import Sylvanite.Proof.Math.Final.SimKid
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Protocol.Client.GameMain
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
/-!
The clients of the final games, which cache keys and speak bytes, as typed clients that validate
the key in every session. This step holds for every hash function.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
open Privacy Function

/-- Handlers that agree on the queries that the program asks. -/
theorem Comp.sim_congr_cost {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
    {c : Comp Q R α} (hc : c.Cost w 0) {h h' : ∀ q, σ → Comp Q' R' (R q × σ)}
    (e : ∀ q s, w q = 0 → h q s = h' q s) (s : σ) : c.sim h s = c.sim h' s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih =>
    have := hc.of_query
    rw [sim_query, sim_query, e q s (by omega)]
    congr 1; funext o; exact ih o.1 ((this.2 _).mono (by omega)) _
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (hc.of_sample b) s)

namespace Seeding
open Suite
variable {S : Suite} (Z : Seeding S) {O : Type}

/-- Blind and Finalize over the seeded oracles. -/
structure ZGen (O : Type) where
  St : Type
  blind : S.ClientKey → S.H.Tag → S.Inputs → Z.M (ℕ × Option (S.Request × St))
  fin : St → S.Response → Z.M (Option O)

variable {Z}
noncomputable def ZGen.oracle (Γ : Z.ZGen O) : ∀ q : S.CQ ⊕ Z.XQ, List (Option Γ.St) →
    Z.M (SumR (S.CRo O) Z.XR q × List (Option Γ.St))
  | .inl (.hash q), s => (·, s) <$> ask (Q := Z.Q) (R := Z.R) (.inl q)
  | .inl (.start pk π tag xs), s => Z.lift (S.checkKey pk π) >>= fun
    | none => pure ((0, none), s ++ [none])
    | some ck => (fun r => ((r.1, r.2.map Prod.fst), s ++ [r.2.map Prod.snd])) <$> Γ.blind ck tag xs
  | .inl (.finish i resp), s =>
    match s[i]? with
    | some (some st) => (·, s.set i none) <$> Γ.fin st resp
    | _ => pure (none, s)
  | .inr x, s => (·, s) <$> extra x

end Seeding

namespace Final
open Suite Seeding Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) {M : Model (TQ C N) (TR C N)} {α : Type}

/-- `typed` with another client. -/
noncomputable abbrev withC (St : Type)
    (blind : (C.suite N).ClientKey → Bytes → List Bytes →
      Comp (TQ C N) (TR C N) (ℕ × Option (Bytes × St)))
    (fin : St → Bytes → Comp (TQ C N) (TR C N) ((ℕ × Option (List Bytes)) × St)) :
    Scheme (TQ C N) (TR C N) ℕ :=
  { typed W (attempts W) Good with St := St, blind := blind, finalize := fin }

noncomputable def encOuts (y : (C.suite N).Outs) : List Bytes := List.ofFn fun i => (y i).elim [] encD

/-- The translator's state: the typed key of each handle, the typed session of each session
(`some none` once it is used), and the number of typed sessions. -/
abbrev Tr (C : Consts P) (N : Proofs P C.hashes) :=
  List (Option (PubKey (C.suite N).H × (C.suite N).pk.Proof)) × List (Option (Option ℕ)) × ℕ

abbrev TEnv (M : Model (TQ C N) (TR C N)) := M.Adv (C.suite N).CQ ((C.suite N).CRo (C.suite N).Outs)

noncomputable def tr : ∀ q : Cli (List Bytes), Tr C N → TEnv M (q.Ans ℕ × Tr C N)
  | .load (.full pk ref), s => (fun r => (([r.1], r.2.map fun k => kref C k.kid),
      s.1 ++ [r.2.bind fun _ => partialInv W.pk (cut pk)], s.2)) <$>
      alone (hon ((typed W (attempts W) Good).validate pk ref))
  | .load (.short ..), s => pure (([], none), s)
  | .start k t xs, s =>
    match s.1[k]? with
    | some (some k) =>
      match partialInv W.tag t, partialInv W.inputs xs with
      | some t, some xs => (fun r : ℕ × Option (C.suite N).Request => (([r.1], r.2.map W.req), s.1,
          s.2.1 ++ [r.2.map fun _ => some s.2.2], s.2.2 + 1)) <$>
          call (RG := (C.suite N).CRo (C.suite N).Outs) (.start k.1 k.2 t xs)
      | _, _ => pure (([0], none), s.1, s.2.1 ++ [none], s.2.2)
    | _ => pure (([], none), s.1, s.2.1 ++ [none], s.2.2)
  | .finish j r, s =>
    match s.2.1[j]? with
    | some (some o) =>
      match o, partialInv W.resp r with
      | some i, some r => (fun y : Option (C.suite N).Outs => (([0], y.map encOuts), s.1,
          s.2.1.set j (some none), s.2.2)) <$>
          call (RG := (C.suite N).CRo (C.suite N).Outs) (.finish i r)
      | _, _ => pure (([0], none), s.1, s.2.1.set j (some none), s.2.2)
    | _ => pure (([], none), s)

noncomputable def zh (Γ : (C.seeding N).ZGen (C.suite N).Outs) (q : (C.suite N).CQ)
    (s : List (Option Γ.St)) :
    Comp (TQ C N) (TR C N) ((C.suite N).CRo (C.suite N).Outs q × List (Option Γ.St)) :=
  liftR (Γ.oracle (.inl q) s)

/-- The typed part of a function on strings and typed queries. -/
abbrev right (H : ∀ q, TR C N q) : ∀ q, (C.seeding N).R q := fun q => H (.inr q)

theorem eval_liftZ (H : ∀ q, TR C N q) (c : (C.seeding N).M α) :
    (liftR c : Comp (TQ C N) (TR C N) α).eval H = c.eval (right H) :=
  eval_subst_of _ _ _ (fun _ => by simp) c

variable {St : Type} {blind fin} {Γ : (C.seeding N).ZGen (C.suite N).Outs}

/-- The byte client `(blind, fin)` is the typed client `Γ` under `H`. -/
structure Speaks (blind : (C.suite N).ClientKey → Bytes → List Bytes →
      Comp (TQ C N) (TR C N) (ℕ × Option (Bytes × St)))
    (fin : St → Bytes → Comp (TQ C N) (TR C N) ((ℕ × Option (List Bytes)) × St))
    (Γ : (C.seeding N).ZGen (C.suite N).Outs) (live : St → Γ.St → Prop) (dead : St → Prop)
    (H : ∀ q, TR C N q) : Prop where
  blind_ok : ∀ ck t xs t' xs', partialInv W.tag t = some t' → partialInv W.inputs xs = some xs' →
    Lift (fun o o' => o.1 = o'.1 ∧ Option.Rel (fun a b => a.1 = W.req b.1 ∧ live a.2 b.2) o.2 o'.2) 0
      ((blind ck t xs).eval H) ((Γ.blind ck t' xs').eval (right H))
  blind_no : ∀ ck t xs, partialInv W.tag t = none ∨ partialInv W.inputs xs = none →
    (blind ck t xs).eval H = PMF.pure (0, none)
  fin_dead : ∀ st r, dead st → ∃ st', dead st' ∧ (fin st r).eval H = PMF.pure ((0, none), st')
  fin_no : ∀ st g r, live st g → partialInv W.resp r = none →
    ∃ st', dead st' ∧ (fin st r).eval H = PMF.pure ((0, none), st')
  fin_ok : ∀ st g r r', live st g → partialInv W.resp r = some r' →
    Lift (fun o o' => o.1 = (0, o'.map encOuts) ∧ dead o.2) 0
      ((fin st r).eval H) ((Γ.fin g r').eval (right H))

variable {live : St → Γ.St → Prop} {dead : St → Prop} {H : ∀ q, TR C N q}

def KeyRel (H : ∀ q, TR C N q) :
    Option (C.suite N).ClientKey → Option (PubKey (C.suite N).H × (C.suite N).pk.Proof) → Prop
  | none, none => True
  | some ck, some k =>
    ((C.seeding N).lift ((C.suite N).checkKey k.1 k.2)).eval (right H) = PMF.pure (some ck)
  | _, _ => False

def SessRel (live : St → Γ.St → Prop) (dead : St → Prop) (u : List (Option Γ.St)) :
    Option ((Bytes × Bytes × List Bytes) × St) → Option (Option ℕ) → Prop
  | none, none => True
  | some a, some none => dead a.2
  | some a, some (some i) => ∃ g, u[i]? = some (some g) ∧ live a.2 g
  | _, _ => False

structure TopRel (live : St → Γ.St → Prop) (dead : St → Prop) (H : ∀ q, TR C N q)
    (s : Final.Clients (C.suite N).ClientKey St) (u : Tr C N × List (Option Γ.St)) : Prop where
  keys : List.Forall₂ (KeyRel H) s.keys u.1.1
  sess : List.Forall₂ (SessRel live dead u.2) s.sessions u.1.2.1
  len : u.1.2.2 = u.2.length
  inj : ∀ j j' i : ℕ, u.1.2.1[j]? = some (some (some i)) → u.1.2.1[j']? = some (some (some i)) → j = j'

theorem SessRel.append {u v : List (Option Γ.St)} : ∀ {a b}, SessRel live dead u a b →
    SessRel live dead (u ++ v) a b
  | none, none, _ => trivial
  | some _, some none, h => h
  | some _, some (some i), ⟨g, h, l⟩ =>
    ⟨g, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h], l⟩

theorem SessRel.lt {u : List (Option Γ.St)} {l l'} (h : List.Forall₂ (SessRel live dead u) l l')
    {j i : ℕ} (e : l'[j]? = some (some (some i))) : i < u.length := by
  rcases Client.forall₂_get h j with ⟨-, e'⟩ | ⟨a, b, -, e', r⟩
  · simp [e] at e'
  · obtain rfl : b = some (some i) := Option.some.inj (e'.symm.trans e)
    cases a with
    | none => exact r.elim
    | some a => obtain ⟨g, h, -⟩ := r; exact (List.getElem?_eq_some_iff.1 h).1

theorem inj_append {l : List (Option (Option ℕ))} {x : Option (Option ℕ)}
    (h : ∀ j j' i : ℕ, l[j]? = some (some (some i)) → l[j']? = some (some (some i)) → j = j')
    (hx : ∀ i, x = some (some i) → ∀ j : ℕ, l[j]? ≠ some (some (some i))) (j j' i : ℕ)
    (e : (l ++ [x])[j]? = some (some (some i))) (e' : (l ++ [x])[j']? = some (some (some i))) :
    j = j' := by
  have k : ∀ j, (l ++ [x])[j]? = some (some (some i)) →
      l[j]? = some (some (some i)) ∨ (j = l.length ∧ x = some (some i)) := fun j e => by
    rcases lt_trichotomy j l.length with c | c | c
    · exact .inl (by rwa [List.getElem?_append_left c] at e)
    · subst c; exact .inr ⟨rfl, by simpa using e⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
  rcases k j e with a | ⟨a, b⟩ <;> rcases k j' e' with a' | ⟨a', b'⟩
  · exact h _ _ _ a a'
  · exact absurd a (hx i b' _)
  · exact absurd a' (hx i b _)
  · omega

theorem inj_set {l : List (Option (Option ℕ))}
    (h : ∀ j j' i : ℕ, l[j]? = some (some (some i)) → l[j']? = some (some (some i)) → j = j')
    (m j j' i : ℕ) (e : (l.set m (some none))[j]? = some (some (some i)))
    (e' : (l.set m (some none))[j']? = some (some (some i))) : j = j' := by
  have k : ∀ j, (l.set m (some none))[j]? = some (some (some i)) → l[j]? = some (some (some i)) :=
    fun j e => by
      rw [List.getElem?_set] at e
      split_ifs at e
      · simp at e
      · exact e
  exact h _ _ _ (k j e) (k j' e')

theorem sess_set {u : List (Option Γ.St)} {l l'} (h : List.Forall₂ (SessRel live dead u) l l')
    (inj : ∀ j j' i : ℕ, l'[j]? = some (some (some i)) → l'[j']? = some (some (some i)) → j = j')
    {j i : ℕ} (e : l'[j]? = some (some (some i))) {a} (ha : dead a.2) :
    List.Forall₂ (SessRel live dead (u.set i none)) (l.set j (some a)) (l'.set j (some none)) := by
  rw [List.forall₂_iff_get] at h ⊢
  refine ⟨by simpa using h.1, fun m h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_set]
  split_ifs with c
  · exact ha
  · have h1' : m < l.length := by simpa using h1
    have h2' : m < l'.length := by simpa using h2
    have r := h.2 m h1' h2'
    simp only [List.get_eq_getElem] at r
    have e2 : l'[m]? = some l'[m] := List.getElem?_eq_getElem _
    generalize l[m] = x at r
    generalize l'[m] = y at r e2
    match x, y, r with
    | none, none, _ => trivial
    | some _, some none, r => exact r
    | some _, some (some i'), ⟨g, r, l⟩ =>
      exact ⟨g, by rw [List.getElem?_set_ne fun d : i = i' => c (inj _ _ _ e (d ▸ e2)), r], l⟩

/-- The clients with short loads refused. -/
noncomputable def noShort (S : Scheme (TQ C N) (TR C N) ℕ) :
    ∀ q : Cli (List Bytes), S.Clients → Comp (TQ C N) (TR C N) (q.Ans ℕ × S.Clients)
  | .load (.short ..), s => pure (([], none), s)
  | q, s => S.clients ⊤ q s

/-- `tr` over the typed clients, as one program. -/
noncomputable def trz (Γ : (C.seeding N).ZGen (C.suite N).Outs) :
    ∀ q : Cli (List Bytes), Tr C N × List (Option Γ.St) →
    Comp (TQ C N) (TR C N) (q.Ans ℕ × Tr C N × List (Option Γ.St))
  | .load (.full pk ref), (s, u) => (fun r => (([r.1], r.2.map fun k => kref C k.kid),
      (s.1 ++ [r.2.bind fun _ => partialInv W.pk (cut pk)], s.2), u)) <$>
      (typed W (attempts W) Good).validate pk ref
  | .load (.short ..), s => pure (([], none), s)
  | .start k t xs, (s, u) =>
    match s.1[k]? with
    | some (some k) =>
      match partialInv W.tag t, partialInv W.inputs xs with
      | some t, some xs => (fun r => (([r.1.1], r.1.2.map W.req), (s.1,
          s.2.1 ++ [r.1.2.map fun _ => some s.2.2], s.2.2 + 1), r.2)) <$>
          zh Γ (.start k.1 k.2 t xs) u
      | _, _ => pure (([0], none), (s.1, s.2.1 ++ [none], s.2.2), u)
    | _ => pure (([], none), (s.1, s.2.1 ++ [none], s.2.2), u)
  | .finish j r, (s, u) =>
    match s.2.1[j]? with
    | some (some o) =>
      match o, partialInv W.resp r with
      | some i, some r => (fun y => (([0], y.1.map encOuts), (s.1,
          s.2.1.set j (some none), s.2.2), y.2)) <$> zh Γ (.finish i r) u
      | _, _ => pure (([0], none), (s.1, s.2.1.set j (some none), s.2.2), u)
    | _ => pure (([], none), s, u)

theorem serve_tr (q : Cli (List Bytes)) (s : Tr C N × List (Option Γ.St)) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> serve (M := M) (zh Γ) (tr W Good q s.1) s.2 =
      hon (trz W Good Γ q s) := by
  obtain ⟨s, u⟩ := s
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, tag, xs⟩ | ⟨j, r⟩
  · simp [tr, trz]
  · rfl
  · simp only [tr, trz]
    split
    · split
      · simp
      · rfl
    · rfl
  · simp only [tr, trz]
    split
    · split
      · simp
      · rfl
    · rfl

theorem clients_start_no {Q R L} (S : Scheme Q R L) (s : S.Clients) {k t xs}
    (e : s.keys[k]? = none ∨ s.keys[k]? = some none) : S.clients ⊤ (.start k t xs) s =
      .pure (([], none), { s with sessions := s.sessions ++ [none] }) := by
  rcases e with e | e <;> simp only [Scheme.clients, e] <;> rfl

theorem clients_start_ok {Q R L} (S : Scheme Q R L) (s : S.Clients) {k t xs ck}
    (e : s.keys[k]? = some (some ck)) : S.clients ⊤ (.start k t xs) s =
      S.blind ck t xs >>= fun r => .pure (([r.1], r.2.map Prod.fst), { s with
        sessions := s.sessions ++ [r.2.map fun o => ((S.cref ck, t, xs), o.2)] }) := by
  simp only [Scheme.clients, e]; rfl

theorem validate_rel {pk ref l k}
    (det : ∀ pk π, ∃ o, ((C.seeding N).lift ((C.suite N).checkKey pk π)).eval (right H) = PMF.pure o)
    (h : (l, k) ∈ (((typed W (attempts W) Good).validate pk ref).eval H).support) :
    KeyRel H k (k.bind fun _ => partialInv W.pk (cut pk)) := by
  cases k with
  | none => trivial
  | some ck =>
    simp only [typed, attempts, eval_map, eval_liftZ, wValidate] at h
    obtain ⟨_, h, e⟩ := (mem_support_map_iff _ _ _).1 h
    obtain ⟨o, ho, rfl⟩ := (mem_support_map_iff _ _ _).1 h
    obtain rfl : o = some ck := (Option.filter_eq_some_iff.1 (congrArg Prod.snd e)).1
    cases c : partialInv W.pk (cut pk) with
    | none => rw [c] at ho; cases (mem_support_pure_iff _ _).1 ho
    | some k =>
      simp only [c] at ho
      obtain ⟨o, e⟩ := det k.1 k.2
      show _ = _
      rw [e] at ho ⊢
      exact congrArg PMF.pure ((mem_support_pure_iff _ _).1 ho).symm

theorem top_step (sp : Speaks W blind fin Γ live dead H)
    (det : ∀ pk π, ∃ o, ((C.seeding N).lift ((C.suite N).checkKey pk π)).eval (right H) = PMF.pure o)
    (q : Cli (List Bytes)) (s : (withC W Good St blind fin).Clients)
    (u : Tr C N × List (Option Γ.St)) (h : TopRel live dead H s u) :
    Lift (fun o o' => o.1 = o'.1 ∧ TopRel live dead H o.2 o'.2) 0
      ((noShort (withC W Good St blind fin) q s).eval H) ((trz W Good Γ q u).eval H) := by
  obtain ⟨⟨ks, ss, n⟩, u⟩ := u
  obtain ⟨hk, hs, hn, hi⟩ := h
  simp only at hk hs hn hi
  subst hn
  have none' : List.Forall₂ (SessRel live dead u) (s.sessions ++ [none]) (ss ++ [none]) :=
    List.rel_append hs (.cons trivial .nil)
  have inj' := inj_append (x := none) hi (by simp)
  rcases q with (⟨pk, ref⟩ | _) | ⟨k, tag, xs⟩ | ⟨j, r⟩
  · simp only [noShort, Scheme.clients, trz, eval_bind, eval_map, pure_def, eval_pure]
    refine Lift.bind_same _ fun ⟨l, k⟩ ho => Lift.pure ⟨rfl, ?_, hs, rfl, hi⟩
    exact List.rel_append hk (.cons (validate_rel W Good det ho) .nil)
  · exact Lift.pure ⟨rfl, hk, hs, rfl, hi⟩
  · simp only [noShort, trz]
    rcases Client.forall₂_get hk k with ⟨e, e'⟩ | ⟨a, b, e, e', r⟩
    · rw [clients_start_no _ s (.inl e)]
      simp only [e']; exact Lift.pure ⟨rfl, hk, none', rfl, inj'⟩
    match a, b, r, e, e' with
    | none, none, _, e, e' =>
      rw [clients_start_no _ s (.inr e)]
      simp only [e']; exact Lift.pure ⟨rfl, hk, none', rfl, inj'⟩
    | some ck, some k, r, e, e' =>
      rw [clients_start_ok _ s e]
      simp only [e', eval_bind]
      split
      · rename_i t xs' ht hx
        simp only [zh, eval_map, eval_liftZ, ZGen.oracle, eval_bind, show _ = _ from r,
          PMF.pure_bind, PMF.map_comp]
        refine (Lift.bind (δ := 0) (sp.blind_ok ck _ _ _ _ ht hx) ?_).mono (fun _ _ h => h) (by simp)
        rintro ⟨n, o⟩ - ⟨_, o'⟩ - ⟨rfl, ho⟩
        cases ho with
        | none =>
          exact Lift.pure ⟨rfl, hk, List.rel_append (hs.imp fun _ _ => SessRel.append)
            (.cons trivial .nil), by simp, inj'⟩
        | some ho =>
          refine Lift.pure ⟨by simp [ho.1], hk, List.rel_append (hs.imp fun _ _ => SessRel.append)
            (.cons ⟨_, by simp, ho.2⟩ .nil), by simp, inj_append hi ?_⟩
          rintro i ⟨⟩ j e
          exact lt_irrefl _ (SessRel.lt hs e)
      · rename_i hn
        rw [sp.blind_no ck tag xs (by
          rcases c : partialInv W.tag tag with _ | t
          · exact .inl rfl
          rcases c' : partialInv W.inputs xs with _ | x
          · exact .inr rfl
          exact (hn _ _ c c').elim), PMF.pure_bind]
        exact Lift.pure ⟨rfl, hk, none', rfl, inj'⟩
  · simp only [noShort, Scheme.clients, trz]
    rcases Client.forall₂_get hs j with ⟨e, e'⟩ | ⟨a, b, e, e', r'⟩
    · simp only [e, e']; exact Lift.pure ⟨rfl, hk, hs, rfl, hi⟩
    match a, b, r' with
    | none, none, _ => simp only [e, e']; exact Lift.pure ⟨rfl, hk, hs, rfl, hi⟩
    | some (a, st), some none, r' =>
      obtain ⟨st', d, ev⟩ := sp.fin_dead st r r'
      simp only [e, e', top_le_iff, ENat.natCast_ne_top, if_false, eval_bind, ev, PMF.pure_bind]
      exact Lift.pure ⟨rfl, hk, Client.forall₂_set hs j d, rfl, inj_set hi j⟩
    | some (a, st), some (some i), ⟨g, hg, lv⟩ =>
      simp only [e, e', top_le_iff, ENat.natCast_ne_top, if_false, eval_bind]
      rcases c : partialInv W.resp r with _ | r'
      · obtain ⟨st', d, ev⟩ := sp.fin_no st g r lv c
        simp only [ev, PMF.pure_bind]
        exact Lift.pure ⟨rfl, hk, Client.forall₂_set hs j d, rfl, inj_set hi j⟩
      · simp only [zh, eval_map, eval_liftZ, ZGen.oracle, hg, PMF.map_comp]
        refine (Lift.bind (δ := 0) (sp.fin_ok st g r r' lv c) ?_).mono (fun _ _ h => h) (by simp)
        rintro ⟨_, st'⟩ - y - ⟨rfl, d⟩
        exact Lift.pure ⟨rfl, hk, sess_set hs hi e' d, by simp, inj_set hi j⟩

/-- The translated environment. -/
noncomputable def trEnv (A : Scheme.Env M ℕ α) : TEnv M α :=
  Prod.fst <$> wrap (tr W Good) A ([], [], 0)

theorem serve_noShort (S : Scheme (TQ C N) (TR C N) ℕ) {A : Scheme.Env M ℕ α}
    (hA : Calls A Scheme.Cli.wShort 0) : serve (S.clients ⊤) A {} = serve (noShort S) A {} :=
  sim_congr_cost hA (by
    rintro (q | (_ | _) | _ | _) s h
    exacts [rfl, rfl, (by cases h), rfl, rfl]) _

theorem serve_trEnv (A : Scheme.Env M ℕ α) : Prod.fst <$> serve (zh Γ) (trEnv W Good A) [] =
    Prod.fst <$> serve (trz W Good Γ) A (([], [], 0), []) := by
  rw [trEnv, serve_map, serve_wrap_of _ _ _ (serve_tr W Good)]
  simp only [Functor.map_map]

end Final
end Sylvanite
