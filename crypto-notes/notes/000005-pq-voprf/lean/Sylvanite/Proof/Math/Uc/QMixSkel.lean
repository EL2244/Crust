import Sylvanite.Spec.Uc.QMix
import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! The wrapper as bookkeeping that does not depend on the inside client, and four operations
that do. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Swap
open Quantum Model Inside
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α : Type} [DecidableEq Q] (S : Scheme Q R Leak)
  (M : Reg Q) (free : Q → Prop)

/-- The calls of an environment. -/
abbrev XQ := (Op R M ⊕ Q) ⊕ Call free
abbrev XR : XQ (R := R) M free → Type := SumR (SumR OpR R) (Call.Ans R Leak)

inductive In
  | out (x : XQ (R := R) M free)
  | hash (q : Q)
  | query (q : Query R M)
  | start (j : ℕ) (ck : S.CK) (t : Bytes) (xs : List Bytes)
  | finish (j : ℕ) (resp : Bytes)

variable {S M free}
abbrev In.Ans : In S M free → Type
  | .out x => XR (Leak := Leak) M free x
  | .hash q => R q
  | .query _ => Unit
  | .start .. => Leak × Option Bytes
  | .finish .. => Option (Leak × Option (List Bytes))

variable (S) in
structure Skel where
  live : List (Option (Bytes × Bytes)) := []
  labels : List (ℕ × Bytes) := []
  held : List (Option (ℕ ⊕ S.CK)) := []
  sessions : List (Option (ℕ ⊕ Unit)) := []
  loads : ℕ := 0
  starts : ℕ := 0
  valid : List Bytes := []
  rejected : ℕ := 0
  early : Bool := false
  /-- The keys accepted inside, and the sessions started inside. -/
  shown : List (Load × S.CK) := []
  asked : List (S.CK × Bytes × List Bytes) := []

variable (S M free) in
abbrev SProg := Comp (In S M free) In.Ans

def op (x : In S M free) : SProg S M free x.Ans := ask (R := In.Ans) x
def ext (q : Call free) : SProg S M free (q.Ans R Leak) := op (.out (.inr q))
def hashed {β} (c : Comp Q R β) : SProg S M free β := c.subst fun q => op (.hash q)

variable (made : List (Scheme.Given Leak)) (lim : ℕ∞)

def onLive (s : Skel S) (i : ℕ) (q : Call free) (d : q.Ans R Leak) :
    SProg S M free (q.Ans R Leak × Skel S) :=
  if (s.live.getD i none).isSome then (·, s) <$> ext q else pure (d, s)

def pass (l : Load) (s : Skel S) : SProg S M free ((List Leak × Option Bytes) × Skel S) :=
  (fun r => (r, { s with held := s.held ++ [r.2.map fun _ => .inl s.loads], loads := s.loads + 1 })) <$>
    ext (.cli (.load l))

def sort (pk : Bytes) (l : Load) (o : Leak × Option S.CK) (s : Skel S) :
    SProg S M free ((List Leak × Option Bytes) × Skel S) :=
  match o.2 with
  | none => pure (([o.1], none), { s with held := s.held ++ [none] })
  | some ck =>
    if S.cref ck ∉ refs made then
      pure (([o.1], some (S.cref ck)), { s with
        held := s.held ++ [some (.inr ck)], valid := S.cref ck :: s.valid, shown := (l, ck) :: s.shown })
    else if s.live.any (·.any (·.2 = S.cref ck)) then pass (.full pk (some (S.cref ck))) s
    else pure (([o.1], none), { s with held := s.held ++ [none], early := true })

def answer : ∀ q : Call free, Skel S → SProg S M free (q.Ans R Leak × Skel S)
  | .hash q h, s => (·, s) <$> ext (.hash q h)
  | .key src, s =>
    let r := if src.any (· ∈ s.labels) then ([], none) else made.getD s.live.length ([], none)
    pure (r, { s with live := s.live ++ [r.2], labels := src.toList ++ s.labels })
  | .corrupt i, s => onLive s i (.corrupt i) none
  | .upkeep i, s => onLive s i (.upkeep i) ([], none)
  | .eval i t req, s => onLive s i (.eval i t req) ([], none)
  | .value i t x, s => onLive s i (.value i t x) ([], none)
  | .check i t x y, s => onLive s i (.check i t x y) ([], false)
  | .cli (.load (.full pk ref)), s => hashed (S.validate pk ref) >>= fun o => sort made pk (.full pk ref) o s
  | .cli (.load (.short sh ref)), s =>
    if ref ∈ refs made then pass (.short sh ref) s
    else if ref ∉ s.valid then pure (([], none), { s with held := s.held ++ [none] }) else
    (fun o => (([o.1], o.2.map S.cref), { s with
      held := s.held ++ [o.2.map .inr], shown := o.2.toList.map (.short sh ref, ·) ++ s.shown })) <$>
      hashed (S.stored sh ref)
  | .cli (.start k t xs), s =>
    match s.held[k]?.join with
    | none => pure (([], none), { s with sessions := s.sessions ++ [none] })
    | some (.inl k') => (fun r => (r, { s with
        sessions := s.sessions ++ [r.2.map fun _ => .inl s.starts], starts := s.starts + 1 })) <$>
        ext (.cli (.start k' t xs))
    | some (.inr ck) => (fun o => (([o.1], o.2), { s with
        sessions := s.sessions ++ [some (.inr ())], asked := (ck, t, xs) :: s.asked })) <$>
        op (.start s.sessions.length ck t xs)
  | .cli (.finish j resp), s =>
    match s.sessions[j]?.join with
    | none => pure (([], none), s)
    | some e => if lim ≤ s.rejected then pure (([], none), s) else
      match e with
      | .inl j' => (fun o => (o, { s with rejected := s.rejected + if o.2.isSome then 0 else 1 })) <$>
          ext (.cli (.finish j' resp))
      | .inr _ => (fun o => o.elim (([], none), s) fun o =>
          (([o.1], o.2), { s with rejected := s.rejected + if o.2.isSome then 0 else 1 })) <$>
          op (.finish j resp)

def step : ∀ q : XQ (R := R) M free, Skel S → SProg S M free (XR (Leak := Leak) M free q × Skel S)
  | .inl (.inl (.act J)), s => (·, s) <$> op (.out (.inl (.inl (.act J))))
  | .inl (.inl (.query q)), s => (·, s) <$> op (.query q)
  | .inl (.inr q), s => (·, s) <$> op (.hash q)
  | .inr q, s => answer made lim q s

variable [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- The bookkeeping around `Z`. -/
noncomputable def skel (Z : Env (qrom R M) free Leak α) : SProg S M free (α × Skel S) :=
  Comp.sim (Q := XQ (R := R) M free) (R := XR M free) (step made lim) Z {}

variable (I : Inside S)

/-- Sessions, programmed entries and the table. -/
abbrev Inner := (ℕ → Option I.St) × Log Q R × Log Q R

noncomputable def onTable {β} (c : Comp Q R β) (P T : Log Q R) :
    Comp (XQ (R := R) M free) (XR (Leak := Leak) M free) (β × Log Q R) :=
  (c.sim (I.look made P) T).subst fun q => ask (R := XR (Leak := Leak) M free) (.inl (.inr q))

noncomputable def inner : ∀ x : In S M free, Inner I →
    Comp (XQ (R := R) M free) (XR (Leak := Leak) M free) (x.Ans × Inner I)
  | .out x, n => (·, n) <$> ask x
  | .hash q, n => (fun o => (o.1, n.1, n.2.1, o.2)) <$> onTable made I (ask q) n.2.1 n.2.2
  | .query q, n => coin ((readAll ask (M.D.toList.filter (I.foreign (refs made)))).run
      (ro (unif R)) n.2.2) >>= fun o => (·, n.1, n.2.1, o.2) <$>
      ask (R := XR (Leak := Leak) M free) (.inl (.inl (.query (overQuery (n.2.1 ++ o.2) q))))
  | .start j ck t xs, n => (fun o => ((o.1.1.1, o.1.1.2.map Prod.fst),
      Function.update n.1 j (o.1.1.2.map Prod.snd), o.1.2 ++ n.2.1, o.2)) <$>
      onTable made I (I.start ck t xs) n.2.1 n.2.2
  | .finish j resp, n => match n.1 j with
    | none => pure (none, n)
    | some st => (fun o => (some o.1.1, Function.update n.1 j (some o.1.2), n.2.1, o.2)) <$>
        onTable made I (I.finish st resp) n.2.1 n.2.2

def sess (f : ℕ → Option I.St) (j : ℕ) (e : Option (ℕ ⊕ Unit)) : Option (ℕ ⊕ I.St) :=
  e.bind (Sum.elim (fun k => some (.inl k)) fun _ => (f j).map .inr)

/-- The wrapper's state. -/
def build (s : Skel S × Inner I) : I.State :=
  { live := s.1.live, labels := s.1.labels, held := s.1.held
    sessions := s.1.sessions.mapIdx (sess I s.2.1), loads := s.1.loads, starts := s.1.starts
    valid := s.1.valid, rejected := s.1.rejected, patch := s.2.2.1, table := s.2.2.2
    early := s.1.early, asked := s.1.asked }

theorem alone_hon {β} (c : Comp Q R β) : (alone (hon c) : Env (qrom R M) free Leak β) =
    c.subst fun q => ask (R := XR (Leak := Leak) M free) (.inl (.inr q)) := by
  rw [alone, hon, subst_subst]; rfl

theorem sim_hashed {β} (c : Comp Q R β) (n : Inner I) :
    (hashed (S := S) (M := M) (free := free) c).sim (inner made I) n =
      (fun o => (o.1, n.1, n.2.1, o.2)) <$> onTable made I c n.2.1 n.2.2 := by
  obtain ⟨f, P, T⟩ := n
  induction c generalizing T with
  | pure a => rfl
  | sample p k ih => simp only [hashed, onTable] at ih ⊢; simp [ih, map_def]
  | query q k ih => simp only [hashed, onTable] at ih ⊢; simp only [op, map_def] at ih ⊢; simp [ih, inner, onTable, map_def]

theorem run_eq {β} (c : Comp Q R β) (s : Skel S × Inner I) :
    (I.run made c (build I s) : Env (qrom R M) free Leak _) =
      (fun o => (o.1, build I (s.1, s.2.1, s.2.2.1, o.2))) <$> onTable made I c s.2.2.1 s.2.2.2 := by
  rw [Inside.run, alone_hon]; rfl

theorem mapIdx_update (l : List (Option (ℕ ⊕ Unit))) (f : ℕ → Option I.St) (v) :
    l.mapIdx (sess I (Function.update f l.length v)) = l.mapIdx (sess I f) :=
  List.ext_getElem (by simp) fun i h _ => by
    simp only [List.length_mapIdx] at h
    simp [sess, Function.update_of_ne h.ne]

theorem mapIdx_set {l : List (Option (ℕ ⊕ Unit))} {j} (h : l[j]?.join = some (.inr ()))
    (f : ℕ → Option I.St) (v) :
    (l.mapIdx (sess I f)).set j (some (.inr v)) = l.mapIdx (sess I (Function.update f j (some v))) :=
  List.ext_getElem (by simp) fun i h₁ _ => by
    simp only [List.length_set, List.length_mapIdx] at h₁
    by_cases e : j = i
    · subst e
      rw [List.getElem?_eq_getElem h₁, Option.join_some] at h
      simp [sess, h]
    · simp [sess, e, Function.update_of_ne (Ne.symm e)]

noncomputable def close {β} (n : Inner I) (x : SProg S M free (β × Skel S)) :
    Comp (XQ (R := R) M free) (XR (Leak := Leak) M free) (β × I.State) :=
  (fun o => (o.1.1, build I (o.1.2, o.2))) <$> x.sim (inner made I) n

theorem ite_app {A B : Type*} (F : B → A) {c : Prop} {d d' : Decidable c} {a b a' b'} (h₁ : a = F a')
    (h₂ : b = F b') : @ite _ c d a b = F (@ite _ c d' a' b') := by
  by_cases h : c <;> simp [h, h₁, h₂]

noncomputable def stepX (q : XQ (R := R) M free) (s : I.State) :
    Comp (XQ (R := R) M free) (XR (Leak := Leak) M free) (XR (Leak := Leak) M free q × I.State) :=
  I.step made lim q s

theorem step_eq (q : XQ (R := R) M free) (s : Skel S × Inner I) :
    stepX made lim I q (build I s) =
      (fun o => (o.1.1, build I (o.1.2, o.2))) <$> (step made lim q s.1).sim (inner made I) s.2 := by
  obtain ⟨s, f, P, T⟩ := s
  unfold stepX
  have hp : ∀ l f P T, (I.pass l (build I (s, f, P, T)) : Comp (XQ (R := R) M free) (XR M free) _) =
      (fun o => (o.1.1, build I (o.1.2, o.2))) <$> (pass l s).sim (inner made I) (f, P, T) := by
    intro l f P T
    simp only [Inside.pass, pass, ext, op, sim_map, sim_ask, inner, Functor.map_map]; rfl
  have hl : ∀ i q d, (I.onLive (build I (s, f, P, T)) i q d : Comp (XQ (R := R) M free) (XR M free) _) =
      (fun o => (o.1.1, build I (o.1.2, o.2))) <$> (onLive s i q d).sim (inner made I) (f, P, T) := by
    intro i q d
    unfold Inside.onLive onLive
    change (if (s.live.getD i none).isSome then _ else _) = _
    split_ifs
    · simp only [ext, op, sim_map, sim_ask, inner, Functor.map_map]; rfl
    · rfl
  rcases q with ((J | q) | q) | q
  · simp only [step, op, sim_map, sim_ask, inner, Functor.map_map]; rfl
  · simp only [step, op, sim_map, sim_ask, inner, Functor.map_map, _root_.map_bind]; rfl
  · simp only [step, op, sim_map, sim_ask, inner, Functor.map_map]; exact run_eq made I _ _
  rcases q with _ | _ | _ | _ | _ | _ | _ | ((⟨pk, ref⟩ | ⟨sh, ref⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩)
  · simp only [step, answer, ext, op, sim_map, sim_ask, inner, Functor.map_map]; rfl
  · rfl
  · exact hl _ (.corrupt _) _
  · exact hl _ (.upkeep _) _
  · exact hl _ (.eval ..) _
  · exact hl _ (.value ..) _
  · exact hl _ (.check ..) _
  · simp only [Inside.step, Inside.answer, step, answer, sim_bind, sim_hashed, _root_.map_bind,
      bind_map_left]
    erw [run_eq, bind_map_left]
    congr 1; funext ⟨⟨l, o⟩, T'⟩
    cases o with
    | none => rfl
    | some ck =>
      simp only [Inside.sort, sort]
      change (if _ then _ else if s.live.any _ then _ else _) = _
      split_ifs
      exacts [hp .., rfl, rfl]
  · simp only [Inside.step, Inside.answer, step, answer]
    refine ite_app (close made I (f, P, T)) (hp ..) ?_
    refine ite_app (close made I (f, P, T)) rfl ?_
    simp only [close, sim_map, sim_hashed, Functor.map_map]
    erw [run_eq, bind_map_left]; rfl
  · simp only [Inside.step, Inside.answer, step, answer]
    change (match s.held[k]?.join with | none => _ | some (.inl k') => _ | some (.inr ck) => _) = _
    rcases s.held[k]?.join with _ | k' | ck
    · refine congrArg Comp.pure ?_
      simp [build, sess, List.mapIdx_append]
    · simp only [ext, op, sim_map, sim_ask, inner, Functor.map_map]
      congr 1; funext ⟨l, o⟩
      cases o <;> simp [build, sess, List.mapIdx_append]
    · simp only [op, sim_map, sim_ask, inner, Functor.map_map]
      erw [run_eq, Functor.map_map]
      congr 1; funext o
      simp [build, List.mapIdx_append, mapIdx_update, sess, Function.comp_def]
  · simp only [Inside.step, Inside.answer, step, answer]
    have e : (build I (s, f, P, T)).sessions[j]?.join = sess I f j s.sessions[j]?.join := by
      simp only [build, List.getElem?_mapIdx]; cases s.sessions[j]? <;> rfl
    rw [e]
    change (match sess I f j s.sessions[j]?.join with
      | none => _ | some e => if lim ≤ s.rejected then _ else _) = _
    rcases e' : s.sessions[j]?.join with _ | j' | _
    · rfl
    · simp only [sess, Option.bind_some, Sum.elim_inl]
      refine ite_app (close made I (f, P, T)) rfl ?_
      simp only [close, ext, op, sim_map, sim_ask, inner, Functor.map_map]; rfl
    · simp only [sess, Option.bind_some, Sum.elim_inr]
      rcases e₂ : f j with _ | st
      · split_ifs
        · rfl
        · simp only [op, sim_map, sim_ask, inner, e₂]; rfl
      · simp only [Option.map_some]
        refine ite_app (close made I (f, P, T)) rfl ?_
        simp only [close, op, sim_map, sim_ask, inner, e₂, Functor.map_map]
        erw [run_eq, Functor.map_map]
        congr 1; funext o
        simp only [build, Option.elim, mapIdx_set I e']

theorem sim_eq (Z : Comp (XQ (R := R) M free) (XR (Leak := Leak) M free) α) (s : Skel S × Inner I) :
    Z.sim (stepX made lim I) (build I s) =
      (fun o => (o.1.1, build I (o.1.2, o.2))) <$> (Z.sim (step made lim) s.1).sim (inner made I) s.2 := by
  induction Z generalizing s with
  | pure a => rfl
  | sample p k ih => simp only [sim_sample, map_def, sample_bind] at ih ⊢; simp only [ih]
  | query q k ih =>
    rw [sim_query, sim_query, sim_bind, _root_.map_bind]
    rw [step_eq, bind_map_left]
    congr 1; funext o; exact ih _ (_, _)

/-- The wrapper after its keys. -/
theorem env_eq (u : ℕ) (Z : Env (qrom R M) free Leak α) : I.env u lim Z = keys u >>= fun made =>
    (fun o => (o.1.1, build I (o.1.2, o.2))) <$>
      (skel made lim Z).sim (inner made I) (fun _ => none, [], []) := by
  unfold Inside.env; congr 1; funext made; exact sim_eq made lim I Z ({}, fun _ => none, [], [])

/-- The wrapper, and then a program `j` on its oracle. -/
noncomputable def judged {β} (u : ℕ) (Z : Env (qrom R M) free Leak α)
    (j : List (S.CK × Bytes × List Bytes) → Comp Q R β) : Env (qrom R M) free Leak ((α × Bool) × β) :=
  keys u >>= fun made => Z.sim (I.step made lim) {} >>= fun o =>
    (fun b => ((o.1, o.2.early), b.1)) <$> I.run made (j o.2.asked) o.2

end Sylvanite.Final.Uc.Swap
