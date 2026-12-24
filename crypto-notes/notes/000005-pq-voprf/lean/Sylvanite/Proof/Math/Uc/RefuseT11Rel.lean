import Sylvanite.Proof.Math.Uc.RefuseT11Sem
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Uc.RareBase
/-! The relation between the ghost and the desk, and what each operation does to the ghost. -/
open ENNReal
namespace Sylvanite.Final.Uc.T11
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {H : Q → A} {α β : Type}
set_option linter.unusedSectionVars false

variable (P H) in
/-- A wrong candidate passes, or a fresh input has no value under its key. -/
def Bad (g : Ghost C F) : Prop :=
  (∃ e ∈ g.tested, ∃ ref c, Gives H (symbolAt P g.servers e.1) (some (ref, c)) ∧ e.2 c ≠ c ∧
    (P.split (H (P.last (ref, e.1.2.1, e.1.2.2, e.2 c)))).1 =
      (P.split (H (P.last (ref, e.1.2.1, e.1.2.2, c)))).1) ∨
  ∃ p ∈ g.nonces, (g.servers.keys[p.1]?.join).isSome ∧ Gives H (symbolAt P g.servers p) none

def Mono (g g' : Ghost C F) : Prop :=
  g.servers.keys <+: g'.servers.keys ∧ g.tested ⊆ g'.tested ∧ g.nonces ⊆ g'.nonces

theorem join_prefix {γ} {l l' : List (Option γ)} (h : l <+: l') {i : ℕ} {a} (e : l[i]?.join = some a) :
    l'[i]?.join = some a := by
  obtain ⟨r, rfl⟩ := h
  have : i < l.length := by
    by_contra c; rw [List.getElem?_eq_none (by omega)] at e; cases e
  rwa [List.getElem?_append_left this]

theorem symbolAt_eq {sv : S.Servers} {p : Triple} {k} (e : sv.keys[p.1]?.join = some k) :
    symbolAt P sv p = Option.map (S.ref k.1, ·) <$> P.symbol (P.key k.1) (S.ref k.1) p.2.1 p.2.2 := by
  simp [symbolAt, e]

theorem Bad.mono {g g' : Ghost C F} (h : Bad P H g) (m : Mono g g') : Bad P H g' := by
  have k : ∀ p : Triple, (g.servers.keys[p.1]?.join).isSome → (g'.servers.keys[p.1]?.join).isSome ∧
      symbolAt P g'.servers p = symbolAt P g.servers p := fun p e => by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 e
    have := join_prefix m.1 e
    exact ⟨by simp [this], by rw [symbolAt_eq e, symbolAt_eq this]⟩
  rcases h with ⟨e, he, r, c, a, b⟩ | ⟨p, hp, a, b⟩
  · refine .inl ⟨e, m.2.1 he, r, c, (k _ ?_).2 ▸ a, b⟩
    by_contra n
    have : symbolAt P g.servers e.1 = pure none := by simp [symbolAt, Option.not_isSome_iff_eq_none.1 n]
    rw [this] at a
    cases Gives.eq a (may_pure.2 rfl)
  · exact .inr ⟨p, m.2.2 hp, (k p a).1, (k p a).2 ▸ b⟩

theorem onKey_leaves {γ} (s : S.Servers) (i d) (c : S.SK → Bytes → Comp Q (fun _ => A) γ) :
    Leaves (fun o => o.2 = s) (S.onKey s i d c) := by
  unfold onKey; split
  exacts [.map _ fun _ => rfl, .pure rfl]

/-- The servers' keys change only when a key is made. -/
theorem servers_keys (q : Srv) (s : S.Servers) (h : q.wKey = 0) :
    Leaves (fun o => o.2.keys = s.keys ∧ o.2.masters = s.masters) (S.servers q s) := by
  have a := fun {γ} i d (c : S.SK → Bytes → Comp Q (fun _ => A) γ) => onKey_leaves s i d c
  have b : ∀ {γ} {c : Comp Q (fun _ => A) (γ × S.Servers)}, Leaves (fun o => o.2 = s) c →
      Leaves (fun o => o.2.keys = s.keys ∧ o.2.masters = s.masters) c := fun hc => by
    simpa using hc.map' (k := id) fun _ e => (by rw [id, e]; exact ⟨rfl, rfl⟩)
  cases q with
  | key => cases h
  | start => exact (a ..).then' fun _ e => .pure (by dsimp only; rw [e]; exact ⟨rfl, rfl⟩)
  | finish =>
    unfold servers; dsimp only; split
    exacts [.map _ fun _ => ⟨rfl, rfl⟩, .pure ⟨rfl, rfl⟩]
  | _ => unfold servers; exact b (a ..)

variable (H) in
def Good (s : S.Servers) : Prop :=
  (∀ k, some k ∈ s.keys → Made S H k.1 k.2) ∧ ∀ e ∈ s.masters, e.2 ∈ S.master.support

theorem may_key (hl : Laws U bytes H) {src} {s : S.Servers} (hs : Good H s) {o}
    (ho : May H (S.servers (.key src) s) o) : Good H o.2 ∧
      ∃ k, o.2.keys = s.keys ++ [k] ∧ o.1.2 = k.map fun k => (k.2, S.ref k.1) := by
  obtain ⟨⟨sd, s'⟩, h1, h2⟩ := may_bind.1 ho
  have : s'.keys = s.keys ∧ (∀ e ∈ s'.masters, e.2 ∈ S.master.support) ∧
      ∀ x, sd = some x → x ∈ S.seed.support := by
    rcases src with _ | ⟨j, l⟩
    · obtain ⟨x, hx, e⟩ := may_map.1 h1
      cases e
      exact ⟨rfl, hs.2, fun _ e => by cases e; simpa [May] using hx⟩
    · unfold newSeed at h1; dsimp only at h1; split at h1
      · cases may_pure.1 h1; exact ⟨rfl, hs.2, nofun⟩
      obtain ⟨⟨m, ms⟩, hm, h1⟩ := may_bind.1 h1
      obtain ⟨x, hx, h1⟩ := may_bind.1 h1
      cases may_pure.1 h1
      have hm : m ∈ S.master.support ∧ ∀ e ∈ ms, e.2 ∈ S.master.support := by
        rw [May, eval_coin] at hm
        cases e : s.masters.get j with
        | some r =>
          simp only [ro, e] at hm; cases (PMF.mem_support_pure_iff ..).1 hm
          exact ⟨hs.2 _ (Log.mem_of_get e), hs.2⟩
        | none =>
          simp only [ro, e] at hm
          obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 hm
          cases e
          exact ⟨hr, List.forall_mem_cons.2 ⟨hr, hs.2⟩⟩
      obtain ⟨y, hy, e⟩ := hl.derive m hm.1 l
      exact ⟨rfl, hm.2, fun _ c => by cases c; rw [Gives.eq e hx]; exact hy⟩
  rcases sd with _ | x
  · cases may_pure.1 h2
    exact ⟨⟨fun k e => hs.1 k (by simpa [this.1] using e), this.2.1⟩, none, by simp [this.1], rfl⟩
  · obtain ⟨⟨l, k⟩, h3, h4⟩ := may_bind.1 h2
    cases may_pure.1 h4
    refine ⟨⟨fun k' e => ?_, this.2.1⟩, k, by simp [this.1], rfl⟩
    rcases List.mem_append.1 e with e | e
    · exact hs.1 _ (this.1 ▸ e)
    · cases List.mem_singleton.1 e
      exact ⟨x, this.2.2 x rfl, l, h3⟩

theorem ghost_mono (q : Op Q F) (g : Ghost C F) : Leaves (fun o => Mono g o.2) (ghost U bytes q g) := by
  have r : Mono g g := ⟨List.prefix_rfl, List.Subset.refl _, List.Subset.refl _⟩
  cases q with
  | srv q =>
    refine Leaves.map' (q := fun o => g.servers.keys <+: o.2.keys) (.of_subst ?_ _) fun _ e => ⟨e, r.2⟩
    cases q with
    | key src =>
      refine Leaves.then' (q := fun o => o.2.keys = g.servers.keys) ?_ fun ⟨a, s⟩ e => ?_
      · rcases src with _ | ⟨j, l⟩
        · exact .map _ fun _ => rfl
        · unfold newSeed; dsimp only; split
          exacts [.pure rfl, .bind _ fun _ => .bind _ fun _ => .pure rfl]
      · dsimp only at e ⊢
        split
        exacts [.bind _ fun _ => .pure (by simp [e]), .pure (by simp [e])]
    | _ => simpa using (servers_keys _ _ rfl).map' (k := id) fun _ e => (by rw [id, e.1])
  | cli q =>
    cases q with
    | load => exact .map _ fun _ => r
    | start => unfold ghost; dsimp only; split; exacts [.pure r, .map _ fun _ => r]
    | finish =>
      unfold ghost; dsimp only; split
      · exact .pure r
      refine .of_subst (.bind _ fun ⟨⟨l, d⟩, st⟩ => ?_) _
      dsimp only; split
      exacts [.bind _ fun _ => .pure r, .pure r]
  | start =>
    refine .bind _ fun _ => ?_
    split
    exacts [.pure r, .map _ fun _ => ⟨r.1, r.2.1, List.subset_append_right ..⟩]
  | finish =>
    unfold ghost; dsimp only; split
    exacts [.pure r, .map _ fun _ => ⟨r.1, List.subset_append_right .., r.2.2⟩]
  | test => exact .map _ fun _ => ⟨r.1, List.subset_cons_self .., r.2.2⟩
  | out => exact .bind _ fun _ => .map _ fun _ => r
  | last => exact .map _ fun _ => r

theorem hL_bad (q : BQ Q A F) (s) (b : Bad P H s.1) : ∀ o ∈ (hL U bytes H q s).support, Bad P H o.2.1 := by
  rcases q with (e | q) | q
  · exact e.elim
  · simpa [hL_hash] using b
  · intro o ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact b.mono ((ghost_mono q s.1).run _ _ o ho')

variable (U H) in
/-- What is known of a session under an honest key, whose honest response is `a`. -/
structure Known (sv : S.Servers) (e : GSession C) (d : Decoy) (sk : S.SK) (a : Bytes) : Prop where
  key : sv.keys[d.i]?.join = some (sk, d.pk)
  ref : S.cref e.ck = S.ref sk
  keyOf : U.keyOf e.ck = P.key sk
  again : ∀ req, S.reqId req = S.reqId d.req →
    (S.blindEval sk d.tag req).eval H = (U.again d.pk d.tag req a).eval H
  answer : ∀ o, May H (S.blindEval sk d.tag d.req) o → o.2 = some a
  honest : ∀ b, d.honest = some b → b = a
  forged : d.forged → d.honest = some a
  live : ¬ d.done → ∀ r l δ st, May H (C.finish e.st r) ((l, some δ), st) →
    δ.map P.dev = U.ratio r a ∧ ((∀ x ∈ δ, x = C.one) → r = a) ∧ δ.length = S.nOut
  done : d.done → ∃ st r o, May H (C.finish st r) (o, e.st)

abbrev CSess (C : S.ClientSim) := (Bytes × Bytes × List Bytes) × (S.CK × Bytes × List Bytes) × C.St

variable (U H) in
def SR (sv : S.Servers) (nonces : List Triple) :
    Option (GSession C) → Option Decoy → Option (CSess C) → Prop
  | none, none, none => True
  | some e, none, some c => e.own = none ∧ c.2 = ((e.ck, e.tag, e.inputs), e.st) ∧ e.inputs.length = S.nOut
  | some e, some d, some c => e.own = some d.i ∧ e.tag = d.tag ∧ e.inputs = d.inputs ∧
      c.2.1 = (e.ck, e.tag, e.inputs) ∧ e.st = U.setLens d.lens c.2.2 ∧ e.inputs.length = S.nOut ∧
      (∀ x ∈ d.inputs, (d.i, d.tag, x) ∈ nonces) ∧ ∃ sk a, Known U H sv e d sk a
  | _, _, _ => False

variable (U H) in
structure Rel (s : Ghost C F × Tab Q O F) (t : Desk Q O F × S.Servers × Cl C) : Prop where
  servers : t.2.1 = s.1.servers
  good : Good H s.1.servers
  table : t.1.table = s.2
  keys : t.2.2.keys = s.1.clients.keys
  valid : t.2.2.valid = s.1.clients.valid
  len : t.1.sessions.length = s.1.sessions.length
  len' : t.2.2.sessions.length = s.1.sessions.length
  sr : ∀ j : ℕ, SR U H s.1.servers s.1.nonces s.1.sessions[j]?.join t.1.sessions[j]?.join
    t.2.2.sessions[j]?.join
  nonces : s.1.nonces.Perm t.1.nonces

theorem SR.mono {sv sv' : S.Servers} {n n'} (h : sv.keys <+: sv'.keys) (hn : n ⊆ n') :
    ∀ {a b c}, SR U H sv n a b c → SR U H sv' n' a b c
  | none, none, none, _ => trivial
  | some _, none, some _, e => e
  | some _, some _, some _, ⟨a, b, c, d, e, f, g, sk, x, k⟩ =>
    ⟨a, b, c, d, e, f, fun x hx => hn (g x hx), sk, x, { k with key := join_prefix h k.key }⟩

theorem join_append {γ} (l : List (Option γ)) (a : Option γ) (j : ℕ) :
    (l ++ [a])[j]?.join = if j = l.length then a else l[j]?.join := by
  rcases lt_trichotomy j l.length with h | h | h
  · rw [List.getElem?_append_left h, if_neg h.ne]
  · simp [h]
  · rw [if_neg h.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]

theorem join_set {γ} {l : List (Option γ)} {i : ℕ} {b} (h : l[i]?.join = some b) (a : γ) (j : ℕ) :
    (l.set i (some a))[j]?.join = if j = i then some a else l[j]?.join := by
  have : i < l.length := by
    by_contra c; rw [List.getElem?_eq_none (by omega)] at h; cases h
  by_cases e : j = i
  · simp [e, this]
  · rw [List.getElem?_set_ne (Ne.symm e), if_neg e]

theorem nonces_congr {l l' : List (Option Decoy)}
    (h : l.map (·.map fun e => (e.i, e.tag, e.inputs)) = l'.map (·.map fun e => (e.i, e.tag, e.inputs)))
    {t t' : Tab Q O F} {w w'} : Desk.nonces ⟨l, t, w⟩ = Desk.nonces ⟨l', t', w'⟩ := by
  have k : ∀ l : List (Option Decoy), (l.reduceOption.flatMap fun e => e.inputs.map (e.i, e.tag, ·)) =
      (l.map (·.map fun e => (e.i, e.tag, e.inputs))).reduceOption.flatMap
        fun e => e.2.2.map (e.1, e.2.1, ·) := fun l => by
    rw [List.reduceOption_map, List.flatMap_map]
  simp only [Desk.nonces, k, h]

theorem nonces_set {l : List (Option Decoy)} {j : ℕ} {e e' : Decoy} (h : l[j]?.join = some e)
    (k : (e'.i, e'.tag, e'.inputs) = (e.i, e.tag, e.inputs)) {t t' : Tab Q O F} {w w'} :
    Desk.nonces ⟨l.set j (some e'), t, w⟩ = Desk.nonces ⟨l, t', w'⟩ := by
  refine nonces_congr (List.ext_getElem? fun i => ?_)
  rw [List.map_set]
  by_cases c : j = i
  · subst c
    obtain ⟨_, h, rfl⟩ : ∃ x, l[j]? = some x ∧ x = some e := by simpa [Option.join_eq_some_iff] using h
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.getElem?_set_self (by simpa using hj), List.getElem?_map, h]
    simp [k]
  · rw [List.getElem?_set_ne c]

/-- The keys, and which sessions are under honest keys. -/
def Ghost.skel (g : Ghost C F) := (g.servers.keys, g.clients.keys, g.sessions.map (·.map (·.own)))

variable (H) in
/-- What an operation needs. -/
def Pre (g : Ghost C F) : Op Q F → Prop
  | .cli (.finish j _) => (Ghost.skel g).2.2[j]?.join.join = none
  | .finish j _ => (Ghost.skel g).2.2[j]?.join ≠ some none
  | .test p ref _ => ∃ k, g.servers.keys[p.1]?.join = some k ∧ S.ref k.1 = ref
  | .start i pk k .. => ∃ sk l ck, g.servers.keys[i]?.join = some (sk, pk) ∧
      g.clients.keys[k]?.join = some ck ∧ Gives H (S.validate pk (some (S.ref sk))) (l, some ck)
  | _ => True

variable (H) in
/-- What an operation does. -/
def Eff (g g' : Ghost C F) : ∀ q : Op Q F, q.Ans A O Leak → Prop
  | .srv (.key _), r => ∃ k, Ghost.skel g' = (g.servers.keys ++ [k], (Ghost.skel g).2) ∧
      r.2 = k.map fun k => (k.2, S.ref k.1)
  | .cli (.load ld), _ => ∃ ck, Ghost.skel g' = (g.servers.keys, g.clients.keys ++ [ck], (Ghost.skel g).2.2) ∧
      ∀ pk r, ld = .full pk r → ∃ l, Gives H (S.validate pk r) (l, ck)
  | .cli (.start ..), _ => ∃ x, Ghost.skel g' = (g.servers.keys, g.clients.keys, (Ghost.skel g).2.2 ++ [x]) ∧
      x.join = none
  | .start .., _ => ∃ x, Ghost.skel g' = (g.servers.keys, g.clients.keys, (Ghost.skel g).2.2 ++ [x]) ∧
      x ≠ some none
  | _, _ => Ghost.skel g' = Ghost.skel g

variable (U bytes H) in
/-- The two sides agree until `Bad`. -/
def Agree (p : α → Ghost C F → Prop) (a : PMF (α × (Ghost C F × Tab Q O F)))
    (b : PMF (α × (Desk Q O F × S.Servers × Cl C))) : Prop :=
  Lift (fun o o' => Bad P H o.2.1 ∨ (o.1 = o'.1 ∧ Rel U H o.2 o'.2 ∧ p o.1 o.2.1)) 0 a b

end Sylvanite.Final.Uc.T11
