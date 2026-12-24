import Ml87.Nilas.Proof.Steps.EarlyBase
-- A copy of `Nilas.Proof.Steps.EarlyInv` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What the early box holds for the runs, and what a corruption shows -/
noncomputable section
namespace Nilas.Steps.Early
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Plan.Early
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {C D : Set ℕ} {e e' : Box P U}

/-- A run holds no nonce at a number that it has not made, and makes none before Open. -/
def Fine (r : Run I.PK P.b) : Prop := (∀ k, r.made ≤ k → r.nonces k = none) ∧ (r.opened = none → r.made = 0)
/-- The box holds the share and its opening until Open, and each unbound nonce with its opening. -/
def Has (ℓ : ℕ) (r : Run I.PK P.b) (e : Box P U) : Prop := (r.opened = none → madeAt e ℓ 0 = some (r.op, r.s)) ∧
  ∀ k x, r.nonces k = some x → x.bound = none → madeAt e ℓ (k + 1) = some (x.op, x.y)
theorem Has.congr {ℓ} {r : Run I.PK P.b} (h : Has ℓ r e) (c : ∀ x : Handle P U, x.1.val = ℓ → e'.made x = e.made x) :
    Has ℓ r e' := ⟨fun o => (madeAt_congr fun x a _ => c x a).trans (h.1 o),
  fun k x hx b => (madeAt_congr fun x a _ => c x a).trans (h.2 k x hx b)⟩
/-- `C` is the set of runs of corrupt parties, and the box holds what the other runs have not shown. -/
structure Inv (C : Set ℕ) (g : State P I) (e : Box P U) : Prop where
  lt : ∀ ℓ ∈ C, ℓ < g.next
  used : ∀ h ∈ e.used, ∃ r, g.runs h.1.val = some r ∧ h.2.val ≤ r.made
  run : ∀ ℓ r, g.runs ℓ = some r → Fine r ∧ (g.keys[r.p]?).isSome ∧ (ℓ ∈ C ↔ r.p ∈ g.corrupt) ∧ (ℓ ∉ C → Has ℓ r e)
theorem Inv.put {g : State P I} (inv : Inv C g e) {ℓ r r'} (hr : g.runs ℓ = some r) (p : r'.p = r.p) (m : r.made ≤ r'.made)
    (fine : Fine r') (has : ℓ ∉ C → Has ℓ r' e') (used : ∀ h ∈ e'.used, h ∈ e.used ∨ (h.1.val = ℓ ∧ h.2.val ≤ r'.made))
    (made : ∀ x : Handle P U, x.1.val ≠ ℓ → e'.made x = e.made x) (log) :
    Inv C (State.mk g.keys g.corrupt (update g.runs ℓ (some r')) g.next log : State P I) e' := by
  refine ⟨inv.lt, fun h hh => ?_, fun k s hs => ?_⟩
  · by_cases c : h.1.val = ℓ
    · refine ⟨r', c ▸ update_self .., ?_⟩
      rcases used h hh with u | u
      · obtain ⟨s, hs, l⟩ := inv.used h u
        obtain rfl : r = s := Option.some.inj (hr.symm.trans (c ▸ hs))
        omega
      · exact u.2
    · obtain ⟨s, hs, l⟩ := inv.used h ((used h hh).resolve_right fun u => c u.1)
      exact ⟨s, (update_of_ne c ..).trans hs, l⟩
  · by_cases c : k = ℓ
    · subst c
      obtain rfl := Option.some.inj ((update_self k (some r') g.runs).symm.trans hs)
      obtain ⟨-, a, b, -⟩ := inv.run k r hr
      exact ⟨fine, p ▸ a, p ▸ b, has⟩
    · obtain ⟨a, b, d, f⟩ := inv.run k s ((update_of_ne c ..).symm.trans hs)
      exact ⟨a, b, d, fun n => (f n).congr fun x hx => made x (hx ▸ c)⟩
theorem Inv.shrinks {g : State P I} (inv : Inv C g e) {ℓ r r'} (hr : g.runs ℓ = some r) (p : r'.p = r.p) (k : Shrinks r r') :
    Inv C { g with runs := update g.runs ℓ (some r') } e := by
  obtain ⟨m, o, op, s, ns⟩ := k
  obtain ⟨f, -, -, h⟩ := inv.run ℓ r hr
  refine inv.put hr p m.ge ⟨fun j l => ?_, fun n => m ▸ f.2 (o ▸ n)⟩
    (fun n => ⟨fun c => op ▸ s ▸ (h n).1 (o ▸ c), fun j x hx => (h n).2 j x (ns j x hx)⟩) (fun _ => .inl) (fun _ _ => rfl) _
  rcases hx : r'.nonces j with _ | x
  · rfl
  · have := ns j x hx; rw [f.1 j (m ▸ l)] at this; cases this
theorem inv_plain (a : Rho × Mat) {g : State P I} (inv : Inv C g e) {x : Move P I} (q : Plain x) :
    Leaves (fun y => Inv C y.2 e) (host P I a x g) := by
  have one {α : Type} (ℓ) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
      (h : ∀ r, Leaves (fun x => x.2.p = r.p ∧ Shrinks r x.2) (f r)) : Leaves (fun y => Inv C y.2 e) (onRun P I ℓ g f) :=
    (leaves_onRun (X := fun r x => x.2.p = r.p ∧ Shrinks r x.2) ℓ g h).mono fun y hy => by
      rcases hy with rfl | ⟨r, r', hr, -, k, e'⟩
      · exact inv
      · rw [e']; exact inv.shrinks hr k.1 k.2
  cases x with
  | finish ℓ ops =>
    refine Leaves.bind (one ℓ fun r => ((keeps_finish ops r).mono fun _ h => h.1.1.p).and (shrinks_finish a ops r)) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | answer ℓ n ops => exact one ℓ fun r => ((keeps_answer n ops r).mono fun _ h => h.1.p).and (shrinks_answer a n ops r)
  | other p ctx M =>
    simp only [host]
    split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => inv) _)) fun _ => inv
    · exact inv
  | _ => exact q.elim

/-! ## A corruption -/
variable (g : (z : Point I.PK P.b ⊕ Label × Seed) → Both P I z)
/-- An opened run whose first `j` nonces are whole. -/
def part (j : ℕ) (r : Run I.PK P.b) : Run I.PK P.b :=
  { r with nonces := fun k => if k < j then r.nonces k else (r.nonces k).map blankNonce }
theorem part_succ (j : ℕ) (r : Run I.PK P.b) :
    part (j + 1) r = { part j r with nonces := update (part j r).nonces j (r.nonces j) } := by
  refine congrArg (fun ns => ({ r with nonces := ns } : Run I.PK P.b)) (funext fun k => ?_)
  by_cases c : k = j
  · subst c; simp
  · rw [update_of_ne c]; simp only [part, show k < j + 1 ↔ k < j by omega]
theorem put_put (s : Held P I) (ℓ : ℕ) (r r' : Run I.PK P.b) : (s.put ℓ r).put ℓ r' = s.put ℓ r' := by
  simp only [Held.put, update_idem]
theorem show_nonces (s : Held P I) {ℓ : ℕ} {r : Run I.PK P.b} (has : Has ℓ r e) (j : ℕ) :
    ∃ e' : Box P U, boxed g ((List.range j).foldlM (fun s k => match s.2.runs ℓ with
        | some r => match r.nonces k with
          | some e => if e.bound.isSome then pure s else (·.2) <$> showNonceBox P I U ℓ r k e s
          | none => pure s
        | none => pure s) (s.put ℓ (part 0 r))) e = .pure (s.put ℓ (part j r), e') ∧ e'.used = e.used ∧
      ∀ x : Handle P U, (x.1.val ≠ ℓ ∨ j < x.2.val) → e'.made x = e.made x := by
  induction j with
  | zero => exact ⟨e, rfl, rfl, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨e₁, h, u, m⟩ := ih
    rw [List.range_succ, List.foldlM_append, boxed_bind, h, PMF.pure_bind, List.foldlM_cons, boxed_bind]
    have hr : (s.put ℓ (part j r)).2.runs ℓ = some (part j r) := update_self ..
    have hn : (part j r).nonces j = (r.nonces j).map blankNonce := if_neg (lt_irrefl j)
    have same (c : (r.nonces j).map blankNonce = r.nonces j) : part (j + 1) r = part j r := by
      rw [part_succ, ← c, ← hn, update_eq_self]
    simp only [hr, hn]
    rcases hx : r.nonces j with _ | ⟨y, op, cm, _ | β⟩
    · rw [same (by rw [hx]; rfl)]
      exact ⟨e₁, PMF.pure_bind .., u, fun x c => m x (by omega)⟩
    · have := (madeAt_congr (e' := e₁) fun x _ b => m x (.inr (by omega))).trans (has.2 j _ hx rfl)
      simp only [Option.map_some, blankNonce, if_true, Option.isSome_none, Bool.false_eq_true, if_false, showNonceBox]
      rw [boxed_map, boxed_bind, boxed_showAt, PMF.pure_bind, this, boxed_pure, PMF.pure_bind, PMF.pure_bind, put_put,
        part_succ, hx]
      exact ⟨_, rfl, (clear_used ..).trans u, fun x c => (clear_made _ _ _ (by omega)).trans (m x (by omega))⟩
    · rw [same (by rw [hx]; rfl)]
      exact ⟨e₁, PMF.pure_bind .., u, fun x c => m x (by omega)⟩
theorem show_run (a : (Rho × Mat) × List (I.PK × I.SK)) {t : State P I} {ℓ : ℕ} {r : Run I.PK P.b} (hr : t.runs ℓ = some r)
    (out : ℓ ∉ D) (fine : Fine r) (has : Has ℓ r e) :
    ∃ e' : Box P U, boxed g (showRunBox P I U (a, veil D t) ℓ) e = .pure ((a, veil (insert ℓ D) t), e') ∧ e'.used = e.used ∧
      ∀ x : Handle P U, x.1.val ≠ ℓ → e'.made x = e.made x := by
  have hv : (veil D t).runs ℓ = some (blankRun r) := by show veilRuns D _ ℓ = _; rw [veil_out _ out, hr]; rfl
  have whole : Held.put (a, veil D t) ℓ r = (a, veil (insert ℓ D) t) :=
    congrArg (fun rs => (a, State.mk t.keys t.corrupt rs t.next t.log)) (update_whole hr)
  simp only [showRunBox, hv, show (blankRun r).opened = r.opened from rfl]
  rcases ho : r.opened with _ | o
  · simp only [showShareBox]
    rw [boxed_map, boxed_bind, boxed_showAt, PMF.pure_bind, has.1 ho, boxed_pure, PMF.pure_bind, ← whole]
    refine ⟨clear e ℓ 0, congrArg (fun x => PMF.pure (Held.put (a, veil D t) ℓ x, clear e ℓ 0)) ?_, clear_used ..,
      fun x c => clear_made _ _ _ (.inl c)⟩
    refine congrArg (fun ns => ({ r with nonces := ns } : Run I.PK P.b)) (funext fun k => ?_)
    show (r.nonces k).map blankNonce = r.nonces k
    rw [fine.1 k (by rw [fine.2 ho]; omega)]; rfl
  · obtain ⟨e', h, u, m⟩ := show_nonces g (a, veil D t) has r.made
    have z : part 0 r = blankRun r := by simp only [part, blankRun, ho]; rfl
    have f : part r.made r = r := congrArg (fun ns => ({ r with nonces := ns } : Run I.PK P.b)) (funext fun k => by
      split_ifs with c
      · rfl
      · rw [fine.1 k (by omega)]; rfl)
    have s0 : Held.put (a, veil D t) ℓ (blankRun r) = (a, veil D t) := by
      simp only [Held.put]; rw [← hv, update_eq_self]
    rw [z, f, whole, s0] at h
    exact ⟨e', h, u, fun x c => m x (.inl c)⟩
theorem show_runs (a : (Rho × Mat) × List (I.PK × I.SK)) {t : State P I} (l : List ℕ) (nd : l.Nodup)
    (h : ∀ ℓ ∈ l, ℓ ∉ D ∧ ∃ r, t.runs ℓ = some r ∧ Fine r ∧ Has ℓ r e) :
    ∃ e' : Box P U, boxed g (l.foldlM (showRunBox P I U) (a, veil D t)) e = .pure ((a, veil (D ∪ {ℓ | ℓ ∈ l}) t), e') ∧
      e'.used = e.used ∧ ∀ x : Handle P U, x.1.val ∉ l → e'.made x = e.made x := by
  induction l generalizing D e with
  | nil => exact ⟨e, by simp [boxed_pure], rfl, fun _ _ => rfl⟩
  | cons ℓ l ih =>
    obtain ⟨out, r, hr, fine, has⟩ := h ℓ (by simp)
    obtain ⟨e₁, h₁, u₁, m₁⟩ := show_run g a hr out fine has
    obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨e₂, h₂, u₂, m₂⟩ := ih (D := insert ℓ D) (e := e₁) nd fun k hk => by
      obtain ⟨o, s, hs, f, c⟩ := h k (by simp [hk])
      have ne : k ≠ ℓ := fun q => n (q ▸ hk)
      exact ⟨by simp [ne, o], s, hs, f, c.congr fun x hx => m₁ x (hx ▸ ne)⟩
    refine ⟨e₂, ?_, u₂.trans u₁, fun x c => ?_⟩
    · rw [List.foldlM_cons, boxed_bind, h₁, PMF.pure_bind, h₂]
      congr 4; ext k; simp [or_assoc, or_left_comm]
    · rw [List.mem_cons, not_or] at c
      exact (m₂ x c.2).trans (m₁ x c.1)
end Nilas.Steps.Early
