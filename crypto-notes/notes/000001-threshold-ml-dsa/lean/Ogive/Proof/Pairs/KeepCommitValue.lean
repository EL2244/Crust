import Ogive.Proof.Pairs.KeepCommitBase
/-! # The value of a Commit at a party of B, from names -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop Keeper
variable {slots : Bool} {Γ : Setting} {A : Mat} {s : Pair} {g : Table slots Γ} {v : Vals slots Γ} {i : Γ.Party} {k : Keeper slots Γ} {pid : Hash} {b K : ℕ}
  {P : Pool slots Γ}
theorem leaves_eval {Z α : Type} {V : Z → Type} {Q : α → Prop} {p : Prog Z V α} (h : Leaves Q p) (G : (z : Z) → V z) : Q (eval G p) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
/-- A draw of the block fails. -/
def SomeFails (A : Mat) (s : Pair) (v : Vals slots Γ) (pid : Hash) (S : Seats slots Γ) (b K : ℕ) : Prop :=
  ∃ t : Fin 64, t.val < K ∧ (Look.fails pid S (b + t)).view A s v = true
theorem ownValues_eq (h : Solves g v) (toss : P.toss = pid) (hp : groupOf P.p = hidden Γ) : ownValues g A pid P b K =
    if SomeFails A s v pid P.S b K then none else
      some fun t : Fin 64 => if t.val < K then update (0 : Fin 2 → Γ.ρ.Value) (hidden Γ) (Γ.ρ.value (image A ((nonceAt A v pid P.S (b + t)).getD 0))) else 0 := by
  have d (j : ℕ) : eval g (drawn A pid P.S P.toss j (hidden Γ)).run = (nonceAt A v pid P.S j).map fun y => Γ.ρ.value (image A y) := by
    rw [eval_drawn, toss, ← h.nonce]; cases nonceAt A v pid P.S j <;> simp
  unfold ownValues
  split_ifs with e
  · obtain ⟨t, m, e⟩ := e
    refine whole_eq_none.2 ⟨t, whole_eq_none.2 ⟨hidden Γ, ?_⟩⟩
    rw [if_pos ⟨m, holds_iff.2 hp⟩, d, Option.isNone_iff_eq_none.1 e]; rfl
  · refine whole_eq_some.2 fun t => whole_eq_some.2 fun c => ?_
    by_cases m : t.val < K
    · by_cases u : c = hidden Γ
      · subst u
        have : ¬ (nonceAt A v pid P.S (b + t)).isNone := fun n => e ⟨t, m, n⟩
        rw [if_pos ⟨m, holds_iff.2 hp⟩, d, if_pos m, update_self]
        cases n : nonceAt A v pid P.S (b + t) with
        | none => exact (this (by rw [n]; rfl)).elim
        | some y => rfl
      · rw [if_neg fun w => u ((holds_iff.1 w.2).symm.trans hp), if_pos m, update_of_ne u]; rfl
    · rw [if_neg fun w => m w.1, if_neg m]; rfl
/-- What a Commit answers at a place of B. -/
def commitOf (A : Mat) (s : Pair) (v : Vals slots Γ) (k : Keeper slots Γ) (pid : Hash) (P : Pool slots Γ) (b K : ℕ) :
    Option (Hash × (Fin 64 → Γ.ρ.Half) × Key) × Keeper slots Γ :=
  let x := (Look.sent pid P.S P.p b K).view A s v; let k := k.setPool pid { P with next := b + K }
  x.2.elim (none, k) fun parts =>
    if SomeFails A s v pid P.S b K then (none, k.drop pid) else
      (some (x.1, parts, (Look.string pid P.S P.p).view A s v), k.setBlock (pid, b) (some (.committed K)))
theorem eval_commitA (h : Solves g v) (hP : k.pools pid = some P) (room : P.Room b K) (own : P.S P.p = i) (toss : P.toss = pid) (hp : groupOf P.p = hidden Γ) :
    eval g (commitA A i pid k b K) = commitOf A s v k pid P b K := by
  subst own
  rw [commitA, eval_bind, eval_commit g A _ k pid hP room, ownValues_eq (s := s) h toss hp, ← h.keeps.com pid P.S (h _), commitOf]
  simp only [Look.view]
  rcases padsOf K (v (.com pid P.S P.p b K)).2 with _ | pad
  · rfl
  simp only [Option.elim_some, Option.map_some]
  by_cases e : SomeFails A s v pid P.S b K
  · simp only [if_pos e, Option.elim_none]; rfl
  have parts : (below K fun t : Fin 64 => Γ.ρ.part (.pairs slots)
      (if t.val < K then update (0 : Fin 2 → Γ.ρ.Value) (hidden Γ) (Γ.ρ.value (image A ((nonceAt A v pid P.S (b + t)).getD 0))) else 0) P.p + pad t) =
      below K fun t : Fin 64 => partFrom (slots := slots) A (nonceAt A v pid P.S (b + t)) P.p + pad t := by
    funext t; simp only [below]; split_ifs <;> rfl
  have := h.keeps.string pid P.S hp A s
  simp only [Look.view] at this
  simp only [if_neg e, Option.elim_some, parts, setBlock, setPool, update_self, this, eval_bind, eval_pure, eval_F]
end Ogive.Pairs.Sym
