import GyreHelped.Engine.Statement.Check
/-! # The folds of the check, by induction on a bound on their number

A vector of at most `16^n` entries takes at most `n` folds. The forms here are cut off after `n` folds, and within the check's cap
of `16^8` pairs they equal the forms of the statement at `n = 8`. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Common Polynomial
variable {S α : Type} [AddCommGroup S] [Module Fq S]

/-- The first `n` numbers of chunks of the folds of `len` entries. -/
def scheduleTo : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, len => if 16 < len then 16 :: scheduleTo n ((len + 15) / 16) else [max len 1]
theorem schedule_to : ∀ n len, 1 ≤ n → len ≤ 16 ^ n → schedule len = scheduleTo n len
  | 0, _, h, _ => by omega
  | n + 1, len, _, l => by
    rw [schedule, scheduleTo]
    split
    · have : n ≠ 0 := by rintro rfl; omega
      rw [schedule_to n _ (by omega) (by rw [pow_succ] at l; omega)]
    · rfl
theorem scheduleTo_full : ∀ n len, 16 ^ n ≤ len → scheduleTo n len = List.replicate n 16
  | 0, _, _ => rfl
  | n + 1, len, l => by
    rw [scheduleTo]
    rw [pow_succ] at l
    split
    · rw [scheduleTo_full n _ (by omega), List.replicate_succ]
    · rcases n with _ | n
      · rw [show len = 16 by omega]; rfl
      · have : 0 < 16 ^ n := by positivity
        rw [pow_succ] at l; omega
theorem schedule_min (pairs : ℕ) : schedule (min pairs (16 ^ 8)) = scheduleTo 8 pairs := by
  rw [schedule_to 8 _ (by omega) (min_le_right _ _)]
  rcases le_total pairs (16 ^ 8) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, scheduleTo_full _ _ h, scheduleTo_full _ _ le_rfl]

variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- The folds, cut off after `n` of them. -/
def foldsTo (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) :
    ℕ → ℕ → ℕ → ℕ → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α
  | 0, _, _, _, _, _, _ => .stop
  | n + 1, f, i, len, u, v, z =>
    if 16 < len then
      fold g pub τ' f 16 1 0 0 i len u v z fun i' _ u' v' z' => foldsTo τ' last n (f + 1) i' ((len + 15) / 16) u' v' z'
    else
      fold g pub τ' f (max len 1) 0 (Ext.read τ' i) (Ext.read τ' (i + 16)) (i + 32) len u v z
        fun i' _ u' v' z' => last i' (u' 0) (v' 0) z'
theorem folds_to (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) :
    ∀ n f i len u v z, 1 ≤ n → len ≤ 16 ^ n → folds g pub τ' last f i len u v z = foldsTo g pub τ' last n f i len u v z
  | 0, _, _, _, _, _, _, h, _ => by omega
  | n + 1, f, i, len, u, v, z, _, l => by
    rw [folds, foldsTo]
    split
    · have : n ≠ 0 := by rintro rfl; omega
      congr 1; funext i' _ u' v' z'
      exact folds_to τ' last n _ _ _ _ _ _ (by omega) (by rw [pow_succ] at l; omega)
    · rfl
/-- The check, with its folds cut off after eight. -/
def checkTo (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) : Plan g.κ S α :=
  let pairs := (log.map (·.1.pairs.length)).sum
  if 2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairs then .stop else
  .deal (checkCounts g.κ pairs).1 (checkCounts g.κ pairs).2 <| .echo <| .take <| .echo <| coinPlan g τ' 0 (.coin 0) fun γ =>
    let us := (log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten
    let vs := (log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten
    let z := (log.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum
    foldsTo g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H k) 8 0 (coinShares g.κ) pairs (us.getD · 0) (vs.getD · 0) z
theorem check_to (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) :
    check g pub n τ τ' log k = checkTo g pub n τ τ' log k := by
  unfold check checkTo
  dsimp only
  split
  · rfl
  · simp only [fun l f i u v z => folds_to (α := α) g pub τ' l 8 f i (log.map (·.1.pairs.length)).sum u v z (by omega) (by omega)]
end GyreHelped.Engine
