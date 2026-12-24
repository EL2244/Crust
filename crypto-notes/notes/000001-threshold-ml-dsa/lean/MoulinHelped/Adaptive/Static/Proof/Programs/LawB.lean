-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.LawB`.
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBFib
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def setB (K : ℕ) (ys : List (List Fp)) (E : ℕ → Fp) (mv : Fin 2816 → Fp) (b : SpaceB) : SpaceB :=
  (mv, fun j => (if (j : ℕ) < K / 4 then blockOf E j else (b.2 j).1, fun i =>
    if 4 * (j : ℕ) + i < K then (coinOf K E (4 * j + i), (selOf ys (4 * j + i)).elim ((b.2 j).2 i).2 fun k => (gateVal K E k : Fp))
    else (b.2 j).2 i))
theorem ofNat_fin {n : ℕ} [NeZero n] (j : Fin n) : Fin.ofNat n (j : ℕ) = j := Fin.ext (by simp)
theorem ofNat_div (j : Fin 8) (i : Fin 4) : Fin.ofNat 8 ((4 * (j : ℕ) + i) / 4) = j := Fin.ext (by simp; omega)
theorem ofNat_mod (j : Fin 8) (i : Fin 4) : Fin.ofNat 4 (4 * (j : ℕ) + i) = i := Fin.ext (by simp)
theorem batchFirst_congr (r : Row) (told : ℕ → Prop) {m m' : ℕ → Fp} {z z' : Fin 8 → Block × (Fin 4 → Coin × Fp)}
    (hm : m = m') (hz : ∀ τ, told τ → (z (.ofNat 8 (τ / 4))).1 = (z' (.ofNat 8 (τ / 4))).1 ∧
      (z (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ) = (z' (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)) :
    batchFirst r told m z = batchFirst r told m' z' := by
  subst hm
  funext x k
  cases x with
  | nonce τ =>
    show (if told τ then _ else 0) = (if told τ then _ else 0)
    split_ifs with h
    · rw [(hz _ h).1]
    · rfl
  | cross τ =>
    show (if told τ then _ else 0) = (if told τ then _ else 0)
    split_ifs with h
    · beta_reduce; rw [(hz _ h).1]
    · rfl
  | noise τ =>
    show (if told τ then _ else 0) = (if told τ then _ else 0)
    split_ifs with h
    · beta_reduce; rw [(hz _ h).2]
    · rfl
  | _ => rfl
theorem selOf_good {ys : List (List Fp)} {τ k : ℕ} (h : selOf ys τ = some k) : goodOf ys k = 1 := by
  have := List.find?_some h; simpa using this
variable {K : ℕ} {live : ℕ → ℕ} {ys : List (List Fp)} {y : MoulinMajority.Vals} {Fr : Bool → ℕ → Prop} {base : Dealt}
def mvOf (K : ℕ) (Fr : Bool → ℕ → Prop) (base : Dealt) (x : Fresh) : Fin 2816 → Fp :=
  fun k => mergeWith Fr base x true (5632 * K + k)
theorem tryB_fin (b : SpaceB) (j : Fin 8) (i : Fin 4) : tryB b (4 * (j : ℕ) + i) = (b.2 j).2 i := by
  rw [tryB, ofNat_div, ofNat_mod]
theorem setB_block (E : ℕ → Fp) (mv : Fin 2816 → Fp) (b : SpaceB) {j : ℕ} (hj : j < K / 4) (hK : K ≤ 32) :
    blockB (setB K ys E mv b) j = blockOf E j := by
  have hj8 : j < 8 := by omega
  have e : ((Fin.ofNat 8 j : Fin 8) : ℕ) = j := by simp; omega
  show (if ((Fin.ofNat 8 j : Fin 8) : ℕ) < K / 4 then blockOf E (Fin.ofNat 8 j : Fin 8) else _) = _
  rw [if_pos (by rw [e]; exact hj), e]
theorem setB_try (E : ℕ → Fp) (mv : Fin 2816 → Fp) (b : SpaceB) {τ : ℕ} (hτ : τ < K) (hK : K ≤ 32) :
    tryB (setB K ys E mv b) τ = (coinOf K E τ, (selOf ys τ).elim (tryB b τ).2 fun k => (gateVal K E k : Fp)) := by
  have e1 : ((Fin.ofNat 8 (τ / 4) : Fin 8) : ℕ) = τ / 4 := by simp; omega
  have e2 : ((Fin.ofNat 4 τ : Fin 4) : ℕ) = τ % 4 := by simp
  have e3 : 4 * (τ / 4) + τ % 4 = τ := by omega
  show (if 4 * ((Fin.ofNat 8 (τ / 4) : Fin 8) : ℕ) + ((Fin.ofNat 4 τ : Fin 4) : ℕ) < K then _ else _) = _
  rw [if_pos (by rw [e1, e2, e3]; exact hτ), e1, e2, e3]
  rfl
theorem setB_fib (hK32 : K ≤ 32) {x : Fresh} (hx : SqB K y (mergeWith Fr base x) ∧
      CondB K live ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x)) (b : SpaceB) :
    FibB K live ys y Fr base x (setB K ys (progSignAt y (mergeWith Fr base x)) (mvOf K Fr base x) b) := by
  refine ⟨hx.1, hx.2, fun k hk => ?_, ?_⟩
  · show _ = nth (mvOf K Fr base x) k
    rw [nth, dif_pos hk]; rfl
  refine ⟨fun j hj => (setB_block _ _ _ hj hK32).symm, fun τ hτ => ?_, fun τ hτ k hs => ?_⟩
  · rw [setB_try _ _ _ hτ hK32]
  · rw [setB_try _ _ _ hτ hK32, hs]
    have hk := selOf_some hs
    have hg := hx.2.2 k (by omega)
    rw [selOf_good hs] at hg
    have hlt : gateVal K (progSignAt y (mergeWith Fr base x)) k < P := by
      by_contra hn; rw [if_neg hn] at hg; exact one_ne_zero hg
    exact (ZMod.val_natCast_of_lt hlt).symm
theorem setB_setB (hK32 : K ≤ 32) {x₀ : Fresh} {b : SpaceB} (h : FibB K live ys y Fr base x₀ b) (E : ℕ → Fp)
    (mv : Fin 2816 → Fp) : setB K ys (progSignAt y (mergeWith Fr base x₀)) (mvOf K Fr base x₀) (setB K ys E mv b) = b := by
  obtain ⟨-, -, hm, hP⟩ := h
  refine Prod.ext (funext fun k => ?_) (funext fun j => Prod.ext ?_ (funext fun i => ?_))
  · show mergeWith Fr base x₀ true (5632 * K + k) = b.1 k
    rw [hm k k.isLt, nth, dif_pos k.isLt]
  · show (if (j : ℕ) < K / 4 then _ else (if (j : ℕ) < K / 4 then _ else (b.2 j).1)) = _
    split_ifs with hj
    · rw [hP.1 j hj, blockB, ofNat_fin]
    · rfl
  · show (if 4 * (j : ℕ) + i < K then _ else (if 4 * (j : ℕ) + i < K then _ else (b.2 j).2 i)) = _
    split_ifs with hτ
    · have hc := hP.2.1 _ hτ
      rw [tryB_fin] at hc
      refine Prod.ext hc ?_
      have e : ((setB K ys E mv b).2 j).2 i = (coinOf K E (4 * j + i),
          (selOf ys (4 * (j : ℕ) + i)).elim ((b.2 j).2 i).2 fun k => (gateVal K E k : Fp)) := if_pos hτ
      show ((selOf ys (4 * (j : ℕ) + i)).elim (((setB K ys E mv b).2 j).2 i).2 _) = _
      rw [e]
      cases hs : selOf ys (4 * (j : ℕ) + i) with
      | none => rfl
      | some k =>
        have hg := hP.2.2 _ hτ k hs
        rw [tryB_fin] at hg
        show ((gateVal K _ k : ℕ) : Fp) = _
        rw [hg, ZMod.natCast_zmod_val]
    · rfl
end MoulinHelped.Adaptive.Prog
