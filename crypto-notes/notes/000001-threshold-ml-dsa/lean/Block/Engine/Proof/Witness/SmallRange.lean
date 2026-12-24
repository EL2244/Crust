import Block.Engine.Proof.BaseCube
import Block.Engine.Proof.Tail
import Block.Engine.Proof.Witness.Plan
import MoulinUnaided.Proof.EngineWitness.SmallTail
open _root_.Common Moulin.Base MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (co_add co_intCast co_poly lawOf_elt_family lawOf_family_eval)
export MoulinUnaided.Engine (Witness.Small.wide_tail)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset
open scoped ENNReal
variable {G : Setup} {Λ ε : ℕ}
attribute [local irreducible] poly co In elt family

theorem cube_shift {o : ℤ} (ho : o.natAbs ≤ ε) (K : Option ℤ → ℝ≥0∞) :
    mean (lawD false (MoulinBlock.Engine.interval (G := G) Λ)) (fun y => K (if Moulin.Engine.Inner Λ ε (y + o) then some (y + o) else none)) =
      mean (lawD false (MoulinBlock.Engine.interval (G := G) Λ)) fun y => K (if Moulin.Engine.Inner Λ ε y then some y else none) := by
  have h : lawD false (MoulinBlock.Engine.interval (G := G) Λ >>= fun y => pure (if Moulin.Engine.Inner Λ ε (y + o) then some (y + o) else none)) =
      lawD false (MoulinBlock.Engine.interval (G := G) Λ >>= fun y => pure (if Moulin.Engine.Inner Λ ε y then some y else none)) :=
    congrArg (PMF.map Prod.fst) (same_cube ho pure Unit _ ())
  simpa only [lawD_bind, lawD_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure] using congrArg (mean · K) h
theorem cube_Ico (hΛ : 0 < Λ) {a : ℤ} {o : ℕ} (h1 : -(Λ : ℤ) ≤ a - o) (h2 : a ≤ Λ) :
    mean (lawD false (MoulinBlock.Engine.interval (G := G) Λ)) (fun y => if y ∈ Ico (a - o) a then 1 else 0) = o / (2 * Λ) := by
  rw [mean, lawD_eq, tsum_eq_sum (s := Ico (a - o) a) fun y hy => by rw [if_neg hy, mul_zero],
    sum_congr rfl (g := fun _ => ((2 * Λ : ℕ) : ℝ≥0∞)⁻¹) fun y hy => by
      rw [if_pos hy, lawOf_cube _ hΛ, if_pos (by rw [mem_Ico] at hy; omega), mul_one],
    sum_const, Int.card_Ico, show (a - (a - o)).toNat = o by omega, nsmul_eq_mul, ← div_eq_mul_inv, Nat.cast_mul,
    Nat.cast_ofNat]
theorem floods_of (hε : ε ≤ Λ) (hΛ : 0 < Λ) {ν : PMF ℤ} (hν : mean ν (fun n => if n.natAbs ≤ Λ - ε then 0 else 1) ≤ 1 / 2)
    {p : PMF (ℤ × ℤ)} (hp : ∀ g, mean p g = mean (lawD false (MoulinBlock.Engine.interval (G := G) Λ)) fun y => mean ν fun n => g (y, y + n)) :
    Floods Λ ε p := by
  refine ⟨fun o ho => Moulin.Base.ext_mean fun g => ?_, fun o ho => ?_⟩
  · rw [Moulin.Base.mean_map, Moulin.Base.mean_map, hp, hp]
    have := cube_shift (G := G) (Λ := Λ) ho fun r => mean ν fun n => g (r.map (· + n))
    refine (Moulin.Base.mean_congr _ fun y _ => ?_).trans (this.trans (Moulin.Base.mean_congr _ fun y _ => ?_)) <;>
      refine Moulin.Base.mean_congr _ fun n _ => ?_ <;> split_ifs <;> simp [add_right_comm]
  · have good : 1 / 2 ≤ mean ν fun n => if n.natAbs ≤ Λ - ε then 1 else 0 := by
      have h : mean ν (fun n => if n.natAbs ≤ Λ - ε then 1 else 0) +
          mean ν (fun n => if n.natAbs ≤ Λ - ε then 0 else 1) = 1 := by
        rw [← Moulin.Base.mean_add, Moulin.Base.mean_congr _ (g' := fun _ => 1) fun n _ => by split_ifs <;> simp, Moulin.Base.mean_const]
      refine (ENNReal.add_le_add_iff_right (a := 1 / 2) (by simp)).1 ?_
      rw [ENNReal.add_halves]
      exact h.symm.trans_le (add_le_add le_rfl hν)
    have half : (o : ℝ≥0∞) / (4 * Λ) = o / (2 * Λ) * (1 / 2) := by
      rw [one_div, ← div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ← ENNReal.mul_inv (by simp) (by simp), show (2 * Λ * 2 : ℝ≥0∞) = 4 * Λ by ring]
    rw [hp, hp, Moulin.Base.mean_comm, Moulin.Base.mean_comm (lawD false _), half]
    refine (add_le_add le_rfl (mul_le_mul_right good _)).trans ?_
    rw [← Moulin.Base.mean_mul, ← Moulin.Base.mean_add]
    refine Moulin.Base.mean_mono _ fun n _ => ?_
    split_ifs with hn
    · rw [mul_one, ← cube_Ico (G := G) hΛ (a := -n) (by omega) (by omega), ← Moulin.Base.mean_add]
      refine Moulin.Base.mean_mono _ fun y _ => ?_
      simp only [mem_Ico]
      split_ifs <;> first | omega | simp
    · rw [mul_zero, add_zero]
      refine Moulin.Base.mean_mono _ fun y _ => ?_
      split_ifs <;> first | omega | simp
theorem mean_eval {ι κ β : Type} [Fintype ι] [Fintype κ] (p : PartyProg G β) (i : ι) (k : κ) (g : β → ℝ≥0∞) :
    mean (lawOf (portLaw false) (family fun _ : ι => family fun _ : κ => p)) (fun v => g (v i k)) =
      mean (lawOf (portLaw false) p) g := by
  rw [← lawOf_family_eval _ (fun _ : κ => p) k, ← lawOf_family_eval _ (fun _ : ι => family fun _ : κ => p) i, Moulin.Base.mean_map,
    Moulin.Base.mean_map]
theorem mean_co (p : PartyProg G ℤ) {n : ℕ} (hn : n < 16384) (g : ℤ → ℝ≥0∞) :
    mean (lawOf (portLaw false) (elt 1 p)) (fun x => g (co x n)) = mean (lawOf (portLaw false) p) g := by
  have hn' : n < 16384 / 1 := by rwa [Nat.div_one]
  rw [lawOf_elt_family, Moulin.Base.mean_map, ← lawOf_family_eval _ (fun _ : Fin (16384 / 1) => p) ⟨n, hn'⟩, Moulin.Base.mean_map]
  refine Moulin.Base.mean_congr _ fun v _ => congrArg g ?_
  rw [co_poly, Nat.div_one n, if_pos ⟨one_dvd _, hn'⟩, nth, dif_pos hn']
theorem law_draw (l : Moulin.Engine.Dist) : lawOf (portLaw false) (draw (G := G) l) = l.pmf false := by rw [← lawD_eq, lawD_draw]
theorem floods_masks (j : Party G) {blk : Bool} (i : Fin 2) (r : Fin 1) {n : ℕ} (hn : n < 16384) : Floods (3 * 2 ^ 47) (17 * 2 ^ 15)
    ((lawD false (taped j blk)).map fun τ => (co (τ.cu i r) n, co (τ.cu i r + τ.gb i r) n)) := by
  refine floods_of (G := G) (by norm_num) (by norm_num)
    (wide_tail (i := 15) (last := 881438214802) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) fun g => ?_
  simp only [Moulin.Base.mean_map, lawD_eq, taped, lawOf_bind, lawOf_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure, Moulin.Base.mean_const, co_add]
  rw [mean_eval _ i r fun x => mean _ fun b : Fin 2 → Fin 1 → O => g (co x n, co x n + co (b i r) n),
    mean_co _ hn fun y => mean _ fun b : Fin 2 → Fin 1 → O => g (y, y + co (b i r) n)]
  refine Moulin.Base.mean_congr _ fun y _ => ?_
  rw [mean_eval _ i r fun x => g (y, y + co x n), mean_co _ hn fun z => g (y, y + z), law_draw]
theorem _root_.MoulinBlock.Engine.Witness.rangesNeeded : RangesNeeded := fun G j blk => by
  refine ⟨fun l d hd => ?_, fun r n hn => ⟨floods_masks j 0 r hn, floods_masks j 1 r hn⟩⟩
  have tail : mean ((claimMask blk).pmf false) (fun n => if n.natAbs ≤ 9 * 2 ^ 152 - claimMargin blk then 0 else 1) ≤ 1 / 2 := by
    cases blk <;>
      exact wide_tail (i := 51) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine floods_of (G := G) (by cases blk <;> norm_num [claimMargin]) (by norm_num) tail fun g => ?_
  have hc : 12 + 8 * l.val + d.val < 36 := by omega
  have key (cu ga : Fin 3 → Fin 8 → ℤ) (u : Fin 36 → O) : co (nth (fun c : Fin 36 => u c + ((if c.val < 12 then 0 else
      nth (nth (fun l => moved (cu l + ga l) 0) ((c - 12) / 8)) ((c - 12) % 8)) - co (u c) 0 : ℤ)) (12 + 8 * l + d)) 0 =
      cu l d + ga l d := by
    rw [nth, dif_pos hc, co_add, co_intCast, if_pos rfl, if_neg (by simp; omega),
      show (12 + 8 * l.val + d.val - 12) / 8 = l by omega, show (12 + 8 * l.val + d.val - 12) % 8 = d by omega,
      nth, dif_pos d.isLt, nth, dif_pos l.isLt, moved, if_neg hd]
    simp
  simp only [Moulin.Base.mean_map, lawD_eq, taped, drawn, lawOf_bind, lawOf_pure, Moulin.Base.mean_bind, Moulin.Base.mean_pure, Moulin.Base.mean_const, key]
  rw [mean_eval _ l d fun y => mean _ fun b : Fin 3 → Fin 8 → ℤ => g (y, y + b l d)]
  refine Moulin.Base.mean_congr _ fun y _ => ?_
  rw [mean_eval _ l d fun z => g (y, y + z), law_draw]
end MoulinBlock.Engine.Witness.Small
