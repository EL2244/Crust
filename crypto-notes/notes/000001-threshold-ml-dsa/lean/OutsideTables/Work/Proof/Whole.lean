import OutsideTables.Work.Proof.Numbers

/-! # The bound in one count of work -/
noncomputable section
namespace OutsideTables.Work
open Common Common.KeyOnly Finset SeedEngine Wire Run Run.Frame
open MoulinCores (bits)
open MoulinCores.Join (bits_ofNat)
open MoulinTables (factors latticeTerm)

theorem join {e x y c c' f t o u b : ℝ} (he : e ≤ u) (r : 1.002 * x + u ≤ o) (hc : c ≤ c') (f₀ : f ≤ 1.002) (z : 0 ≤ x) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    e + f * (x + t * max (y + c) b) ≤ o + 1.002 * t * max (y + c') b := by
  have m : max (y + c) b ≤ max (y + c') b := max_le_max_right _ (by linarith)
  have s₁ := mul_le_mul_of_nonneg_right f₀ z
  have s₂ := mul_le_mul f₀ (mul_le_mul_of_nonneg_left m ht) (mul_nonneg ht (le_max_of_le_right hb)) (by norm_num)
  rw [mul_add]; linarith
theorem bits_nonneg (x : ℝ) : 0 ≤ bits x := Real.rpow_nonneg (by norm_num) _
theorem terms_nonneg (p : Profile) (cap W h m : ℕ) : 0 ≤ layer p cap W W (bits 256) (1 / MoulinTables.prime ^ 4) + m * bits 256 + MoulinTables.floor cap h m := by
  have := bits_nonneg 256; have := bits_nonneg 511; have := bits_nonneg 217; have := bits_nonneg 299; have := bits_nonneg 333; have := bits_nonneg 490
  have := bits_nonneg MoulinTables.Row.three.farBits
  simp only [layer, MoulinTables.floor, MoulinTables.Row.floor]; positivity
theorem inWork (deploys : Deploys) (lattices : ToLattices) : InWork := by
  intro p F Y d cap W a ok fit dev hM hh hm hD hA hc one hW C C' Cs sub few P calls
  dsimp only
  have J := (deploys p F Y _ _ _ ok).1 C C' Cs sub few
  obtain ⟨n₁, n₂⟩ := counts (p := p) one hW hm
  have main := lattices.2 p F C C' Cs (Y.rules C C') cap d P _ W W W W W W _ _ a J fit dev hc calls
  have e := engine one hW hM hD hA ok.fields.2.1 ok.fields.2.2
  have r := rest (p := p) (cap := cap) one hW hh n₁ n₂
  dsimp only at main
  unfold latticeTerm at main
  generalize OutsideTables.forger C Cs cap _ = B at main ⊢
  generalize onMessagesShown _ Cs cap _ P = x at main ⊢
  generalize World.rom.mlwe65 _ + World.rom.stmsis65 _ = y at main ⊢
  exact main.trans (join e r (collisions one hW n₁ n₂) (factors_le hM).2 (terms_nonneg ..) (Real.rpow_nonneg (by norm_num) _) (bits_nonneg a))

end OutsideTables.Work
