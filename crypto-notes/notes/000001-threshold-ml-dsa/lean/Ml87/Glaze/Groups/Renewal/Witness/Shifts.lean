import Ml87.Glaze.Groups.Renewal.Statement.Spares
import Ml87.Glaze.Groups.Renewal.Proof.Prices
/-! # Witnesses and controls for shifts -/
noncomputable section
namespace Glaze.Game.Joined.Renewal.Witness
open Finset Groups Classical

/-- A generation on the printed weights of its class, on those for all `N` signers, and on the plain weights. -/
def printed (ρ : Row) (U : Finset (Party ρ)) : Generation := ⟨ρ, U, fun t' z j => ρ.weight t' z j / ρ.whole⟩
def forAll (ρ : Row) (U : Finset (Party ρ)) : Generation := ⟨ρ, U, fun _ z j => ρ.weight ρ.N z j / ρ.whole⟩
def plain (ρ : Row) (U : Finset (Party ρ)) : Generation := ⟨ρ, U, fun _ z j => if j = 1 then 1 / (ρ.fold z * z * ρ.m.choose z) else 0⟩
/-- 17 of `N` on groups of five. -/
def fives (N : ℕ) : Row := { lines[3].toRow with N := N }

/-- The places whose numbers pass a test. -/
def among (ρ : Row) (p : ℕ → Bool) : Finset (Party ρ) := {i | p i.val}

/-- **Witness.** Each row on small groups, widened by any factor and beside any set of fewer than `T` exposed places, meets the premises of `Shifts` at its size of signer sets. -/
theorem rowsFit : ∀ L ∈ lines, ∀ (w : ℚ) (U : Finset (Party (wider L.toRow w))), #U < L.T →
    (printed (wider L.toRow w) U).Fits ∧ L.T ≤ L.T' ∧ L.T' ≤ L.N ∧ (printed (wider L.toRow w) U).Balanced L.T' := fun L h w U hU => by
  obtain ⟨a, b, c, d, e⟩ := (by unfold Generation.Balanced printed; decide +kernel : ∀ L ∈ lines,
    L.T ≤ L.N ∧ 1 ≤ L.h ∧ L.T ≤ L.T' ∧ L.T' ≤ L.N ∧ (printed L.toRow ∅).Balanced L.T') L h
  exact ⟨⟨hU, a, b⟩, c, d, e⟩
/-- **Witness.** At 17 of 26, 27 and 28 the plain weights meet (1) at each size. -/
theorem plainFits : ∀ N ∈ [26, 27, 28], ∀ U : Finset (Party (fives N)), #U < 17 → (plain (fives N) U).Fits ∧ ∀ t' ∈ Icc 17 N, (plain (fives N) U).Balanced t' := fun N h U hU => by
  obtain ⟨a, b, c, e⟩ := (by unfold Generation.Balanced plain; decide +kernel : ∀ N ∈ [26, 27, 28],
    (fives N).T = 17 ∧ (fives N).T ≤ (fives N).N ∧ 1 ≤ (fives N).h ∧ ∀ t' ∈ Icc 17 N, (plain (fives N) ∅).Balanced t') N h
  exact ⟨⟨hU.trans_eq a.symm, b, c⟩, e⟩
/-- A printed class for spare places as a row. -/
def spare (x : ℕ × List ℚ × ℚ × ℚ × ℚ) : Row := { fives x.1 with groups := x.2.1 }
/-- Their weights, with those on single signers of up to three places solved from (1). -/
def solved (x : ℕ × List ℚ × ℚ × ℚ × ℚ) (z j : ℕ) : ℚ :=
  let m : ℚ := x.1 - 16; let a := x.2.2.1 / 2 ^ 24; let b := x.2.2.2.1 / 2 ^ 24; let c := x.2.2.2.2 / 2 ^ 24
  let one := 1 / m - a * (m - 1) - c * ((m - 1) * (m - 2) / 2)
  let two := 1 / (m - 1) - a * (m - 2) - b * (m - 2) - c * ((m - 2) * (m - 3) / 2) - one
  let three := 1 / (m - 2) - a * (m - 3) - b * (2 * (m - 3)) - c * ((m - 3) * (m - 4) / 2) - one - 2 * two
  if 3 < z then (plain (spare x) ∅).γ 17 z j else if j = 1 then [0, one, two, three].getD z 0 else if j = 2 then [0, 0, a, b].getD z 0 else c
/-- **Witness.** At 17 of 26 and 17 of 28, some weights with the printed values on pairs and triples and the plain ones above meet (1), the classes are priced at `w = 1` and 2, and `π(16)` is under 1. -/
theorem sparesFit : ∀ x ∈ spares, (∃ γ : ℕ → ℕ → ℚ, γ 2 2 = x.2.2.1 / 2 ^ 24 ∧ γ 3 2 = x.2.2.2.1 / 2 ^ 24 ∧ γ 3 3 = x.2.2.2.2 / 2 ^ 24 ∧ (∀ z > 3, γ z = (plain (spare x) ∅).γ 17 z) ∧
    ∀ U, #U < 17 → Generation.Fits ⟨spare x, U, fun _ => γ⟩ ∧ Generation.Balanced ⟨spare x, U, fun _ => γ⟩ 17) ∧ (∀ w ∈ [1, 2], ∀ r < 17, Priced (spare x) w r) ∧ share (spare x) 16 < 1 := fun x h => by
  obtain ⟨a, b, c, d, e, f⟩ := (by unfold Generation.Balanced share priceAt narrow; decide +kernel : ∀ x ∈ spares, (spare x).T = 17 ∧ (spare x).T ≤ (spare x).N ∧ 1 ≤ (spare x).h ∧
    Generation.Balanced ⟨spare x, ∅, fun _ => solved x⟩ 17 ∧ (∀ v ∈ [(spare x).width.1, (spare x).width.2], 0 < v ∧ ∀ z ∈ Icc 1 (spare x).m, 4 < (spare x).steps z v) ∧ share (spare x) 16 < 1) x h
  refine ⟨⟨solved x, rfl, rfl, rfl, fun z hz => funext fun j => if_pos hz, fun U hU => ⟨⟨hU.trans_eq a.symm, b, c⟩, d⟩⟩, fun w hw r hr => ⟨hr.trans_eq a.symm, b, e, ?_⟩, f⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> norm_num
/-- **Witness.** Each class of these rows is priced at each of the eight listed factors. -/
theorem keysPriced : ∀ ρ ∈ keys, ∀ r < ρ.T, ∀ w ∈ [(1 : ℚ), 1.25, 1.5, 2, 3, 4, 6, 8], Priced ρ w r := fun ρ k r hr w hw => by
  obtain ⟨a, b⟩ := (by decide +kernel : ∀ ρ ∈ keys, ρ.T ≤ ρ.N ∧ ∀ v ∈ [ρ.width.1, ρ.width.2], 0 < v ∧ ∀ z ∈ Icc 1 ρ.m, 4 < ρ.steps z v) ρ k
  refine ⟨hr, a, b, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
/-- Fours at 17 of 25, triples at 13 of 19, and then fives at 17 of 25. -/
def classOf (e : ℕ) : Row := [lines[2].toRow, lines[7].toRow].getD e lines[3].toRow
/-- **Witness.** These three generations at `w = 3` and `T - 1` reads meet the premises of `Budget`, and a fourth breaks (B′). -/
theorem budgetMet : (∀ e < 3, (classOf e).width = (0.7, 0.45) ∧ Priced (classOf e) 3 ((classOf e).T - 1)) ∧ ∑ e ∈ range 3, share (classOf e) ((classOf e).T - 1) / 3 ≤ 1 ∧
    1 < ∑ e ∈ range 4, share (classOf e) ((classOf e).T - 1) / 3 := by
  refine ⟨fun e he => ?_, by unfold share priceAt narrow; decide +kernel, by unfold share priceAt narrow; decide +kernel⟩
  have := (by decide +kernel : ∀ e < 3, (classOf e).width = (0.7, 0.45) ∧ classOf e ∈ keys ∧ (classOf e).T - 1 < (classOf e).T) e he
  exact ⟨this.1, keysPriced _ this.2.1 _ this.2.2 3 (by simp)⟩
/-- **Control.** At the factor 1.03 the class of row 143 pays more than `π(r)/(w ρ²)` at each `r`, and so does the class at 17 of 28 at the factor 1.243 and `r = 0`. -/
theorem nearOne : (∀ r < 17, share (fives 25) r / (1.03 * 0.45 ^ 2 : ℚ) < priceAt (wider (fives 25) 1.03) r 0.45) ∧
    share (spare spares[1]) 0 / (1.243 * 0.45 ^ 2 : ℚ) < priceAt (wider (spare spares[1]) 1.243) 0 0.45 := by unfold share priceAt narrow; decide +kernel
/-- **The exact sum is that of the key on small groups**: there the rest rounds `D y`. -/
theorem restRounds (ρ : Row) (c : ρ.Class) (U S : Finset (Party ρ)) (i : Party ρ) (d : Deal ρ) :
    (∀ k, (d.rest S i).1 k = ⌊ρ.D * (printed ρ U).exact (fun x => (d.copy x).1 k) S i + 1 / 2⌋) ∧ ∀ k, (d.rest S i).2 k = ⌊ρ.D * (printed ρ U).exact (fun x => (d.copy x).2 k) S i + 1 / 2⌋ := by
  have f0 : (ρ.folds : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (folds_pos c).ne'
  have d0 : (ρ.D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun e => by simpa [e] using scale_prime c
  have key (n : Copy ρ → ℤ) : (∑ x with i ∈ x.window, ρ.weight #S #x.set #(x.set ∩ S) * n x + 2 ^ 28 * ρ.folds) / (2 ^ 29 * ρ.folds) = ⌊ρ.D * (printed ρ U).exact n S i + 1 / 2⌋ := by
    have := Rat.floor_intCast_div_natCast (∑ x with i ∈ x.window, ρ.weight #S #x.set #(x.set ∩ S) * n x + 2 ^ 28 * ρ.folds) (2 ^ 29 * ρ.folds)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [← this]
    push_cast
    unfold Generation.exact
    rw [add_div, sum_div, mul_sum]
    congr 2
    · refine sum_congr rfl fun x _ => ?_
      change _ = (ρ.D : ℚ) * ((ρ.weight #S #x.set #(x.set ∩ S) : ℚ) / ρ.whole * (n x / 32))
      rw [Row.whole]; push_cast; field_simp; ring
    · field_simp; norm_num
  exact ⟨fun k => Eq.trans (by simp [Deal.rest, divided, Prod.fst_sum]) (key fun x => (d.copy x).1 k), fun k => Eq.trans (by simp [Deal.rest, divided, Prod.snd_sum]) (key fun x => (d.copy x).2 k)⟩

theorem moves {g : Generation} (f : g.Fits) (S : Finset (Party g.ρ)) (x : g.Tops) (ne : #(S ∩ x.1) * side g #S #(S ∩ x.1) ≠ 1) :
    ∃ n' : Copy g.ρ → ℤ, Shifted (fun _ : Unit => g) 0 0 (fun _ => n') 1 ∧ ∑ i ∈ S \ g.U, g.exact n' S i - 1 ≠ ∑ i ∈ S \ g.U, g.exact 0 S i - 0 := by
  refine ⟨fun k => 0 + g.spread (Pi.single x 32) k, fun _ => ⟨Pi.single x 32, by simp, fun _ => rfl⟩, ?_⟩
  rw [sum_move f (n := 0) (n' := fun k => 0 + g.spread (Pi.single x 32) k) (fun _ => rfl), sum_eq_single x (fun y _ ne => by simp [ne]) (by simp), Pi.single_eq_same, sub_zero,
    add_sub_assoc, Ne, add_eq_left, sub_eq_zero]
  simpa using ne
theorem leaves {g : Generation} (f : g.Fits) {S : Finset (Party g.ρ)} {i : Party g.ρ} (x y : g.Tops) (hi : i ∈ S) (hx : i ∈ x.1) (hy : i ∉ y.1) (e : side g #S #(S ∩ x.1) = 1 / 11) :
    ∃ n' : Copy g.ρ → ℤ, Shifted (fun _ : Unit => g) 0 0 (fun _ => n') 0 ∧ ¬∃ c : ℤ, 2520 * g.exact n' S i = 2520 * g.exact 0 S i + c / 32 := by
  have ne : x ≠ y := fun e => hy (e ▸ hx)
  obtain ⟨δ, hδ⟩ : ∃ δ : g.Tops → ℤ, δ = Pi.single x 1 - Pi.single y 1 := ⟨_, rfl⟩
  refine ⟨fun k => 0 + g.spread δ k, fun _ => ⟨δ, by simp [hδ], fun _ => rfl⟩, fun ⟨c, h⟩ => ?_⟩
  rw [exact_move f (n := 0) (n' := fun k => 0 + g.spread δ k) (fun _ => rfl) hi, hδ, sum_eq_single x (fun z _ zx => ?_) (by simp), if_pos hx, e] at h
  · simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne ne] at h
    have : (2520 : ℤ) = 11 * c := by exact_mod_cast (by push_cast at h ⊢; linarith : (2520 : ℚ) = 11 * c)
    omega
  · by_cases zy : z = y
    · rw [zy, if_neg hy, mul_zero]
    · simp [zx, zy]

/-- **Control.** At 17 of 25 on groups of five, under the weights for 25 signers, a shift by 1 moves `Y_S` for a set of 17. -/
theorem unbalanced : let g := forAll (fives 25) ∅; let S := among g.ρ (· < 17)
    g.Fits ∧ #S = 17 ∧ ∃ n' : Copy g.ρ → ℤ, Shifted (fun _ : Unit => g) 0 0 (fun _ => n') 1 ∧ ∑ i ∈ S \ g.U, g.exact n' S i - 1 ≠ ∑ i ∈ S \ g.U, g.exact 0 S i - 0 := by
  intro g S
  have f : g.Fits := by unfold Generation.Fits; decide +kernel
  exact ⟨f, by decide +kernel, moves f S ⟨among _ (16 ≤ ·), by decide +kernel⟩ (by unfold side; decide +kernel)⟩
/-- **Control.** At 17 of 28 on groups of five, a shift by 0 moves `D_s y` off the grid `2⁻⁵`, so the finer grid is needed. -/
theorem coarse : let g := plain (fives 28) ∅; let S := among g.ρ (· < 17)
    g.Fits ∧ #S = 17 ∧ ∃ (i : Party g.ρ) (n' : Copy g.ρ → ℤ), i ∈ S \ g.U ∧ Shifted (fun _ : Unit => g) 0 0 (fun _ => n') 0 ∧ ¬∃ c : ℤ, 2520 * g.exact n' S i = 2520 * g.exact 0 S i + c / 32 := by
  intro g S
  have f : g.Fits := by unfold Generation.Fits; decide +kernel
  obtain ⟨n', h⟩ := leaves f (S := S) (i := ⟨0, by decide +kernel⟩) ⟨among _ (fun i => i < 11 || i = 17), by decide +kernel⟩ ⟨among _ (16 ≤ ·), by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold side; decide +kernel)
  exact ⟨f, by decide +kernel, _, n', by decide +kernel, h⟩
/-- **Control.** Beside `T` exposed places no shift moves the key. -/
theorem noRoom (g : Generation) (hN : g.ρ.T ≤ g.ρ.N) (hU : g.ρ.T ≤ #g.U) (n n' : Copy g.ρ → ℤ) (s s' : ℤ) (h : Shifted (fun _ : Unit => g) (fun _ => n) s (fun _ => n') s') : s' = s := by
  obtain ⟨δ, sum, -⟩ := h ()
  have : IsEmpty g.Tops := Fintype.card_eq_zero_iff.1 (card_tops.trans (Nat.choose_eq_zero_of_lt (by rw [Row.m]; omega)))
  rw [Fintype.sum_empty] at sum
  omega

end Glaze.Game.Joined.Renewal.Witness
