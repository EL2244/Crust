-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgSem`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSemCoins
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgSemNx
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

theorem goodOf_ys {j : ℕ} (hj : j < 2 * t.attempts) :
    goodOf (ysOf t γ) j = (got t γ (j / 2 % t.slots) (2 * (j / 2 / t.slots) + j % 2)).1 := by
  rw [goodOf, ysOf, List.getD_append_right _ _ _ _ (by simp)]
  simp [hj]
theorem group_lt (hz : Sized t) {τ : ℕ} (hτ : τ < t.attempts) : τ % t.slots < t.slots ∧ τ / t.slots < attemptGroups t := by
  have hk : 0 < t.slots := by have := hz.sizes.2.1; omega
  exact ⟨Nat.mod_lt _ hk, (Nat.div_lt_iff_lt_mul hk).2 (by have := hz.units.2.2.2.2.1; rw [mul_comm]; omega)⟩
theorem selOf_ys (hz : Sized t) {τ : ℕ} (hτ : τ < t.attempts) {ys : List (List Fp)}
    (hy : ∀ j < 2 * attemptGroups t, goodOf ys j = (got t γ (τ % t.slots) j).1) :
    selOf (ysOf t γ) τ = (selOf ys (τ / t.slots)).map fun j => 2 * τ + j % 2 := by
  have hg := (group_lt hz hτ).2
  have e0 : goodOf (ysOf t γ) (2 * τ) = goodOf ys (2 * (τ / t.slots)) := by
    rw [goodOf_ys (by omega), hy _ (by omega), show 2 * τ / 2 = τ by omega, show 2 * τ % 2 = 0 by omega, add_zero]
  have e1 : goodOf (ysOf t γ) (2 * τ + 1) = goodOf ys (2 * (τ / t.slots) + 1) := by
    rw [goodOf_ys (by omega), hy _ (by omega), show (2 * τ + 1) / 2 = τ by omega, show (2 * τ + 1) % 2 = 1 by omega]
  simp only [selOf, List.find?_cons, List.find?_nil, e0, e1]
  by_cases a : goodOf ys (2 * (τ / t.slots)) = 1
  · simp [a]
  · by_cases b : goodOf ys (2 * (τ / t.slots) + 1) = 1
    · simp [a, b, show (2 * (τ / t.slots) + 1) % 2 = 1 by omega]
    · simp [a, b]
theorem bitAt_signs (τ : ℕ) {j : ℕ} (hj : j < 764) : bitAt t.attempts (signsOf t V) τ j = bitsAt t V (τ % t.slots) (τ / t.slots) j := by
  rw [bitAt, bitsAt, signsOf, (aOf_bit hj).1, (aOf_bit hj).2]
theorem numAt_signs (τ : ℕ) {j n : ℕ} (hj : j + n ≤ 764) :
    numAt t.attempts (signsOf t V) τ j n = Prog.numB (bitsAt t V (τ % t.slots)) (τ / t.slots) j n :=
  sum_congr rfl fun l hl => by rw [bitAt_signs τ (by have := mem_range.1 hl; omega)]
theorem coin_signs (τ : ℕ) : MoulinHelped.Adaptive.coinOf t.attempts (signsOf t V) τ = Prog.coinB (bitsAt t V (τ % t.slots)) (τ / t.slots) := by
  refine Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => bitAt_signs τ (by have := j.2; omega))
  exact congrArg (· % 2 ^ 46) (numAt_signs τ (by have := u.2; omega))
theorem gate_signs (τ : ℕ) {j : ℕ} (hj : j / 2 = τ / t.slots) :
    gateVal t.attempts (signsOf t V) (2 * τ + j % 2) = Prog.gateB (bitsAt t V (τ % t.slots)) j := by
  rw [gateVal, Prog.gateB, show (2 * τ + j % 2) / 2 = τ by omega, show (2 * τ + j % 2) % 2 = j % 2 by omega, hj]
  exact numAt_signs τ (by omega)
theorem elim_map {f g g' : ℕ → ℕ} (o : Option ℕ) (h : ∀ j, o = some j → g (f j) = g' j) : (o.map f).elim 0 g = o.elim 0 g' := by
  cases o with
  | none => rfl
  | some j => exact h j rfl
theorem sel_half {ys : List (List Fp)} {i j : ℕ} (h : selOf ys i = some j) : j / 2 = i := by
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega
theorem first_coin {r : Row} {K τ g : ℕ} {ys ys' : List (List Fp)} {E m : ℕ → Fp} {B : ℕ → ℕ → Bool} (ht : toldOf K ys τ) (hτ : τ < 32)
    (hc : MoulinHelped.Adaptive.coinOf K E τ = Prog.coinB B g) (hg : (selOf ys τ).elim 0 (gateVal K E) = (selOf ys' g).elim 0 (Prog.gateB B)) (n : ℕ) :
    batchFirst r (toldOf K ys) m (zOf K ys E) (.noise τ) n = Prog.coinVal B ys' g n := by
  simp only [batchFirst, ht, if_true]
  rw [(Prog.zOf_at _ _ hτ).2, hc, hg]
  unfold Prog.coinVal
  cases n with
  | zero => rfl
  | succ j => rfl
variable (h : Ok t) (hz : Sized t) (hR : Rooted t V) (hM : Masked t γ V) (hk : Kron) {τ : ℕ} (hτ : τ < t.attempts)
include h hz hR hM hk hτ
theorem nxOf_at (g : ℕ) : nonceCoeffs t (γ 3) τ g V = Prog.nonceAt (signsOf t V) τ g := by
  obtain ⟨-, -, q, hq⟩ := tries_facts h
  by_cases hg : g < 2816
  · have := nx_at h hz hR hM (b := τ / 4) (by omega) hk (u := 11 * (τ % 4) + g / 256) (q := g % 256) (by omega) (by omega)
    rw [show 44 * (τ / 4) + (11 * (τ % 4) + g / 256) = 11 * τ + g / 256 by omega,
      show 256 * (11 * (τ % 4) + g / 256) + g % 256 = 2816 * (τ % 4) + g by omega] at this
    rw [nonceCoeffs, Prog.below_at, if_pos hg, this, Prog.nonceAt_lt _ _ _ hg]
  · rw [nonceCoeffs, Prog.below_at, if_neg hg, Prog.nonceAt_ge _ _ _ (by omega)]; rfl
theorem u_at {n : ℕ} (hn : n < 256) : V true (rest t true + (2816 + 256 * τ + n)) + ((γ 7).sum (256 * τ + n)).1 =
    ∑ b ∈ range 11, scaleOf t.row b * slot (Prog.nonceAt (signsOf t V) τ) b n * slot (mAt t V) b (255 - n) := by
  have lt : 256 * τ + n < (crossRelations t (γ 3)).length := by simp only [crossRelations, List.length_map, List.length_range]; omega
  have e := hM.u ((crossRelations t (γ 3))[256 * τ + n], ((γ 7).sum (256 * τ + n)).1)
    (List.mem_map.2 ⟨(_, 256 * τ + n), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt), rfl⟩)
  simp only [crossRelations, List.getElem_map, List.getElem_range, onPoints, List.map_map, show (256 * τ + n) / 256 = τ by omega,
    show (256 * τ + n) % 256 = n by omega] at e
  rw [← e, add_assoc 2816]
  have e' : ((List.range 11).map ((fun p : Affine × Affine => read V p.1 * read V p.2) ∘ fun b =>
      (scaleOf t.row b • slot (nonceCoeffs t (γ 3) τ) b n, slot (keptValue t) b (255 - n)))).sum =
      ∑ b ∈ range 11, scaleOf t.row b * slot (Prog.nonceAt (signsOf t V) τ) b n * slot (mAt t V) b (255 - n) := by
    show ∑ b ∈ range 11, read V (scaleOf t.row b • slot (nonceCoeffs t (γ 3) τ) b n) * read V (slot (keptValue t) b (255 - n)) = _
    refine sum_congr rfl fun b hb => ?_
    rw [Prog.readSmul, Prog.read_slot, Prog.read_slot,
      show (fun j => read V (nonceCoeffs t (γ 3) τ j)) = Prog.nonceAt (signsOf t V) τ from funext (nxOf_at h hz hR hM hk hτ)]
    refine congrArg _ ?_
    unfold slot ntt
    refine sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    show V true (rest t true + (256 * b + j)) = mAt t V (256 * b + j)
    rw [mAt, if_pos (by have := j.2; have := mem_range.1 hb; omega)]
  rw [e']
  show V true _ + (_ + -V true _) = _
  ring
omit h hz hR hM hk hτ in
theorem means : Means := by
  intro G t h γ V hz hs hki hk _ h11 hR hM K ys
  obtain ⟨-, hK, -⟩ := tries_facts h
  have ended : ∀ s, s < t.slots → ∃ o, ends t γ s = some o := fun s hst => Option.isSome_iff_exists.1 (h11 s hst)
  choose o ho using ended
  choose Y y1 y2 y3 y4 y5 using fun s hst => coins_at hs hki hM hst hz hR (ho s hst)
  have coin (τ) (hτ : τ < t.attempts) : coinOf t γ τ = o _ (group_lt hz hτ).1 (τ / t.slots) := by
    rw [coinOf, if_pos hτ, ho _ (group_lt hz hτ).1]; rfl
  have told (τ) : (coinOf t γ τ).isSome ↔ toldOf K ys τ := by
    by_cases hτ : τ < t.attempts
    · rw [coin τ hτ, y3, toldOf, selOf_ys hz hτ (y1 _ (group_lt hz hτ).1), Option.isSome_map]
      exact ⟨fun x => ⟨hτ, x.2⟩, fun x => ⟨(group_lt hz hτ).2, x.2⟩⟩
    · rw [coinOf, if_neg hτ]; exact ⟨nofun, fun x => absurd x.1 hτ⟩
  refine ⟨fun j hj => ?_, fun τ => ?_, ?_, fun hG x n => ?_⟩
  · obtain ⟨l1, l2⟩ := group_lt hz (show j / 2 < t.attempts by omega)
    rw [goodOf_ys hj, ← y1 _ l1 _ (by omega)]
    exact y2 _ l1 _ (by omega)
  · rw [← told]; exact Iff.of_eq (congrArg (· = true) Option.isSome_map)
  · refine ⟨fun x s hst j hj => ?_, fun x j hj s hst => (y4 s hst).2 (fun j hj => ?_) j hj⟩
    · rw [← y1 s hst j hj]; exact (y4 s hst).1 (fun j hj => x j hj s hst) j hj
    · rw [y1 s hst j hj]; exact x s hst j hj
  cases x with
  | keyMask =>
    show below 2816 (keptValue t) n V = mAt t V n
    unfold below mAt; split_ifs <;> rfl
  | nonce τ =>
    dsimp only [withSpare]
    show (if (coinOf t γ τ).isSome then nonceCoeffs t (γ 3) τ n else 0 : Affine) V = batchFirst _ _ _ _ (.nonce τ) n
    by_cases ht : toldOf K ys τ
    · simp only [batchFirst, ht, if_true, (told τ).2 ht]
      rw [nxOf_at h hz hR hM hk ht.1, (Prog.zOf_at _ _ (by have := ht.1; omega)).1]; rfl
    · simp only [batchFirst, ht, if_false, if_neg (mt (told τ).1 ht)]; rfl
  | cross τ =>
    dsimp only [withSpare]
    show (if (coinOf t γ τ).isSome ∧ n < 256 then keptValue t (2816 + 256 * τ + n) + ((γ 7).sum (256 * τ + n)).1 • 1 else 0 : Affine) V =
      batchFirst _ _ _ _ (.cross τ) n
    by_cases ht : toldOf K ys τ
    · simp only [batchFirst, ht, if_true, (told τ).2 ht, true_and, Prog.below_at]
      split_ifs with hn
      · rw [(Prog.zOf_at _ _ (by have := ht.1; omega)).1]
        exact (congrArg (_ + ·) (mul_one _)).trans (u_at h hz hR hM hk ht.1 hn)
      · rfl
    · simp only [batchFirst, ht, if_false, if_neg fun x : _ ∧ n < 256 => ht ((told τ).1 x.1)]; rfl
  | noise τ =>
    dsimp only [withSpare]
    show (coinOf t γ τ).getD 0 n V = batchFirst _ _ _ _ (.noise τ) n
    by_cases ht : toldOf K ys τ
    · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 ((told τ).2 ht)
      obtain ⟨l1, l2⟩ := group_lt hz ht.1
      have same : f n V = f n (atSlot t V (τ % t.slots)) := by
        have := hs.outs (.noise τ) n (atSlot t V (τ % t.slots)) V fun _ _ _ => rfl
        simpa only [outs, hf, Option.getD_some] using this
      have gate : (selOf ys τ).elim 0 (gateVal K (signsOf t V)) = (selOf (Y _ l1) (τ / t.slots)).elim 0 (Prog.gateB (bitsAt t V (τ % t.slots))) := by
        rw [selOf_ys hz ht.1 (y1 _ l1)]
        exact elim_map _ fun j e => gate_signs τ (sel_half e)
      rw [hf, Option.getD_some, same, first_coin ht (by have := ht.1; omega) (coin_signs τ) gate]
      exact y5 _ l1 (fun j hj => hG j hj _ l1) _ f ((coin τ ht.1).symm.trans hf) n
    · have : coinOf t γ τ = none := Option.not_isSome_iff_eq_none.1 (mt (told τ).1 ht)
      simp only [batchFirst, ht, if_false, this, Option.getD_none]; rfl
  | macKeys =>
    show below t.macCount.1 (fun n => cell true (mid t + n)) n V = below t.macCount.1 (spareOf (mid t) t.macCount.1 V) n
    unfold spareOf below
    split_ifs <;> rfl
  | tagTest => exact Eq.symm (if_neg (by omega))
  | _ => rfl
end MoulinHelped.Adaptive.Packed.Prog
