import MoulinMajority.Witness.Runs.MoreSigCoin
/-! # A batch whose first attempt has the nonce 0, the mask 0 and noise from chosen bits -/
open Moulin.Engine Moulin.Proof.Nonce
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

variable (cb : ℕ → Bool)
def bitW (n : ℕ) : Bool := if n < 247808 then rowBit (n / 11264) else cb (n - 247808)
def signW' (n : ℕ) : Moulin.Fp := if bitW cb n then sqrtLow 1 else -sqrtLow 1
def coinW : Coin := (fun u => ⟨(∑ l ∈ range 46, 2 ^ l * (cb (46 * u + l)).toNat) % 2 ^ 46, Nat.mod_lt _ (by positivity)⟩, fun j => cb (552 + j))
variable {cb}
theorem signW_sq (n : ℕ) : signW' cb n ^ 2 = 1 := by
  unfold signW'; split <;> simp [sq, coin_root_sq]
theorem signW_ne (n : ℕ) : signW' cb n ≠ 0 := fun h => by simpa [h] using signW_sq (cb := cb) n

theorem progSign_zeroW {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 = v false n ^ 2) (hv : v false n = signW' cb n) :
    progSignAt y v n = if bitW cb n then 1 else -1 := by
  unfold progSignAt signsOf
  rw [read_smul]
  show (sqrtLow (y n).1)⁻¹ * v false n = _
  rw [hy, hv, signW_sq, signW']
  split
  · exact inv_mul_cancel₀ coin_root_ne
  · rw [mul_neg, inv_mul_cancel₀ coin_root_ne]

variable {E : ℕ → Moulin.Fp} (hE : ∀ n < 62716 * 4, E n = if bitW cb n then 1 else -1)
include hE

theorem isOne_zeroW {n : ℕ} (hn : n < 62716 * 4) : isOne (E n) = bitW cb n := by
  unfold isOne
  rw [hE n hn]
  cases bitW cb n <;> simp [Prog.neg_one_ne_one']

theorem nonce_zeroW (g : Fin 11264) : (blockOf E 0).nonce g = 0 := by
  have h : ∀ h : Fin 11264, (blockOf E 0).2 h = zeroOm := fun h => by
    have hh := h.2
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have hi := i.2
      show isOne (E (247808 * 0 + 11264 * i + h)) = rowBit i
      rw [isOne_zeroW hE (by omega), bitW, if_pos (by omega), show (247808 * 0 + 11264 * i.val + h.val) / 11264 = i by omega]
    · have hi := i.2
      show isOne (E (247808 * 0 + 11264 * (14 + i) + h)) = rowBit (14 + i)
      rw [isOne_zeroW hE (by omega), bitW, if_pos (by omega),
        show (247808 * 0 + 11264 * (14 + i.val) + h.val) / 11264 = 14 + i by omega]
  unfold Block.nonce
  rw [sum_eq_zero fun x _ => by rw [h x, tv_zero, mul_zero], mul_zero]

theorem coinOf_zeroW (hcb : ∀ j, 552 ≤ j → cb j = false) : coinOf 4 E 0 = coinW cb ∧ gateVal 4 E 0 = 0 ∧ gateVal 4 E 2 = 0 := by
  have hb : ∀ j < 764, bitAt 4 E 0 j = cb j := fun j hj => by
    unfold bitAt
    rw [isOne_zeroW hE (by omega), bitW, if_neg (by omega), show 61952 * 4 + 764 * 0 + j - 247808 = j by omega]
  refine ⟨Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => hb _ (by omega)), ?_, ?_⟩
  · have h : numAt 4 E 0 (46 * u) 46 = ∑ l ∈ range 46, 2 ^ l * (cb (46 * u + l)).toNat :=
      sum_congr rfl fun l hl => by rw [hb _ (by have := mem_range.1 hl; omega)]
    exact congrArg (· % 2 ^ 46) h
  · unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 0 / 2 = 0 from rfl, hb _ (by omega), hcb _ (by omega)]; rfl
  · unfold gateVal numAt bitAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [isOne_zeroW hE (by omega), bitW, if_neg (by omega), hcb _ (by omega)]; rfl
omit hE

attribute [local irreducible] batchProgram Block.nonce in
theorem zero_outW (hcb : ∀ j, 552 ≤ j → cb j = false) {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = signW' cb n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ (out.revealed 1).isSome ∧ read v (out.shared (.noise 0) 0) = (coinW cb).gn ∧
      (∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧ ∀ g, read v (out.shared (.nonce 0) g) = 0 := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if bitW cb n then 1 else -1 :=
    fun n hn => progSign_zeroW (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg, hg'⟩ := coinOf_zeroW hE hcb
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hgood' : goodOf ys 2 = 1 := by rw [(hcond.1 hP).2 2 (by norm_num), hg', if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hz : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (coinW cb, 0) := by
    show (coinOf 4 (progSignAt y v) 0, (((selOf ys 0).elim 0 (gateVal 4 (progSignAt y v)) : ℕ) : Moulin.Fp)) = _
    rw [hc, hsel, Option.elim_some, hg, Nat.cast_zero]
  have hn : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).1.nonce = 0 := funext (nonce_zeroW hE)
  refine ⟨(htold 0).2 ht, (htold 1).2 ⟨by norm_num, by simp [selOf, hgood']⟩, ?_, fun j => ?_, fun g => ?_⟩
  · rw [hval hP]; simp only [batchFirst, if_pos ht, hz, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [batchFirst, if_pos ht, hn]
    simp [flat, modP, Moulin.Proof.slice, nth]

theorem batch_zeroW (hcb : ∀ j, 552 ≤ j → cb j = false) (key : KeyInfo) (hkey : key.committee = 0) : ∃ (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)),
    BatchEarly key T (fun _ => 0) batchReplies N (fun _ => κ) ∧ (κ.revealed 0).isSome ∧ (κ.revealed 1).isSome ∧ ∃ X C : ℕ → Vals,
      (∀ j, κ.out j (own' (tb key) T (fun _ => 0) j) (.nonce 0) = curve 1 X ((trio 1).point j)) ∧
      (∀ j, κ.out j (own' (tb key) T (fun _ => 0) j) (.noise 0) = curve 1 C ((trio 1).point j)) ∧
      (C 0 0).1 = (coinW cb).gn ∧ ∀ j, (C 0 (1 + j)).1 = hotOf 0 j := by
  let δ : Row → ℕ → Pair := fun _ => 0
  have hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, nth_zero'⟩
  have hok := tb_ok key hkey
  have hlen : (tb key).plan.signs + (tb key).plan.masks + 24 ≤ ((tb key).plan.count (tb key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hplain, hT0⟩ := exists_plain shifts (trio_ok 1) rfl (tb key) hok rfl (planned _ (trio_ok 1) _ hok rfl) δ
    fun n => if n < (tb key).plan.signs then signW' cb n else 0
  have hT : ∀ n < (tb key).plan.signs, Find.totals (tb key) (own' (tb key) T δ) false n = signW' cb n := fun n hn => by
    rw [hT0 n (by omega), if_pos hn]
  have hb : ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ)) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact signW_ne n) fun c hc => by
      rw [hT0 _ (by omega), if_neg (by omega)]
  have hnonce : ∀ j, (batchReplies 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (batchReplies 0).nonces j' = .inl i → i < 6 := by
    intro j
    refine ⟨rfl, fun j' i h => ?_⟩
    simp only [batchReplies, if_true, Sum.inl.injEq] at h
    have := j'.2; simp [trio] at this; omega
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  obtain ⟨N, κ, hbe⟩ := BatchEarly.of planned hkey hδ hnonce haud hb
  have hA := agree_ownOf (tb key) T (dithOf (tb key) δ)
  let i₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨r₂, out, -, hκ, hsq, -, -, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done i₀)
  rw [tb_run] at hsem
  obtain ⟨htold, htold', h0, hj, -⟩ := zero_outW hcb (r := (tb key).row) (live_lt (tb key) r₂ (by show 0 < 4; norm_num))
    (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  obtain rfl : κ = fun _ => (tb key).plan.ended (tb key) out r₂ := funext fun j => (kappa_common hbe j i₀).trans hκ
  obtain ⟨X, hX⟩ := out_curve (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key)
    (engine_kept (tb key) i₀ rfl _ _ (hbe.done i₀)) (.nonce 0)
  choose α hα hα0 using fun k => held_curve_at (tb key) (own' (tb key) T δ) (trio_ok 1) hok rfl hA (tb_seats key)
    (out.shared (.noise 0) k)
  refine ⟨T, N, _, hbe, htold, htold', X, fun m k => (α k m, 0), fun j => ?_, fun j => ?_, (hα0 0).trans h0, fun j => (hα0 _).trans (hj j)⟩
  · have h := hX j (mem_univ _)
    rw [tb_f] at h
    exact h
  · funext k
    have h := hα k j (mem_univ _)
    rw [tb_f] at h
    exact Prod.ext (by rw [vals_curve_fst]; exact h) (by rw [vals_curve_snd]; simp [Plan.ended])
end MoulinMajority.Witness.More
