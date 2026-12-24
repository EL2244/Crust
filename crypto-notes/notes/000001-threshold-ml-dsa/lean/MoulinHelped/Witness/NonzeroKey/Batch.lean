import MoulinHelped.Witness.NonzeroKey.BatchDraw
import MoulinHelped.Witness.NonzeroKey.Plan
import MoulinHelped.Witness.Runs.MoreSigCoin
open Moulin.Proof.Nonce MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More

def rowBit₁ (i : ℕ) : Bool := i ∈ [0, 5, 6, 7, 8, 9, 11, 12]
def om₁ : Om := (fun i => rowBit₁ i.val, fun i => rowBit₁ (14 + i.val))
theorem tv_om₁ : tv om₁ = 30 := by decide +kernel
def bit₁ (n : ℕ) : Bool := if n < 247808 then (if n / 11264 = 21 then decide (Hd (.ofNat _ n) 0 = 1)
  else if n % 11264 = 0 then rowBit₁ (n / 11264) else rowBit (n / 11264)) else coinBit (n - 247808)
def sign₁ (n : ℕ) : Moulin.Fp := if bit₁ n then sqrtLow 1 else -sqrtLow 1
theorem sign₁_sq (n : ℕ) : sign₁ n ^ 2 = 1 := by
  unfold sign₁; split <;> simp [sq, coin_root_sq]
theorem sign₁_ne (n : ℕ) : sign₁ n ≠ 0 := fun h => by simpa [h] using sign₁_sq n
theorem progSign₁ {y : Vals} {v : Dealt} {n : ℕ} (hy : (y n).1 = v false n ^ 2) (hv : v false n = sign₁ n) :
    progSignAt y v n = if bit₁ n then 1 else -1 := by
  unfold progSignAt signsOf
  rw [read_smul]
  show (sqrtLow (y n).1)⁻¹ * v false n = _
  rw [hy, hv, sign₁_sq, sign₁]
  split
  · exact inv_mul_cancel₀ coin_root_ne
  · rw [mul_neg, inv_mul_cancel₀ coin_root_ne]
section
variable {E : ℕ → Moulin.Fp} (hE : ∀ n < 62716 * 4, E n = if bit₁ n then 1 else -1)
include hE
theorem isOne₁ {n : ℕ} (hn : n < 62716 * 4) : isOne (E n) = bit₁ n := by
  unfold isOne
  rw [hE n hn]
  cases bit₁ n <;> simp [Prog.neg_one_ne_one']
theorem nonce₁ (g : Fin 11264) : (blockOf E 0).nonce g = 30 := by
  have row (i h : ℕ) (hi : i < 21) (hh : h < 11264) : isOne (E (247808 * 0 + 11264 * i + h)) = if h = 0 then rowBit₁ i else rowBit i := by
    rw [isOne₁ hE (by omega), bit₁, if_pos (by omega), show (247808 * 0 + 11264 * i + h) / 11264 = i by omega,
      show (247808 * 0 + 11264 * i + h) % 11264 = h by omega, if_neg (by omega)]
  have h (h : Fin 11264) : (blockOf E 0).2 h = if h.val = 0 then om₁ else zeroOm := by
    refine Prod.ext (funext fun i => (row i h (by omega) h.2).trans ?_) (funext fun i => (row (14 + i) h (by omega) h.2).trans ?_) <;>
      split_ifs <;> rfl
  have s : (blockOf E 0).1 g = decide (Hd g 0 = 1) := by
    have := g.2
    show isOne (E (247808 * 0 + 236544 + g)) = _
    rw [isOne₁ hE (by omega), bit₁, if_pos (by omega), if_pos (by omega),
      show Fin.ofNat 11264 (247808 * 0 + 236544 + g) = g from Fin.ext (by simp only [Fin.val_ofNat]; omega)]
  have pm : Hd g 0 = 1 ∨ Hd g 0 = -1 := by unfold Hd Pal; split_ifs <;> norm_num
  rw [Block.nonce, s, sum_eq_single 0 (fun x _ hx => by
    rw [h x, if_neg (show ¬ x.val = 0 from fun e => hx (Fin.ext e)), tv_zero, mul_zero])
    (by simp), h 0, if_pos (show (0 : Fin 11264).val = 0 from rfl), tv_om₁]
  rcases pm with e | e <;> rw [e] <;> rfl
theorem coinOf₁ : coinOf 4 E 0 = coinC ∧ gateVal 4 E 0 = 0 := by
  have hb : ∀ j < 764, bitAt 4 E 0 j = coinBit j := fun j hj => by
    unfold bitAt
    rw [isOne₁ hE (by omega), bit₁, if_neg (by omega), show 61952 * 4 + 764 * 0 + j - 247808 = j by omega]
  refine ⟨Prod.ext (funext fun u => Fin.ext ?_) (funext fun j => hb _ (by omega)), ?_⟩
  · have h : numAt 4 E 0 (46 * u) 46 = ∑ l ∈ range 46, 2 ^ l * (coinBit (46 * u + l)).toNat :=
      sum_congr rfl fun l hl => by rw [hb _ (by have := mem_range.1 hl; omega)]
    exact congrArg (· % 2 ^ 46) h
  · unfold gateVal numAt
    refine sum_eq_zero fun l hl => ?_
    have := mem_range.1 hl
    rw [show 0 / 2 = 0 from rfl, hb _ (by omega)]
    simp [coinBit, show ¬ (676 + l < 552) by omega]
end
theorem flat_x₁ {k : ℕ} (hk : k < 2816) : flat x₁ k = 30 := by
  simp only [flat, nth_eq, x₁]; split_ifs <;> first | rfl | omega
theorem flat_μ₁ (k : ℕ) : flat μ₁ k = if k = 512 then 3 else 0 := by
  simp only [flat, nth_eq, μ₁, Pi.zero_apply]; split_ifs <;> first | rfl | omega

attribute [local irreducible] batchProgram Block.nonce in
theorem out₁ {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4) (hv : ∀ n, v true n = 0)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = sign₁ n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ read v (out.shared (.noise 0) 0) = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧
      (∀ g < 2816, read v (out.shared (.nonce 0) g) = ((30 : ℤ) : Moulin.Fp)) ∧ (∀ g, read v (out.shared (.cross 0) g) = 0) ∧ ∀ g, read v (out.shared .keyMask g) = 0 := by
  obtain ⟨ys, P, hP, hl⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if bit₁ n then 1 else -1 := fun n hn => progSign₁ (hy n hn).1 (hy n hn).2
  obtain ⟨-, htold, hcond, hval⟩ := hl fun n hn => by rw [hE n hn]; split <;> simp
  obtain ⟨hc, hg⟩ := coinOf₁ hE
  have hgood : goodOf ys 0 = 1 := by rw [(hcond.1 hP).2 0 (by norm_num), hg, if_pos (by norm_num)]
  have hsel : selOf ys 0 = some 0 := by simp [selOf, hgood]
  have ht : toldOf 4 ys 0 := ⟨by norm_num, by rw [hsel]; rfl⟩
  have hz : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).2 (.ofNat 4 0) = (coinC, 0) := by
    show (coinOf 4 (progSignAt y v) 0, (((selOf ys 0).elim 0 (gateVal 4 (progSignAt y v)) : ℕ) : Moulin.Fp)) = _
    rw [hc, hsel, Option.elim_some, hg, Nat.cast_zero]
  have hn : (zOf 4 ys (progSignAt y v) (.ofNat 8 (0 / 4))).1.nonce = fun _ => 30 := funext (nonce₁ hE)
  have hm : mOf 4 v = 0 := funext fun k => by simp [mOf, hv]
  have s (b k) : slot (0 : ℕ → Moulin.Fp) b k = 0 := by simp [slot, ntt]
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_, fun g hg => ?_, fun g => ?_, fun g => ?_⟩
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hz, gn_coinC, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hn, flat, modP, Moulin.Proof.slice, nth_eq]
    split_ifs <;> first | rfl | omega
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hm, s, mul_zero, sum_const_zero, below, ite_self]
  · rw [hval hP]; simp only [withSpare, batchFirst, hm, Pi.zero_apply]

theorem batch_at (key : KeyInfo) (hkey : key.committee = 0) : ∃ T δ N κ, BatchAt key T δ N κ x₁ μ₁ := by
  have hok := tb_ok key hkey
  have hF := planned _ (trio_ok 1) _ hok rfl
  have hlen : (tb key).plan.signs + (tb key).plan.masks + 24 ≤ ((tb key).plan.count (tb key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, hplain, hT₀⟩ := exists_plain shifts (trio_ok 1) rfl (tb key) hok rfl hF δ₁ fun n => if n < (tb key).plan.signs then sign₁ n else 0
  obtain ⟨T, hr, hsame, hkept⟩ := exists_flat shifts (trio_ok 1) rfl (tb key) hok hF δ₁ hplain v₁
  have hp (j) := hkept j (tb_seats key true j (mem_univ _))
  have hT : ∀ n < (tb key).plan.signs, Find.totals (tb key) (own' (tb key) T δ₁) false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tb key) (own' (tb key) T δ₁) true n = 0 := by
    simp only [Find.totals, hp, through, Finset.sum_apply, Prod.fst_sum]
    exact sum_eq_zero fun j _ => by simp [cut, v₁]
  have hb : ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ₁)) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact sign₁_ne n) fun c hc => by
      rw [hsame, hT₀ _ (by omega), if_neg (by omega)]
  have hnonce : ∀ j, (batchReplies 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (batchReplies 0).nonces j' = .inl i → i < 6 := by
    intro j
    refine ⟨rfl, fun j' i h => ?_⟩
    simp only [batchReplies, if_true, Sum.inl.injEq] at h
    have := j'.2; simp [trio] at this; omega
  have haud : #(batchReplies 2).audited = (tb key).attempts ∧ (batchReplies 2).audited ⊆ range (2 * (tb key).attempts) := by
    refine ⟨by simp [batchReplies, Task.attempts], ?_⟩
    simp only [batchReplies, show (2 : ℕ) ≠ 0 by omega, if_false, if_true]
    exact range_subset.2 (by simp [Task.attempts]; omega)
  obtain ⟨N, κ, hbe⟩ := BatchEarly.of planned hkey δ₁_mem hnonce haud hb
  have hA := agree_ownOf (tb key) T (dithOf (tb key) δ₁)
  let i₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨r₂, out, h2, hκ, hsq, -, hgives, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done i₀)
  rw [tb_run] at hsem hgives
  have hlive := live_lt (tb key) r₂ (by show 0 < 4; norm_num)
  obtain ⟨htold, h0, hj, hnx, hu, hm⟩ := out₁ (r := (tb key).row) hlive hk (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  obtain rfl : κ = fun _ => (tb key).plan.ended (tb key) out r₂ := funext fun j => (kappa_common hbe j i₀).trans hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  choose α hα hα0 using fun x k => held_curve_at (tb key) (own' (tb key) T δ₁) (trio_ok 1) hok rfl hA (tb_seats key) (out.shared x k)
  have hN : 3 ≤ N := by
    have : 2 < (L (tb key) T δ₁ batchReplies N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  have q (j k) : (((tb key).plan.ended (tb key) out r₂).out j (own' (tb key) T δ₁ j) (.nonce 0) k).2 = (flat μ₁ k : ℤ) := by
    have l : candidateOf (tb key) r₂ 0 < 2 * 4 := hlive 0
    simp only [Plan.ended, htold, true_and, hp, flat_μ₁]
    by_cases c : k < 2816
    · rw [if_pos c]
      refine (if_pos (show _ < 5632 * 4 + (tb key).macCount.2 + 16 by omega)).trans ?_
      simp only [v₁, show (2816 * candidateOf (tb key) r₂ 0 + k) % 2816 = k by omega]
      split_ifs <;> simp
    · rw [if_neg c, if_neg (by omega), Int.cast_zero]
  refine ⟨T, δ₁, N, _, hbe, hN, ⟨x, hx, fun g hg => ?_⟩, ⟨fun m x k => (α x k m, if x = .nonce 0 ∧ m = 0 then (flat μ₁ k : ℤ) else 0),
    fun j x hx => ?_, fun k => (hα0 _ k).trans (hu k), fun k => (hα0 _ k).trans (hm k), fun k hk => ?_, (hα0 _ 0).trans h0,
    fun j => (hα0 _ _).trans (hj j)⟩, flat_fields hr hp, fun i n => congrFun (flat_share hr hp i) n⟩
  · have h := hnx g hg
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    rw [flat_x₁ hg]
    exact (zero_add _).symm.trans ((congrArg (· + x g) (hk _).symm).trans h)
  · funext k
    have h := hα x k j (mem_univ _)
    rw [tb_f] at h
    refine Prod.ext (by rw [vals_curve_fst]; exact h) ?_
    rw [vals_curve_snd]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [Plan.ended]
    · rw [q]; simp [sum_range_succ]
    · simp [Plan.ended]
    · simp [Plan.ended]
  · exact Prod.ext ((hα0 _ k).trans ((hnx k hk).trans (by rw [flat_x₁ hk]))) (if_pos ⟨rfl, rfl⟩)

theorem batch_made : BatchMade := by
  refine ⟨batch_at, fun key u hu => ?_⟩
  have e1 : (((-(((q : ℕ) : Moulin.Fp) * ((196608 : ℕ) : Moulin.Fp)) * ((30 : ℤ) : Moulin.Fp) - ((0 : ℤ) : Moulin.Fp)).valMinAbs : ℤ) : Fq) = ((3 : ℤ) : Fq) := by decide +kernel
  have e2 : (((-(((q : ℕ) : Moulin.Fp) * ((49152 : ℕ) : Moulin.Fp)) * ((30 : ℤ) : Moulin.Fp) - ((0 : ℤ) : Moulin.Fp)).valMinAbs : ℤ) : Fq) = ((1 : ℤ) : Fq) := by decide +kernel
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · have := k.2
    simp only [modq, rounded, zero_add, residue, both, hu k (by omega), flat_x₁ (show k.val < 2816 by omega)]
    exact e1
  · have := k.2
    simp only [modq, rounded, zero_add, residue, both, hu (1280 + k) (by omega), flat_x₁ (show 1280 + k.val < 2816 by omega)]
    exact e2
end MoulinHelped.Witness.Keyed
