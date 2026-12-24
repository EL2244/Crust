import Refine.MoulinMajorityFull.Proof.Game.Run.Fast
open Moulin Moulin.Proof.Nonce
namespace MoulinMajority
open Finset Shared.Games Moulin.Proof MoulinMajority.Run

theorem half_eq' : (2 : Fp)⁻¹ = halfP' := inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem inv256_eq' : (256 : Fp)⁻¹ = inv256P' := inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem psi_eq' : psi = psiP' := by
  unfold psi; rw [← powF_eq' 64 _ _ (by norm_num)]; decide +kernel
theorem psiInv_eq' : psi⁻¹ = psiInvP' := by rw [psi_eq']; exact inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem sumTo_eq (f : ℕ → Fp) (n : ℕ) (acc : Fp) : sumTo f n acc = acc + ∑ i ∈ range n, f i := by
  induction n generalizing acc with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]; ring
theorem horner_eq (w : Fp) (x : ℕ → Fp) (o n : ℕ) (acc : Fp) :
    horner w x o n acc = acc * w ^ n + ∑ i ∈ range n, w ^ i * x (o + i) := by
  induction n generalizing acc with
  | zero => simp [horner]
  | succ n ih => rw [horner, ih, sum_range_succ]; ring
theorem bit_eq' (e : Fp) : bit e = bitF' e := by rw [bit, half_eq']; rfl
theorem slot_eq (x : ℕ → Fp) (b k : ℕ) : slot x b k = slotG x (256 * b + k % 256) := by
  have h1 : (256 * b + k % 256) % 256 = k % 256 := by omega
  have h2 : (256 * b + k % 256) / 256 = b := by omega
  rw [slotG, h1, h2, horner_eq, powF_eq' _ _ _ (by omega), zero_mul, zero_add, slot, ntt,
    ← Fin.sum_univ_eq_sum_range (fun i => (psiP' ^ (2 * (k % 256) + 1)) ^ i * x (256 * b + i)) 256]
  refine sum_congr rfl fun i _ => ?_
  rw [psi_eq', pow_mul]; rfl
theorem intt_eq (b : ℕ → Fp) (i : ℕ) : intt (fun k : Fin 256 => b k) (.ofNat 256 i) = inttG b i := by
  rw [inttG, horner_eq, powF_eq' _ _ _ (by omega), powF_eq' _ _ _ (by omega), zero_mul, zero_add, intt, inv256_eq', psiInv_eq',
    ← Fin.sum_univ_eq_sum_range (fun k => (psiInvP' ^ (2 * (i % 256))) ^ k * b (0 + k)) 256, smul_eq_mul, mul_assoc]
  refine congrArg (inv256P' * ·) ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, Fin.val_ofNat, zero_add]; ring
theorem unroot3' (y : Fp) : (cubeRoot y)⁻¹ = y ^ 12815110198613 := by
  rcases eq_or_ne y 0 with rfl | e
  · rw [cubeRoot, zero_pow (by decide), inv_zero, zero_pow (by decide)]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [cubeRoot, ← pow_add]; exact ZMod.pow_card_sub_one_eq_one e
theorem third_eq' : (omega - omega ^ 2)⁻¹ = (573881758233 : Fp) := inv_eq_of_mul_eq_one_right (by decide +kernel)
theorem tritsF_eq (n : ℕ) (a : ℕ → Fp) : tritsC n a = tritsF n a := by
  refine congrArg₂ bind rfl (funext fun sq => congrArg₂ bind rfl (funext fun y => congrArg₂ bind rfl (funext fun _ =>
    congrArg pure (congrArg (below n) (funext fun i => ?_)))))
  dsimp only
  rw [third_eq', unroot3', powF_eq' _ _ _ (by norm_num), pow_two]; rfl
theorem sum_blocks (f : ℕ → Fp) (m n : ℕ) : ∑ h ∈ range (m * n), f h = ∑ b ∈ range n, ∑ j ∈ range m, f (m * b + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
theorem mixer_eq (v : ℕ → Fp) (g : ℕ) :
    ∑ h : Fin 11264, (Hd (.ofNat _ g) h : Fp) • v h = outerG (innerG v) g := by
  let F (h : ℕ) : Fp := ((Pal (g % 11264 / 256) (h / 256) *
    (if pop (g % 11264 % 256 &&& h % 256) 8 % 2 = 0 then 1 else -1) : ℤ) : Fp) * v h
  have : ∑ h : Fin 11264, (Hd (.ofNat _ g) h : Fp) • v h = ∑ h : Fin 11264, F h := rfl
  rw [this, Fin.sum_univ_eq_sum_range F 11264, show 11264 = 256 * 44 from rfl, sum_blocks]
  simp only [outerG, innerG, sumTo_eq, zero_add, palT, sylT, look_tab, mul_sum]
  refine sum_congr rfl fun b hb => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hb hj
  have h1 : (256 * b + j) / 256 = b := by omega
  have h2 : (256 * b + j) % 256 = j := by omega
  have h3 : (44 * (g % 11264 / 256) + b) / 44 = g % 11264 / 256 := by omega
  have h4 : (44 * (g % 11264 / 256) + b) % 44 = b := by omega
  have h5 : (256 * b + g % 256) / 256 = b := by omega
  have h6 : (256 * ((256 * b + g % 256) % 256) + j) / 256 = g % 11264 % 256 := by omega
  have h7 : (256 * ((256 * b + g % 256) % 256) + j) % 256 = j := by omega
  simp only [F, palF, sylF, h1, h2, h3, h4, h5, h6, h7, decide_eq_true_eq]
  split_ifs <;> simp
theorem halves_eq (w : Fin 14 → ℤ) (e : ℕ → Fp) (g : ℕ) :
    (2 : Fp)⁻¹ • ∑ i, (w i : Fp) • e (11264 * i + g) = halfF (weightF w) e g := by
  rw [halfF, sumTo_eq, zero_add, half_eq', ← Fin.sum_univ_eq_sum_range (fun i => weightF w i * e (11264 * i + g)) 14]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  simp [weightF]
theorem block_eq (e cx : ℕ → Fp) : nonceBlock e cx = blockF e cx := by
  unfold nonceBlock blockF
  simp only [vT, mT, look_tab, halves_eq, bit_eq', sumTo_eq, zero_add, sum_Ico_eq_sum_range]
  refine congrArg₂ bind rfl (funext fun made => ?_)
  have hm : ∀ g, ∑ x : Fin 11264, (Hd (.ofNat _ g) x : Fp) • (halfF (weightF M) e x + made x) =
      outerG (innerG fun h => halfF (weightF M) e h + made h) g := mixer_eq fun h => halfF (weightF M) e h + made h
  simp only [hm]
theorem batchingF_eq (r : Row) (kept e : ℕ → Fp) (K : ℕ) (live : ℕ → ℕ) :
    batchProgram r kept e K live = batchingF r kept e K live := by
  rw [batching_eq]; unfold batchingC batchingF
  have hs (y : ℕ → ℕ → Fp) (i : ℕ) : below 2816 (after (2816 * (i % 4)) (y (i / 4))) =
      below 2816 fun g => y ((2816 * i + g) / 11264) ((2816 * i + g) % 11264) := by
    funext g; unfold below after; split_ifs with h
    · congr 1 <;> omega
    · rfl
  simp only [look_tab, block_eq, bit_eq', slot_eq, smul_eq_mul, mul_one, hs]
  rfl
theorem gram_eq (r : Row) (s : ℕ → Fp) : gram r s = gramF r s := by
  unfold gram gramF
  simp only [look_tab, slot_eq, smul_eq_mul, ← inv_eqP]
  refine congrArg₂ bind rfl (funext fun half => ?_)
  have hi : ∀ i, intt (fun k : Fin 256 => half (if k.val < 128 then k.val else 255 - k.val)) (.ofNat 256 i) =
      inttG (fun k => half (if k < 128 then k else 255 - k)) i := intt_eq fun k => half (if k < 128 then k else 255 - k)
  simp only [hi]
attribute [local irreducible] tritsF in
theorem makingF_eq (r : Row) (kept e : ℕ → Fp) : keygenProgram r kept e = makingF r kept e := by
  rw [making_eq]; unfold makingC makingF
  simp only [look_tab, tritsF_eq, bit_eq', gram_eq, smul_eq_mul, ← inv_eqP, horner_eq, zero_mul, zero_add]
  rfl
end MoulinMajority
