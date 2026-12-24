import MoulinMajority.Witness.NonzeroKey.Batch
import MoulinMajority.Witness.NonzeroKeyBeside.Key
/-! # The values of the batch at 3 of 4, with the last party corrupt -/
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common MoulinMajority.Witness.More
open Moulin.Proof.Box (Ora X)

def fourth : Setup := ⟨4, 64, 1, 1, 1, 32, {⟨3, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
theorem fourth_on : fourth.members 0 = univ := by ext j; simp [Setup.members, fourth]
theorem fourth_ok : fourth.Ok := by
  refine ⟨fun j => ⟨by simp [fourth], by simp only [fourth]; omega⟩, fun ρ => ⟨fun a _ b _ hab => Nat.succ_lt_succ hab, ?_, ?_⟩⟩
  · exact (card_le_card inter_subset_right).trans (by simp [fourth, Setup.f])
  · by_cases h : ρ = 0
    · subst h; right; rw [fourth_on]; exact ⟨le_rfl, by show 3 ≤ #(univ : Finset (Fin 4)); simp, rfl⟩
    · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
abbrev tq (key : KeyInfo) : Task fourth := .batch univ key 4
theorem mem_hon {t : Task fourth} (h : t.parties = univ) (j : Party fourth) : j ∈ hon t ↔ j.val < 3 := by
  rw [hon, h, mem_sdiff, and_iff_right (mem_univ _)]
  refine (not_congr mem_singleton).trans ?_
  revert j; show ∀ j : Fin 4, ¬ j = 3 ↔ j.val < 3; decide
theorem hon_card {t : Task fourth} (h : t.parties = univ) : #(hon t) = 3 := by
  rw [hon, h, card_univ_sdiff, Fintype.card_fin]; rfl
theorem tq_f (key : KeyInfo) : (tq key).f = 1 := by simp [Task.f, Setup.f, fourth]
theorem tq_rounders (key : KeyInfo) : (tq key).rounders = hon (tq key) := by
  ext j
  rw [mem_hon rfl, Task.rounders, List.mem_toFinset, show (tq key).parties = univ from rfl, Fin.sort_univ, tq_f]
  revert j; show ∀ j : Fin 4, j ∈ (List.finRange 4).take 3 ↔ j.val < 3; decide
theorem tq_ok (key : KeyInfo) (h : key.committee = 0) : (tq key).Ok :=
  ⟨by show univ ⊆ fourth.members key.committee; rw [h, fourth_on], ⟨⟨0, by decide⟩, mem_univ _⟩,
    by show 3 ≤ #(univ : Finset (Fin 4)); simp, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
theorem weights_one (key : KeyInfo) (h : key.committee = 0) :
    ∑ j ∈ hon (tq key), (weight fourth.point (hon (tq key)) j 0).2 * (vanishing (tq key).committee j).2 = 1 := by
  have := congrArg (fun v : Vals => (v 0).2) (through_Z_smul fourth_ok (ρ := (tq key).committee) (s := hon (tq key))
    (by show _ ⊆ fourth.members key.committee; rw [h, fourth_on]; exact subset_univ _) (by rw [hon_card rfl]; exact (congrArg (· + 1) (tq_f key)).trans_le (by norm_num)) fun _ => 1)
  simpa [through, Finset.sum_apply, Prod.snd_sum] using this
def repliesQ (key : KeyInfo) : ℕ → Broadcast fourth := fun n =>
  if n = 0 then { nonces := fun j => if j ∈ hon (tq key) then .inl (numberedC (tq key) 3 j) else .inr 0 } else if n = 2 then { audited := range 4 } else {}

section
variable {key : KeyInfo} {T : Table fourth} (hr : ∀ i j, T i j .rounding = 0)
  (hp : ∀ j ∈ hon (tq key), (tq key).plan.points (tq key) j (own' (tq key) T δ₁ j) true =
    vanishing (tq key).committee j • cut ((tq key).plan.count (tq key) true) v₁)
include hr hp
omit hp in
theorem no_pad (j : Party fourth) : padOver j (tq key).rounders (own' (tq key) T δ₁ j).streams .rounding = 0 := by
  simp [padOver, own', ownOf, hr, nth_zero']
theorem no_share {i : Party fourth} (hi : i ∈ hon (tq key)) : (tq key).plan.additiveShare (tq key) i (own' (tq key) T δ₁ i) = 0 := funext fun n => by
  rw [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl, hp i hi, no_pad hr]
  simp [cut, v₁]
theorem no_fields (h : key.committee = 0) (n : ℕ) :
    ∑ i ∈ (tq key).rounders, ((tq key).plan.roundingMessage (tq key) i (own' (tq key) T δ₁ i) n).2 = 0 := by
  by_cases hn : n < 2816 * 8
  swap
  · refine sum_eq_zero fun i hi => ?_
    rw [Plan.roundingMessage, if_pos hi]
    exact if_neg hn
  have e (i) (hi : i ∈ (tq key).rounders) : ((tq key).plan.roundingMessage (tq key) i (own' (tq key) T δ₁ i) n).2 = (if n % 2816 = 512 then 1 else 0) -
      (weight fourth.point (hon (tq key)) i 0).2 * (vanishing (tq key).committee i).2 * if n % 2816 = 512 then 3 else 0 := by
    have hi' : i ∈ hon (tq key) := tq_rounders key ▸ hi
    have d : (own' (tq key) T δ₁ i).dither (n / 2816) = dith (tq key).roundingRow := by
      show dithOf (tq key) δ₁ i _ = _
      rw [dithOf, if_pos ⟨hi, by show 4 ≠ 0; norm_num⟩, δ₁, nth_eq, dif_pos (by omega)]
    rw [Plan.roundingMessage, if_pos hi, no_pad hr, add_zero, Plan.weightedMask, Plan.cx_plain rfl, hp i hi', weightIn, if_pos hi, tq_rounders]
    refine (if_pos hn).trans ?_
    show ((flat ((tq key).plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - _ * (_ * if n < 5632 * 4 + 16 then _ else _) = _
    rw [if_pos (by omega), Plan.roundedShare, no_share hr hp hi', d, ← rounded_dith key, mul_assoc]
    rfl
  rw [sum_congr rfl e, sum_sub_distrib, ← sum_mul, tq_rounders, weights_one key h, one_mul, sum_const, hon_card rfl]
  split_ifs
  · show (3 : ℕ) • (1 : Fq) - 3 = 0; simp
  · simp
end

/-- A true batch on key beside the corrupt party, whose attempt 0 has the nonce x₁ mod P and the part μ₁ mod q. -/
structure BatchBeside (key : KeyInfo) (T : Table fourth) (n : ℕ) (κ : PrepResult fourth) : Prop where
  apart : ∀ j c, c ∈ fourth.corrupt → T j c = 0 ∧ T c j = 0
  long : 2 ≤ n
  calm : CalmC (tq key) T δ₁ (repliesQ key) (n + 1)
  done : ∀ j, after (tq key) j (L (tq key) T δ₁ (repliesQ key) (n + 1)) = .done κ
  told : ∃ u, κ.revealed 0 = some u ∧ ∀ k < 2816, u k = (flat x₁ k : ℤ)
  lined : ∃ K : ℕ → OutputShares, (∀ j x, κ.out j (own' (tq key) T δ₁ j) x = curve 1 (K · x) (fourth.point j)) ∧
    (∀ k, (K 0 (.cross 0) k).1 = 0) ∧ (∀ k, (K 0 .keyMask k).1 = 0) ∧
    (∀ k < 2816, K 0 (.nonce 0) k = (((flat x₁ k : ℤ) : Moulin.Fp), ((flat μ₁ k : ℤ) : Fq))) ∧
    (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j
  differ : (κ.out ⟨0, by decide⟩ (own' (tq key) T δ₁ ⟨0, by decide⟩) (.nonce 0) 512).2 ≠ (κ.out ⟨1, by decide⟩ (own' (tq key) T δ₁ ⟨1, by decide⟩) (.nonce 0) 512).2
  fields : ∀ n, ∑ i ∈ (tq key).rounders, ((tq key).plan.roundingMessage (tq key) i (own' (tq key) T δ₁ i) n).2 = 0
  share : ∀ i ∈ hon (tq key), (tq key).plan.additiveShare (tq key) i (own' (tq key) T δ₁ i) = 0

attribute [local irreducible] batchProgram in
theorem tq_run (key : KeyInfo) (e : ℕ → Affine) (l : ℕ → ℕ) : (tq key).plan.program e l = batchProgram (tq key).row (cell true) e 4 l := rfl
theorem batch_beside (key : KeyInfo) (hkey : key.committee = 0) : ∃ T n κ, BatchBeside key T n κ := by
  have hok := tq_ok key hkey
  have hF := planned _ fourth_ok _ hok rfl
  have hlen : (tq key).plan.signs + (tq key).plan.masks + 24 ≤ ((tq key).plan.count (tq key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, a₀, hplain, hT₀⟩ := exists_plainC shifts fourth_ok (tq key) hok rfl hF δ₁ fun n => if n < (tq key).plan.signs then sign₁ n else 0
  obtain ⟨T, hC, hr, hsame, -, hp⟩ := exists_flatC shifts fourth_ok (tq key) hok rfl hF δ₁ T₀ a₀ hplain v₁
  have hT : ∀ n < (tq key).plan.signs, Find.totals (tq key) (own' (tq key) T δ₁) false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tq key) (own' (tq key) T δ₁) true n = 0 := by
    simp only [Find.totals, through, Finset.sum_apply, Prod.fst_sum]
    refine sum_eq_zero fun j hj => ?_
    simp only [Task.core, List.mem_toFinset] at hj
    rw [hp j (mem_sdiff.2 ⟨mem_univ _, by simpa using (List.mem_filter.1 (List.mem_of_mem_take hj)).2⟩)]
    simp [cut, v₁]
  have hb : ¬ Find.Bad (tq key) (Find.totals (tq key) (own' (tq key) T δ₁)) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact sign₁_ne n) fun c hc => by
      rw [hsame, hT₀ _ (by omega), if_neg (by omega)]
  have haud : #(repliesQ key 2).audited = (tq key).attempts ∧ (repliesQ key 2).audited ⊆ range (2 * (tq key).attempts) :=
    ⟨card_range 4, range_subset_range.2 (by show 4 ≤ 2 * 4; norm_num)⟩
  obtain ⟨N, κ, -, hd, hmin⟩ := batch_first planned fourth_ok (tq key) hok (by show 0 < 4; norm_num) T δ₁ (repliesQ key) haud hb
  have hA := agree_ownOf (tq key) T (dithOf (tq key) δ₁)
  obtain ⟨r₂, out, h2, hκ, hsq, hbl, hgives, hsem⟩ := pass_sem planned fourth_ok hok rfl hA
    (replies_true (tq key) _ (repliesQ key) (N := N) fun _ => haud) (hd ⟨0, by decide⟩ (mem_univ _))
  rw [tq_run] at hsem hgives
  have hlive := live_lt (tq key) r₂ (by show 0 < 4; norm_num)
  obtain ⟨htold, h0, hj, hnx, hu, hm⟩ := out₁ (r := (tq key).row) hlive hk (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have hN : 3 ≤ N := by
    have : 2 < (L (tq key) T δ₁ (repliesQ key) N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  subst hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  choose C hC' hC0 using ended_on_curve fourth_ok hok rfl hA r₂ hbl
  rw [tq_f] at hC'
  have q (j) (hj : j ∈ hon (tq key)) (k) (c : k < 2816) : (((tq key).plan.ended (tq key) out r₂).out j (own' (tq key) T δ₁ j) (.nonce 0) k).2 =
      (vanishing (tq key).committee j).2 * (flat μ₁ k : ℤ) := by
    have l : candidateOf (tq key) r₂ 0 < 2 * 4 := hlive 0
    simp only [Plan.ended, htold, true_and, hp j hj, flat_μ₁, if_pos c]
    refine congrArg (_ * ·) ((if_pos (show _ < 5632 * 4 + 16 by omega)).trans ?_)
    simp only [v₁, show (2816 * candidateOf (tq key) r₂ 0 + k) % 2816 = k by omega]
    split_ifs <;> simp
  refine ⟨T, n, _, hC, by omega, calm_of_firstC _ T δ₁ _ hC rfl (fun _ => _) (fun j _ => hd j (mem_univ _)) fun m h j _ => hmin m h j (mem_univ _),
    fun j => hd j (mem_univ _), ⟨x, hx, fun g hg => ?_⟩, ⟨fun m x => C x m, fun j x => hC' x j (mem_univ _), fun k => (hC0 _ k).trans (hu k),
    fun k => (hC0 _ k).trans (hm k), fun k hk => Prod.ext ((hC0 _ k).trans ((hnx k hk).trans (by rw [flat_x₁ hk]))) ?_, (hC0 _ 0).trans h0,
    fun j => (hC0 _ _).trans (hj j)⟩, fun e => ?_, no_fields hr hp hkey, fun i => no_share hr hp⟩
  · have h := hnx g hg
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    rw [flat_x₁ hg]
    exact (zero_add _).symm.trans ((congrArg (· + x g) (hk _).symm).trans h)
  · have e := through_curve (x := fourth.point) (s := hon (tq key)) (fun a _ b _ h => Fin.ext (Nat.succ.inj h)) (fun a _ => (fourth_ok.1 a).2)
      (f := 1) (by rw [hon_card rfl]; decide) (C (.nonce 0)) 0
    rw [Find.curve_zero] at e
    show (C (.nonce 0) 0 k).2 = _
    rw [← e, ← one_mul ((flat μ₁ k : ℤ) : Fq), ← weights_one key hkey, sum_mul]
    simp only [through, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_assoc, ← q j hj k hk]
    exact congrArg (fun v : Vals => _ * (v k).2) (hC' (.nonce 0) j (mem_univ _)).symm
  · have h := e
    simp only [q ⟨0, by decide⟩ ((mem_hon rfl _).2 (by decide)) 512 (by norm_num), q ⟨1, by decide⟩ ((mem_hon rfl _).2 (by decide)) 512 (by norm_num),
      vanishing, show (tq key).committee = 0 from hkey, fourth_on, univ_inter, flat_μ₁, if_true] at h
    simp only [fourth, prod_singleton, Prod.snd_sub, Prod.snd_mul, Prod.snd_inv, Prod.snd_natCast, Prod.snd_one] at h
    have four : ((3 + 1 : ℕ) : Fq)⁻¹ * 3 = 0 := by push_cast at h ⊢; linear_combination h
    exact absurd four (mul_ne_zero (inv_ne_zero (by decide +kernel)) (by decide +kernel))
end MoulinMajority.Witness.Keyed.Beside
