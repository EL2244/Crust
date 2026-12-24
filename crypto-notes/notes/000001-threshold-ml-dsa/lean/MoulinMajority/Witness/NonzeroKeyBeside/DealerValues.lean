import MoulinMajority.Witness.NonzeroKeyBeside.Key
import MoulinMajority.Witness.NonzeroKeyOnBytes.Values
/-! # The values of the batch at 3 of 3, with a corrupt party that deals and rounds -/
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside.Dealer
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common MoulinMajority.Witness.More
open Moulin.Proof.Box (Ora X)

def third : Setup := { trio 1 with corrupt := {⟨2, by decide⟩} }
theorem third_on : third.members 0 = univ := trio_on_zero
theorem third_ok : third.Ok := ⟨(trio_ok 1).1, fun ρ => ⟨((trio_ok 1).2 ρ).1,
  (card_le_card inter_subset_right).trans ((card_singleton _).trans_le (by simp [third, trio, Setup.f])), ((trio_ok 1).2 ρ).2.2⟩⟩
abbrev tq (key : KeyInfo) : Task third := .batch univ key 4
theorem mem_hon {t : Task third} (h : t.parties = univ) (j : Party third) : j ∈ hon t ↔ j.val < 2 := by
  rw [hon, h, mem_sdiff, and_iff_right (mem_univ _)]
  refine (not_congr mem_singleton).trans ?_
  revert j; show ∀ j : Fin 3, ¬ j = 2 ↔ j.val < 2; decide
theorem hon_card {t : Task third} (h : t.parties = univ) : #(hon t) = 2 := by
  rw [hon, h, card_univ_sdiff, Fintype.card_fin]; rfl
theorem tq_f (key : KeyInfo) : (tq key).f = 1 := tb_f key
theorem tq_rounders (key : KeyInfo) : (tq key).rounders = univ := tb_rounders key
theorem tq_ok (key : KeyInfo) (h : key.committee = 0) : (tq key).Ok := tb_ok key h
theorem weights_one (key : KeyInfo) (h : key.committee = 0) :
    ∑ j ∈ hon (tq key), (weight third.point (hon (tq key)) j 0).2 * (vanishing (tq key).committee j).2 = 1 := by
  have := congrArg (fun v : Vals => (v 0).2) (through_Z_smul third_ok (ρ := (tq key).committee) (s := hon (tq key))
    (by show _ ⊆ third.members key.committee; rw [h, third_on]; exact subset_univ _) (by rw [hon_card rfl]; exact (congrArg (· + 1) (tq_f key)).trans_le (by norm_num)) fun _ => 1)
  simpa [through, Finset.sum_apply, Prod.snd_sum] using this
def repliesQ (key : KeyInfo) : ℕ → Broadcast third := fun n =>
  if n = 0 then { nonces := fun j => if j ∈ hon (tq key) then .inl (numberedC (tq key) 2 j) else .inr 0 } else if n = 2 then { audited := range 4 } else {}

theorem z_at (key : KeyInfo) (h : key.committee = 0) (j : Party third) :
    vanishing (tq key).committee j = 1 - ((j.val % 3 + 1 : ℕ) : Twin) * ((3 : ℕ) : Twin)⁻¹ := by
  rw [vanishing, show (tq key).committee = 0 from h, third_on, univ_inter]; exact prod_singleton ..
/-- The weight of an honest party times the value at its point of the polynomial that is 0 at the corrupt point. -/
def wz (i : Party third) : ℤ := if i.val = 0 then 2 else -1
theorem weight_wz (key : KeyInfo) (h : key.committee = 0) {i : Party third} (hi : i ∈ hon (tq key)) :
    weightIn (tq key).rounders i * vanishing (tq key).committee i = (wz i : Twin) := by
  have p : (3 : Moulin.Fp) ≠ 0 := by decide +kernel
  have q : (3 : Fq) ≠ 0 := by decide +kernel
  rw [show weightIn (tq key).rounders i = _ from trio_weight key i, z_at key h]
  rw [mem_hon rfl] at hi
  obtain ⟨i, lt⟩ := i
  have : i < 2 := hi
  interval_cases i <;> refine Prod.ext ?_ ?_ <;> simp [weightZ, wz] <;> field_simp <;> norm_num
section
variable {key : KeyInfo} {T : Table third} (h : key.committee = 0) (hr : ∀ i j, T i j .rounding = 0)
  (hp : ∀ j ∈ hon (tq key), (tq key).plan.points (tq key) j (own' (tq key) T (fun _ => 0) j) true =
    vanishing (tq key).committee j • cut ((tq key).plan.count (tq key) true) v₂)
include h hr hp
omit h hp in
theorem bare_pad (j : Party third) : padOver j (tq key).rounders (own' (tq key) T (fun _ => 0) j).streams .rounding = 0 := by
  simp [padOver, own', ownOf, hr, nth_zero']
theorem bare_share {i : Party third} (hi : i ∈ hon (tq key)) {c k : ℕ} (hc : c < 8) (hk : k < 2816) :
    (tq key).plan.additiveShare (tq key) i (own' (tq key) T (fun _ => 0) i) (2816 * c + k) = wz i * mask₂ k := by
  rw [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl, hp i hi, bare_pad hr, smul_smul, weight_wz key h hi, ← show (cut ((tq key).plan.count (tq key) true) v₂ (2816 * c + k)).1 = _ from kept_fst key hc hk]
  simp
theorem bare_mask (c : ℕ) (hc : c < 8) (k : ℕ) (hk : k < 2816) :
    ∑ i ∈ hon (tq key), (tq key).plan.additiveShare (tq key) i (own' (tq key) T (fun _ => 0) i) (2816 * c + k) = mask₂ k := by
  rw [sum_congr rfl fun i hi => bare_share h hr hp hi hc hk, ← sum_mul,
    show hon (tq key) = {⟨0, by decide⟩, ⟨1, by decide⟩} by ext j; rw [mem_hon rfl]; simp [Fin.ext_iff]; omega, sum_pair (by simp)]
  simp only [wz]; norm_num
theorem bare_field (i : Party third) (hi' : i ∈ hon (tq key)) (n : ℕ) : ((tq key).plan.roundingMessage (tq key) i (own' (tq key) T (fun _ => 0) i) n).2 = 0 := by
  have hi : i ∈ (tq key).rounders := by rw [tq_rounders]; exact mem_univ _
  by_cases hn : n < 2816 * 8
  swap
  · rw [Plan.roundingMessage, if_pos hi]
    exact if_neg hn
  have d : (own' (tq key) T (fun _ => 0) i).dither = 0 := by simp [own', ownOf, dithOf]
  have e (w : ℤ) (hw : w = 2 ∨ w = -1) :
      (((-(((q : ℕ) : Moulin.Fp) * ((196608 : ℕ) : Moulin.Fp)) * ((w : Moulin.Fp) * 30) - ((0 : ℤ) : Moulin.Fp)).valMinAbs : ℤ) : Fq) = w * 3 := by
    rcases hw with rfl | rfl <;> decide +kernel
  have y : ((flat ((tq key).plan.roundedShare (tq key) i (own' (tq key) T (fun _ => 0) i) (n / 2816)) (n % 2816) : ℤ) : Fq) =
      wz i * if n % 2816 = 512 then 3 else 0 := by
    have s (k) (hk : k < 2816) := bare_share h hr hp hi' (show n / 2816 < 8 by omega) hk
    have lt : n % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    generalize n % 2816 = k at lt
    rw [Plan.roundedShare, d]
    simp only [flat, nth_eq, rounded, residue, both, MoulinMajority.after, Pi.zero_apply, zero_add]
    split_ifs with h1 h2 h3 h4 h5
    · rw [s _ lt, mask₂, if_pos h2]; exact e _ (by unfold wz; split_ifs <;> simp)
    · rw [s _ lt, mask₂, if_neg h2]; simp
    · omega
    · rw [show 1280 + (k - 1280) = k by omega, s _ lt, mask₂, if_neg (by omega)]; simp
    all_goals omega
  rw [Plan.roundingMessage, if_pos hi, bare_pad hr, add_zero, Plan.weightedMask, Plan.cx_plain rfl, hp i hi', smul_smul, weight_wz key h hi']
  refine (if_pos hn).trans ?_
  show ((flat ((tq key).plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - _ * (if n < 5632 * 4 + 16 then _ else _) = _
  rw [if_pos (by omega), y]
  simp only [v₂, show n < 22528 by omega, and_true]
  split_ifs <;> simp
omit h hp in
theorem idle_field {i : Party third} (hi : (tq key).plan.points (tq key) i (own' (tq key) T (fun _ => 0) i) true = 0) (n : ℕ) :
    ((tq key).plan.roundingMessage (tq key) i (own' (tq key) T (fun _ => 0) i) n).2 = 0 := by
  have w : (tq key).plan.weightedMask (tq key) i (own' (tq key) T (fun _ => 0) i) = 0 := by
    rw [Plan.weightedMask, Plan.cx_plain rfl, hi, smul_zero]
  have s : (tq key).plan.additiveShare (tq key) i (own' (tq key) T (fun _ => 0) i) = 0 := funext fun n => by
    rw [Plan.additiveShare, w, bare_pad hr]; rfl
  have d : (own' (tq key) T (fun _ => 0) i).dither = 0 := by simp [own', ownOf, dithOf]
  rw [Plan.roundingMessage, if_pos (by rw [tq_rounders]; exact mem_univ _), bare_pad hr, add_zero, w]
  simp only [cut, ofQ, Plan.roundedShare, s, d, Pi.zero_apply, Prod.snd_zero, sub_zero]
  rw [show MoulinMajority.after (2816 * (n / 2816)) (0 : ℕ → Moulin.Fp) = 0 from rfl]
  simp [flat, nth_eq, rounded, residue, both]
end

/-- A true batch on key beside the corrupt party, whose attempt 0 has the nonce x₁ mod P and the part μ₁ mod q. -/
structure BatchBeside (key : KeyInfo) (T : Table third) (n : ℕ) (κ : PrepResult third) : Prop where
  apart : ∀ j c, c ∈ third.corrupt → T j c = 0 ∧ T c j = 0
  long : 2 ≤ n
  calm : CalmC (tq key) T (fun _ => 0) (repliesQ key) (n + 1)
  done : ∀ j, after (tq key) j (L (tq key) T (fun _ => 0) (repliesQ key) (n + 1)) = .done κ
  told : ∃ u, κ.revealed 0 = some u ∧ ∀ k < 2816, u k = (flat x₁ k : ℤ) - mask₂ k
  lined : ∃ K : ℕ → OutputShares, (∀ j x, κ.out j (own' (tq key) T (fun _ => 0) j) x = curve 1 (K · x) (third.point j)) ∧
    (∀ k, (K 0 (.cross 0) k).1 = 0) ∧ (∀ k, (K 0 .keyMask k).1 = 0) ∧
    (∀ k < 2816, K 0 (.nonce 0) k = (((flat x₁ k : ℤ) : Moulin.Fp), ((flat μ₁ k : ℤ) : Fq))) ∧
    (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j
  differ : (κ.out ⟨0, by decide⟩ (own' (tq key) T (fun _ => 0) ⟨0, by decide⟩) (.nonce 0) 512).2 ≠
    (κ.out ⟨1, by decide⟩ (own' (tq key) T (fun _ => 0) ⟨1, by decide⟩) (.nonce 0) 512).2
  fields : ∀ i n, ((tq key).plan.roundingMessage (tq key) i (own' (tq key) T (fun _ => 0) i) n).2 = 0
  share : ∀ c < 8, ∀ k < 2816, ∑ i ∈ hon (tq key), (tq key).plan.additiveShare (tq key) i (own' (tq key) T (fun _ => 0) i) (2816 * c + k) = mask₂ k

attribute [local irreducible] batchProgram in
theorem tq_run (key : KeyInfo) (e : ℕ → Affine) (l : ℕ → ℕ) : (tq key).plan.program e l = batchProgram (tq key).row (cell true) e 4 l := rfl
theorem batch_beside (key : KeyInfo) (hkey : key.committee = 0) : ∃ T n κ, BatchBeside key T n κ := by
  have hok := tq_ok key hkey
  have hF := planned _ third_ok _ hok rfl
  have hlen : (tq key).plan.signs + (tq key).plan.masks + 24 ≤ ((tq key).plan.count (tq key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, a₀, hplain, hT₀⟩ := exists_plainC shifts third_ok (tq key) hok rfl hF (fun _ => 0) fun n => if n < (tq key).plan.signs then sign₁ n else 0
  obtain ⟨T, hC, hr, hsame, hbad, hp⟩ := exists_flatC shifts third_ok (tq key) hok rfl hF (fun _ => 0) T₀ a₀ hplain v₂
  have hT : ∀ n < (tq key).plan.signs, Find.totals (tq key) (own' (tq key) T (fun _ => 0)) false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tq key) (own' (tq key) T (fun _ => 0)) true n = (cut ((tq key).plan.count (tq key) true) v₂ n).1 := by
    simp only [Find.totals]
    rw [through_congr' third.point fun j hj => hp j (mem_sdiff.2 ⟨mem_univ _, by
      simp only [Task.core, List.mem_toFinset] at hj; simpa using (List.mem_filter.1 (List.mem_of_mem_take hj)).2⟩),
      through_Z_smul third_ok (by show _ ⊆ third.members key.committee; rw [hkey, third_on]; exact subset_univ _) (Find.core_card third_ok hok rfl true).ge]
  have hb : ¬ Find.Bad (tq key) (Find.totals (tq key) (own' (tq key) T (fun _ => 0))) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact sign₁_ne n) fun c hc => by
      rw [hsame, hT₀ _ (by omega), if_neg (by omega)]
  have haud : #(repliesQ key 2).audited = (tq key).attempts ∧ (repliesQ key 2).audited ⊆ range (2 * (tq key).attempts) :=
    ⟨card_range 4, range_subset_range.2 (by show 4 ≤ 2 * 4; norm_num)⟩
  obtain ⟨N, κ, -, hd, hmin⟩ := batch_first planned third_ok (tq key) hok (by show 0 < 4; norm_num) T (fun _ => 0) (repliesQ key) haud hb
  have hA := agree_ownOf (tq key) T (dithOf (tq key) (fun _ => 0))
  obtain ⟨r₂, out, h2, hκ, hsq, hbl, hgives, hsem⟩ := pass_sem planned third_ok hok rfl hA
    (replies_true (tq key) _ (repliesQ key) (N := N) fun _ => haud) (hd ⟨0, by decide⟩ (mem_univ _))
  rw [tq_run] at hsem hgives
  have hlive := live_lt (tq key) r₂ (by show 0 < 4; norm_num)
  obtain ⟨htold, h0, hj, hnx, hu, hm⟩ := out₂ (r := (tq key).row) hlive (fun k => (hk _).trans (by simp [cut, v₂])) (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have hN : 3 ≤ N := by
    have : 2 < (L (tq key) T (fun _ => 0) (repliesQ key) N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  subst hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  choose C hC' hC0 using ended_on_curve third_ok hok rfl hA r₂ hbl
  rw [tq_f] at hC'
  have q (j) (hj : j ∈ hon (tq key)) (k) (c : k < 2816) : (((tq key).plan.ended (tq key) out r₂).out j (own' (tq key) T (fun _ => 0) j) (.nonce 0) k).2 =
      (vanishing (tq key).committee j).2 * (flat μ₁ k : ℤ) := by
    have l : candidateOf (tq key) r₂ 0 < 2 * 4 := hlive 0
    simp only [Plan.ended, htold, true_and, hp j hj, flat_μ₁, if_pos c]
    refine congrArg (_ * ·) ((if_pos (show _ < 5632 * 4 + 16 by omega)).trans ?_)
    simp only [v₂, show (2816 * candidateOf (tq key) r₂ 0 + k) % 2816 = k by omega, show 2816 * candidateOf (tq key) r₂ 0 + k < 22528 by omega, and_true]
    split_ifs <;> simp
  refine ⟨T, n, _, hC, by omega, calm_of_firstC _ T (fun _ => 0) _ hC rfl (fun _ => _) (fun j _ => hd j (mem_univ _)) fun m h j _ => hmin m h j (mem_univ _),
    fun j => hd j (mem_univ _), ⟨x, hx, fun g hg => ?_⟩, ⟨fun m x => C x m, fun j x => hC' x j (mem_univ _), fun k => (hC0 _ k).trans (hu k),
    fun k => (hC0 _ k).trans (hm k), fun k hk => Prod.ext ((hC0 _ k).trans ((hnx k hk).trans (by rw [flat_x₁ hk]))) ?_, (hC0 _ 0).trans h0,
    fun j => (hC0 _ _).trans (hj j)⟩, fun e => ?_, fun i => (Classical.em (i ∈ third.corrupt)).elim (fun c => idle_field hr (hbad i c))
      fun c => bare_field hkey hr hp i (mem_sdiff.2 ⟨mem_univ _, c⟩), bare_mask hkey hr hp⟩
  · have h := hnx g hg
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    have l : candidateOf (tq key) r₂ 0 < 2 * 4 := hlive 0
    have e : Find.totals (tq key) (own' (tq key) T (fun _ => 0)) true (2816 * candidateOf (tq key) r₂ 0 + g) = mask₂ g :=
      (hk _).trans (kept_fst key (by omega) hg)
    rw [flat_x₁ hg]
    exact eq_sub_of_add_eq' ((congrArg (· + x g) e.symm).trans h)
  · have e := through_curve (x := third.point) (s := hon (tq key)) (fun a _ b _ h => trio_point_inj (mem_univ a) (mem_univ b) h) (fun a _ => (third_ok.1 a).2)
      (f := 1) (by rw [hon_card rfl]) (C (.nonce 0)) 0
    rw [Find.curve_zero] at e
    show (C (.nonce 0) 0 k).2 = _
    rw [← e, ← one_mul ((flat μ₁ k : ℤ) : Fq), ← weights_one key hkey, sum_mul]
    simp only [through, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [mul_assoc, ← q j hj k hk]
    exact congrArg (fun v : Vals => _ * (v k).2) (hC' (.nonce 0) j (mem_univ _)).symm
  · have h := e
    simp only [q ⟨0, by decide⟩ ((mem_hon rfl _).2 (by decide)) 512 (by norm_num), q ⟨1, by decide⟩ ((mem_hon rfl _).2 (by decide)) 512 (by norm_num),
      z_at key hkey, flat_μ₁, if_true] at h
    simp only [Prod.snd_sub, Prod.snd_mul, Prod.snd_inv, Prod.snd_natCast, Prod.snd_one] at h
    have four : ((3 : ℕ) : Fq)⁻¹ * 3 = 0 := by
      rw [show ((0 % 3 + 1 : ℕ) : Fq) = 1 by norm_num, show ((1 % 3 + 1 : ℕ) : Fq) = 2 by norm_num, Int.cast_ofNat] at h; linear_combination h
    exact absurd four (mul_ne_zero (inv_ne_zero (by decide +kernel)) (by decide +kernel))
end MoulinMajority.Witness.Keyed.Beside.Dealer
