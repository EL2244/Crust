import MoulinHelped.Proof.Correct.Nonce
import MoulinHelped.Witness.NonzeroKeyOnBytes.ValuesBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)

def vB : Vals := fun n => if n < 22528 then (if n % 2816 = 512 then (30, 3) else 0) else (if n < 27336 then 0 else 1, 1)
theorem exists_flat' {G : Setup} (hS : Shifts) (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t) (δ : Row → ℕ → Pair)
    {T : Table G} (hT : More.Plain T) (v : Vals) : ∃ T' : Table G, (∀ i j, T' i j .rounding = 0 ∧ T' i j .online = 0) ∧
      (∀ n, Find.totals t (own' t T' δ) false n = Find.totals t (own' t T δ) false n) ∧
      ∀ j ∈ t.dealtTo true, t.plan.points t j (own' t T' δ j) true = cut (t.plan.count t true) v := by
  obtain ⟨shift, hu, hmove⟩ := hS G t true hG ht
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T δ j).received, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T v
  have hC' : ∀ j, j ∉ G.corrupt := fun j => by rw [hC]; exact notMem_empty j
  have same : ∀ i j u, u ≠ .point true → u ≠ .deal true → (T + shift v) i j u = T i j u := fun i j u h1 h2 => by
    show T i j u + shift v i j u = _
    rw [hu v i j u h1 h2, add_zero]
  have keys (U : Table G) (j) : (own' t U δ j).streams = (S.holds U j).streams := by
    funext i; simp [SessionView.holds, own', ownOf, S, hC' i]
  have hand (j) : (own' t (T + shift v) δ j).received true = (own' t T δ j).received true := by
    funext i
    show t.plan.entry t i (own' t (T + shift v) δ i) true j = t.plan.entry t i (own' t T δ i) true j
    rw [entry_congr t t.plan i (keys _ i), (hpts i (hC' i)).1, entry_congr t t.plan i (keys T i)]
  refine ⟨T + shift v, fun i j => ⟨(same i j .rounding nofun nofun).trans (hT i j .rounding nofun nofun),
    (same i j .online nofun nofun).trans (hT i j .online nofun nofun)⟩, fun n => ?_, fun j hj => ?_⟩
  · have hf (j i : Party G) (u : Use) (hu' : u = .point false ∨ u = .deal false) :
        ((own' t (T + shift v) δ j).streams i).1 u = ((own' t T δ j).streams i).1 u ∧
        ((own' t (T + shift v) δ j).streams i).2 u = ((own' t T δ j).streams i).2 u := by
      rcases hu' with rfl | rfl <;> exact ⟨same _ _ _ (by simp) (by simp), same _ _ _ (by simp) (by simp)⟩
    simp only [Find.totals]
    rw [through_congr' G.point (s := t.core false) (g := fun j => t.plan.points t j (own' t T δ j) false) fun j _ =>
      points_congr' t t.plan j false (hf j) (funext fun i => congrFun
        (entry_congr' t t.plan i (o := own' t (T + shift v) δ i) (o' := own' t T δ i) false fun l u h => (hf i l u h).1) j)]
  · rw [points_congr' t t.plan j (o' := S.holds (T + shift v) j) true (fun i u _ => by rw [keys]; exact ⟨rfl, rfl⟩) (hand j),
      (hpts j (hC' j)).2 hj, points_congr' t t.plan j (o := S.holds T j) (o' := own' t T δ j) true
        (fun i u _ => by rw [keys]; exact ⟨rfl, rfl⟩) rfl, hT.kept, zero_add]
    simp [vanishing, hC, S]

structure BatchBare (key : KeyInfo) (T : Table (trio 1)) (N : ℕ) (κ : PrepResult (trio 1)) : Prop where
  early : BatchEarly key T (fun _ => 0) batchReplies N fun _ => κ
  long : 3 ≤ N
  told : ∃ u, κ.revealed 0 = some u ∧ ∀ k < 2816, u k = (flat x₁ k : ℤ) - mask₂ k
  same : ∃ V : OutputShares, (∀ j, κ.out j (own' (tb key) T (fun _ => 0) j) = V) ∧ V .pad = 0 ∧ (∀ k, (V (.cross 0) k).1 = 0) ∧ (∀ k, (V .keyMask k).1 = 0) ∧
    (∀ k < 2816, V (.nonce 0) k = (((flat x₁ k : ℤ) : Moulin.Fp), ((flat μ₁ k : ℤ) : Fq))) ∧
    (V (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (V (.noise 0) (1 + j)).1 = hotOf 0 j
  field : ∀ i n, ((tb key).plan.roundingMessage (tb key) i (own' (tb key) T (fun _ => 0) i) n).2 = 0
  share : ∀ c < 8, ∀ k < 2816, ∑ i ∈ (tb key).rounders, (tb key).plan.additiveShare (tb key) i (own' (tb key) T (fun _ => 0) i) (2816 * c + k) = mask₂ k
  late : ∀ i j, T i j .online = 0

theorem kept_fst (key : KeyInfo) {c k : ℕ} (hc : c < 8) (hk : k < 2816) :
    (cut ((tb key).plan.count (tb key) true) vB (2816 * c + k)).1 = mask₂ k := by
  have e : ((tb key).plan.count (tb key) true).1 = 6130 * 4 + 2816 + (tb key).macCount.1 + 8 := rfl
  rw [cut_fst, if_pos (by omega)]
  simp only [vB, mask₂, show (2816 * c + k) % 2816 = k by omega, show 2816 * c + k < 22528 by omega, if_true]
  split_ifs <;> rfl
section
variable {key : KeyInfo} {T : Table (trio 1)} (hr : ∀ i j, T i j .rounding = 0)
  (hp : ∀ j, (tb key).plan.points (tb key) j (own' (tb key) T (fun _ => 0) j) true = cut ((tb key).plan.count (tb key) true) vB)
include hr hp
omit hp in
theorem bare_pad (j : Party (trio 1)) : padOver j (tb key).rounders (own' (tb key) T (fun _ => 0) j).streams .rounding = 0 := by
  simp [padOver, own', ownOf, hr, nth_zero']
theorem bare_share (i : Party (trio 1)) {c k : ℕ} (hc : c < 8) (hk : k < 2816) :
    (tb key).plan.additiveShare (tb key) i (own' (tb key) T (fun _ => 0) i) (2816 * c + k) = weightZ i * mask₂ k := by
  rw [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl, hp, bare_pad hr, trio_weight, ← kept_fst key hc hk]
  simp
theorem bare_mask (c : ℕ) (hc : c < 8) (k : ℕ) (hk : k < 2816) :
    ∑ i ∈ (tb key).rounders, (tb key).plan.additiveShare (tb key) i (own' (tb key) T (fun _ => 0) i) (2816 * c + k) = mask₂ k := by
  rw [sum_congr rfl fun i _ => bare_share hr hp i hc hk, ← sum_mul, tb_rounders]
  refine (congrArg (· * _) ((Fin.sum_univ_three (M := Moulin.Fp) _).trans ?_)).trans (one_mul _)
  simp [weightZ]
theorem bare_field (i : Party (trio 1)) (n : ℕ) : ((tb key).plan.roundingMessage (tb key) i (own' (tb key) T (fun _ => 0) i) n).2 = 0 := by
  have hi : i ∈ (tb key).rounders := by rw [tb_rounders]; exact mem_univ _
  by_cases hn : n < 2816 * 8
  swap
  · rw [Plan.roundingMessage, if_pos hi]
    exact if_neg hn
  have d : (own' (tb key) T (fun _ => 0) i).dither = 0 := by simp [own', ownOf, dithOf]
  have e (w : ℤ) (hw : w = 3 ∨ w = -3 ∨ w = 1) :
      (((-(((q : ℕ) : Moulin.Fp) * ((196608 : ℕ) : Moulin.Fp)) * ((w : Moulin.Fp) * 30) - ((0 : ℤ) : Moulin.Fp)).valMinAbs : ℤ) : Fq) = w * 3 := by
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have y : ((flat ((tb key).plan.roundedShare (tb key) i (own' (tb key) T (fun _ => 0) i) (n / 2816)) (n % 2816) : ℤ) : Fq) =
      weightZ i * if n % 2816 = 512 then 3 else 0 := by
    have s (k) (hk : k < 2816) := bare_share hr hp i (show n / 2816 < 8 by omega) hk
    have lt : n % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    generalize n % 2816 = k at lt
    rw [Plan.roundedShare, d]
    simp only [flat, nth_eq, rounded, residue, both, MoulinHelped.after, Pi.zero_apply, zero_add]
    split_ifs with h1 h2 h3 h4 h5
    · rw [s _ lt, mask₂, if_pos h2]; exact e _ (by unfold weightZ; split_ifs <;> simp)
    · rw [s _ lt, mask₂, if_neg h2]; simp
    · omega
    · rw [show 1280 + (k - 1280) = k by omega, s _ lt, mask₂, if_neg (by omega)]; simp
    all_goals omega
  rw [Plan.roundingMessage, if_pos hi, bare_pad hr, add_zero, Plan.weightedMask, Plan.cx_plain rfl, hp, trio_weight]
  refine (if_pos hn).trans ?_
  show ((flat ((tb key).plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - _ * (if n < 5632 * 4 + (tb key).macCount.2 + 16 then _ else _) = _
  rw [if_pos (by omega), y]
  simp only [vB, show n < 22528 by omega, if_true]
  split_ifs <;> simp
end

attribute [local irreducible] batchProgram Block.nonce in
theorem outB {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4) (hv : ∀ k < 2816, v true (5632 * 4 + k) = 0)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = sign₁ n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ read v (out.shared (.noise 0) 0) = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧
      (∀ g < 2816, read v (out.shared (.nonce 0) g) = ((30 : ℤ) : Moulin.Fp)) ∧ (∀ g, read v (out.shared (.cross 0) g) = 0) ∧
      (∀ g, read v (out.shared .keyMask g) = 0) ∧ ∀ g, read v (out.shared .pad g) = 0 := by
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
  have hm : mOf 4 v = 0 := funext fun k => by
    simp only [mOf, below, Pi.zero_apply]; split_ifs
    exacts [hv _ ‹_›, rfl]
  have s (b k) : slot (0 : ℕ → Moulin.Fp) b k = 0 := by simp [slot, ntt]
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_, fun g hg => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hz, gn_coinC, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [withSpare, batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hn, flat, modP, Moulin.Proof.slice, nth_eq]
    split_ifs <;> first | rfl | omega
  · rw [hval hP]; simp only [withSpare, batchFirst, if_pos ht, hm, s, mul_zero, sum_const_zero, below, ite_self]
  · rw [hval hP]; simp only [withSpare, batchFirst, hm, Pi.zero_apply]
  · rw [hval hP]; rfl

theorem batch_bare (key : KeyInfo) (hkey : key.committee = 0) : ∃ T N κ, BatchBare key T N κ := by
  let δ : Row → ℕ → Pair := fun _ => 0
  have hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support := fun row =>
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, nth_zero'⟩
  have hok := tb_ok key hkey
  have hF := planned _ (trio_ok 1) _ hok rfl
  have hlen : (tb key).plan.signs + (tb key).plan.masks + 24 ≤ ((tb key).plan.count (tb key) false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, hplain, hT₀⟩ := exists_plain shifts (trio_ok 1) rfl (tb key) hok rfl hF δ fun n => if n < (tb key).plan.signs then sign₁ n else 0
  obtain ⟨T, hr', hsame, hkept⟩ := exists_flat' shifts (trio_ok 1) rfl (tb key) hok hF δ hplain vB
  have hr (i j) := (hr' i j).1
  have hp (j) := hkept j (tb_seats key true j (mem_univ _))
  have hT : ∀ n < (tb key).plan.signs, Find.totals (tb key) (own' (tb key) T δ) false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) : Find.totals (tb key) (own' (tb key) T δ) true n = (cut ((tb key).plan.count (tb key) true) vB n).1 := by
    simp only [Find.totals, hp, through, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
    rw [← sum_mul, (Correct.total_fst (trio_ok 1) hok rfl 0 .keyMask 0).2.1, one_mul]
  have hb : ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ)) :=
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
  obtain ⟨N, κ, hbe⟩ := BatchEarly.of planned hkey hδ hnonce haud hb
  have hA := agree_ownOf (tb key) T (dithOf (tb key) δ)
  let i₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned (trio_ok 1) hok rfl hA
    (replies_true (tb key) _ batchReplies (N := N) fun _ => haud) (hbe.done i₀)
  rw [tb_run] at hsem hgives
  have hlive := live_lt (tb key) r₂ (by show 0 < 4; norm_num)
  obtain ⟨htold, h0, hj, hnx, hu, hm, hpd⟩ := outB (r := (tb key).row) hlive
    (fun k c => (hk _).trans (by simp [cut, vB, show 5632 * 4 + k < 27336 by omega])) (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  obtain rfl : κ = fun _ => (tb key).plan.ended (tb key) out r₂ := funext fun j => (kappa_common hbe j i₀).trans hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  have held (j y k) : (tb key).plan.eval (tb key) j (own' (tb key) T δ j) (out.shared y k) =
      read (Find.totals (tb key) (own' (tb key) T δ)) (out.shared y k) := by
    unfold Plan.eval read
    refine hB y k _ _ fun b n hn => ?_
    cases b
    · simp at hn
    · rw [hp, hk]
  let V : OutputShares := ((tb key).plan.ended (tb key) out r₂).out i₀ (own' (tb key) T δ i₀)
  have V1 (y k) : (V y k).1 = read (Find.totals (tb key) (own' (tb key) T δ)) (out.shared y k) := by simp only [V, Plan.ended, held]
  have hN : 3 ≤ N := by
    have : 2 < (L (tb key) T δ batchReplies N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  have q (j k) : (((tb key).plan.ended (tb key) out r₂).out j (own' (tb key) T δ j) (.nonce 0) k).2 = (flat μ₁ k : ℤ) := by
    have l : candidateOf (tb key) r₂ 0 < 2 * 4 := hlive 0
    simp only [Plan.ended, htold, true_and, hp, flat_μ₁]
    by_cases c : k < 2816
    · rw [if_pos c]
      refine (if_pos (show _ < 5632 * 4 + (tb key).macCount.2 + 16 by omega)).trans ?_
      simp only [vB, show (2816 * candidateOf (tb key) r₂ 0 + k) % 2816 = k by omega, show 2816 * candidateOf (tb key) r₂ 0 + k < 22528 by omega, if_true]
      split_ifs <;> simp
    · rw [if_neg c, if_neg (by omega), Int.cast_zero]
  refine ⟨T, N, _, hbe, hN, ⟨x, hx, fun g hg => ?_⟩, ⟨V, fun j => ?_, funext fun k => Prod.ext ((V1 ..).trans (hpd k)) (by simp only [V, Plan.ended]; rfl),
    fun k => (V1 ..).trans (hu k), fun k => (V1 ..).trans (hm k), fun k hk => Prod.ext ((V1 ..).trans ((hnx k hk).trans (by rw [flat_x₁ hk]))) (q _ k),
    (V1 ..).trans h0, fun j => (V1 ..).trans (hj j)⟩, bare_field hr hp, bare_mask hr hp, fun i j => (hr' i j).2⟩
  · have h := hnx g hg
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    have l : candidateOf (tb key) r₂ 0 < 2 * 4 := hlive 0
    have e : Find.totals (tb key) (own' (tb key) T δ) true (2816 * candidateOf (tb key) r₂ 0 + g) = mask₂ g := by
      rw [hk, kept_fst key (by omega) hg]
    rw [flat_x₁ hg]
    exact eq_sub_of_add_eq' ((congrArg (· + x g) e.symm).trans h)
  · funext y k
    exact show ((tb key).plan.ended (tb key) out r₂).out j (own' (tb key) T δ j) y k = V y k by simp only [V, Plan.ended, held, hp]
end MoulinHelped.Witness.Keyed
