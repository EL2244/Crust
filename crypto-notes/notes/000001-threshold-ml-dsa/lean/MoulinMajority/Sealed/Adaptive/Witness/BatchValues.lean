import MoulinMajority.Sealed.Witness.BesideInner
import MoulinMajority.Sealed.Witness.Course
/-! # The values of a batch in one committee of any size -/
open Common Common.Hop Shared.Gauss MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Seen.Any
open Classical Finset Function Shared.Games Moulin.Proof
open MoulinMajority.Witness hiding honest Keys Ready Signs tq
open MoulinMajority.Witness.More MoulinMajority.Witness.Keyed
open MoulinMajority.Packed.Wit (waveQG)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup}

/-- The further fields of the replies: the audit, and the word W. -/
def replied (W : Vals) (n : ℕ) : Broadcast G := if n = 2 then { audited := range 4 } else if n = 3 then { word := W } else {}
/-- The candidate of attempt τ. -/
def chosen (G : Setup) (key : KeyInfo) (τ : ℕ) : ℕ := candidateOf (whole G key 4) { audited := range 4 } τ
theorem chosen_lt (key : KeyInfo) (τ : ℕ) : chosen G key τ < 8 := live_lt (whole G key 4) _ (by show 0 < 4; norm_num) τ
theorem bind_done {O Q α β : Type} {R : Q → Type} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} {b} (h : p >>= f = .done b) :
    ∃ a, f a = .done b := by
  cases p with
  | done a => exact ⟨a, h⟩
  | _ => cases h
theorem after_two (key : KeyInfo) (j : Party G) (x y : Broadcast G) (l : List (Broadcast G)) : Witness.after (whole G key 4) j (x :: y :: l) =
    ((whole G key 4).plan.engine (whole G key 4) j).after (l.map fun r => (r, r.list)) := by
  generalize e : whole G key 4 = t
  have hk : t.slots = 0 := e ▸ rfl
  have hn : t.receivers = ∅ := e ▸ rfl
  simp only [Witness.after, Plan.party, if_neg (not_not.2 hk), if_pos hn, List.map_cons]
  rfl
theorem engine_first (t : Task G) (P : Plan) (j : Party G) : ∃ s k, P.engine t j = .send s k ∧ (∀ o, (s.body o).toCoordinator = P.roundingMessage t j o) ∧
    ∀ r l κ, k r l ≠ .done κ := by
  refine ⟨_, _, rfl, fun _ => rfl, fun r l κ h => ?_⟩
  obtain ⟨_, h⟩ := bind_done h
  obtain ⟨⟨out, seen, n⟩, h⟩ := bind_done h
  obtain ⟨_, h⟩ := bind_done h
  cases h
/-- A true batch among all parties, whose attempt 0 has the nonce x₁ mod P and the shared part μ mod q. The mask of the key is 1 at each place. -/
structure Values (key : KeyInfo) (μ : ℕ → Fq) (T : Table G) (r : ℕ → Broadcast G) (N : ℕ) (κ : PrepResult G) : Prop where
  long : 4 ≤ N ∧ N ≤ 30
  calm : Calm (whole G key 4) T none' r N
  done : ∀ j, Witness.after (whole G key 4) j (L (whole G key 4) T none' r N) = .done κ
  sums : ∀ n < 2816 * 8, ∑ i ∈ (whole G key 4).rounders, ((bodies G key 4 T r 2 i).toCoordinator n).2 = -μ n
  told : ∃ u, κ.revealed 0 = some u ∧ ∀ k < 2816, u k = (flat x₁ k : ℤ)
  lined : ∃ K : ℕ → OutputShares, (∀ j x, κ.out j (own' (whole G key 4) T none' j) x = curve (whole G key 4).f (K · x) (G.point j)) ∧
    (∀ k < 256, (K 0 (.cross 0) k).1 = ∑ b ∈ range 11, scaleOf (whole G key 4).row b * slot (flat (modP x₁)) b k * slot (fun k => (K 0 .keyMask k).1) b (255 - k)) ∧
    (∀ k < 2816, (K 0 .keyMask k).1 = 1) ∧
    (∀ k < 2816, K 0 (.nonce 0) k = (((flat x₁ k : ℤ) : Moulin.Fp), μ (2816 * chosen G key 0 + k))) ∧
    (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j
  other : ∃ T' : Table G, ∀ j, ∀ k < 2816, (κ.out j ⟨fun i => (T' j i, T' i j), (own' (whole G key 4) T none' j).received, 0⟩ .keyMask k).1 = 0
open Moulin.Proof.Nonce in
attribute [local irreducible] batchProgram Block.nonce in
theorem out_any {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = sign₁ n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (MoulinMajority.cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ MoulinMajority.read v (out.shared (.noise 0) 0) = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ (∀ j, MoulinMajority.read v (out.shared (.noise 0) (1 + j)) = hotOf 0 j) ∧
      (∀ g < 2816, MoulinMajority.read v (out.shared (.nonce 0) g) = ((30 : ℤ) : Moulin.Fp)) ∧
      (∀ k < 256, MoulinMajority.read v (out.shared (.cross 0) k) = ∑ b ∈ range 11, scaleOf r b * slot (flat (modP x₁)) b k * slot (mOf 4 v) b (255 - k)) ∧
      ∀ g, MoulinMajority.read v (out.shared .keyMask g) = mOf 4 v g := by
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
  have hx : Moulin.Proof.slice (fun _ => 30) (.ofNat 4 0) = x₁ := rfl
  refine ⟨(htold 0).2 ht, ?_, fun j => ?_, fun g hg => ?_, fun g hg => ?_, fun g => ?_⟩
  · rw [hval hP]; simp only [batchFirst, if_pos ht, hz, gn_coinC, add_zero]
  · rw [hval hP, add_comm 1 j]; simp only [batchFirst, if_pos ht, hz]
  · rw [hval hP]; simp only [batchFirst, if_pos ht, hn, flat, modP, Moulin.Proof.slice, nth_eq]
    split_ifs <;> first | rfl | omega
  · rw [hval hP]; simp only [batchFirst, if_pos ht, hn, hx, below, if_pos hg]
  · rw [hval hP]; simp only [batchFirst]
theorem batching_mask (r : Row) (e : ℕ → Affine) (K : ℕ) (live : ℕ → ℕ) : (batchProgram r (MoulinMajority.cell true) e K live).Gives fun out =>
    ∀ k < 2816, out.shared .keyMask k = MoulinMajority.cell true (5632 * K + k) := by
  unfold batchProgram
  dsimp only
  refine gives_bind _ ?_
  rintro ⟨⟨shown, nx, u⟩, coin⟩
  exact .done fun k hk => if_pos hk
/-- Other streams fit the same deals and move all kept values by δ. -/
theorem exists_other (hG : G.Ok) (hC : G.corrupt = ∅) (t : Task G) (ht : t.Ok) (hF : t.plan.Fits t) (T : Table G) (δ : Vals) : ∃ T' : Table G,
    ∀ j ∈ t.holders true, t.plan.points t j ⟨fun i => (T' j i, T' i j), (own' t T none' j).received, 0⟩ true =
      t.plan.points t j (own' t T none' j) true + cut (t.plan.count t true) δ := by
  obtain ⟨shift, -, hmove⟩ := shifts G t true hG ht
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, (own' t T none' j).received, ∅⟩, dithOf t none' j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) T δ
  have hC' : ∀ j, j ∉ G.corrupt := fun j => by rw [hC]; exact notMem_empty j
  have keys (U : Table G) (j) : (own' t U none' j).streams = (S.holds U j).streams := by
    funext i; simp [SessionView.holds, own', ownOf, S, hC' i]
  refine ⟨T + shift δ, fun j hj => ?_⟩
  rw [points_congr' t t.plan j (o := ⟨fun i => ((T + shift δ) j i, (T + shift δ) i j), (own' t T none' j).received, 0⟩) (o' := S.holds (T + shift δ) j) true
      (fun i u _ => by rw [← keys]; exact ⟨rfl, rfl⟩) rfl, (hpts j (hC' j)).2 hj,
    points_congr' t t.plan j (o := S.holds T j) (o' := own' t T none' j) true (fun i u _ => by rw [keys]; exact ⟨rfl, rfl⟩) rfl]
  simp [vanishing, hC, S]
theorem whole_ok {key : KeyInfo} (hG : G.Ok) (all : G.members 0 = univ) (pos : 0 < G.n) (home : key.committee = 0) : (whole G key 4).Ok := by
  have ne : (G.members 0).Nonempty := all ▸ ⟨⟨0, pos⟩, mem_univ _⟩
  refine ⟨by show univ ⊆ G.members key.committee; rw [home, all], ⟨⟨0, pos⟩, mem_univ _⟩, ?_, le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  show G.threshold key.committee ≤ #(univ : Finset (Party G))
  rw [home, ← all]; exact (roster_bounds hG ne).2.2.1
attribute [local irreducible] batchProgram in
theorem whole_run (key : KeyInfo) (e : ℕ → Affine) (l : ℕ → ℕ) : (whole G key 4).plan.program e l = batchProgram (whole G key 4).row (MoulinMajority.cell true) e 4 l := rfl
theorem values {key : KeyInfo} (hG : G.Ok) (hC : G.corrupt = ∅) (hok : (whole G key 4).Ok) (μ : ℕ → Fq) :
    ∃ T : Table G, ∀ W, ∃ N κ, Values key μ T (replied W) N κ := by
  set t := whole G key 4 with ht
  have hF := planned _ hG _ hok rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  have inj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono (coe_subset.2 hok.1)
  have le (a : Party G) : G.point a ≤ 128 := (hG.1 a).2
  have many : t.f + 1 ≤ #t.parties := by have := f_bounds hG hok; omega
  obtain ⟨T₀, hplain, hT₀⟩ := exists_plain shifts hG hC t hok rfl hF none' fun n => if n < t.plan.signs then sign₁ n else 0
  obtain ⟨T, hr, hsame, hkept⟩ := exists_flat shifts hG hC t hok hF none' hplain fun n => (if n < 5632 * 4 then 0 else 1, μ n)
  have hp (j) : t.plan.points t j (own' t T none' j) true = cut (t.plan.count t true) fun n => (if n < 5632 * 4 then 0 else 1, μ n) :=
    hkept j (by simp [Task.holders, t, Task.receivers, Task.parties])
  have hT : ∀ n < t.plan.signs, Find.totals t (own' t T none') false n = sign₁ n := fun n hn => by
    rw [hsame, hT₀ n (by omega), if_pos hn]
  have hk (n) (hn : n < 5632 * 4 + 2816) : Find.totals t (own' t T none') true n = if n < 5632 * 4 then 0 else 1 := by
    have ne : (t.core true).Nonempty := by
      obtain ⟨i, -⟩ := hok.2.1
      rw [Task.core, List.toFinset_nonempty_iff, ← List.length_pos_iff, List.length_take]
      exact lt_min (Nat.succ_pos _) (List.length_pos_of_mem (a := i) (by simp [Task.holders, t, Task.receivers, Task.parties, hC]))
    simp only [Find.totals, hp, through]
    rw [← sum_smul, weights_sum ne (inj.mono fun a _ => mem_coe.2 (mem_univ a)) (fun a _ => le a) 0, one_smul]
    exact if_pos (show n < 6130 * 4 + 2816 + 8 by omega)
  have hb : ¬ Find.Bad t (Find.totals t (own' t T none')) :=
    not_bad_of _ hok _ (fun n hn => by rw [hT n hn]; exact sign₁_ne n) fun c hc => by
      rw [hsame, hT₀ _ (by omega), if_neg (by omega)]
  have pad (j) : padOver j t.rounders (own' t T none' j).streams .rounding = 0 := by simp [padOver, own', ownOf, hr, Witness.nth_zero']
  have part (i n) (hn : n < 5632 * 4) : t.plan.additiveShare t i (own' t T none' i) n = 0 := by
    rw [Plan.additiveShare, Plan.weightedMask, Plan.cx_plain rfl, hp, pad]
    simp [cut, hn]
  have one : ∑ i ∈ t.rounders, (weightIn t.rounders i).2 = 1 := by
    have ne : t.rounders.Nonempty := by
      rw [Task.rounders, List.toFinset_nonempty_iff, ← List.length_pos_iff, List.length_take, length_sort]; omega
    rw [← Prod.snd_sum, sum_congr rfl fun i hi => show weightIn _ i = _ from if_pos hi,
      weights_sum ne (inj.mono fun a _ => mem_coe.2 (mem_univ a)) (fun a _ => le a) 0]
    rfl
  have sums (n) (hn : n < 2816 * 8) : ∑ i ∈ t.rounders, (t.plan.roundingMessage t i (own' t T none' i) n).2 = -μ n := by
    have e (i) (hi : i ∈ t.rounders) : (t.plan.roundingMessage t i (own' t T none' i) n).2 = -((weightIn t.rounders i).2 * μ n) := by
      have d : (own' t T none' i).dither (n / 2816) = 0 := by
        show dithOf t none' i _ = _
        unfold dithOf; split_ifs <;> rfl
      rw [Plan.roundingMessage, if_pos hi, pad, add_zero, Plan.weightedMask, Plan.cx_plain rfl, hp]
      refine (if_pos hn).trans ?_
      show ((flat (t.plan.roundedShare _ _ _ _) _ : ℤ) : Fq) - _ * (if n < 5632 * 4 + 16 then _ else _) = _
      rw [if_pos (by omega), Plan.roundedShare, d]
      have z : rounded t (MoulinMajority.after (2816 * (n / 2816)) (t.plan.additiveShare t i (own' t T none' i))) 0 = 0 := by
        have b : both (MoulinMajority.after (2816 * (n / 2816)) (t.plan.additiveShare t i (own' t T none' i))) = 0 :=
          Prod.ext (funext fun k => part i _ (by have := k.2; omega)) (funext fun k => part i _ (by have := k.2; omega))
        rw [rounded, b]
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [residue]
      rw [z]
      simp [flat, Witness.nth_zero']
    rw [sum_congr rfl e, sum_neg_distrib, ← sum_mul, one, one_mul]
  refine ⟨T, fun W => ?_⟩
  have haud : #(replied (G := G) W 2).audited = t.attempts ∧ (replied (G := G) W 2).audited ⊆ range (2 * t.attempts) :=
    ⟨card_range 4, range_subset_range.2 (by show 4 ≤ 2 * 4; norm_num)⟩
  obtain ⟨N, κ, h30, hd, hmin⟩ := batch_first planned hG t hok (by show 0 < 4; norm_num) T none' (replied W) haud hb
  have hA := agree_ownOf t T (dithOf t none')
  obtain ⟨i₀, -⟩ := hok.2.1
  obtain ⟨r₂, out, h2, hκ, hsq, hbl, hgives, hsem⟩ := pass_sem planned hG hok rfl hA
    (replies_true t _ (replied W) (N := N) fun _ => haud) (hd i₀ (mem_univ _))
  rw [whole_run] at hsem hgives
  have hlive := live_lt t r₂ (by show 0 < 4; norm_num)
  obtain ⟨htold, h0, hj, hnx, hu, hm⟩ := out_any (r := t.row) hlive (fun n hn => ⟨(hsq n hn).1, hT n hn⟩) hsem
  have hN : 3 ≤ N := by
    have : 2 < (L t T none' (replied W) N).length := (List.getElem?_eq_some_iff.1 h2).1
    rwa [L_length] at this
  have four : 4 ≤ N := by
    by_contra c
    obtain rfl : N = 3 := by omega
    obtain ⟨s, k, e, -, no⟩ := engine_first t t.plan i₀
    have := hd i₀ (mem_univ _)
    rw [show L t T none' (replied W) 3 = [_, _, _] from rfl, after_two, e] at this
    exact no _ _ κ (by simpa only [List.map_cons, List.map_nil, PartySteps.after_fly_cons, PartySteps.after_nil] using this)
  have cand : candidateOf t r₂ 0 = chosen G key 0 := by
    rw [replies_get _ _ _ (by omega)] at h2
    rw [← Option.some.inj h2]; rfl
  subst hκ
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 htold
  choose C hC' hC0 using ended_on_curve hG hok rfl hA r₂ hbl
  have q (j) (k) (c : k < 2816) : ((t.plan.ended t out r₂).out j (own' t T none' j) (.nonce 0) k).2 = μ (2816 * chosen G key 0 + k) := by
    have l := chosen_lt (G := G) key 0
    simp only [Plan.ended, htold, true_and, hp j, if_pos c, cand]
    exact if_pos (show _ < 5632 * 4 + 16 by omega)
  refine ⟨N, _, ⟨four, h30⟩, calm_of_first _ T none' _ hC rfl (fun _ => _) hd hmin, fun j => hd j (mem_univ _), fun n hn => ?_, ⟨x, hx, fun g hg => ?_⟩,
    ⟨fun m x => C x m, fun j x => hC' x j (mem_univ _), fun k c => (hC0 _ k).trans ((hu k c).trans (by rw [funext fun k => (hC0 .keyMask k).trans (hm k)])),
    fun k c => (hC0 _ k).trans ((hm k).trans ((if_pos c).trans ((hk _ (by omega)).trans (if_neg (by omega))))), fun k hk => Prod.ext ((hC0 _ k).trans ((hnx k hk).trans (by rw [flat_x₁ hk]))) ?_, (hC0 _ 0).trans h0,
    fun j => (hC0 _ _).trans (hj j)⟩, ?_⟩
  · refine (sum_congr rfl fun i _ => ?_).trans (sums n hn)
    obtain ⟨s, k, e, b, -⟩ := engine_first t t.plan i
    have : Witness.after t i (L t T none' (replied W) 2) = .send s k := by
      rw [show L t T none' (replied W) 2 = [_, _] from rfl, after_two, e]; rfl
    simp only [bodies, nextBody, ← ht, this, b]
  · have h := hnx g hg
    rw [hgives _ (batching_told _ _ _ _ _) 0 x hx g hg, Prog.readAdd, Prog.readSmul, Prog.readOne, mul_one] at h
    rw [flat_x₁ hg]
    exact (zero_add _).symm.trans ((congrArg (· + x g) ((hk _ (by have := chosen_lt (G := G) key 0; omega)).trans (if_pos (by have := chosen_lt (G := G) key 0; omega))).symm).trans h)
  · have e := through_curve (x := G.point) (s := t.parties) inj (fun a _ => le a) many (C (.nonce 0)) 0
    have w := congrArg (·.2) (weights_sum (x := G.point) (s := t.parties) hok.2.1 inj (fun a _ => le a) 0)
    rw [Find.curve_zero] at e
    show (C (.nonce 0) 0 k).2 = _
    rw [← e, ← one_mul (μ _), ← show ∑ a ∈ t.parties, (weight G.point t.parties a 0).2 = 1 from (Prod.snd_sum ..).symm.trans w, sum_mul]
    simp only [through, Finset.sum_apply, Prod.snd_sum, Pi.smul_apply, smul_eq_mul, Prod.snd_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [← q j k hk]
    exact congrArg (fun v : Vals => _ * (v k).2) (hC' (.nonce 0) j (mem_univ _)).symm
  · obtain ⟨T', h'⟩ := exists_other hG hC t hok hF T fun _ => (-1, 0)
    refine ⟨T', fun j k c => ?_⟩
    show t.plan.eval t j _ (out.shared .keyMask k) = 0
    rw [hgives _ (batching_mask _ _ _ _) k c]
    show (t.plan.points t j _ true (5632 * 4 + k)).1 = 0
    rw [h' j (by simp [Task.holders, t, Task.receivers, Task.parties]), hp]
    have l : 5632 * 4 + k < (t.plan.count t true).1 := show _ < 6130 * 4 + 2816 + 8 by omega
    simp [cut, l]
end MoulinMajority.Sealed.Seen.Any
