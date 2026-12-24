import MoulinMajority.AnyDepth.Proof.Priced
import MoulinMajority.WithoutKeyFile.AnyDepth.Statement
import MoulinMajority.Proof.CleanBound
import MoulinMajority.WithoutKeyFile.Proof.Combined.All
open Common.Hop MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.ManyKeys MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.WithoutKeyFile.AnyDepth
open MoulinMajority.AnyDepth
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.Linking MoulinMajority.WithoutKeyFile.OnBytes
open Common (Gains)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G}

theorem forging_le {v : Gains} {L : ℕ} {X g P : ℝ} (t : Priced v L X g P) {A : ByteAdversary G Win} {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23)
    (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64) (hM : M ≤ 2 ^ 98) (hL : 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ L) :
    Approvals.forging k 4096 v M A ≤ Clean.bound G (reduced (k := k) A) + P := by
  obtain ⟨q, d, h, few, core⟩ := t.core
  refine add_le_add (Clean.sum_le (M := 2 ^ 30 * (M + 2)) hR hB _ _ fun κ => (core ..).trans
    (core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) hN ?_ _ le_rfl)) ?_
  · show q + (34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) + h) ≤ 2 ^ 300
    omega
  · rw [Byte.staged_collide]; exact (le_max_right ..).trans (t.collide _ hL)

theorem mu_le {M L : ℕ} (h : 2 * calls M ≤ L) : 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ L := by
  unfold calls at h; linarith [Nat.zero_le M]
theorem slack_le {v : Gains} {L : ℕ} {X g P : ℝ} (t : Priced v L X g P) {M : ℕ} (hL : calls M ≤ L) : OnBytes.slack v M ≤ 13 / 12 * P := by
  have a := t.collide _ hL; have b := t.square _ hL
  unfold OnBytes.slack
  rw [show (calls M : ℝ) ^ 2 / 2 ^ 513 = (calls M : ℝ) ^ 2 / 2 ^ 512 / 2 by ring]
  linarith

theorem low_le (level : ℕ) {n M L : ℕ} {A : CombinedAdversary G} {v : Gains} {X g P : ℝ} (ok : k.Ok) (hR : G.maxKeys ≤ 2 ^ 23)
    (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64) (hM : M + 2 ≤ 2 ^ 98) (hv : v.Bounds Approvals.isOra (met k n A))
    (hs : Common.Sends Approvals.isOra (met k n A) M) (t : Priced (v.under id (2 ^ 5 * (M + 2))) L X g P) (hL : 2 * calls (M + 2) ≤ L) :
    (shut k).chance ((above k (lost level)).run (front k n A)) ≤ Clean.bound G (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) +
      (checkError G + G.maxKeys / 2 ^ 146) + 2 * blameError G + (if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)) + 25 / 4 * P := by
  obtain ⟨d1, d2, s1, s2⟩ := lasts G
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ small_tested _ _ hv hs
  have c : calls (M + 2) ≤ L := by omega
  have f := forging_le (k := k) (A := fun i => (·.2.1.2) <$> front k n A i) t hR hB hN hM (mu_le hL)
  have l : (shut k).chance ((above k (lost 0)).run (front k n A)) ≤ _ := lowKeys G k 4096 (met k n A) v M ok (by norm_num) (by norm_num) hv hs
  have s := slack_le t c
  have e := (le_max_right ..).trans (t.collide _ c)
  have k0 := l.trans (add_le_add (add_le_add (add_le_add f le_rfl) e) s)
  have u := (OnBytes.union G k _ (front k n A)).2 _ _ _ (s1 level) fun o s => ⟨d1 _ o s, d1 _ o s, d2 _ o s⟩
  have u' := (OnBytes.union G k _ (front k n A)).2 _ _ _ (s2 level) fun o s => ⟨d2 _ o s, d2 _ o s, d2 _ o s⟩
  have n1 := (lowNames G k n _ A _ ok a b).trans (add_le_add le_rfl s)
  have n2 := (lowFinds G k n _ A _ ok a b).trans (add_le_add (add_le_add le_rfl (t.search _ c)) s)
  clear l f a b s e
  have p := t.pos
  have b0 : 0 ≤ blameError G := by unfold blameError checkError; positivity
  rcases level with _ | _ | level
  · rw [if_pos (by norm_num)]; linarith
  · rw [if_pos (by norm_num)]; simp only [zero_add] at u ⊢; linarith
  · rw [if_neg (by omega)]; linarith

theorem near_all {α : Type} (ok : k.Ok) {last : α → State G → Box.X Bool} {B : ByteAdversary G α} {w : Gains} {M L : ℕ} {X g P y o c : ℝ}
    (hv : w.Bounds ByteMove.isOra B) (hs : Common.Sends ByteMove.isOra B M) (t : Priced w L X g P) (n1 : calls (big M) ≤ L) (n2 : calls M ≤ L)
    (low : (shut k).chance ((above k last).run B) ≤ y) (c1 : 0 ≤ c) (o0 : 0 ≤ o) (hc : c ≤ (gameOf k last).chance B + o) :
    c ≤ (X + √(advantage k ((safe k false).run ((probedOf k last).run B)) + (y + k.m * #{h | k.host h = h} *
      (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) + g + 49 / 12 * P + o))) ^ 2 := by
  have sp := OnBytes.split G k α last B w M ok hv hs
  obtain ⟨fair, u, s2⟩ := OnBytes.counted G k α last B w M ok hv hs
  obtain ⟨p1, p2⟩ := probeLow G k α last B w M ok hv hs
  have l0 := chance_nonneg (shut k) ((above k last).run B)
  have t0 := chance_nonneg (shut k) ((ByteMove.aboveTied k α).run B)
  have hops := ManyKeys.near_of_hops ok fair u s2 (add_nonneg l0 t0) (((OnBytes.union G k α B).1 last).trans (by
    unfold OnBytes.slack at p1; linarith))
  dsimp only at sp hops
  rw [chance_comp (probedOf k last)] at sp
  have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
  have c0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  have a0 : 0 ≤ advantage k ((safe k false).run ((probedOf k last).run B)) := abs_nonneg _
  have m0 (y : ℝ) : 0 ≤ max 0 y := le_max_left ..
  have κ0 (m H a b : ℝ) (_ : 0 ≤ m) (_ : 0 ≤ H) (_ : 0 ≤ a) (_ : 0 ≤ b) : 0 ≤ m * H * (a + m * (H + 1) * b) := by positivity
  have e0 (a b c n : ℝ) (_ : 0 ≤ n) : 0 ≤ max 0 a + 3 * max 0 b + max 0 c + 3 * n / 2 ^ 256 + 3 * n ^ 2 / 2 ^ 512 := by positivity
  have all := Join.near_trans sp hops (add_nonneg (m0 _) (by norm_num)) (add_nonneg (m0 _) (mul_nonneg (by norm_num) (m0 _)))
    (add_nonneg (add_nonneg (add_nonneg l0 t0) (add_nonneg (κ0 _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) f0 c0) a0))
      (e0 _ _ _ _ (Nat.cast_nonneg _)))
  have x0 := add_nonneg (m0 (w.freshX 2 (calls (big M)) 1 (1 / 2 ^ 512))) (add_nonneg (m0 (w.hideX 2 (calls (big M)) (2 / 2 ^ 256)))
    (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (m0 (w.hideX 2 (calls (big M)) (calls (big M) / 2 ^ 512)))))
  replace all := Join.near_trans (Join.near_of_le hc) all o0 x0 (add_nonneg (add_nonneg (add_nonneg l0 t0)
    (add_nonneg (κ0 _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) f0 c0) a0))
    (add_nonneg (add_nonneg (m0 _) (by norm_num)) (e0 _ _ _ _ (Nat.cast_nonneg _))))
  rw [← add_assoc ((shut k).chance _ + _), zero_add] at all
  have tied := p2.trans (slack_le t n2)
  have i1 := t.key _ n1; have i2 := t.long _ n1; have i3 := t.collide _ n1; have i4 := t.fresh _ n1; have i5 := t.square _ n1
  refine near_le all c1 (t.outer _ n1) ?_ le_rfl
  rw [mul_div_assoc 3 ((calls (big M) : ℝ) ^ 2)]
  linarith

theorem counts (M : ℕ) : let M' := 2 ^ 7 * (M + 2); let s := 2 ^ 22 * (M + 2) + 2 ^ 5 * (M' + 2)
    let L := 2 ^ 25 * (M + 2) ^ 2 + 2 ^ 50 * (M + 2)
    calls (big (M' + 2)) ≤ L ∧ 2 * calls (M' + 2) ≤ L ∧ L + 3 * s ≤ MoulinMajority.AnyDepth.own M ∧ 1 ≤ s ∧ calls (2 ^ 10 * (M + 2)) ≤ MoulinMajority.AnyDepth.own M := by
  intro M' s L
  have e : (M' + 2) ^ 2 = 2 ^ 14 * (M + 2) ^ 2 + 2 ^ 9 * (M + 2) + 4 := by simp only [M']; ring
  simp only [calls, big, MoulinMajority.AnyDepth.own, s, L, e]
  generalize (M + 2) ^ 2 = u
  simp only [M']
  omega

theorem further_eq (level n : ℕ) (A : CombinedAdversary G) (g P o : ℝ) :
    advantage k ((safe k false).run ((probedOf k (lost level)).run (front k n A))) +
      (Clean.bound G (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) + (checkError G + G.maxKeys / 2 ^ 146) + 2 * blameError G +
        (if level < 2 then 0 else (n : ℝ) / 2 ^ (22.88 : ℝ)) + 25 / 4 * P + k.m * #{h | k.host h = h} *
        (k.K.fail + k.m * (#{h | k.host h = h} + 1) * k.K.clash) + g + 49 / 12 * P + o) =
      further k level n A + (g + 31 / 3 * P + o) := by
  have e : Clean.bound G (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) = checkError G + (∑ κ ∈ range G.maxKeys,
      1.07 * Clean.advantage G κ (reduced (k := k) fun i => (·.2.1.2) <$> front k n A i) ^ (511 / 512 : ℝ) + G.maxKeys / 2 ^ 133) := by
    unfold Clean.bound checkError; rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div]
  rw [e]
  show advantage k ((safe k false).run ((probed k level).run (front k n A))) + _ = _
  unfold further hard fixedTerms blameError
  ring

theorem each (level : ℕ) {n M : ℕ} (ok : k.Ok) (hs : Clean.Sizes G M) (A : CombinedAdversary G) (v : Gains) (hv : v.Bounds Play.isOra A)
    (hM : Common.Sends Play.isOra A M) {X g P o : ℝ} (odd : ∀ N ≤ MoulinMajority.AnyDepth.own M, 2 * max 0 (v.search 2 N (1 / 2 ^ 310)) ≤ o)
    (t : ∀ a b L, L + 3 * (a + b) ≤ MoulinMajority.AnyDepth.own M → 1 ≤ a + b → Priced ((v.under id a).under id b) L X g P) :
    (whole k level).chance (met k n A) ≤ (X + √(further k level n A + (g + 11 * P + o))) ^ 2 := by
  obtain ⟨hR, hB, hN, hm⟩ := hs
  have m : 2 ^ 7 * (M + 2) + 2 ≤ 2 ^ 98 := by omega
  obtain ⟨c1, c2, c3, c4, c5⟩ := counts M
  obtain ⟨s1, g1, -⟩ := met_holds G k n M A ok hM
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ small_tested _ _ (g1 v hv) s1
  have f := t _ _ _ c3 c4
  have o1 := odd _ c5
  have o0 : 0 ≤ o := (mul_nonneg zero_le_two (le_max_left ..)).trans o1
  have h := near_all ok a b f c1 ((Nat.le_mul_of_pos_left _ two_pos).trans c2) (low_le level ok hR hB hN m (g1 v hv) s1 f c2) (chance_nonneg ..) o0
    ((watched G k level n M A v ok hv hM).trans (add_le_add le_rfl o1))
  have e := further_eq (k := k) level n A g P o
  have p := f.pos
  have x0 : 0 ≤ X := le_trans (by positivity) (f.outer 0 (Nat.zero_le _))
  refine h.trans (pow_le_pow_left₀ (add_nonneg x0 (Real.sqrt_nonneg _)) (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) 2)
  exact e.trans_le (by linarith)

theorem combined (level : ℕ) : Combined level := fun G k n M ok hs => by
  have big : (MoulinMajority.AnyDepth.own M : ℝ) ≤ 2 ^ 206 := by
    have m : (M + 2) ^ 2 ≤ (2 ^ 90 + 2) ^ 2 := Nat.pow_le_pow_left (by have := hs.2.2.2; omega) 2
    exact_mod_cast (show MoulinMajority.AnyDepth.own M ≤ 2 ^ 206 by have := hs.2.2.2; unfold MoulinMajority.AnyDepth.own; omega)
  refine ⟨fun A q d h c hq hM => ?_, fun A h c hh hM => ?_⟩
  · have := each level ok hs _ _ (Mix.claim _ _ _ _ _ A q d h c) hM (n := n) (fun N hN => odd_mixed q d h hN) fun a b L hL one => by
      rw [MoulinMajority.AnyDepth.mixed_under, MoulinMajority.AnyDepth.mixed_under, add_assoc]; exact priced_mixed hq hL one (by exact_mod_cast big)
    simpa only [MoulinMajority.AnyDepth.bound, MoulinMajority.AnyDepth.guessed, add_assoc] using this
  · have := each level ok hs A _ ((tools.meets _ _ _ _ _).1 A h c) hM (n := n) (fun N hN => odd_counted h hN) fun a b L hL one => by
      rw [MoulinMajority.AnyDepth.counted_under, MoulinMajority.AnyDepth.counted_under, add_assoc]; exact priced_counted hh hL one (by exact_mod_cast big)
    rw [zero_add, Real.sq_sqrt] at this
    · simpa only [MoulinMajority.AnyDepth.guessed, add_assoc] using this
    · have o0 : (0 : ℝ) ≤ MoulinMajority.AnyDepth.own M := Nat.cast_nonneg _
      have f0 : 0 ≤ k.K.fail := ENNReal.toReal_nonneg
      have c0 : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun κ _ => mul_nonneg (by norm_num)
        (Real.rpow_nonneg (Clean.hard_nonneg ..) _)) (abs_nonneg _)) ?_) (by split_ifs <;> positivity)) (by
          generalize (MoulinMajority.AnyDepth.own M : ℝ) = x at o0; unfold Mix.price; positivity)
      unfold fixedTerms checkError; positivity
theorem fixedAtCaps : FixedAtCaps := fun G k M c => by
  have κ := kem_small c
  have q : (G.maxRuns : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c.1
  have r : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast c.2.2.2.1
  unfold fixedTerms checkError
  exact le_trans (by gcongr : _ ≤ (2 : ℝ) ^ 23 / 2 ^ 133 + 6 * (2 ^ 64 / 2 ^ 329) + 3 * 2 ^ 23 / 2 ^ 146 + 1 / 2 ^ 114) (by norm_num)

end MoulinMajority.WithoutKeyFile.AnyDepth
