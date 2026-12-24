import Graupel.Proof.Delivery.HintPlan
import Graupel.Proof.Delivery.IdealHeavy
import Graupel.Proof.Delivery.IdealRate
import Graupel.Proof.Delivery.IdealTyp
import Graupel.Proof.Delivery.IdealXJoin
import Graupel.Proof.Delivery.IdealXRank
import Graupel.Proof.Delivery.NarrowSize
import Graupel.Proof.Delivery.Rounds
import Graupel.Proof.Delivery.Splits
open Common
/-! # Graupel: the ideal game, conditioned on the challenge

For each good challenge the test accepts with chance at least a over the residues, the key and Γ. The first part z leaves
its room with chance at most δz, and the shares are not typical with chance at most δ1 + δ2. None of these bounds reads
the challenge's rank, so the chance of a good challenge is a factor of their difference. -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

/-- The draws other than the challenge, the matrix and the pads. -/
structure Inner where
  (φ : Residues) (s : Pair) (Γ : Gamma) (u : Party → Use.Coins .wideNoise) (u' : Party → Use.Coins .narrowNoise)
def innerLaw : PMF Inner := (unif Residues).bind fun φ => testedKey.bind fun s => (roundedGamma (gammaCentre s)).bind fun Γ =>
  (unif (Party → Use.Coins .wideNoise)).bind fun u => (unif (Party → Use.Coins .narrowNoise)).bind fun u' =>
    PMF.pure ⟨φ, s, Γ, u, u'⟩
theorem drawLaw_pick : drawLaw.map (fun d => (d.pick, (⟨d.φ, d.s, d.Γ, d.u, d.u'⟩ : Inner))) =
    challengeDraw.bind fun pick => innerLaw.map fun i => (pick, i) := by
  simp only [drawLaw_eq, innerLaw, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  simp only [PMF.bind_comm _ challengeDraw]
theorem inner_accept : innerLaw.map (fun i => (i.φ, i.s, i.Γ)) = testedKey.bind fun s =>
    (roundedGamma (gammaCentre s)).bind fun Γ => (unif Residues).map fun φ => (φ, s, Γ) := by
  simp only [innerLaw, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rw [PMF.bind_comm (unif Residues) testedKey]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.bind_comm (unif Residues) (roundedGamma (gammaCentre s))]
  refine congrArg _ (funext fun Γ => ?_)
  rw [← PMF.bind_pure_comp]; rfl
theorem inner_z : innerLaw.map (fun i => (i.φ, i.u)) = zLaw := by
  simp only [innerLaw, zLaw, PMF.map_bind, PMF.pure_map, PMF.bind_const]
theorem inner_spans : innerLaw.map (fun i => (i.φ, i.u', i.s, i.u)) = (unif Residues).bind fun φ =>
    (unif (Party → Use.Coins .narrowNoise)).bind fun u' => spansLaw.map fun z => (φ, u', z.1, z.2) := by
  simp only [innerLaw, spansLaw, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  refine congrArg _ (funext fun φ => ?_)
  have e : (testedKey.bind fun s => (unif (Party → Use.Coins .wideNoise)).bind fun u =>
      (unif (Party → Use.Coins .narrowNoise)).bind fun u' => PMF.pure (φ, u', s, u)) =
      testedKey.bind fun s => (unif (Party → Use.Coins .narrowNoise)).bind fun u' =>
        (unif (Party → Use.Coins .wideNoise)).bind fun u => PMF.pure (φ, u', s, u) :=
    congrArg _ (funext fun s => PMF.bind_comm _ _ _)
  rw [e, PMF.bind_comm testedKey]
theorem inner_short : innerLaw.map (fun i => (i.s, i.u, i.φ, i.u')) = testedKey.bind fun s =>
    (unif (Party → Use.Coins .wideNoise)).bind fun u => shortLaw.map fun z => (s, u, z.1, z.2) := by
  simp only [innerLaw, shortLaw, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rw [PMF.bind_comm (unif Residues) testedKey]
  refine congrArg _ (funext fun s => ?_)
  rw [PMF.bind_comm (unif Residues) (unif (Party → Use.Coins .wideNoise))]

variable {n : ℕ} {a L δz δn δ1 δ2 : ℝ} {S : Finset Party} (k : Fin 7) {c : Challenge}
/-- The signers' rounded shares. -/
def Inner.y (i : Inner) (S : Finset Party) (k : Fin 7) : Party → Pair := sharesClear S (nonce (plainBlock i.φ) k) i.u i.u'
/-- The test accepts, and z lies in its room. -/
def Inner.Passes (i : Inner) (S : Finset Party) (k : Fin 7) (c : Challenge) : Prop :=
  accepts i.s i.Γ k c i.φ ∧ ∀ j, |zClear S (nonce (plainBlock i.φ) k) i.u j| ≤ zRoom
theorem inner_passes (hA : AcceptsAt a) (hZ : ZTail n δz) (hn : #S ≤ n) (good : GoodChallenge c) :
    a - δz ≤ chance innerLaw fun i => i.Passes S k c := by
  have sub := chance_or_le innerLaw (fun i => accepts i.s i.Γ k c i.φ) (fun i => i.Passes S k c)
    (fun i => ¬ ∀ j, |zClear S (nonce (plainBlock i.φ) k) i.u j| ≤ zRoom) fun i acc => by
      by_cases zok : ∀ j, |zClear S (nonce (plainBlock i.φ) k) i.u j| ≤ zRoom
      exacts [.inl ⟨acc, zok⟩, .inr zok]
  have ha : a ≤ chance innerLaw fun i => accepts i.s i.Γ k c i.φ := by
    rw [← chance_map innerLaw (fun i => (i.φ, i.s, i.Γ)) (fun x => accepts x.2.1 x.2.2 k c x.1), inner_accept]
    refine (ENNReal.ofReal_le_iff_le_toReal (outer_ne_top _ _)).1
      (le_bind _ _ _ _ fun s hs => le_bind _ _ _ _ fun Γ hΓ => le_trans (hA s hs Γ hΓ k c good) (le_of_eq ?_))
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    rfl
  have hz : chance innerLaw (fun i => ¬ ∀ j, |zClear S (nonce (plainBlock i.φ) k) i.u j| ≤ zRoom) ≤ δz := by
    have e := chance_map innerLaw (fun i => (i.φ, i.u)) (fun x => ∃ j, zRoom < |zClear S (nonce (plainBlock x.1) k) x.2 j|)
    rw [inner_z] at e
    have z := hZ S k hn
    change chance zLaw _ ≤ δz at z
    rw [e] at z
    simpa only [not_forall, not_le] using z
  linarith
theorem outer_le_of {α : Type} {p : PMF α} {E : α → Prop} {δ : ℝ} (h : chance p E ≤ δ) :
    p.toOuterMeasure {x | E x} ≤ .ofReal δ := by
  rw [← ENNReal.ofReal_toReal (outer_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal h
theorem inner_typical (hs : Hint.SpansOften δ1) (hl : Hint.ShortOften n L δ2) (hne : S.Nonempty) (hn : #S ≤ n)
    (good : GoodChallenge c) : chance innerLaw (fun i => ¬ Hint.Typical L S i.s c (i.y S k)) ≤ δ1 + δ2 := by
  refine (chance_or_le innerLaw _ (fun i => ¬ Hint.Spans (∑ j ∈ S, modq (i.y S k j).1) (modq i.s.1))
    (fun i => L < ∑ j, (Hint.rest S i.s c (i.y S k) j : ℝ) ^ 2) fun i nt => ?_).trans (add_le_add ?_ ?_)
  · by_cases sp : Hint.Spans (∑ j ∈ S, modq (i.y S k j).1) (modq i.s.1)
    exacts [.inr (not_le.1 fun le => nt ⟨sp, le⟩), .inl sp]
  · have e := chance_map innerLaw (fun i => (i.φ, i.u', i.s, i.u))
      (fun x => ¬ Hint.Spans (∑ j ∈ S, modq (sharesClear S (nonce (plainBlock x.1) k) x.2.2.2 x.2.1 j).1) (modq x.2.2.1.1))
    refine e.symm.trans_le ?_
    rw [inner_spans]
    refine ENNReal.toReal_le_of_le_ofReal ((chance_nonneg _ _).trans (hs S 0 0 hne))
      (bind_le _ _ _ _ fun φ _ => bind_le _ _ _ _ fun u' _ => ?_)
    rw [PMF.toOuterMeasure_map_apply]
    exact outer_le_of (hs S (nonce (plainBlock φ) k) u' hne)
  · obtain ⟨s₀, hs₀⟩ := testedKey.support_nonempty
    have e := chance_map innerLaw (fun i => (i.s, i.u, i.φ, i.u'))
      (fun x => L < ∑ j, (Hint.rest S x.1 c (sharesClear S (nonce (plainBlock x.2.2.1) k) x.2.1 x.2.2.2) j : ℝ) ^ 2)
    refine e.symm.trans_le ?_
    rw [inner_short]
    refine ENNReal.toReal_le_of_le_ofReal ((chance_nonneg _ _).trans (hl S k s₀ c 0 hne hn hs₀ good))
      (bind_le _ _ _ _ fun s hs' => bind_le _ _ _ _ fun u _ => ?_)
    rw [PMF.toOuterMeasure_map_apply]
    exact outer_le_of (hl S k s c u hne hn hs' good)
/-- A bound X at each good challenge gives X times the chance that the drawn challenge meets R. -/
theorem by_challenge (R : Fin 16 × Challenge → Prop) (E : Challenge → Inner → Prop) {X : ℝ}
    (h : ∀ c, GoodChallenge c → X ≤ chance innerLaw (E c)) :
    chance challengeDraw (fun p => ∃ jc ∈ p, R jc) * X ≤
      chance drawLaw fun d => ∃ jc ∈ d.pick, R jc ∧ E jc.2 ⟨d.φ, d.s, d.Γ, d.u, d.u'⟩ := by
  by_cases hX : X < 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (chance_nonneg _ _) hX.le) (chance_nonneg _ _)
  have e := chance_map drawLaw (fun d => (d.pick, (⟨d.φ, d.s, d.Γ, d.u, d.u'⟩ : Inner)))
    (fun x => ∃ jc ∈ x.1, R jc ∧ E jc.2 x.2)
  refine le_trans ?_ e.le
  rw [drawLaw_pick, chance, chance, ← ENNReal.toReal_ofReal (not_lt.1 hX), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (outer_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun pick => ?_
  rw [Set.indicator_apply]
  split_ifs with h0
  · by_cases hp : pick ∈ challengeDraw.support
    · obtain ⟨jc, hjc, r⟩ := h0
      refine mul_le_mul' le_rfl ?_
      rw [PMF.toOuterMeasure_map_apply]
      refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (outer_ne_top _ _)).2 (h _ (good_of_draw hp hjc))) ?_
      exact MeasureTheory.measure_mono fun i hi => ⟨jc, hjc, r, hi⟩
    · rw [(PMF.apply_eq_zero_iff _ _).2 hp, zero_mul]; exact bot_le
  · rw [zero_mul]; exact bot_le
theorem narrow_draw0 (hN : Tail.NarrowTail0 n δn) (hn : #S ≤ n) :
    chance drawLaw (fun d => ∃ jc ∈ d.pick, jc.1 = 0 ∧
      ¬ ∀ i, |narrowClear S (nonce (plainBlock d.φ) k) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom) ≤ δn := by
  obtain ⟨s₀, hs₀⟩ := testedKey.support_nonempty
  have e := chance_map drawLaw (fun d => (d.s, d.A, d.φ, d.pick, d.u')) (fun x => ∃ jc ∈ x.2.2.2.1, jc.1 = 0 ∧
    ∃ i, narrowRoom < |narrowClear S (nonce (plainBlock x.2.2.1) k) x.2.2.2.2 jc.2 x.1 (_root_.Common.image x.2.1 x.1) i|)
  simp only [not_forall, not_le]
  rw [← e, drawLaw_narrow]
  refine ENNReal.toReal_le_of_le_ofReal ((chance_nonneg _ _).trans (hN S k s₀ 0 hn hs₀))
    (bind_le _ _ _ _ fun s hs => bind_le _ _ _ _ fun A _ => ?_)
  rw [PMF.toOuterMeasure_map_apply]
  exact outer_le_of (hN S k s A hn hs)

/-- The first form: the chance of a good challenge among 16 times a - δz, less the tail of the second part. -/
theorem idealLess_at (h128 : n ≤ 128) (hA : AcceptsAt a) (hZ : ZTail n δz) (hN : NarrowTail n δn) (pos : δz ≤ a) :
    IdealLess n ((1 - (1 - goodShare) ^ 16) * (a - δz) - δn) heavy := by
  intro E t p b hne hn hHas hst
  have sp := splits E t p b hHas hst
  have q0 : 0 ≤ p ^ (t.extra.val + 1) := pow_nonneg hst.1 _
  generalize p ^ (t.extra.val + 1) = q at sp q0 ⊢
  have hB := by_challenge (fun _ => True) (fun c i => i.Passes t.signers b.position c)
    fun c good => inner_passes b.position hA hZ hn good
  have hsome : 1 - (1 - goodShare) ^ 16 ≤ chance challengeDraw fun p => ∃ jc ∈ p, True :=
    (isSome_chance _ challengeDraw_none.le).trans_eq (congrArg _ (funext fun p => by cases p <;> simp))
  have good := chance_sub_le drawLaw
    (fun d => ∃ jc ∈ d.pick, True ∧ Inner.Passes ⟨d.φ, d.s, d.Γ, d.u, d.u'⟩ t.signers b.position jc.2)
    (fun d => ∃ jc ∈ d.pick,
      ¬ ∀ i, |narrowClear t.signers (nonce (plainBlock d.φ) b.position) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom)
    (fun d => ∃ jc ∈ d.pick, 55 < weight (d.response t.signers b.position jc.1 jc.2).h) (fun _ => False)
    (Good t.signers b.position) fun d hd ⟨jc, hjc, _, acc, zok⟩ => by
      obtain ⟨hs, hp⟩ := drawLaw_mem hd
      by_cases nok : ∀ i, |narrowClear t.signers (nonce (plainBlock d.φ) b.position) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom
      · by_cases heavy : 55 < weight (d.response t.signers b.position jc.1 jc.2).h
        · exact .inr (.inr (.inl ⟨jc, hjc, heavy⟩))
        · obtain ⟨r1, r2⟩ := rounds _ _ d jc hne (hn.trans h128) hs (good_of_draw hp hjc) zok nok
          exact .inl ⟨jc, hjc, acc, r1, r2, not_lt.1 heavy⟩
      · exact .inr (.inl ⟨jc, hjc, nok⟩)
  rw [chance_false, heavy_part] at good
  have hnr := narrow_draw b.position hN hn
  have m := mul_le_mul_of_nonneg_right hsome (sub_nonneg.2 pos)
  have lower : (1 - (1 - goodShare) ^ 16) * (a - δz) - δn - heavy t.signers b.position ≤
    chance drawLaw (Good t.signers b.position) := by linarith
  exact ((mul_le_mul_of_nonneg_right lower q0).trans_eq (mul_comm ..)).trans sp
/-- The second form: the hint at rank 0 is light with chance at least 1 - h for typical shares. -/
theorem idealX_at {h : ℝ} (h128 : n ≤ 128) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hA : AcceptsAt a) (hZ : ZTail n δz)
    (hN : Tail.NarrowTail0 n δn) (hHF : HintFactor0 n (Hint.Typical L) h) (hs : Hint.SpansOften δ1)
    (hl : Hint.ShortOften n L δ2) : IdealX n ((1 - h) * (goodShare * (a - δz - (δ1 + δ2))) - δn) := by
  intro E t p b hne hn hHas hst
  have sp := splits E t p b hHas hst
  have q0 : 0 ≤ p ^ (t.extra.val + 1) := pow_nonneg hst.1 _
  generalize p ^ (t.extra.val + 1) = q at sp q0 ⊢
  set S := t.signers
  set k := b.position
  let inner (r : Rest) : Inner := ⟨r.φ, r.s, r.Γ, r.u, r.u'⟩
  let B (r : Rest) : Prop := ∃ jc ∈ r.pick, jc.1 = 0 ∧ (inner r).Passes S k jc.2 ∧ Hint.Typical L S r.s jc.2 ((inner r).y S k)
  let H (r : Rest) (x : Mat × (Party → Vec 6 Fq)) : Prop := ∃ jc ∈ r.pick,
    55 < weight (responseClear S x.1 r.s ((inner r).y S k) x.2 jc.1 jc.2).h
  have fac := factor (B := B) (H := H) h0 h1 fun r hr ⟨jc, hjc, j0, _, ty⟩ => by
    obtain ⟨hs', hp⟩ := restLaw_mem hr
    refine le_trans (MeasureTheory.measure_mono fun x ⟨jc', hjc', w⟩ => ?_)
      (hHF S r.s jc.2 ((inner r).y S k) hne hn hs' (good_of_draw hp hjc) ty)
    obtain rfl : jc = jc' := Option.mem_unique hjc hjc'
    rwa [j0] at w
  have good := chance_or_le drawLaw
    (fun d => B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ ∧ ¬ H ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ (d.A, d.P))
    (fun d => Good S k d ∨ d ∉ drawLaw.support) (fun d => ∃ jc ∈ d.pick, jc.1 = 0 ∧
      ¬ ∀ i, |narrowClear S (nonce (plainBlock d.φ) k) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom)
    fun d ⟨⟨jc, hjc, j0, ⟨acc, zok⟩, _⟩, light⟩ => by
      by_cases hd : d ∈ drawLaw.support
      · obtain ⟨hs', hp⟩ := drawLaw_mem hd
        by_cases nok : ∀ i, |narrowClear S (nonce (plainBlock d.φ) k) d.u' jc.2 d.s (_root_.Common.image d.A d.s) i| ≤ narrowRoom
        · obtain ⟨r1, r2⟩ := rounds S k d jc hne (hn.trans h128) hs' (good_of_draw hp hjc) zok nok
          exact .inl (.inl ⟨jc, hjc, acc, r1, r2, not_lt.1 fun heavy => light ⟨jc, hjc, heavy⟩⟩)
        · exact .inr ⟨jc, hjc, j0, nok⟩
      · exact .inl (.inr hd)
  have supp := chance_sub_le drawLaw (fun d => Good S k d ∨ d ∉ drawLaw.support) (fun _ => False) (fun _ => False)
    (fun _ => False) (Good S k) fun d hd h => .inl (h.resolve_right (not_not.2 hd))
  rw [chance_false] at supp
  have hB : chance challengeDraw (fun p => ∃ jc ∈ p, jc.1 = 0) * (a - δz - (δ1 + δ2)) ≤
      chance drawLaw fun d => B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ :=
    by_challenge (·.1 = 0) (fun c i => i.Passes S k c ∧ Hint.Typical L S i.s c (i.y S k)) fun c good => by
      have one := inner_passes k hA hZ hn good
      have two := inner_typical k hs hl hne hn good
      have three := chance_or_le innerLaw (fun i => i.Passes S k c)
        (fun i => i.Passes S k c ∧ Hint.Typical L S i.s c (i.y S k)) (fun i => ¬ Hint.Typical L S i.s c (i.y S k))
        fun i ok => (Classical.em _).imp_left fun ty => ⟨ok, ty⟩
      linarith
  rw [chance, rank0_chance, ENNReal.toReal_ofReal goodShare_nonneg] at hB
  have hnr := narrow_draw0 k hN hn
  have hf := mul_le_mul_of_nonneg_left hB (sub_nonneg.2 h1)
  have hG : (1 - h) * (goodShare * (a - δz - (δ1 + δ2))) - δn ≤ chance drawLaw (Good S k) := by linarith
  exact (mul_le_mul_of_nonneg_right hG q0).trans ((mul_comm _ _).trans_le sp)
end Graupel.Luck.Ideal
