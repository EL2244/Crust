import Ml87.Glaze.Joined.Proof.Figures.OneCheater
-- A copy of `Glaze.Joined.Proof.Figures.Covered` at the constants of ML-DSA-87.
/-! # The cheaters' totals lie below the covering measure -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Function JointTest Glaze.Game.Qty
open Finset hiding image
open Pingo.Squares (err)
open scoped ENNReal NNReal RealInnerProductSpace
variable {L : Line} {R : Rotation} {b b' τ c : ℝ} {H : ℕ → ℝ → ℝ}

/-- Key and direction on the real scale, with the sign of the side. -/
def keyVec (L : Line) (σ : ℤ) (x : Entry) (c : Chal) : Vec 257 := (-σ : ℝ) • Gap.cutKey L x.κ c
def dirVec (x : Entry) : Vec 257 := WithLp.toLp 2 fun t => x.a t / (x.d * 2 ^ 12)
theorem le_of_sq_le_sq₀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := (sq_le_sq₀ ha hb).1 h
theorem norm_mem (h : L ∈ lines) (hb : Scales L b b') {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : Entry} {w : Twist R} {ch : Chal} (p : x.InRange L w ch) :
    ‖keyVec L σ x ch‖ * ‖dirVec x‖ ∈ Set.Icc b' b := by
  obtain ⟨-, ⟨d1, -⟩, ⟨a1, a2⟩, r, -⟩ := p
  obtain ⟨-, ⟨b1, -⟩, ⟨s1, -⟩, ⟨B1, -⟩, -⟩ := facts h
  have S : 0 < L.scale := by linarith
  have d0 : (0 : ℝ) < x.d := Nat.cast_pos.2 d1
  have b1 : (42000 : ℝ) ≤ L.b := by exact_mod_cast b1
  have n : ‖keyVec L σ x ch‖ = ‖Gap.cutKey L x.κ ch‖ := by rcases hσ with rfl | rfl <;> simp [keyVec, norm_smul]
  obtain ⟨k1, k2⟩ := Gap.cutKey_norm h (sub_nonneg.1 r)
  have k3 : (L.b - 2) / L.scale ≤ ‖Gap.cutKey L x.κ ch‖ := by
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le r
    have hm' : (L.b : ℝ) ^ 2 - ∑ t, ((polyMul (selfAdjoint x.κ) ch t : ℤ) : ℝ) ^ 2 = m := by exact_mod_cast hm
    have u : (m : ℝ) ≤ Nat.sqrt m ^ 2 + 2 * Nat.sqrt m := by have := Nat.lt_succ_sqrt' m; exact_mod_cast (by nlinarith : m ≤ Nat.sqrt m ^ 2 + 2 * Nat.sqrt m)
    have v : (Nat.sqrt m : ℝ) ^ 2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
    have z : 0 ≤ ∑ t, ((polyMul (selfAdjoint x.κ) ch t : ℤ) : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have y : (Nat.sqrt m : ℝ) ≤ L.b := le_of_sq_le_sq₀ (by positivity) (by linarith) (by linarith)
    refine le_of_sq_le_sq₀ (div_nonneg (by linarith) S.le) (norm_nonneg _) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Gap.cutKey, Gap.keyInt, Fin.snoc_castSucc, Fin.snoc_last, div_pow, ← sum_div, ← add_div, show L.b ^ 2 - _ = (m : ℤ) from hm, Int.sqrt_natCast, Int.cast_natCast]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have e : ‖dirVec x‖ ^ 2 = (∑ t, x.a t ^ 2 : ℤ) / (x.d * 2 ^ 12) ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, dirVec, div_pow, ← sum_div, Int.cast_sum, Int.cast_pow]
  have a1 := (Int.cast_le (R := ℝ)).2 a1.le; have a2 := (Int.cast_le (R := ℝ)).2 a2
  generalize ((∑ t, x.a t ^ 2 : ℤ) : ℝ) = q at *
  push_cast at a1 a2
  have u1 : ‖dirVec x‖ ≤ 4101 / 4096 := le_of_sq_le_sq₀ (norm_nonneg _) (by norm_num) (by rw [e, div_le_iff₀ (by positivity)]; nlinarith)
  have u2 : 4084.9 / 4096 ≤ ‖dirVec x‖ := le_of_sq_le_sq₀ (by norm_num) (norm_nonneg _) (by rw [e, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x.d : ℝ)])
  rw [n, mul_comm]
  exact ⟨hb.2.2.trans (mul_le_mul u2 k3 (div_nonneg (by linarith) S.le) (norm_nonneg _)), (mul_le_mul u1 k1 (norm_nonneg _) (by norm_num)).trans hb.1⟩
/-- The inner product of the relation is the one with the computed matrix, plus the errors of the last rounding. -/
theorem split (σ : ℤ) (x : Entry) (ch : Chal) (w : Turn R) :
    ⟪keyVec L σ x ch, R.mean w.word (dirVec x)⟫ + ∑ i, ∑ t, keyVec L σ x ch i * dirVec x t / 2 ^ 13 * err (2 ^ 27) (R.computed w.word i t) (w.coins i t) =
    -σ * (∑ i, Gap.keyInt L x.κ ch i * ∑ t, w.rounded i t * x.a t : ℤ) / (x.d * 2 ^ 25 * L.scale) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Rotation.mean, keyVec, Gap.cutKey, PiLp.smul_apply, smul_eq_mul, dirVec, err, Turn.rounded, Int.cast_sum,
    Int.cast_mul, mul_sum, sum_mul, sum_div, ← sum_add_distrib, Nat.cast_pow, Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  ring
theorem score_le (h : L ∈ lines) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (X r : ℤ) {d : ℕ} (d1 : 1 ≤ d) (r0 : 0 ≤ r) (r1 : r ≤ 24163) :
    (σ * (L.C - L.m₀ * r * ((X + 2 ^ 19 * d) / (2 ^ 20 * d)) - L.m₁ * r ^ 2) + L.slack : ℤ) * unit ≤ σ * (L.C * unit) + (L.slack + 12082 * L.m₀) * unit +
      (r / 1024 * (-σ * X / (d * 2 ^ 25 * L.scale)) - σ * L.t * (r / 1024) ^ 2 / 2) := by
  obtain ⟨⟨m1, -⟩, -, ⟨s1, -⟩, -, -, -, mu, -⟩ := facts h
  have S : 0 < L.scale := by linarith
  have d0 : (0 : ℤ) < 2 ^ 20 * d := by positivity
  have d0' : (0 : ℝ) < d := Nat.cast_pos.2 d1
  have n1 := Int.ediv_mul_le (X + 2 ^ 19 * d) d0.ne'
  have n2 := Int.lt_ediv_add_one_mul_self (X + 2 ^ 19 * d) d0
  generalize (X + 2 ^ 19 * d) / (2 ^ 20 * d) = n at *
  have n1 := (Int.cast_le (R := ℝ)).2 n1; have n2 := (Int.cast_le (R := ℝ)).2 n2.le
  push_cast at n1 n2
  have q1 : n - X / (2 ^ 20 * d) ≤ (1 / 2 : ℝ) := by rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; linarith
  have q2 : X / (2 ^ 20 * d) - n ≤ (1 / 2 : ℝ) := by rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
  have r0 : (0 : ℝ) ≤ r := by exact_mod_cast r0
  have r1 : (r : ℝ) ≤ 24163 := by exact_mod_cast r1
  have u0 := unit_pos
  have e : r / 1024 * (-σ * X / (d * 2 ^ 25 * L.scale)) = -σ * (L.m₀ * r * unit * (X / (2 ^ 20 * d))) := by
    rw [show L.m₀ * r * unit = r / (2 ^ 15 * L.scale) by rw [eq_div_iff (by positivity)]; linear_combination r * mu]
    field_simp; ring
  have p0 : 0 ≤ L.m₀ * r * unit := by positivity
  have p1 : L.m₀ * r * unit ≤ L.m₀ * 24163 * unit := by gcongr
  have p2 : 0 ≤ L.m₀ * unit := by positivity
  have q1 := mul_le_mul_of_nonneg_left q1 p0
  have q2 := mul_le_mul_of_nonneg_left q2 p0
  rw [e, Line.t]
  rcases hσ with rfl | rfl <;> (push_cast; linarith)

variable {ι : Type} {e : ι → Option Entry} {ω : ι → Twist R} {ch : Chal} {l : ι} {x : Entry}
theorem scores_eq (hx : e l = some x) : scores L e ω ch l = (fun r => x.score L (ω l) ch r) '' Set.Icc (lowEnd (x.shell (ω l))) (highEnd (x.shell (ω l))) := by
  ext y; simp [scores, hx, eq_comm]
theorem scores_facts (hx : e l = some x) : (scores L e ω ch l).Finite ∧ (scores L e ω ch l).Nonempty := by
  have s := shell_lt (x.j + (ω l).2.1) (x.j' + (ω l).2.2)
  rw [scores_eq hx]
  refine ⟨(Set.finite_Icc ..).image _, (Set.nonempty_Icc.2 ?_).image _⟩
  rw [Entry.shell, (tables _ s).1, (tables _ s).2]
  exact (by decide +kernel : ∀ s < 63, (lowTable.getD s 0 : ℤ) ≤ highTable.getD s 0) _ s
/-- A cheater's extreme score on one side, in nats. -/
def side (L : Line) (ch : Chal) (σ : ℤ) (e : Option Entry) (w : Twist R) : ℝ :=
  (σ * (if σ = 1 then sSup (scores L (fun _ : Unit => e) (fun _ => w) ch ()) else sInf (scores L (fun _ : Unit => e) (fun _ => w) ch ())) + L.slack : ℤ) * unit
theorem side_below (hR : R.NearHaar) (h : L ∈ lines) (hb : Scales L b b') (hH : Majors b b' τ c H) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ ≤ σ * L.t) (hc : c ≤ 0.08 + σ * 0.08)
    {w₀ : Twist R} (p : x.InRange L w₀ ch) : Below Mono (twisting R) (side L ch σ (some x)) (cover (σ * (L.C * unit) + margin L b) b c H) := fun F hF => by
  obtain ⟨-, -, -, ⟨B1, -⟩, ⟨t1, t2⟩, -⟩ := facts h
  have hH' : Majors b b' (σ * L.t) c H := ⟨hH.meas, hH.size, fun s hs r hr β hβ u hu => le_trans (by nlinarith [sq_nonneg r]) (hH.le s hs r hr β hβ u hu)⟩
  rw [margin, ← add_assoc]
  refine (mean_mono _ fun w _ => hF.le ?_).trans (one_real hR (keyVec L σ x ch) (dirVec x) (by linarith [hb.1]) (norm_mem h hb hσ p)
    (by rcases hσ with rfl | rfl <;> (push_cast at hc ⊢; constructor <;> linarith)) hH' x.j x.j' _ F hF)
  have s := shell_lt (x.j + w.2.1) (x.j' + w.2.2)
  obtain ⟨f1, f2⟩ := scores_facts (L := L) (e := fun _ : Unit => some x) (ω := fun _ => w) (ch := ch) (l := ()) rfl
  obtain ⟨r, hr, er⟩ : (if σ = 1 then sSup (scores L (fun _ : Unit => some x) (fun _ => w) ch ()) else sInf (scores L (fun _ : Unit => some x) (fun _ => w) ch ())) ∈
      (fun r => x.score L w ch r) '' Set.Icc (lowEnd (x.shell w)) (highEnd (x.shell w)) := by
    rw [← scores_eq (e := fun _ : Unit => some x) (ω := fun _ => w) (l := ()) rfl]
    split_ifs
    exacts [f2.csSup_mem f1, f2.csInf_mem f1]
  rw [Entry.shell, (tables _ s).1, (tables _ s).2] at hr
  have top := (by decide +kernel : ∀ s < 63, (highTable.getD s 0 : ℤ) ≤ 24163) _ s
  rw [side, ← er, split]
  refine (score_le h hσ _ r p.2.1.1 ((Nat.cast_nonneg _).trans hr.1) (hr.2.trans top)).trans (add_le_add le_rfl (le_best ⟨?_, ?_⟩ _))
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hr.1) (by norm_num)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hr.2) (by norm_num)
theorem sides (hR : R.NearHaar) (h : L ∈ lines) (hb : Scales L b b') (hH : Majors b b' τ c H) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ ≤ σ * L.t) (hc : c ≤ 0.08 + σ * 0.08)
    (C : Finset (Party L.toRow)) (e : Party L.toRow → Option Entry) (ch : Chal) {F : ℝ → ℝ} (hF : Mono F) :
    mean (tossed _ R) (fun ω => ind (Provable L C e ω ch) * .ofReal (F (∑ l ∈ C, side L ch σ (e l) (ω l)))) ≤
      ∫⁻ y, .ofReal (F (∑ i, y i)) ∂Measure.pi fun _ : Fin #C => cover (σ * (L.C * unit) + margin L b) b c H := by
  by_cases p : ∃ ω : Party L.toRow → Twist R, Provable L C e ω ch
  swap
  · exact (mean_le _ fun ω _ => by rw [ind_neg fun q => p ⟨ω, q⟩, zero_mul]).trans zero_le
  obtain ⟨ω₀, p⟩ := p
  have := hH.finite (σ * (L.C * unit) + margin L b)
  set μ := cover (σ * (L.C * unit) + margin L b) b c H
  have : ∀ n, SFinite (power μ n) := fun n => by unfold power; infer_instance
  refine (mean_mono _ fun ω _ => mul_le_of_le_one_left' (ind_le_one _)).trans
    ((below_sum Mono.shift Mono.meas (redraws_indep _) (fun l => side L ch σ (e l)) (fun _ => μ) (fun s => power μ #s)
      (power_zero _) (fun i s hi => by rw [card_insert_of_notMem hi, power_succ]) C (fun l hl => ?_) F hF).trans_eq
      (lintegral_map hF.meas.ennreal_ofReal (by fun_prop)))
  obtain ⟨x, hx, q⟩ := p l hl
  rw [Option.mem_def.1 hx]
  exact side_below hR h hb hH hσ hτ hc q
/-- **Lemma W3** of proofs/glaze-shaped.md. -/
theorem covered : Covered := by
  intro R hR L h b b' τ c H hb hH C e ch F hF
  constructor <;> intro hτ hc
  · have := sides hR h hb hH (σ := 1) (.inl rfl) (by simpa using hτ) (by push_cast; linarith) C e ch hF
    simp only [Int.cast_one, one_mul] at this
    refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) this
    congr 3
    simp only [side, most, if_true, one_mul, ← sum_mul, ← Int.cast_sum]
    rfl
  · have := sides hR h hb hH (σ := -1) (.inr rfl) (by simpa using hτ) (by push_cast; linarith) C e ch hF
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at this
    refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) this
    congr 3
    simp only [side, least, if_neg (show (-1 : ℤ) ≠ 1 by decide), neg_one_mul, ← sum_mul, ← Int.cast_sum, ← neg_mul, ← Int.cast_neg, ← sum_neg_distrib, neg_sub', sub_neg_eq_add]
    rfl

end Glaze.Game.Joined.Qty
