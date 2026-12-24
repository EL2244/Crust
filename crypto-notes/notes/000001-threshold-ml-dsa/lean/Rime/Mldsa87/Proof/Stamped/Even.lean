import Common.Hops.Proof.RenyiBase
import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.EvenSplit
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Rime.Mldsa87.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type} {a : ℝ}
attribute [local irreducible] accept narrow low bare outer shareOf
def mom (a : ℝ) : ℝ≥0∞ := moment a maskLaw (unif _) 1
theorem mom_ne_top (ha : 1 < a) : mom a ≠ ⊤ := by
  rw [mom, moment, tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun v _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (PMF.apply_ne_top _ _))
    (ENNReal.rpow_ne_top_of_ne_zero ?_ (PMF.apply_ne_top _ _))) ENNReal.one_ne_top
  exact (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype v)
theorem one_le_mom (ha : 1 < a) : 1 ≤ mom a := by
  have := subadd ha maskLaw (unif (Vec 7 Fq)) (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  simpa only [PMF.tsum_coe, ENNReal.one_rpow, mul_one, mom, moment, Pi.one_apply] using this
theorem moment_on (ha : 1 < a) (P P' : PMF β) {w w' : β → ℝ≥0∞} (h : ∀ b ∈ P.support, w b ≤ w' b) :
    moment a P P' w ≤ moment a P P' w' := ENNReal.tsum_le_tsum fun b => by
  by_cases hb : b ∈ P.support
  · exact mul_le_mul_right (h b hb) _
  · rw [(PMF.apply_eq_zero_iff P b).2 hb, ENNReal.zero_rpow_of_pos (by linarith), zero_mul, zero_mul, zero_mul]
theorem avg_le_const (P : PMF β) {f : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b ∈ P.support, f b ≤ c) : avg P f ≤ c :=
  (avg_le_avg P h).trans (by simp only [avg, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, le_refl])
theorem law_eq {z : Low ρ W} (h : isMk z = false) (b b' : Bool) : z.law b = z.law b' := by cases z <;> first | rfl | cases h
theorem lazyT_same {p : L ρ W α} (h : Law.Calls isMk p 0) (b b' : Bool) (T) : lazyT (Low.law b) p T = lazyT (Low.law b') p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact bind_congr_on fun x hx => ih x (h x hx) T
  | ask z k ih =>
    have hz : isMk z = false := by simpa using h.1
    have hk (v) : Law.Calls isMk (k v) 0 := by simpa using h.2 v
    cases e : T z with
    | some v => rw [lazyT_ask_some k e, lazyT_ask_some k e, ih v (hk v)]
    | none => simp only [lazyT_ask_none k e, law_eq hz b b', ih _ (hk _)]
theorem moment_calls (ha : 1 < a) {p : L ρ W α} {b : ℕ} (h : Law.Calls isMk p b) (T) :
    moment a (lazyT (Low.law false) p T) (lazyT (Low.law true) p T) 1 ≤ mom a ^ b := by
  induction p generalizing T b with
  | ret x => rw [lazyT_ret, lazyT_ret, moment_self ha, avg_pure]; exact one_le_pow₀ (one_le_mom ha)
  | draw q k ih =>
    refine (moment_bind ha ..).trans ?_
    rw [moment_self ha]; exact avg_le_const _ fun x hx => ih x (h x hx) T
  | ask z k ih =>
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some k e, lazyT_ask_some k e]
      exact (ih v (h.2 v) T).trans (pow_le_pow_right₀ (one_le_mom ha) (Nat.sub_le ..))
    | none =>
      rw [lazyT_ask_none k e, lazyT_ask_none k e]
      refine (moment_bind ha ..).trans ((moment_mono _ _ _ fun v => ih v (h.2 v) _).trans ?_)
      cases hz : isMk z with
      | false => rw [law_eq hz false true, moment_self ha]; exact avg_le_const _ fun _ _ => by simp
      | true =>
        have h1 : 1 ≤ b := by simpa [hz] using h.1
        rw [moment_const]
        cases z <;> try cases hz
        exact le_of_eq (show mom a * mom a ^ (b - 1) = _ by rw [← pow_succ', Nat.sub_add_cancel h1])
theorem reads_inner (i S c lab v) : Reads ρ.n (inner (W := W) i S c lab v) :=
  ⟨fun _ => Law.calls_map.2 (Law.calls_mono (calls_each (n := 1) fun _ => calls_ite (calls_one _) trivial) (by omega)),
    fun K => leaves_map _ fun _ => .refl K⟩
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key)
theorem reads_share {μ : Masking ρ W} {b : ℕ} (h : ∀ i S c lab v, Reads b (μ i S c lab v)) (t ct X u j d ch) :
    Reads b (share (masked μ) i E k t ct X u j d ch) :=
  .ite (((Calm.look _).toReads.bind fun _ => (h ..).map some).mono (by omega)) (.pure _ _)
theorem reads_shares {μ : Masking ρ W} {b : ℕ} (h : ∀ i S c lab v, Reads b (μ i S c lab v)) (t ct d p X u) :
    Reads (ρ.K * b) (shares i E k μ t ct d p X u) := .each fun j => by
  cases p j with
  | none => exact .pure _ _
  | some x => rw [Option.elim_some]; exact reads_share i E k h t ct X (u j) j (d j) x.c
theorem reads_answers {μ : Masking ρ W} {b : ℕ} (h : ∀ i S c lab v, Reads b (μ i S c lab v)) (t total D mu ct d) :
    Reads (ρ.K * b) (answers (masked μ) g i E k t total D mu ct d) :=
  ((Calm.each fun j => .look (.offset D mu j)).toReads.bind fun _ => (Calm.onF _).toReads.bind fun p =>
    (Calm.look (.challenges ct (cts p))).toReads.bind fun X => (Calm.up (calls_sample _)).toReads.bind fun u =>
    (reads_shares i E k h t ct d p X u).bind (b' := 0) fun _ => .pure _ _).mono (by omega)
theorem reads_rest {μ : Masking ρ W} {b : ℕ} (h : ∀ i S c lab v, Reads b (μ i S c lab v)) (room s t c e) :
    Reads (ρ.K * b) (rest g i E k room μ s t c e) :=
  .ite (((Calm.each fun j => .look (.digits e.D e.mu j)).toReads.bind (b' := ρ.K * b) fun _ => .ite
    (((Calm.up (calls_sample _)).toReads.bind (b' := ρ.K * b) fun _ => .ite (.pure _ _)
      ((reads_answers g i E k h ..).bind (b' := 0) fun _ => .pure _ _)).mono (by omega)) (.pure _ _)).mono (by omega)) (.pure _ _)
def charge (a : ℝ) (s : State ρ W × Tb ρ W) : ℝ := Real.log (maskMoment a) * ((ρ.K * ρ.n : ℕ) * s.1.kept.signed.length)
theorem one_le_mask (ha : 1 < a) : 1 ≤ maskMoment a :=
  (ENNReal.toReal_le_toReal ENNReal.one_ne_top (mom_ne_top ha)).2 (one_le_mom ha)
theorem weight (ha : 1 < a) (b : ℕ) : mom a ^ b * .ofReal (Real.exp (-(Real.log (maskMoment a) * b))) = 1 := by
  have p : 0 < maskMoment a := one_pos.trans_le (one_le_mask ha)
  rw [Real.exp_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log p, ENNReal.ofReal_inv_of_pos (pow_pos p b),
    ENNReal.ofReal_pow p.le, show ENNReal.ofReal (maskMoment a) = mom a from ENNReal.ofReal_toReal (mom_ne_top ha)]
  exact ENNReal.mul_inv_cancel (pow_ne_zero _ (one_pos.trans_le (one_le_mom ha)).ne') (ENNReal.pow_ne_top (mom_ne_top ha))
theorem moment_host (ha : 1 < a) (C' : PieceSet (Gs ρ W)) (x) (s : State ρ W × Tb ρ W) :
    moment a (hostL C' false inner x s) (hostL C' true inner x s) (fun r => .ofReal (Real.exp (charge a s - charge a r.2))) ≤ 1 := by
  refine (moment_map ha ..).trans ?_
  obtain ⟨p, -, e, c, l⟩ | ⟨G, i, E, k, room, l, t, c, sd, ctr, ctx, M, φ, -, hφ, -, e⟩ := answer_split C' x s.1
  · rw [e, lazyT_same c false true, moment_self ha]
    exact avg_le_const _ fun r hr => by simp [charge, (leaves_of_path l r hr).1.1]
  · rw [show answer C' (masked inner) x s.1 = _ from e inner s.1.kept.sent, lazyT_map, lazyT_map]
    refine (moment_map ha ..).trans ?_
    simp only [signing, run_bind, lazyT_bind, charge, (hφ _).1]
    refine (moment_bind ha ..).trans ?_
    rw [lazyT_same ((calm_opening G t c sd ctr ctx M).calls _) false true, moment_self ha]
    refine avg_le_const _ fun r hr => ?_
    have l₁ := (leaves_of_path ((calm_opening G t c sd ctr ctx M).later _) r hr).1
    have R := reads_rest G i E k reads_inner room l t c
    generalize rest G i E k room inner l t c = p at R ⊢
    cases r.1.1 with
    | some e =>
      replace R := R e
      rw [Option.elim_some]
      refine (moment_on ha _ _ (w' := fun _ => .ofReal (Real.exp (-(Real.log (maskMoment a) * (ρ.K * ρ.n : ℕ))))) fun y hy => ?_).trans ?_
      · rw [(leaves_of_path (R.later _) y hy).1, Kept.sign, List.length_cons, l₁]
        exact le_of_eq (congrArg _ (congrArg _ (by simp only [Kept.put]; push_cast; ring)))
      · rw [moment_const, ← weight ha (ρ.K * ρ.n)]; exact mul_le_mul_left (moment_calls ha (R.calls _) _) _
    | none => rw [Option.elim_none, run_pure, lazyT_pure, lazyT_pure, moment_self ha, avg_pure, l₁]; simp [Kept.put]
theorem chance_nonneg' {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (A : I → Prog Q R α) : 0 ≤ Γ.chance A :=
  ENNReal.toReal_nonneg
theorem _root_.Rime.Mldsa87.Share.evens (T : Tools) : Evens := by
  intro ρ W C' B _ a ha
  have p : 0 < maskMoment a := one_pos.trans_le (one_le_mask ha)
  have θ : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  have θ' : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Real.rpow_nonneg (chance_nonneg' _ _) _)),
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (chance_nonneg' _ _) θ.le,
    valued_stored C' T, valued_stored C' T, lazyT_same begin_calls false true]
  have f : finL (ρ := ρ) (W := W) false = finL true := by
    funext o s; simp only [finL, lazy_eq_map, lazyT_same (final_calls o s.1) false true]
  refine le_trans ?_ (mul_le_mul_right ((T.renyi a ha).2.2.2.1 _ _ _ _ θ θ') _)
  rw [avg, avg, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ (lazyT (Low.law true) (begin : L ρ W _) fun _ => none).support
  swap; · rw [(PMF.apply_eq_zero_iff _ y).2 hy]; simp
  rw [mul_left_comm, f]
  refine mul_le_mul_right ((((T.renyi a ha).2.2.2.2 _ _ _ _ _ _ (charge a) (fun s => InvT s.1 s.2) (fun x s h r hr => ?_)
    (fun x s _ => moment_host ha C' x s) _ (B y.1.1) (y.1.2, y.2) (fun _ _ => PMF.coe_le_one _ _) (invT_begin y hy)).2
    (Real.log (maskMoment a) * drawn ρ W) fun t ht => ?_).trans (le_of_eq ?_)) _
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact invT_answer keeps_inner C' x h r' hr'
  · have l := Real.log_nonneg (one_le_mask ha)
    have : ((ρ.K * ρ.n : ℕ) * t.1.kept.signed.length : ℝ) ≤ drawn ρ W := by
      exact_mod_cast (Nat.mul_le_mul_left _ ht.1.counts.2.1).trans (le_of_eq (by rw [drawn]; ring))
    exact (sub_le_self _ (by unfold charge; positivity)).trans (mul_le_mul_of_nonneg_left this l)
  · rw [Real.rpow_def_of_pos p, mul_div_assoc]; rfl
end Rime.Mldsa87.Share.Mk
