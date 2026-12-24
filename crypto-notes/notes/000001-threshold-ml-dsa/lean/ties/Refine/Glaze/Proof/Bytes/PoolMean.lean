import Refine.Glaze.Proof.Bytes.PoolTable
/-! # The mean, with the streams of Pool1 -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}
open scoped ENNReal
variable (cl : (z : Y.Point) → Place.spots (.inl z) ≠ [] → Cell z)

abbrev Twice (Y : Setup) : Y.Point ⊕ Idx Y → Type := Two (Streams.Hashes₅ Y.N) fun _ => Pre Y
instance (y : Y.Point ⊕ Idx Y) : MeasurableSpace (Twice Y y) := ⊤
instance (y : Y.Point ⊕ Idx Y) : DiscreteMeasurableSpace (Twice Y y) := ⟨fun _ => trivial⟩
instance (y : Y.Point ⊕ Idx Y) : Countable (Twice Y y) := by cases y <;> infer_instance
def twice (p : (Idx Y → Tape₇ Y) × Y.Tables) : (y : Y.Point ⊕ Idx Y) → Twice Y y | .inl z => put p.1 p.2 z | .inr x => (p.1 x).pre
theorem measurable_twice : Measurable (twice (Y := Y)) := Measurable.of_eval fun y => by
  rcases y with z | x
  · exact (measurable_pi_apply z).comp measurable_put
  · have m : Measurable fun p : (Idx Y → Tape₇ Y) × Y.Tables => p.1 x := (measurable_pi_apply _).comp measurable_fst
    exact fun E _ => m (show MeasurableSet ((fun t : Tape₇ Y => t.pre) ⁻¹' E) from trivial)
def upL (p : OnPoints Y α) : Prog (Y.Point ⊕ Idx Y) (Twice Y) α := p.via fun z => call (R := Twice Y) (.inl z)
def hostL : (y : Common.Threshold.Move Y.S ⊕ Idx Y) → Config Y.S →
    Prog (Y.Point ⊕ Idx Y) (Twice Y) (Two Common.Threshold.Move.Reply (fun _ => Pre Y) y × Config Y.S)
  | .inl x, c => upL (Y.model.answer x c)
  | .inr z, c => (·, c) <$> call (R := Twice Y) (.inr z)
theorem fixed_upL (p) (q : OnPoints Y α) : fixed (twice p) (upL q) = fixed (put p.1 p.2) q := fixed_through (fun _ => rfl) q
theorem fixed_hostL (p) (R : Taping Y α) : ∀ c,
    fixed (twice p) (R.serve hostL c) = fixed (put p.1 p.2) ((R.via (ansT fun z => (p.1 z).pre)).serve Y.model.answer c) := by
  induction R with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun c => congrArg q.bind (funext fun b => ih b c)
  | ask y k ih =>
    intro c
    have : fixed (twice p) (hostL y c) = fixed (put p.1 p.2) ((ansT (fun z => (p.1 z).pre) y).serve Y.model.answer c) := by
      rcases y with x | z
      exacts [(fixed_upL ..).trans (by rw [ansT, Common.serve_call]), rfl]
    refine (fix_bind _ (hostL y c) _).trans ?_
    rw [this, show (Prog.ask y k).via (ansT fun z => (p.1 z).pre) = ansT _ y >>= fun r => (k r).via (ansT _) from rfl, Common.serve_seq, fix_bind]
    exact congrArg _ (funext fun r => ih _ _)
theorem measurable_run [DryEar Y] (K : Funs Y) (A : Reader Y) (x c) : Measurable fun p : (Idx Y → Tape₇ Y) × Y.Tables => fixed (put p.1 p.2)
    ((toModel K (heeding K (filled fun x => (A x).via (ansPool fun z => (p.1 z).pre))) x).serve Y.model.answer c >>= fun r => Y.model.unapproved 0 r.1 r.2) True := by
  convert (measurable_fixed ((taping K.φ x.1.1 (A x)).serve hostL c >>= fun r => upL (Y.model.unapproved 0 r.1 r.2)) True).comp
    measurable_twice using 2 with p
  simp only [Function.comp, fix_bind, fixed_hostL, fixed_upL, taping_ans]
theorem measurable_game [DryEar Y] (K : Funs Y) (A : Reader Y) : Measurable fun p : (Idx Y → Tape₇ Y) × Y.Tables => fixed (put p.1 p.2)
    (Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled fun x => (A x).via (ansPool fun z => (p.1 z).pre))))) True := by
  convert (measurable_fixed (upL Y.S.setup >>= fun d => (taping K.φ d.1.1 (A (inputOf (S := Y.S) Y.C d))).serve hostL
    ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>= fun r => upL (Y.model.unapproved 0 r.1 r.2)) True).comp measurable_twice using 2 with p
  simp only [Function.comp, game_eq, fix_bind, fixed_hostL, fixed_upL, ← taping_ans K A _ (inputOf (S := Y.S) Y.C _)]
  rfl
theorem lintegral_bind_apply {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : PMF β) (F : Ω → β → PMF Prop) (m : ∀ d, Measurable fun ω => F ω d True) :
    ∫⁻ ω, p.bind (F ω) True ∂μ = ∑' d : p.support, p d * ∫⁻ ω, F ω d True ∂μ := by
  haveI := p.support_countable.to_subtype
  rw [← funext fun d : p.support => lintegral_const_mul (μ := μ) (p d) (m d), ← lintegral_tsum fun d => ((m _).const_mul _).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [PMF.bind_apply]
  exact (tsum_subtype_eq_of_support_subset (s := p.support) fun d hd z => hd (by simp only [z, zero_mul])).symm
theorem game_hop [DryEar Y] (a : Apart₆ Y) (K : Funs Y) (A : Reader Y) {q} (hq : ∀ x, Common.Law.Calls Sum.isLeft (A x) q) (g : Y.Tables) :
    ∫⁻ τ, fixed (put τ g) (Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled fun x => (A x).via (ansPool fun z => (τ z).pre))))) True
      ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => streamLaw Y) ≤
    ∫⁻ τ, fixed (put τ g) (Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled A)))) True ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => apartLaw Y) +
      q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  have mput : Measurable fun τ : Idx Y → Tape₇ Y => put τ g := measurable_put.comp (measurable_id.prodMk measurable_const)
  have setup (τ) : fixed (put τ g) Y.S.setup = fixed g Y.S.setup := (setup_law _).trans (setup_law _).symm
  let run (B : Adversary Y.S (Forgery (types Y.G))) (d : (Public × Pair) × (Party Y.ρ → Y.S.State) × Ideal Y.G) : OnPoints Y Prop :=
    (B (inputOf (S := Y.S) Y.C d)).serve Y.model.answer ⟨⟨d.1, Y.C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>= fun r => Y.model.unapproved 0 r.1 r.2
  have split (μ : Measure (Idx Y → Tape₇ Y)) (B : (Idx Y → Tape₇ Y) → Adversary Y.S (Forgery (types Y.G)))
      (m : ∀ d, Measurable fun τ => fixed (put τ g) (run (B τ) d) True) :
      ∫⁻ τ, fixed (put τ g) (Y.model.game Y.C (Y.model.unapproved 0) (B τ)) True ∂μ =
        ∑' d : (fixed g Y.S.setup).support, fixed g Y.S.setup d * ∫⁻ τ, fixed (put τ g) (run (B τ) d) True ∂μ := by
    rw [← lintegral_bind_apply μ _ _ m]
    exact lintegral_congr fun τ => by rw [game_eq, fix_bind, setup]
  rw [split _ (fun τ => toModel K (heeding K (filled fun x => (A x).via (ansPool fun z => (τ z).pre))))
    fun d => (measurable_run K A _ _).comp (measurable_id.prodMk measurable_const), split _ (fun _ => _) fun d => (measurable_fixed _ True).comp mput]
  have tot : ∑' d : (fixed g Y.S.setup).support, fixed g Y.S.setup d = 1 :=
    (tsum_subtype_eq_of_support_subset (f := fixed g Y.S.setup) subset_rfl).trans (PMF.tsum_coe _)
  rw [← one_mul (q * _ : ℝ≥0∞), ← tot, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have := tape_hop g stream_rows apart_rows _ _ (taping_same a stream_pre K A (inputOf (S := Y.S) Y.C d)) (taping_dry ..) (model_dry ..)
    (taping_calls _ _ (hq _)) (Y.model.unapproved 0) win_pool ⟨⟨d.1.1, Y.C.toList.map .corrupt⟩, d.1.2.1, d.1.2.2⟩
  simpa only [taping_ans K A _ (inputOf (S := Y.S) Y.C d)] using this
theorem mean_le [DryEar Y] (a : Apart₆ Y) (inj : Injective (pooling (Y := Y))) (K : Funs Y) (A : Reader Y) {q : ℕ} (hq : ∀ x, Common.Law.Calls Sum.isLeft (A x) q)
    (h : ∀ᵐ t ∂both₆ Y, winsBytes K A t ≤ fixed (paired (put (tapesAt t.1) (valueAt cl t)) fun y => string Y.L (t.1 y) 0) (opened₆ K.φ A) True) :
    chanceBytes K A ≤ Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled A))) + q / 2 ^ 256 := by
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  have F : Measurable fun p => fixed (tableAt cl p) (opened₆ K.φ A) True := (measurable_fixed _ True).comp (measurable_table cl)
  have G : Measurable fun t : (Spot → Flow) × Y.Tables => fixed (tableAt cl (t, tapesAt t.1)) (opened₆ K.φ A) True :=
    F.comp (measurable_id.prodMk (measurable_tapesAt.comp measurable_fst))
  have key : ∫⁻ t, fixed (tableAt cl (t, tapesAt t.1)) (opened₆ K.φ A) True ∂both₆ Y ≤
      Common.lazy biased (Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled A)))) (fun _ => none) True + q * ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    refine (lintegral_split (fun _ : Spot => flows) _ (Set.range (pooling (Y := Y))) _ F tapesAt measurable_tapesAt
      (fun f f' e => funext fun x => congrArg tapeIn (e _ ⟨x, rfl⟩)) fun f f' w s e => by rw [table_off cl a w s e]).le.trans ?_
    erw [tapes_law inj]
    refine (lintegral_congr (mean_tapes cl a K A)).le.trans ?_
    rw [lintegral_lintegral_swap (measurable_game K A).aemeasurable, lazy_eq_lintegral]
    refine (lintegral_mono fun g => game_hop a K A hq g).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, put_apart (measurable_fixed _ True)]
    rfl
  rw [Common.Threshold.Model.adv, Common.Env.Pr, Common.Env.law_random]
  refine le_trans (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, by finiteness⟩) (le_trans ?_ key)) (le_of_eq ?_)
  · obtain ⟨N, sub, mN, null⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    refine (iInf_le _ fun t => if t ∈ N then 1 else fixed (tableAt cl (t, tapesAt t.1)) (opened₆ K.φ A) True).trans
      ((iInf_le _ (Measurable.ite mN measurable_const G)).trans ((iInf_le _ fun t => ?_).trans (lintegral_congr_ae ?_).le))
    · dsimp only
      split
      · exact PMF.coe_le_one _ _
      · rw [table_at]; exact not_not.1 fun c => ‹t ∉ N› (sub c)
    · exact (measure_eq_zero_iff_ae_notMem.1 null).mono fun t ht => if_neg ht
  · rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by finiteness)]
    simp [div_eq_mul_inv]

end Refine.Glaze.Play
