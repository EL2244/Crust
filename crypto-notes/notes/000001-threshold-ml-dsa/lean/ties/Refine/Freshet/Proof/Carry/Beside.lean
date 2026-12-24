import Refine.Freshet.Statement.Prepare.Beside
import Refine.Freshet.Proof.Carry.Top
import Refine.Freshet.Proof.Carry.Signer
/-! # A finalization beside a notarization -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function MeasureTheory Safety
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
open scoped ENNReal

theorem ownHashes : OwnHashes := fun Y ok a T κ =>
  ⟨⟨ok.lengths.1, ok.lengths.2, ok.lengths.3, ok.lengths.4, ok.lengths.5, ok.lengths.6, ok.lengths.7, ok.lengths.8⟩, ok.score, rfl,
    fun g s κ' l R τ h c m M b => by
      show checkClaim (tabled a T κ' (s.notes κ' l).sid (Refine.RangeKeys.Spec.cut h.bytes 65 32) 0 fun _ _ => none) Y.s m M b =
        checkClaim (tabled a T κ [] [] 0 fun _ _ => none) Y.s m M b
      by_cases e : ∃ φ who, readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1) = .ok φ ∧ signers Y.s Y.s.t (b.drop Y.s.claimLen) = some who
      · obtain ⟨φ, who, h1, h2⟩ := e
        exact (Votes.checkClaim_read ok m M h1 h2 rfl rfl (fun _ => rfl) rfl).trans (Votes.checkClaim_read ok m M h1 h2 rfl rfl (fun _ => rfl) rfl).symm
      · rw [Votes.checkClaim_bad _ _ _ _ e, Votes.checkClaim_bad _ _ _ _ e]⟩

/-- Both forms at once. The event asks P of the state, and the last mean pays for the runs that meet P with a failed link. -/
theorem rival_le [Lock] {Y : Setting} (E) (B : Claiming Y) (O : Y.Table → Rho × Mat → Oracles) {q n u : ℕ} (ok : Y.Ok)
    (hc : Counted (fun j => Prod.fst <$> B j) q n u) (P : Prop → Prop) :
    odds B (fun T a o s => P s.sound ∧ Rival O T a o s) ≤
      .ofReal (Dealing.chance (toModel E fun j => Prod.fst <$> B j) Dealing.Ending.Forged + loss E (fun j => Prod.fst <$> B j) q n + guessed Y n u) +
      overTables fun T => .ofReal (∑ i, Y.scheme.euf World.rom.env (toSigner T i (O T) B)) +
        Common.fixed (fun _ => ()) ((fun e => P e.2 ∧ ¬ e.2) <$> game T fun j => Prod.fst <$> B j) True := by
  set A : Adversary Y := fun j => Prod.fst <$> B j with hA
  let _ : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Point Y.G, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have m (p : Dealing.O Y.G Prop) : Measurable fun T : Y.Table => Common.fixed T p True := by
    simp only [← mean_ind_true]; exact measurable_fixed p ind
  have c (x : ℝ≥0∞) : x = ∫⁻ _ : Y.Table, x ∂Measure.infinitePi fun z => (Point.law z).toMeasure := by rw [lintegral_const, measure_univ, mul_one]
  refine le_trans ?_ (add_le_add (Top.whole_le ok E hc) le_rfl)
  rw [whole, odds, overTables, overTables, ← Top.left_eq, c (Hid.left ..), ← lintegral_add_left (m _), ← lintegral_add_left ((m _).add_const _)]
  refine lintegral_mono fun T => le_trans ?_ (add_le_add (game_le ok T E hc) (add_le_add (ENNReal.ofReal_sum_of_nonneg fun i _ => Env.pr_nonneg _ _).ge le_rfl))
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (Finset.sum_le_sum fun i _ => forges ok (Env.random fun _ => unif Out) (O T) B i) le_rfl))
  have fst (T : Y.Table) a k i : (A i).serve (host T a k) .start = (fun r => (r.1.1, r.2)) <$> (B i).serve (host T a k) .start := Law.serve_bind ..
  simp only [← mean_ind_true, game, fst, Fix.bind, Fix.map, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_map, mean_pure, ← mean_sum, ← mean_add]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => mean_mono _ fun r hr => ?_
  by_cases e : P r.2.sound ∧ Rival O T a r.1 r.2
  swap; · exact (ind_neg e).le.trans zero_le
  obtain ⟨p, once, h, n, view, ne⟩ := e
  by_cases sound : r.2.sound
  swap; · exact (ind_le_one _).trans (le_add_left (le_add_left (ind_pos ⟨p, sound⟩).ge))
  by_cases w : Forged T a r.1.1 r.2
  · exact (ind_le_one _).trans (le_add_right (ind_pos ⟨w, sound⟩).ge)
  · obtain ⟨i, hi, -⟩ := unvoted_at ok ⟨_, _, _, hr⟩ once h w n view ne
    exact (ind_le_one _).trans (le_add_left (le_add_right ((ind_pos hi).ge.trans (Finset.single_le_sum (f := fun i => ind (Unexplained k r.2 (O T a)
      (bytes r.1.2.1.val) (bytes r.1.2.2.val) i)) (fun _ _ => zero_le) (Finset.mem_univ i)))))

theorem beside : Beside := by
  intro _ Y E B O q n u ok A hc
  refine ⟨(rival_le E B O ok hc id).trans_eq ?_, ?_⟩
  · refine congrArg (_ + overTables ·) (funext fun T => ?_)
    simp only [id, and_not_self, ← mean_ind_true, Fix.map, mean_map, ind_neg not_false]
    simp [mean]
  · simpa only [true_and] using rival_le E B O ok hc fun _ => True
theorem Priced.mono [Lock] {Y : Setting} {O} {B : Claiming Y} {b b' : ℝ} (h : Priced O B b) (le : b ≤ b') : Priced O B b' :=
  ⟨h.1.trans (add_le_add (ENNReal.ofReal_le_ofReal le) le_rfl), h.2.trans (add_le_add (ENNReal.ofReal_le_ofReal le) le_rfl)⟩

end Refine.Freshet.Whole
