import Glaze.Game.Quantum.Proof.Sessions.TiedLift
/-! # The tie follows if each move keeps the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open scoped ENNReal
variable (F : Ctx Γ) (d : Deal Γ.ρ)

/-- A typed call of the translator. -/
theorem below_theirs (z : Ora Γ) (t : Sess.Top Γ) (v : RSt Γ) : lawWith (below F) (theirs z) (t, v) =
    (tabled F.g (.inr z) v.2).map fun r => (r.1, t, (v.1.1, v.1.2.asked F.U v.1.1 z r.1), r.2) := by
  refine (lawWith_call ..).trans ?_
  simp only [below, under, ruling, rightIn, watched, Sess.real, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
/-- The point of the spare content. -/
abbrev sparePoint : Ora Γ := .content 0 0 0 [] (fun _ => none) 0
/-- The notes at the start. -/
abbrev notes₀ (ct : Dig) : Notes Γ :=
  { key := F.k, pair l j := ((Sess.given₀ F.U F.k d F.K).2 l).elim 0 (·.2.2.pair j), spare := ct }
theorem good_start (lone : Sess.Lone F.U F.K) (ct : Dig) {_ : DecidableEq (Ora Γ)} :
    Good F (notes₀ F d ct) (fun _ => {}) (Sess.real₀ F.k d F.K, {})
      ((Sess.real₀ F.k d F.K, (Sess.watch₀ F.U F.K).asked F.U (Sess.real₀ F.k d F.K) sparePoint ct),
        update (fun _ => none) sparePoint (some ct)) := by
  have one {_ : DecidableEq (Ora Γ)} (z : Ora Γ) (h : update (fun _ => none : Sess.Table Γ) sparePoint (some ct) z ≠ none) : z = sparePoint :=
    by_contra fun e => h (Sess.update_off e)
  have some' {_ : DecidableEq (Ora Γ)} {z : Ora Γ} {v} (h : update (fun _ => none : Sess.Table Γ) sparePoint (some ct) z = some v) :
      z = sparePoint := one z (h.trans_ne (Option.some_ne_none _))
  have sn {z : Ora Γ} {v} (h : ((Sess.watch₀ F.U F.K).asked F.U (Sess.real₀ F.k d F.K) sparePoint ct).seen z = some v) : z = sparePoint := by
    simp only [Sess.Watch.asked, Sess.watch₀] at h; exact some' h
  have at₀ : ((Sess.watch₀ F.U F.K).asked F.U (Sess.real₀ F.k d F.K) sparePoint ct).seen sparePoint = some ct := by
    simp only [Sess.Watch.asked]; exact Sess.update_on
  refine ⟨rfl, fun l hl i => ?_, lone, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun⟩, nofun,
    ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, nofun, fun _ _ _ _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ _ h => absurd rfl h,
      fun _ _ _ _ _ _ _ h => absurd rfl h⟩,
    ⟨rfl, rfl, fun _ => (ite_self _).symm, fun _ => ⟨nofun, fun _ => rfl⟩, nofun, fun z v h => ?_, fun a sd h => ?_, nofun, nofun⟩,
    ⟨nofun, nofun, nofun, fun _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => (sn h).trans (sn h').symm, at₀⟩,
    ⟨nofun, fun _ _ _ _ _ _ _ _ h => nomatch some' (z := .mask ..) h⟩⟩
  · simp only [Sess.given₀, if_pos hl, Option.elim_some, dealt]
  · obtain rfl := sn h
    obtain rfl := Option.some.inj (at₀.symm.trans h)
    dsimp only; exact Sess.update_on
  · rcases h with h | ⟨n, h⟩ <;> exact nomatch one _ h

/-- The claim for one deal under fixed functions. -/
theorem fixed_tied (h : ∀ x, Keeps F x) (B : Adversary (scheme Γ) (Forgery (types Γ))) :
    mean (lawWith (leftMove F) (B (Sess.given₀ F.U F.k d F.K))
      (Sess.top₀ F.U F.k (d.estimate ∅), Sess.real₀ F.k d F.K, {})) (fun r => ind (WinL F r)) ≤
    mean (lawWith (below F) (belowRun B F.U.1 (Sess.given₀ F.U F.k d F.K))
      (Sess.top₀ F.U F.k (d.estimate ∅), (Sess.real₀ F.k d F.K, Sess.watch₀ F.U F.K), fun _ => none)) fun r => ind (WinR F r) := by
  rw [belowRun, mean_lawWith_seq, mean_lawWith_map, below_theirs, mean_map]
  simp only [tabled, Option.elim_none, mean_map, mean_lawWith_seq, mean_lawWith_pure, mean_lawWith_serve]
  refine le_mean _ fun ct _ => ?_
  let S (s : Sess.Top Γ × LSt Γ) (s' : Notes Γ × Sess.Top Γ × RSt Γ) : Prop := Stop s.2 s'.2.2
  have kL : ∀ x s t, S s t → ∀ r ∈ (leftMove F x s).support, S r.2 t := fun x s t e r hr => e.imp_left fun b => bad_leftMove F x s b r hr
  have kR : ∀ x s t, S s t → ∀ r ∈ (rightMove F x t).support, S s r.2 := fun x s t e r hr => e.imp_right fun b => stop_rightMove F x t b r hr
  have fin {p : PMF (Forgery (types Γ) × Sess.Top Γ × LSt Γ)} {p' : PMF (Forgery (types Γ) × Notes Γ × Sess.Top Γ × RSt Γ)}
      (c : Coupled (fun r r' => S r.2 r'.2 ∨ r.1 = r'.1 ∧ Inv F r.2 r'.2) 1 0 p p') :
      mean p (fun r => ind (WinL F r)) ≤ mean p' fun r => ind (WinR F (r.1, r.2.2)) := by
    refine (c _ _ (fun _ => ind_le_one _) fun r r' e => ind_mono fun w => ?_).trans_eq (by rw [one_mul, add_zero])
    rcases e with (e | e) | ⟨e, l, -⟩
    · exact absurd e w.2
    · exact .inr e
    · exact .inl ⟨e ▸ w.1.1, fun i run x s => e ▸ w.1.2 i run x ((l.started ..).2 s)⟩
  refine fin ?_
  by_cases lone : Sess.Lone F.U F.K
  · exact Sess.coupled_run kL kR (fun _ => True) (fun x s t _ i => h x s t i) _ (Sess.only_true _)
      ⟨⟨fun _ _ _ => Iff.rfl, rfl, rfl⟩, rfl, good_start F d lone ct⟩
  · refine (Sess.coupled_stopped kL kR _ _ (.inr ?_)).mono (fun _ _ => .inl) le_rfl le_rfl
    simp [Sess.Watch.asked, Sess.Watch.halt, Sess.watch₀, lone]

theorem tied_of_keeps (h : ∀ (Γ : Setting), Γ.ρ ∈ rows → ∀ (F : Ctx Γ) x, Keeps F x) : Tied :=
  fun Γ n U B hρ => lift_tied B n U fun F d => fixed_tied F d (h Γ hρ F) B

end Glaze.Game.Quantum.Sessions.Pairing
