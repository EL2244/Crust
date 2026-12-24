import Ml87.Glaze.Game.Proof.Untested.ForgeKey
import Ml87.Glaze.Game.Proof.Untested.StrictJoin
import Ml87.Glaze.Game.Proof.Untested.RelayFrame
-- A copy of `Glaze.Game.Proof.Untested.ForgeGame` at the constants of ML-DSA-87.
/-! # From the first part of the key to a forgery -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Forge
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- The code of a step. -/
abbrev Step (Γ : Setting) := Party Γ.ρ → ℕ → Command (types Γ) ⊕ In Γ → Unit → State Γ → Calls Γ ((Said Γ × List (Note (types Γ))) × State Γ)
/-- The scheme with other steps. -/
abbrev stepped (st : Step Γ) : Scheme (types Γ) (Bytes ⊕ Ora Γ) (Hashes Γ) := { scheme Γ with step := st }
/-- A step notes nothing and keeps the key. -/
def Keeps (st : Step Γ) : Prop := ∀ i run x u s, Leaves (fun r => r.1.2 = [] ∧ r.2.2.2.key = s.2.2.key) (st i run x u s)
theorem leaves_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw p f ih => exact fun b => ih b (h b) s
  | ask x f ih => exact leaves_bind _ _ (leaves_all _ fun r => ih r.1 (h r.1) r.2)
theorem keeps_duties (κ : Duties) : Keeps (κ.scheme Γ).step := fun i run x _ s => leaves_map _ _ (leaves_mono _
  (leaves_serve _ (·.key = s.2.2.key) (fun o v e => leaves_mono _ (Relay.dutiesOp_leaves s.1 i o v) fun _ h => h.1.trans e) _ _ rfl) fun _ h => ⟨rfl, h⟩)
theorem keeps_all : Keeps (scheme Γ).step := fun i run x _ s => leaves_map _ _ (leaves_mono _
  (leaves_serve _ (·.key = s.2.2.key) (fun o v e => leaves_mono _ (Relay.operate_leaves s.1 i o v) fun _ h => h.1.trans e) _ _ rfl) fun _ h => ⟨rfl, h⟩)

variable {st : Step Γ} (M : Model (stepped st))
/-- The public key and the holdings stay as dealt, and nothing is noted. -/
def Dealt (k : Public) (d : Deal Γ.ρ) (c : Config (stepped st)) : Prop :=
  c.log.pub.1 = k ∧ (∀ l, (c.state l).2.2.key = d.heldBy l) ∧ ∀ i run y, ¬ c.log.Noted i run y
theorem answer_dealt (keeps : Keeps st) (k d) (x : Move (stepped st)) (c) (h : Dealt k d c) : Leaves (fun r => Dealt k d r.2) (M.answer x c) := by
  cases x with
  | oracle x => exact fun _ => h
  | corrupt j =>
    rw [Model.answer]; split_ifs
    · exact ⟨h.1, h.2.1, fun i run y ⟨x, o, n, m, e⟩ => h.2.2 i run y ⟨x, o, n, by simpa [Log.add] using m, e⟩⟩
    · exact h
  | ideal j x =>
    rw [Model.answer]; split_ifs
    exacts [leaves_map _ _ (leaves_all _ fun _ => h), h]
  | step j run x =>
    rw [Model.answer]; split_ifs
    swap; · exact h
    refine leaves_bind _ _ (leaves_all _ fun u => leaves_bind _ _ (leaves_mono _ (leaves_served (keeps j run x u (c.state j)) _ _) ?_))
    rintro ⟨⟨y, s⟩, z⟩ ⟨quiet, key⟩
    refine ⟨h.1, fun l => ?_, fun i run' w ⟨x', o, n, m, e⟩ => ?_⟩
    · by_cases e : l = j
      · subst e; simpa only [update_self] using key.trans (h.2.1 l)
      · simpa only [update_of_ne, ne_eq, e, not_false_eq_true] using h.2.1 l
    · rcases List.mem_cons.1 m with m | m
      · cases m; rw [show y.2 = [] from quiet] at e; cases e
      · exact h.2.2 i run' w ⟨x', o, n, m, e⟩
variable (g : Table Γ)
theorem play_signing (C) (A : Finder (stepped st)) (M') : fixed g (M.play C (signing A M')) =
    (fixed g (M.play C A)).map fun r => (⟨r.1.1, M', sigAt g.H r.1.1.key M' r.1.2⟩, r.2) := by
  simp only [Model.play, Witness.fixed_bind, PMF.map_bind]
  refine congrArg _ (funext fun ⟨pub, state, sh⟩ => ?_)
  simp only [signing, Pg.serve_bind, Witness.fixed_bind]
  refine congrArg _ (funext fun ⟨⟨h, s⟩, c⟩ => ?_)
  have hash (x : Bytes) : lawWith (Run.game g M) (call (Move.oracle (.inl x))) c = .pure (g.H x, c) := by
    simp only [lawWith_call, Run.game, Model.answer, Witness.fixed_map, call, fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
  rw [Run.fixed_serve]
  erw [reads_sign (reads_still (Run.game g M) c) hash, PMF.pure_bind]
  rfl
/-- The value is the first part of a deal with these holdings, and no honest party approved the message. -/
abbrev found (M' : Bytes) : Goal (stepped st) (Holding (types Γ) × Common.Vec 7 ℤ) :=
  M.recovered fun c _ s => (∃ d : Deal Γ.ρ, (∀ l, (c.state l).2.2.key = d.heldBy l) ∧ s = d.secret.1) ∧ Unasked c.log M'
theorem forges (keeps : Keeps st) (row : Γ.ρ ∈ rows) {r : ℝ} (sound : Γ.Δ.Sound r) (C) (A : Finder (stepped st)) (M') :
    fixed g (M.game C (found M M') A) True ≤ fixed g (M.game C (M.unapproved 0) (signing A M')) True + .ofReal (r / 2 ^ 700) := by
  have win (f : Forgery (types Γ)) (c : Config (stepped st)) : fixed g (M.unapproved 0 f c) = .pure ((accAt g.H f.origin.key f.msg f.sig ∧
      M.Protects c.log (strictAt 0) f.origin) ∧ M.New c.log c.log.Approved false 0 f) :=
    (reads_fixed g).bind ((reads_fixed g).bind (Witness.verdict g ..) rfl) rfl
  rw [Model.game, Model.game, Witness.fixed_bind, Witness.fixed_bind, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind, play_signing, mean_map]
  simp only [win, mean_pure]
  rw [Model.play, Witness.fixed_bind]
  change mean (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _ ≤
    mean (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.pure _) _) _ + _
  simp only [PMF.bind_bind, PMF.pure_bind, mean_bind]
  rw [← mean_const (Common.unif (Rho × Mat)) (ENNReal.ofReal _), ← mean_add]
  refine mean_mono _ fun a _ => le_trans ?_ (add_le_add le_rfl (given_signs row sound))
  refine mean_le_add_bad _ (fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _) fun d _ short => ?_
  refine mean_mono _ fun K _ => mean_mono _ fun ⟨⟨h, s⟩, c⟩ m => ?_
  have dealt : Dealt (a, image a.2 d.secret) d c := leaves_support g _ (leaves_serve _ _ (answer_dealt M keeps _ d) _ _
    ⟨rfl, fun _ => rfl, fun _ _ _ ⟨_, _, _, m, _⟩ => by simp at m⟩) _ m
  refine (mean_pure ..).trans_le (ind_mono ?_)
  rintro ⟨safe, ⟨d', held, rfl⟩, new⟩
  obtain rfl : h = holding c.log.pub.1 := safe.1.resolve_right fun ⟨_, _, i, _, run, _, _, n⟩ => dealt.2.2 i run _ n
  refine ⟨⟨?_, safe⟩, fun _ _ ⟨q, e, l, _, ok⟩ => new l q ok e.2⟩
  rw [dealt.1, StrictJoin.secret_eq row fun l => (held l).symm.trans (dealt.2.1 l)]
  exact accepted g.H a (not_not.1 short) M'
theorem forges_all (keeps : Keeps st) (row : Γ.ρ ∈ rows) {r : ℝ} (sound : Γ.Δ.Sound r) (C) (A : Finder (stepped st)) (M') :
    AllTables fun E => M.adv E C (found M M') A - r / 2 ^ 700 ≤ M.adv E C (M.unapproved 0) (signing A M') := by
  have r0 := Join.rate_nonneg sound
  refine Join.AllTables.imp (Join.tables_le _ _ (a := 1) (b := 1) fun g => by simpa only [one_mul] using forges M g keeps row sound C A M') fun E h => ?_
  rw [one_mul, one_mul] at h
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  exact sub_le_iff_le_add.2 this
end Forge
open Forge

theorem keySigns : KeySigns := fun κ _ _ _ C A M' _ row sound => forges_all _ (keeps_duties κ) row sound C A M'
theorem keySecret_of (h : ToKeyOnly) : KeySecret := fun Γ n C U j A M' fits sub counted =>
  sub_le_iff_le_add.1 ((forges_all (model Γ n.Qa n.Qs) keeps_all fits.row fits.dealer C A M').1.trans (h Γ n C U j _ fits sub counted))

end Glaze.Game.Untested.Proof
