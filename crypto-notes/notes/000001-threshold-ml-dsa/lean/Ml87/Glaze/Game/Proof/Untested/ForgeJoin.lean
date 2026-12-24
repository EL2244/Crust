import Ml87.Glaze.Game.Proof.Untested.ForgeGame
import Ml87.Glaze.Game.Proof.Untested.RelayMoves
-- A copy of `Glaze.Game.Proof.Untested.ForgeJoin` at the constants of ML-DSA-87.
/-! # The networks that find the key forge -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run Real
open Finset hiding image
open scoped ENNReal
namespace Forge
variable {Γ : Setting} {κ : Duties} {P : Probe Γ}

/-- Each approval that the move asks for is of `m`. -/
def Asks (m : Bytes) (x : Move (κ.scheme Γ)) : Prop := ∀ i run q, x = .step i run (.inl (.sign q)) → q.msg = m
theorem asks_network {pool : PoolCode κ Γ} (only : ∀ pub st mu id, Only (Relay.Names P id) (pool pub st mu id).run) (x) :
    Only (Asks P.M) (P.finder κ pool x) := by
  have hash (y) : Only (Asks (κ := κ) (Γ := Γ) P.M) (call (R := Move.Reply) (.oracle (.inl y))) := ⟨nofun, fun _ => trivial⟩
  refine Relay.only_map _ (only_bind ⟨fun _ _ _ e => by cases e; rfl, fun _ => trivial⟩ fun _ =>
    only_bind (only_bind (hash _) fun _ => only_bind (hash _) fun _ => trivial) fun _ => Relay.only_pools fun id _ => Relay.only_mono ?_ (only ..))
  rintro _ h i run q rfl
  obtain ⟨-, -, _, e, -⟩ := h
  cases e
theorem unasked (g : Table Γ) (M : Model (κ.scheme Γ)) (C) {A : Finder (κ.scheme Γ)} {m M' : Bytes} (ne : M' ≠ m) (only : ∀ x, Only (Asks m) (A x)) :
    ∀ r ∈ (fixed g (M.play C A)).support, Unasked r.2.log M' := by
  intro r hr
  obtain ⟨⟨pub, state, sh⟩, -, hr⟩ := mem_support_fixed_bind g |>.1 hr
  rw [Run.fixed_serve] at hr
  have := Relay.inv_only (h := Run.game g M) (I := fun c => ∀ i run q, c.log.Started i run (.sign q) → q.msg = m) ?_ (only _)
    (fun _ _ _ ⟨_, _, m⟩ => by simp at m) r hr
  · rintro c q ⟨i, -, run, started⟩ e
    exact ne (e.symm.trans (this i run q started))
  intro x c ok h
  refine leaves_support g _ ?_
  cases x with
  | oracle x => exact fun _ => h
  | corrupt j =>
    rw [Model.answer]; split_ifs
    · exact fun i run q ⟨o, n, m⟩ => h i run q ⟨o, n, by simpa [Log.add] using m⟩
    · exact h
  | ideal j x =>
    rw [Model.answer]; split_ifs
    exacts [leaves_map _ _ (leaves_all _ fun _ => h), h]
  | step j run x =>
    rw [Model.answer]; split_ifs
    swap; · exact h
    refine leaves_bind _ _ (leaves_all _ fun u => leaves_bind _ _ (leaves_all _ fun y i run' q ⟨o, n, m⟩ => ?_))
    rcases List.mem_cons.1 m with m | m
    · cases m; exact ok _ _ _ rfl
    · exact h i run' q ⟨o, n, m⟩
theorem finds_forges (signs : KeySigns) {Qa Qs r M'} (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound r) (ne : M' ≠ P.M) {pool : PoolCode κ Γ}
    (only : ∀ pub st mu id, Only (Relay.Names P id) (pool pub st mu id).run) : let M := κ.model Γ Qa Qs
    AllTables fun E => M.adv E P.C (M.recovered fun g _ => FirstPart κ g) (P.finder κ pool) - r / 2 ^ 700 ≤
      M.adv E P.C (M.unapproved 0) (signing (P.finder κ pool) M') := by
  intro M
  have same := Join.tables_le (M.game P.C (M.recovered fun g _ => FirstPart κ g) (P.finder κ pool))
    (M.game P.C (M.recovered fun g _ s => FirstPart κ g s ∧ Unasked g.log M') (P.finder κ pool)) (a := 1) (b := 1) (c := 0) fun g => by
      rw [one_mul, one_mul, add_zero, Model.game, Model.game, Witness.fixed_bind, Witness.fixed_bind, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
      exact mean_mono _ fun x hx => (mean_pure ..).trans_le ((ind_mono fun w =>
        ⟨w.1, w.2, unasked g M P.C ne (asks_network only) x hx⟩).trans_eq (mean_pure ..).symm)
  have forge := signs κ Γ Qa Qs P.C (P.finder κ pool) M' r row sound
  simp only [one_mul, add_zero] at same
  exact ⟨(sub_le_sub_right (ENNReal.toReal_mono (PMF.apply_ne_top _ _) same.1) _).trans forge.1,
    fun g => (sub_le_sub_right (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (same.2 g)) _).trans (forge.2 g)⟩
theorem halves (r : ℝ) : r / 2 ^ 699 = r / 2 ^ 700 + r / 2 ^ 700 := by rw [show (2 : ℝ) ^ 700 = 2 ^ 699 * 2 from pow_succ ..]; ring
end Forge
open Forge

theorem forged_of (signs : KeySigns) (shown : KeyShown) : Forged := fun κ Γ Qa Qs P drop row fits M' r ne haar sound caps many => by
  have a := shown κ Γ Qa Qs P drop row fits r haar sound caps many
  have b := (finds_forges (Qa := Qa) (Qs := Qs) (pool := P.ask κ) signs row sound ne fun _ _ _ _ => Relay.only_ask ..).1
  exact (by rw [halves]; ring : _ = _).trans_le ((sub_le_sub_right a _).trans b)
theorem reuseForged_of (signs : KeySigns) (shows : ReuseShows) : ReuseForged := fun Γ Qa Qs P δ M' r ne row fits one haar sound => by
  have a := shows Γ Qa Qs P δ r row fits one haar sound
  have b := finds_forges (κ := ⟨True, True, False⟩) (Qa := Qa) (Qs := Qs) (pool := (P.askTwice _ · · · · δ)) signs row sound ne
    fun _ _ _ _ => Relay.only_askTwice ..
  exact ⟨(by rw [halves]; ring : _ = _).trans_le ((sub_le_sub_right a.1 _).trans b.1),
    fun g => (by rw [halves]; ring : _ = _).trans_le ((sub_le_sub_right (a.2 g) _).trans (b.2 g))⟩

end Glaze.Game.Untested.Proof
