import MoulinHelped.Adaptive.Proof.LinkDefs
/-! # Programs of the simulator with notes, beside the ideal signer at a fixed table -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (g : Oracles) (n : Notes G) (l : List KeyState)

theorem sims_pure (a : α) : onBox G g ((pure a : Sims G α) n) l = PMF.pure ((a, n), l) := rfl
theorem sims_bind (x : Sims G α) (f : α → Sims G β) :
    onBox G g ((x >>= f) n) l = (onBox G g (x n) l).bind fun r => onBox G g (f r.1.1 r.1.2) r.2 := onBox_bind g l (x n) _
theorem sims_map (f : α → β) (x : Sims G α) :
    onBox G g ((f <$> x) n) l = (onBox G g (x n) l).map fun r => ((f r.1.1, r.1.2), r.2) := onBox_bind g l (x n) _
theorem sims_lift (p : X α) : onBox G g ((Sim.freeHooks (G := G)).lift p n) l = (fixed g p).map fun r => ((r, n), l) := by
  show onBox G g ((·, n) <$> viaIdeal p) l = _
  rw [onBox_map, onBox_boxed, PMF.map_comp]; rfl
/-- The hook does nothing in a session that is no batch. -/
theorem ahead_other {a : OnlineRun G} (h : ¬ a.transcript.task matches .batch ..) (x : Step) (s : State G) : Sim.ahead a x s n = pure (s, n) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  cases t
  exacts [rfl, absurd rfl h, rfl]
/-- A run goes on until it sends or ends. The wide masks of the hooks play no part. -/
theorem sims_settle (wide : Bool → Sims G Vals) {c : ℕ} {a : OnlineRun G} (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.runs[c]? = some a →
    onBox G g (State.settle { Sim.freeHooks with wideMask := wide } c p s n) l = match p.head g with
      | .send f k => (onBox G g (Sim.ahead a f.step (s.called g a p) n) l).map fun r =>
          ((r.1.1.sends c (r.1.1.runs[c]?.getD a) f k, r.1.2), r.2)
      | _ => PMF.pure ((s.ends g c a p, n), l) := by
  induction p with
  | done b => intro s h; simp only [State.settle, h]; rfl
  | fail => intro s _; rfl
  | send f k _ =>
    intro s h
    simp only [State.settle, h, Option.elim, sims_bind]
    rfl
  | ask x k ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    rw [sims_bind]
    erw [sims_lift]
    rw [fixed_serve, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem free_settle {c : ℕ} {a : OnlineRun G} (p : PostCommit G (Option ReadyBatch)) (s : State G) (h : s.runs[c]? = some a) :
    onBox G g (State.settle Sim.freeHooks c p s n) l = match p.head g with
      | .send f k => (onBox G g (Sim.ahead a f.step (s.called g a p) n) l).map fun r =>
          ((r.1.1.sends c (r.1.1.runs[c]?.getD a) f k, r.1.2), r.2)
      | _ => PMF.pure ((s.ends g c a p, n), l) := sims_settle g n l (fun _ => pure 0) p s h
/-- A change of the gap, on a run that lies below the game's by the old gap. -/
theorem less_less (a : OnlineRun G) (γ γ' : Gap G) : (a.less γ).less (gain γ γ') = a.less γ' := by
  simp only [OnlineRun.less, gain, Pi.sub_apply, sub_sub, add_sub_cancel]
theorem less_self (a : OnlineRun G) (γ : Gap G) : a.less (gain γ γ) = a := by simp only [OnlineRun.less, gain, sub_self, Pi.zero_apply, sub_zero]
theorem bare_less (a : OnlineRun G) (γ : Gap G) : bare (a.less γ) = bare a := rfl
/-- The form of the hook's move on a state that lies below s by the gap γ. -/
theorem moved_less [Side] (s : State G) {γ γ' : Gap G} {l l' : List KeyState} (bk : (∀ m, boxKey l' m = boxKey l m) ∧ γ'.extra = γ.extra ∧ γ'.notes = γ.notes) :
    ({ s.down γ l with runs := (s.down γ l).runs.map (·.less (gain γ γ')) } : State G) = s.down γ' l' := by
  have : (s.down γ l).runs.map (·.less (gain γ γ')) = s.runs.map (·.less γ') := by
    rw [less_runs, List.map_map]; exact List.map_congr_left fun a _ => less_less a γ γ'
  rw [this]; simp only [State.down, fullKey, bk]
variable {g n l} {w w' : World G} {s s' : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G}
/-- The notes stay true while runs go on and no round of four is sent. -/
theorem Noted.grow (N : Noted g w s ds p q γ n l) (runs : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.own.1 = b.own.1)
    (side : s'.fast = s.fast) : Noted g w s' ds p q γ n l where
  rids := N.rids
  len := N.len
  recs C hC := let ⟨y, hy, ω, hω, x, hx, x', hx', R⟩ := N.recs C hC
    ⟨y, hy, ω, hω, x, hx, x', hx', fun j hj h => R.due j hj fun b hb e =>
      let ⟨b', hb', e1, e2⟩ := runs b hb; e2 ▸ h b' hb' (e1.trans e), R.secret⟩
  sided := N.sided.rise side .refl ⟨rfl, rfl⟩
  sent := side ▸ N.sent
  sums := N.sums
  extra := N.extra
theorem Noted.later (N : Noted g w s ds p q γ n l) (m : s.Later s') (side : s'.fast = s.fast) : Noted g w s' ds p q γ n l :=
  N.grow (fun b hb => let ⟨b', h1, h2, h3, _⟩ := m.runs b hb; ⟨b', h1, h2, h3⟩) side
end MoulinHelped.Adaptive.Link
