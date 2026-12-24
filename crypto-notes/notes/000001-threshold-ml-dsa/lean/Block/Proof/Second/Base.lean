import Block.Proof.Second.Plan
import Common.Threshold.Proof.Simulate
/-! # Runs on the core at a fixed table, and facts that last -/
noncomputable section
namespace Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets Public KeyingStage BatchStage TryStage)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J J' : Joint} {s s' : Said} {α β : Type}

theorem fbind (p : Prog Oracle Oracle.Answer α) (k : α → Prog Oracle Oracle.Answer β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (k a)).symm
  | draw p f ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask x f ih => exact ih _
/-- A program on the core, at the table `g`. -/
def srv (g : Table) (Q : Caps) (q : Cored α) (σ : Public × Secrets) : PMF (α × Public × Secrets) :=
  fixed g (q.serve (Core.answer Q) σ)
@[simp] theorem srv_pure (a : α) (σ) : srv g Q (pure a) σ = .pure (a, σ) := rfl
theorem srv_bind (q : Cored α) (k : α → Cored β) (σ) : srv g Q (q >>= k) σ = (srv g Q q σ).bind fun r => srv g Q (k r.1) r.2 := by
  unfold srv
  show fixed g ((q.bind k).serve _ σ) = _
  rw [Prog.serve_bind, fbind]
theorem srv_map (f : α → β) (q : Cored α) (σ) : srv g Q (f <$> q) σ = (srv g Q q σ).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, srv_bind]; rfl
theorem srv_call (x : Core.Call) (σ) : srv g Q (call x) σ = fixed g (Core.answer Q x σ) := by
  show fixed g ((Core.answer Q x σ).bind fun r => .ret (r.1, r.2)) = _
  rw [fbind]; exact PMF.bind_pure _
theorem srv_oracle (z : Oracle) (σ) : srv g Q (call (Core.Call.oracle z)) σ = .pure (g z, σ) := by rw [srv_call]; rfl
theorem srv_sample (p : PMF α) (σ) : srv g Q (sample p) σ = p.map (·, σ) := rfl

theorem Joint.Named.unique {sid t t'} (h : J.Named sid t) (h' : J.Named sid t') : t = t' := by
  obtain ⟨N, e⟩ := h; obtain ⟨N', e'⟩ := h'; rw [e] at e'; cases e'; rfl
theorem Task.Fit.honest {t : Task} (h : t.Fit bad) : t.lead bad ∈ honest bad t.S := by
  refine mem_filter.2 (Task.lead_mem ?_)
  cases t with
  | keygen c => exact exists_honest h.2.2.2 (Subset.refl _) h.2.1
  | reshare _ h' S c => exact exists_honest h.1.2.2.2 h.2.1 h.2.2.1
  | batch _ h' S _ => exact exists_honest h.1.2.2.2 h.2.1 h.2.2
theorem total_some {M : Type} [AddCommMonoid M] {S : Finset ℕ} {ready : ℕ → Prop} {x : ℕ → Option M}
    (h : (Channels.total bad S ready x).isSome) : ∀ j ∈ honest bad S, ready j := by
  unfold Channels.total at h; split_ifs at h with c; exacts [c, by cases h]
/-- At a complete check each honest party of `S` has committed. -/
theorem Joint.Boarded.vowed_of (F : J.Boarded g bad s) {a : rounds.At} (h : (J.B.check bad a).isSome) {j} (hj : j ∈ honest bad a.2) :
    (J.B.vowed a j).isSome := F.counted a j (total_some h j hj)
/-- One place at most is complete for each check. -/
theorem Joint.Inv.place_eq (F : J.Inv g bad Q s) {a a' : Place} (n : J.Named a.sid a.task) (n' : J.Named a'.sid a'.task)
    (h : (J.B.check bad a.at).isSome) (h' : (J.B.check bad a'.at).isSome) (e : a.sid = a'.sid) (l : a.view.length = a'.view.length) :
    a = a' := by
  have t : a.task = a'.task := n.unique (e ▸ n')
  have m := Task.Fit.honest (F.started.fit _ _ n)
  exact congrArg Prod.fst (F.board.once a.at a'.at _ (F.board.vowed_of h m) (F.board.vowed_of h' (by simpa [Place.at, ← t] using m))
    (Prod.ext e l))

/-! ## Facts that last under a change of the memo and the core's public state -/
/-- The resources are the same, and no check value is lost. -/
structure Same (J J' : Joint) : Prop where
  (b : J'.b = J.b) (B : J'.B = J.B) (u : J'.u = J.u)
  check : ∀ c δ, J.n.check c = some δ → J'.n.check c = some δ
theorem Same.asked (e : Same J J') {a} (h : J.Asked g bad a) : J'.Asked g bad a := by
  obtain ⟨b, n, B, p, u⟩ := J; obtain ⟨b', n', B', p', u'⟩ := J'; obtain ⟨rfl, rfl, rfl, c⟩ := e
  exact ⟨h.1, h.2.1, c _ _ h.2.2⟩
theorem Same.cancels (e : Same J J') {a} : J'.Cancels g bad a ↔ J.Cancels g bad a := by
  simp only [Joint.Cancels, e.B, e.u]
theorem Same.passed (e : Same J J') {a} (h : J.Passed g bad a) : J'.Passed g bad a := ⟨e.asked h.1, e.cancels.2 h.2⟩
theorem Same.named (e : Same J J') {sid t} : J'.Named sid t ↔ J.Named sid t := by simp only [Joint.Named, e.b]
theorem Same.drawn (e : Same J J') {sid t} : J'.Drawn sid t ↔ J.Drawn sid t := by simp only [Joint.Drawn, e.named, e.b]
theorem Joint.Vows.mono {j a} (h : J.Vows g bad s j a) (d : ∀ sid t, J.Drawn sid t → J'.Drawn sid t)
    (p : ∀ a, J.Passed g bad a → J'.Passed g bad a) (le : s.Le s') : J'.Vows g bad s' j a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨d _ _ h1, h2, fun o h S c e => le.1 _ _ (h3 o h S c e), h4.imp (And.imp_right (Or.imp_right ?_)) id⟩
  rintro ⟨Xi, b, t', y, sd, D, x, db, e, q⟩; exact ⟨Xi, b, t', y, sd, D, x, db, e, p _ q⟩
theorem Joint.Sends.mono {j a} (h : J.Sends g bad s j a) (d : ∀ sid t, J.Drawn sid t → J'.Drawn sid t)
    (p : ∀ a, J.Passed g bad a → J'.Passed g bad a) (pub : ∀ sid t, J.Drawn sid t → J'.pub g bad sid t = J.pub g bad sid t)
    (le : s.Le s') : J'.Sends g bad s' j a := by
  obtain ⟨sid, t, att, L⟩ := a
  refine ⟨d _ _ h.1, ?_⟩
  have h2 := h.2
  cases att with
  | none =>
    refine h2.imp_right (And.imp_right (Or.imp_right ?_))
    rintro ⟨y, sd, D, x, db, e, q⟩; exact ⟨y, sd, D, x, db, e, p _ q⟩
  | some k =>
    obtain ⟨old, h', S, z, D, dw, e, st, q, pa⟩ := h2
    exact ⟨old, h', S, z, D, dw, e, le.1 _ _ st, p _ q, by rw [pub _ _ h.1]; exact pa⟩
theorem Said.Le.refl (s : Said) : s.Le s := ⟨fun _ _ => id, fun _ => id⟩
theorem Same.boarded (e : Same J J') (F : J.Boarded g bad s) : J'.Boarded g bad s := by
  have d sid t : J.Drawn sid t → J'.Drawn sid t := e.drawn.2
  refine ⟨fun a j h => ?_, fun a j h => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, y, z⟩ := F.sent a j (e.B ▸ h)
    exact ⟨x, y, z.mono d (fun _ => e.passed) (fun _ _ _ => by unfold Joint.pub; rw [e.b]) (.refl s)⟩
  · obtain ⟨x, y, z⟩ := F.vowed a j (e.B ▸ h)
    exact ⟨x, y.mono d (fun _ => e.passed) (.refl s), e.B ▸ z⟩
  · rw [e.B]; exact F.once
  · rw [e.B]; exact F.counted
  · simp only [Joint.Sent, e.B]; exact F.path
/-- The facts hold for a longer log. -/
theorem Joint.Inv.later (F : J.Inv g bad Q s) (le : s.Le s') (cap : s'.tried.encard ≤ Q.attempts) : J.Inv g bad Q s' := by
  refine ⟨⟨fun a j h => ?_, fun a j h => ?_, F.board.once, F.board.counted, F.board.path⟩,
    { F.started with old := fun sid t d o h e => ?_, signed := fun m hm => ?_, opened := ?_, cap := cap }, F.keyed, F.batched, F.tried, F.unset⟩
  · obtain ⟨x, y, z⟩ := F.board.sent a j h
    exact ⟨x, y, z.mono (fun _ _ => id) (fun _ => id) (fun _ _ _ => rfl) le⟩
  · obtain ⟨x, y, z⟩ := F.board.vowed a j h
    exact ⟨x, y.mono (fun _ _ => id) (fun _ => id) le, z⟩
  · exact (F.started.old sid t d o h e).imp_left (le.2 h)
  · obtain ⟨sid, old, h, S, z, k, d, a⟩ := F.started.signed m hm
    exact ⟨sid, old, h, S, z, k, d, fun j hj n => le.1 _ _ (a j hj n)⟩
  · obtain ⟨O, a, b⟩ := F.started.opened
    exact ⟨O, a, fun x hx => ⟨(b x hx).1, let ⟨h, S, m, j, q⟩ := (b x hx).2; ⟨h, S, m, j, le.1 _ _ q⟩⟩⟩
end Block.Middle.OnCore
