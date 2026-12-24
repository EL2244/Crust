import Refine.StatelessKeygen.Proof.RestartSteps
/-! # The replies on which a step ends anew -/
noncomputable section
namespace Refine.StatelessKeygen.Restart
open Common Rust Classical
open nunatak_stateless (Abort)

/-- The outcome y of the steps l on p keeps the final state, or ends on the replies of its view or of a Repair in l. -/
def Source (E : Setting) (p : Party) (l : List Step) (y : Out Reply) : Prop := y.2.final = p.final ∨
  (∀ r, y.1 = .ok r → ¬ r.GoesOn) ∧ ∃ f ∈ y.2.final, ∃ r, (∀ m ∈ p.disk.commits, E.EndsOn (E.lambda m.1) r f) ∧
    ((∃ v ∈ y.2.view, r = [v.o₁.getD [], v.o₂, v.o₃, f.t]) ∨ ∃ L d g s c, .repair L d g r s c ∈ l)
variable {E : Setting} {p : Party} {l : List Step}
theorem Source.onView {f : View → Out Reply}
    (h : ∀ v ∈ p.view, (∀ m ∈ p.disk.commits, E.lambda m.1 = E.lambda v.list) → Source E p l (f v)) :
    Source E p l (E.onView p f) := by
  unfold Setting.onView
  split
  · split_ifs with c
    exacts [.inl rfl, h _ ‹_› fun m hm => by_contra fun n => c ⟨m, hm, n⟩]
  · exact .inl rfl
theorem Source.ending {q : Party} {L b r f} (s) (e : E.derive L b r = .ok f) (same : q.final = p.final)
    (c : ∀ m ∈ p.disk.commits, E.lambda m.1 = E.lambda L)
    (n : (∃ v ∈ q.view, r = [v.o₁.getD [], v.o₂, v.o₃, f.t]) ∨ ∃ L d g s c, .repair L d g r s c ∈ l) :
    Source E p l (E.ending q f r s) := by
  unfold Setting.ending
  dsimp only
  split_ifs
  · exact .inl same
  split
  · exact .inl same
  exact .inr ⟨by rintro _ ⟨⟩; exact id, f, rfl, r, fun m hm => c m hm ▸ (derived e).1, n⟩
theorem serve_final {q : Party} {h} (e : E.serve p h = some q) : q.final = p.final := by
  unfold Setting.serve at e
  split_ifs at e <;> cases e <;> rfl
theorem Source.step (s : Step) (hs : s ∈ l) : Source E p l (E.step p s) := by
  cases s with
  | start | tags | marks => exact .inl rfl
  | hellos hs =>
    simp only [Setting.step, Setting.onHellos]
    split_ifs
    · refine .inl (fold_keeps (fun y : List Hello × Party => y.2.final = p.final) _ _ (fun y x _ g => ?_) _ rfl)
      split_ifs
      · cases e : E.serve y.2 x
        exacts [g, (serve_final e).trans g]
      · exact g
    · exact .inl rfl
  | list =>
    simp only [Setting.step, Setting.onList]
    split_ifs
    any_goals exact .inl rfl
    split <;> exact .inl rfl
  | forward =>
    simp only [Setting.step, Setting.onForward]
    split_ifs
    any_goals exact .inl rfl
    split
    · exact .inl rfl
    · rename_i q e
      exact .inl (serve_final e)
  | commit c o ws =>
    refine .onView fun v _ _ => ?_
    dsimp only
    by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named (E.lambda v.list) x
    · rw [if_pos c1]; exact .inl rfl
    rw [if_neg c1]
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2]; exact .inl rfl
    rw [if_neg c2]; exact .inl rfl
  | prove o ws =>
    refine .onView fun v _ _ => ?_
    dsimp only
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c]; exact .inl rfl
    · rw [if_neg c]; exact .inl rfl
  | ends =>
    refine .onView fun v _ _ => ?_
    dsimp only
    split_ifs
    any_goals exact .inl rfl
    split <;> exact .inl rfl
  | signProof => exact .onView fun _ _ _ => .inl rfl
  | cubes =>
    refine .onView fun v _ _ => ?_
    dsimp only
    split_ifs <;> exact .inl rfl
  | key =>
    refine .onView fun v _ _ => ?_
    dsimp only
    split_ifs
    · exact .inl rfl
    · split <;> exact .inl rfl
  | final o t =>
    refine .onView fun v hv same => ?_
    split_ifs
    · exact .inl rfl
    split
    · exact .inl rfl
    rename_i f r e
    have : E.derive v.list v.bytes r = .ok f ∧ ∃ z, r = [v.o₁.getD [], v.o₂, v.o₃, z] := by
      simp only [bind, Except.bind, pure, Except.pure] at e
      split at e
      · cases e
      · split at e <;> cases e
        exact ⟨‹_›, _, rfl⟩
    obtain ⟨a, z, rfl⟩ := this
    exact .ending _ a rfl same (.inl ⟨v, hv, by rw [(derived a).1.2.2.2]; rfl⟩)
  | repair L d f r s c =>
    simp only [Setting.step, Setting.onRepair]
    split_ifs with c1 c2 c3 c4
    any_goals exact .inl rfl
    split
    iterate 2 exact .inl rfl
    rename_i e
    exact .ending _ e rfl (fun m hm => by_contra fun n => c3 ⟨m, hm, n⟩) (.inr ⟨_, _, _, _, _, hs⟩)
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith]
    split <;> exact .inl rfl

variable {C : Calls} {j : ℕ} {u : Purpose} {sk : Bytes}
theorem Source.steps (S : C.Sound j u sk) : ∀ (k : List Step) {p : Party}, Inv C j u sk p → (∀ s ∈ k, Sized s ∧ s ∈ l) →
    Source (C.env u) p l ((C.env u).steps p k)
  | [], _, _, _ => .inl rfl
  | [s], _, _, z => .step s (z s (by simp)).2
  | s :: t :: k, p, h, z => by
    have g := (Restart.step S h s (z s (by simp)).1).1
    have a := Source.step (E := C.env u) (p := p) s (z s (by simp)).2
    rw [Setting.steps]
    · split
      · rename_i r q e
        rw [e] at g a
        split_ifs with c
        · have same : q.final = p.final := a.resolve_right fun n => n.1 r rfl c
          exact (steps S (t :: k) g.inv fun x m => z x (by simp [m])).imp (·.trans same) fun ⟨b, f, hf, r, on, n⟩ =>
            ⟨b, f, hf, r, fun m hm => on m (g.commits m hm), n⟩
        · exact a
      · exact a
    · nofun
theorem source (S : C.Sound j u sk) (h : Inv C j u sk p) (x : Bytes) : ((C.env u).answer p x).2.final = p.final ∨
    ∃ f ∈ ((C.env u).answer p x).2.final, ∃ r ∈ offered x ((C.env u).answer p x).2,
      ∀ m ∈ p.disk.commits, (C.env u).EndsOn ((C.env u).lambda m.1) r f := by
  unfold offered Setting.answer
  cases e : Request.read x with
  | none => exact .inl rfl
  | some rq =>
    have z := request_sized e
    have a : Source (C.env u) p rq.stepList ((C.env u).request p rq) := by
      cases rq
      · exact .step _ (by simp [Request.stepList])
      · refine .onView fun v _ _ => ?_
        split
        · exact .inl rfl
        · split_ifs
          exacts [.step _ (by simp [Request.stepList]), .inl rfl]
      · exact .steps S _ h fun s m => ⟨z s m, m⟩
    refine a.imp_right fun ⟨_, f, hf, r, on, n⟩ => ⟨f, hf, r, List.mem_append.2 (n.imp ?_ ?_), on⟩
    · rintro ⟨v, hv, rfl⟩
      simp [Option.mem_def.1 hv, Option.mem_def.1 hf]
    · rintro ⟨L, d, g, s, c, m⟩
      exact List.mem_filterMap.2 ⟨_, m, rfl⟩

end Refine.StatelessKeygen.Restart
