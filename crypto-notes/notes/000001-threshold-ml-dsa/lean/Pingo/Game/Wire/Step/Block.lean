import Pingo.Game.Wire.Step.Mid
import Pingo.Game.Wire.Logic

/-! # Pingo: from a message for a block to the step on its state -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {X : Ctx Γ}

theorem Mir.stepped_eq (s : Mir Γ) (i n) (y : In Γ) (Y j u) :
    s.stepped i n (.inr y) ((s.book.desk i).after n Y j u) = s.restage i n Y j u := by
  simp [Mir.stepped, Mir.restage]
/-- A message that is refused with no change. -/
theorem Ctx.Fine.refused {c s L i n r} (F : X.Fine c s L) (e : (s.book.desk i).pool n = some r) (y : In Γ) :
    X.Fine (stepped c i n (.inr y) none ((s.book.desk i).after n r.L r.j r.stage) ((c.state i).vault n) c.shared)
      ((s.readied r.stage).stepped i n (.inr y) ((s.book.desk i).after n r.L r.j r.stage)) L := by
  obtain ⟨h, N, D⟩ := F.rest
  obtain ⟨hi, -, -, -, H⟩ := D.pool i n r e
  have e1 : s.readied r.stage = s := by
    rcases q : r.stage with _ | _ | _ | _ | ⟨x, m, tr⟩ | _ <;> try rfl
    rw [q] at H; exact Mir.readied_late (N.ready _ _ _ H.2.2.2.1).1
  have e2 : (s.book.desk i).after n r.L r.j r.stage = s.book.desk i := by simp [Desk.after, ← e]
  have e3 : s.stepped i n (.inr y) (s.book.desk i) = s := by simp [Mir.stepped]
  have S := F.same
  rw [e1, e2, e3]
  refine ⟨F.fine, F.tabs, F.shut, ⟨h, N, D⟩, S.pub, fun i' hi' => ?_, S.shared, fun i => ?_, fun i n' => ?_, fun i n' r e => ?_, fun i n' t => ?_⟩
  · simpa [stepped, ← (S.state i hi).2.2.1] using S.state i' hi'
  · simpa [Log.Corrupt, Log.add, stepped] using S.corrupt i
  · simpa [Log.Started, Log.add, stepped] using S.begun i n'
  · simpa [Log.Started, Log.add, stepped] using S.approved i n' r e
  · rintro ⟨y', o, l, e, k⟩
    rcases List.mem_cons.1 e with e | e
    · cases e; cases k
    · exact S.quiet i n' t ⟨y', o, l, e, k⟩
/-- From a message for a block to the step on its state. -/
theorem Ctx.keeps_block {i n b} {y : In Γ} (hy : y.block = some b) (hn : ∀ L, noted L (.inr y) = L)
    (H : ∀ h c Y j x m tr s L v ok msg, Mid X h c n Y j x m tr b s L v → b < Y.blocks → BlockOk X.g s L Y j x.pid tr b (x.block b) →
      X.Runs Y j (some y) (.ready x m tr) msg (blocking X.p.key Y j x m tr b ok y (x.block b)) v c.shared s L fun a v w s' L' =>
        w = c.shared ∧ Mid X h c n Y j x m tr b s' L' v ∧ BlockOk X.g s' L' Y j x.pid tr b a.2) : X.Keeps (.step i n (.inr y)) := by
  refine keeps_message fun c s L ⟨Y, j, u⟩ F e => ?_
  have no := F.refused e y
  simp only [hn, Stage.step, hy] at no ⊢
  cases u <;> try exact .pure no
  rename_i x m tr
  dsimp only
  split_ifs with hb
  swap; · exact .pure no
  obtain ⟨rfl, h, M, B⟩ := Mid.start F e hb
  refine .map ((H h c Y j x m tr s L _ _ _ M hb B).mono ?_)
  rintro a v _ s' L' ⟨rfl, M', B'⟩
  have d : s.book.desk (Y.S j) = s'.book.desk (Y.S j) := by
    have a := (F.same.state _ M.honest).2.2.1; have b := (M'.same.state _ M.honest).2.2.1
    simp only [withVault, update_self] at b; exact a.symm.trans b
  have := M'.finish B' y a.1
  rw [Mir.readied_late (y := { x with block := update x.block b a.2 }) M'.late, d, Mir.stepped_eq]
  rwa [(F.same.state _ M.honest).2.2.1, d] at this
end Pingo.Game
