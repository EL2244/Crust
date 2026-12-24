import Common.Threshold.Refused.Statement.Deaf
import Common.Threshold.Proof.Serve
import Common.Laws
/-! # The swap plays the game exactly, from the laws of programs alone

The tree at ML-DSA-87 has its own copies of some modules that the general proof imports, so the two facts that it needs are
proved again here. -/
noncomputable section
namespace Ml87.Glaze.Swap
open Classical Function Common Common.Threshold Common.Threshold.Witness
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S}
theorem mem_voided {i run x o n} : .step i run x o n ∈ w.voided.events ↔ ∃ y, voided y = x ∧ .step i run y o n ∈ w.events := by
  refine List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun ⟨y, e, m⟩ => ⟨_, m, e ▸ rfl⟩⟩
  cases e <;> cases h
  exact ⟨_, rfl, m⟩
theorem corrupt_voided : w.voided.Corrupt = w.Corrupt := by
  funext i
  refine propext (List.mem_map.trans ⟨fun ⟨e, m, h⟩ => ?_, fun m => ⟨_, m, rfl⟩⟩)
  cases e <;> cases h
  exact m
theorem unstarted_voided {i run} : (∀ t, ¬ w.voided.Started i run t) ↔ ∀ t, ¬ w.Started i run t := by
  refine ⟨fun h t ⟨o, n, m⟩ => ?_, fun h t ⟨o, n, m⟩ => ?_⟩
  · cases t <;> exact h _ ⟨o, n, mem_voided.2 ⟨_, rfl, m⟩⟩
  · obtain ⟨y, e, m⟩ := mem_voided.1 m
    rcases y with t' | _
    · exact h t' ⟨o, n, m⟩
    · cases e
theorem voided_isLeft (x : Command τ ⊕ S.In) : (voided x).isLeft = x.isLeft := by
  rcases x with (_ | _ | _ | _ | _) | _ <;> rfl
def host (x : Move S) (u : Unit) : Prog (Move S) Move.Reply (x.Reply × Unit) := (S.swap (α := Unit)).host x u
theorem answer (ok : M.Deaf) (x) (g : Config S) : (host x ()).serve M.answer { g with log := g.log.voided } =
    (fun r => ((r.1, ()), { r.2 with log := r.2.log.voided })) <$> M.answer x g := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [host, Scheme.swap, Pg.serve_map, Pg.serve_call]
  · rfl
  · simp only [Model.answer, corrupt_voided, ok.allows, ok.step, voided_isLeft, unstarted_voided]
    split_ifs
    · simp only [_root_.map_bind]; rfl
    · rfl
  · simp only [Model.answer, corrupt_voided, ok.corruptible]
    split_ifs <;> rfl
  · simp only [Model.answer, corrupt_voided]
    split_ifs
    · simp only [Functor.map_map]
    · rfl
theorem serve (ok : M.Deaf) (p : Prog (Move S) Move.Reply α) (g : Config S) :
    (p.serve host ()).serve M.answer { g with log := g.log.voided } =
      (fun r => ((r.1, ()), { r.2 with log := r.2.log.voided })) <$> p.serve M.answer g := by
  induction p generalizing g with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b g)
  | ask x k ih =>
    show (host x () >>= fun r => (k r.1).serve host r.2).serve _ _ = _ <$> (M.answer x g >>= fun r => (k r.1).serve _ r.2)
    rw [Pg.serve_bind, answer ok, Pg.bind_map, Pg.map_bind]
    exact congrArg (M.answer x g >>= ·) (funext fun r => ih r.1 r.2)
theorem exact (ok : M.Deaf) (E C) (win : Goal S α) (A) : M.adv E C win.voided A = M.adv E C win (S.swap.run A) := by
  refine congrArg E.Pr ?_
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc]
  refine congrArg (S.setup >>= ·) (funext fun d => ?_)
  have := serve ok (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)) ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
  rw [show (⟨d.1, C.toList.map .corrupt⟩ : Log S).voided = ⟨d.1, C.toList.map .corrupt⟩ from
    congrArg (Log.mk d.1) (by rw [List.map_map]; rfl)] at this
  rw [show ∀ y, S.swap.run A y = Prod.fst <$> (A y).serve host () from fun _ => rfl, Pg.serve_map, this, Pg.bind_map, Pg.bind_map]
  rfl
theorem calls {o : Move S → Bool} (h : ∀ i run y, o (.step i run (voided y)) = o (.step i run y)) {A : Adversary S α} {n x}
    (u : Law.Calls o (A x) n) : Law.Calls o (S.swap.run A x) n := by
  show Law.Calls o (Prod.fst <$> (A x).serve host ()) n
  generalize A x = p at u
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (u b hb)
  | ask y k ih =>
    rcases y with z | ⟨i, run, y⟩ | i | ⟨c, y⟩
    case step => exact ⟨(h i run y).symm ▸ u.1, fun r => (h i run y).symm ▸ ih r (u.2 r)⟩
    all_goals exact ⟨u.1, fun r => ih r (u.2 r)⟩
/-- A function of the log that skips each command to reshare reads the same on the log with void holdings. -/
theorem filterMap_voided {β : Type} (f : Event S → Option β)
    (skip : ∀ i run h new aux o n, f (.step i run (.inl (.reshare h new aux)) o n) = none) (w : Log S) :
    w.voided.events.filterMap f = w.events.filterMap f := by
  rw [Log.voided, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  rcases e with ⟨i, run, (_ | ⟨h, new, aux⟩ | _ | _ | _) | _, o, n⟩ | i
  case step.inl.reshare => exact (skip ..).trans (skip ..).symm
  all_goals rfl
end Ml87.Glaze.Swap
