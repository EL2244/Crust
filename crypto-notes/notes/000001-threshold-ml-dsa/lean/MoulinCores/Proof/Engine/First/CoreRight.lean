import MoulinCores.Proof.Engine.LateRight
import MoulinCores.Proof.Engine.First.Core

/-! # Late draws on the right, with the further calls -/
noncomputable section
namespace MoulinCores.Run.LateRight
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread Core
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}

theorem fine_hid (c : F.Copy C C') (t W) : Fine (setH t c) W ↔ Fine c W :=
  ⟨fun h => { h with }, fun h => { h with }⟩
/-- The further calls read no hidden stream. -/
theorem extra_hid (key : Key) (x : Extra F) (c : F.Copy C C') (t w k) : extraR N key x ((setH t c, w), k) =
    (fun r => (r.1, (setH t r.2.1.1, r.2.1.2), r.2.2)) <$> extraR N key x ((c, w), k) := by
  cases x with
  | tags k' d =>
    show pure ((), if MayTag c.toFront c.func then _ else _) = pure ((), _)
    by_cases h : MayTag c.toFront c.func
    · simp only [if_pos h]; rfl
    · simp only [if_neg h]
  | book x => obtain ⟨W, V⟩ := w; simp only [extraR, _root_.map_bind, map_pure]; rfl
  | fine => exact congrArg (fun a => pure (a, (setH t c, w), k)) (propext (fine_hid c t _))
  | _ => rfl
/-- They change the store and the desks alone. -/
theorem extra_leaves (key : Key) (x : Extra F) (c : F.Copy C C') (w k) :
    Leaves (fun r => ∃ st W, r.2.1.1 = { c with desk := W, func := { c.func with store := st } } ∧ (st = c.func.store ∨ ∃ d, st = (tagged 0 0 d c.func).store))
      (extraR N key x ((c, w), k)) := by
  cases x with
  | tags k' d =>
    show ∃ st W, (if MayTag c.toFront c.func then _ else _ : Core.Right F C C').1.1 = _ ∧ _
    split_ifs
    exacts [⟨_, _, rfl, .inr ⟨d, rfl⟩⟩, ⟨_, _, rfl, .inl rfl⟩]
  | book x => exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ⟨_, _, rfl, .inl rfl⟩
  | _ => exact ⟨_, _, rfl, .inl rfl⟩
theorem Good.store {c : F.Copy C C'} (h : Good X c) (st W) : Good X { c with desk := W, func := { c.func with store := st } } :=
  h.moves (h.inv.store st).1 ⟨fun _ => rfl, rfl, rfl, fun _ => id, fun _ _ => .inl rfl⟩ rfl rfl rfl rfl

theorem _root_.MoulinCores.Run.coreRight : CoreRight := by
  intro p F C C' X N key g α D φ _
  let fillC (u : Core.Right F C C' × Tab (ZV F C C')) : PMF (Core.Right F C C' × Tab (ZV F C C')) :=
    (fill u.1.1.1).map fun c => (((c, u.1.1.2), u.1.2), u.2)
  have main := under_fill (E := coreR N X key) (L := coreRL N X key) fillC (fun u => InvH X (u.1.1, u.2)) ?_ ?_ D startR inv_start
  · rw [show fillC startR = (fill (firstRight : Over.Right F C C').1).map _ from rfl, fill_first, PMF.pure_map, PMF.pure_bind] at main
    have := congrArg (fun l => mean l φ) main
    simp only [mean_map] at this
    exact this.ge
  · rintro (x | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ h r hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact keeps_host g key x _ h y hy
    · obtain ⟨st, W, e, -⟩ := lawWith_leaves (extra_leaves (N := N) key x c w k) T y hy
      refine ⟨by dsimp only; rw [e]; exact h.1.store st W, fun rid z a => grows ν _ (h.2 rid z ?_) y hy⟩
      dsimp only at a; rwa [e] at a
  · rintro (x | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ h
    · have := congrArg (PMF.map fun r => (r.1, (r.2.1, k), r.2.2)) (step_host (N := N) g key x _ h)
      simpa only [fillC, fillH, wider, beside, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have e : (sample (unif (Hid F)) >>= fun m => extraR N key x ((setH (mix c.func m) c, w), k)).Same (extraR N key x ((c, w), k) >>= fun r =>
          (fun m => (r.1, (setH (mix r.2.1.1.func m) r.2.1.1, r.2.1.2), r.2.2)) <$> sample (unif (Hid F))) := by
        simp only [extra_hid, map_eq_pure_bind]
        refine (Prog.Same.sample_comm _ _ _).trans (same_right (extra_leaves key x c w k) ?_)
        rintro r ⟨st, W, e, -⟩
        rw [e]; exact .refl _
      have := congrArg (PMF.map fun r => (r.1.1, r.1.2, r.2)) (e _ (ro ν) T)
      simp only [lawWith_sample_seq, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] at this
      simpa only [fillC, fill, wider, under, PMF.bind_map, PMF.map_comp, comp_def] using this

end MoulinCores.Run.LateRight
