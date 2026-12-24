import LateApproval.Proof.Plan
import Common.Tools.Law

/-! # One position of each walk -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Function Classical MoulinTables
variable {F : Form} {p : Profile} (flag : F.Cover → Bool) (ball : Seed → Out) (k : Public)

theorem spareWalk_cons (A : Mat) (l : Listing p) (κ : Toss) (x : Position) (rest : List Position) (i : ℕ) (live : Bool) (s : Blind F p) :
    spareWalk flag ball A l κ (x :: rest) i live s = (unif Plus).bind fun y =>
      (if live && flag (s.covers x.attempt) then PMF.pure (s.ahead x.attempt).values else unif (Fin 16 → Out)).bind fun o => (unif F.M).bind fun D =>
      (biased (.ofReal (F.rate (s.covers x.attempt) (s.faces x.kit) ((pickOf ball o).getD 0) D))).bind fun b =>
      (spareWalk flag ball A l κ rest (i + 1) (live && (pickOf ball o).isSome && !b) { s with
        shifts := update s.shifts (κ, l, i) (some y)
        plans := if live && (pickOf ball o).isSome then update s.plans x.kit (some (x.attempt, (pickOf ball o).getD 0, D, b)) else s.plans }).map fun w =>
      (opened A l x y o :: w.1, (if live && flag (s.covers x.attempt) then List.ofFn fun j => (l.msg, p.candidate A x.commit y j) else []) ++ w.2.1, w.2.2) := by
  rw [spareWalk]
  refine congrArg _ (funext fun y => ?_)
  dsimp only
  split_ifs <;> rfl

theorem aheadWalk_cons (test : Test F) (u : Early F p) (l : Listing p) (x : Position) (rest : List Position) (live : Bool) (plans : Plans F) :
    aheadWalk flag ball k test u l (x :: rest) live plans = (unif Plus).bind fun y =>
      (if live && flag (u.seen.cover x.attempt) then PMF.pure (u.values x.attempt) else unif (Fin 16 → Out)).bind fun o =>
      (if live then pickOf ball o else none).elim
        ((aheadWalk flag ball k test u l rest false plans).map fun w => (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2)) fun c =>
        (unif F.M).bind fun D => (test (u.seen.cover x.attempt) (u.seen.face x.kit) c D (u.seen.commit x.attempt).1).bind fun z =>
        (aheadWalk flag ball k test u l rest z.isNone (update plans x.kit (some (x.attempt, c, D, z)))).map fun w =>
          (opened k.1.2 l x y o :: w.1, (y, pickOf ball o) :: w.2.1, w.2.2) := by
  rw [aheadWalk]
  refine congrArg _ (funext fun y => ?_)
  split_ifs <;> rfl

end LateApproval
