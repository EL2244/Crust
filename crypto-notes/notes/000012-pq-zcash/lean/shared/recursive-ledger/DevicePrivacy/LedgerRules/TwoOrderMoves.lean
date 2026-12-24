import DevicePrivacy.LedgerRules.TwoOrderRelations
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One move under the two orders: all moves but send, offer, answer, prove, agg and blocks. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} [DecidableEq W] {c : Core W} {F F' : Alt c} {B : ParOrders c} {w : World (alt c F)} {E : Env W} {l : W → W → Bool}
  {kf : Tab (alt c F')} {pk : List (Option (PackRec (alt c F')))} {dk : List (Nat × c.Disk × Tab (alt c F'))}
abbrev Goal (B : ParOrders c) (E : Env W) (l : W → W → Bool) (w : World (alt c F)) (X : Loose (alt c F')) (m : Move (alt c F)) : Prop :=
  OR (Post B) (step E w m) (step (reE E l) (put w X) (reM F' m))
theorem OR.ite {α β} {S : α → β → Prop} {b b' : Bool} {x y} (e : b' = b) (k : b = false → OR S x y) :
    OR S (if b then Option.none else x) (if b' then Option.none else y) := by
  subst e; cases b'; exact k rfl; exact .none
theorem put_filter {X : Loose (alt c F')} (r) (p : PlanRec (alt c F') → Bool) :
    ((put w X).plan? r).filter p = ((w.plan? r).filter (p ∘ reP F')).map (reP F') := by
  rw [put_plan]; cases w.plan? r with | none => rfl | some x => simp only [Option.map_some, Option.filter_some, Function.comp]; split <;> rfl
theorem put_closed {X : Loose (alt c F')} (r) : ((put w X).plan? r).filter (·.closed) = ((w.plan? r).filter (·.closed)).map (reP F') := put_filter ..
theorem put_len {X : Loose (alt c F')} : (put w X).plans.length = w.plans.length := length_map _
variable (h : Blind F F' E B) (t : Tight B w (tl w kf pk dk))
include h t
theorem s_part (r to) : Goal B E l w (tl w kf pk dk) (.part r to) := OR.ite rfl fun _ => .some (by
  rw [put_plan]; cases w.plan? r <;> exact t.sim.emit _ _)
theorem s_nop : Goal B E l w (tl w kf pk dk) .nop := .some (t.sim.emit _ _)
theorem s_press (r to) : Goal B E l w (tl w kf pk dk) (.press r to) := OR.ite (by rw [put_len]; rfl) fun _ => .some (by
  rw [put_closed]
  generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
  · exact t.sim.emit _ _
  · dsimp only [Option.map_some]
    rw [show device (alt c F') (reE E l) x.p (c.sreq x.plan x.p) = device (alt c F) E x.p (c.sreq x.plan x.p) from rfl]
    generalize device (alt c F) E x.p (c.sreq x.plan x.p) = y; rcases y with _ | ⟨D, ss⟩
    · exact t.sim.emit _ _
    · exact Sim.emit (by exact ⟨tl w kf pk dk, by simp only [put, map_set]; rfl, { t with }⟩) _ _)
theorem s_pressX (p s) : Goal B E l w (tl w kf pk dk) (.pressX p s) := OR.guard .rfl fun _ => by
  rw [show device (alt c F') (reE E l) p s = device (alt c F) E p s from rfl]
  generalize device (alt c F) E p s = y; rcases y with _ | ⟨D, ss⟩
  · exact .some (t.sim.emit _ _)
  · exact .some (Sim.emit (by exact .of rfl t.KF t.packs t.disks t.qK t.qN t.pi) _ _)
theorem s_job (r tip fee dp to) : Goal B E l w (tl w kf pk dk) (.job r tip fee dp to) := OR.img (t.node tip) fun n e => OR.same fun an _ => by
  have j : ∀ o : Option (PlanRec (alt c F)), ((o.map (reP F')).map fun x => (alt c F').job (keys (alt c F') (reE E l) x.p) (reN F' n).chain x.plan x.sigs fee dp) =
      o.map fun x => (alt c F).job (keys (alt c F) E x.p) n.chain x.plan x.sigs fee dp := by
    rintro (_ | x); rfl; exact congrArg (fun f => some (f x.plan x.sigs fee dp)) ((h.same (t.chain e)).2 _)
  rw [put_closed, j]
  refine .some (Sim.emit ?_ _ _); show Sim B (ite (sees E to = true) _ _) (ite (sees E to = true) _ _)
  split
  · generalize (w.plan? r).filter (·.closed) = x
    cases x <;> exact .of rfl t.KF t.packs t.disks t.qK t.qN t.pi
  · exact t.sim
theorem s_ask (a i d tip pol to) : Goal B E l w (tl w kf pk dk) (.ask a i d tip pol to) := OR.img (t.node tip) fun n e => OR.guard .rfl fun _ => by
  have k := t.disk a.1 d
  generalize diskOf w a.1 d = x at k; generalize diskOf (put w _) a.1 d = y at k
  obtain ⟨x, tab⟩ := x; obtain ⟨y, tab'⟩ := y; cases h.disk x y
  dsimp only; rw [put_note, ((h.same (t.chain e)).1 _ _).2.2]
  exact .some (Sim.emit (Sim.save (by exact ⟨tl w kf pk dk, rfl, { t with }⟩) _ _ _ k) _ _)
theorem s_credit (a i d tip) : Goal B E l w (tl w kf pk dk) (.credit a i d tip) := OR.img (t.node tip) fun n e => by
  have k := t.disk a.1 d
  generalize diskOf w a.1 d = x at k; generalize diskOf (put w _) a.1 d = y at k
  obtain ⟨x, tab⟩ := x; obtain ⟨y, tab'⟩ := y; cases h.disk x y
  dsimp only; rw [put_note, ((h.same (t.chain e)).1 _ _).1]
  refine .some (Sim.emit (Sim.save ?_ _ _ _ k) _ _)
  exact (fun (b : Bool) z => by cases b; exact t.sim; exact ⟨tl w kf pk dk, rfl, { t with }⟩ : ∀ (b : Bool) z,
    Sim B (if b then { w with credits := z } else w) (if b then { put w (tl w kf pk dk) with credits := z } else put w _)) _ _
theorem s_deliver (a m tip) : Goal B E l w (tl w kf pk dk) (.deliver a m tip) := OR.guard (by rw [t.nlen]; rfl) fun _ => by
  obtain ⟨X, e, u⟩ := (t.sim.nameChg [sv (c := alt c F) m]).name [m] none (some (.got w.got.length))
  refine .some ?_
  erw [e, show nm (reE E l) (put _ X) m = nm E _ m from put_nmS u.names _]
  exact Sim.emit (by exact ⟨{ X with inbox := _ }, rfl, { u with inbox := congrArg (· ++ _) u.inbox }⟩) _ _
theorem s_reveal (x) (nd : ∀ p d, x ≠ .disk p d) : Goal B E l w (tl w kf pk dk) (.reveal x) := OR.ite rfl fun _ => by
  cases x with
  | pk a => exact .some (t.sim.emit _ _)
  | nseed a => exact .some (t.sim.emit _ _)
  | pak a => exact .some (Sim.emit (by exact ⟨tl w kf pk dk, rfl, { t with }⟩) _ _)
  | host a => exact .some (Sim.emit (by exact ⟨tl w kf pk dk, rfl, { t with }⟩) _ _)
  | seed a => exact .some (Sim.emit (by exact ⟨tl w kf pk dk, rfl, { t with }⟩) _ _)
  | note i => exact .some (by rw [put_note]; exact t.sim.emit _ _)
  | disk p d => exact absurd rfl (nd p d)
  | plan r =>
    refine .some ?_
    rw [put_closed]
    generalize (w.plan? r).filter (·.closed) = x; rcases x with _ | x
    · exact t.sim.emit _ _
    · exact Sim.emit (by exact .of rfl t.KF t.packs t.disks t.qK t.qN t.pi) _ _
theorem s_serve (s d tip) : Goal B E l w (tl w kf pk dk) (.serve s d tip) := OR.same fun ⟨p, q⟩ _ => OR.img (t.node tip) fun n e => by
  have k := t.disk p d
  have z : ∀ ch co, (q.map fun q => c.serve ch q co).getD ([], none) = ([], none) := fun _ _ => by cases q; rfl; exact h.serve ..
  dsimp only; rw [z, z]
  refine .some (Sim.emit' (Sim.save (by exact .of rfl t.KF (t.packs.snoc .none) t.disks t.qK t.qN (t.pi.snoc (b := false) nofun)) _ _ _
    (DR.app ?_ k)) (by rw [t.plen]) rfl)
  have : ∀ {G : Alt c} (db : Tab (alt c G)) (g : c.Ask → List (Nat × W)) (r : Nat × W → Nat × Option W × Option W → Bool) f, f ∈ fcts ([] ++ q.toList.flatMap fun q =>
      (g q).filterMap fun y => db.find? fun x => (c.rowKey x.1).any (r y)) → B.adv f := fun db g r f m => by
    obtain ⟨x, u, rfl⟩ := mem_map.1 m
    obtain ⟨_, _, m⟩ := mem_flatMap.1 u
    obtain ⟨y, _, m⟩ := mem_filterMap.1 m
    have := find?_some m
    exact h.row _ (by revert this; cases c.rowKey x.1; exact id; exact fun _ => rfl)
  exact fun f n => ⟨fun m => absurd (this _ _ _ f m) n, fun m => absurd (this _ _ _ f m) n⟩
theorem s_join (r hon hos od) : Goal B E l w (tl w kf pk dk) (.join r hon hos od) := OR.guard (by rw [put_len]; rfl) fun _ => by
  have a : (fun i => ((put w (tl w kf pk dk)).plan? i).map (·.part)) = fun i => (w.plan? i).map (·.part) := funext fun i => by
    rw [put_plan]; cases w.plan? i <;> rfl
  refine .some ?_
  rw [a, put_plan]
  generalize hy : (w.plan? r >>= _ : Option (PlanRec (alt c F))) = y
  generalize hz : ((w.plan? r).map (reP F') >>= _ : Option (PlanRec (alt c F'))) = z
  obtain rfl : z = y.map (reP F') := by
    subst hy hz
    cases w.plan? r with
    | none => rfl
    | some x =>
      show (_ >>= _) = Option.map _ (_ >>= _)
      cases hon.mapM fun i => (w.plan? i).map (·.part) with
      | none => rfl
      | some ps =>
        show (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _) =
          Option.map _ (c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) >>= _)
        cases c.join x.plan (ps ++ hos) (if od.isEmpty then range (acts w (r :: hon)) else od) <;> rfl
  clear hy hz
  obtain ⟨X, e, u⟩ := Sim.fold (B := B) (R := fun a b => b = a)
    (f := fun w (x : Option c.Note × Nat) => w.name x.1.toList (some r) (some (.out r x.2))) (g := fun w x => w.name x.1.toList (some r) (some (.out r x.2)))
    (fun _ _ _ _ q s => q ▸ s.name _ _ _) (F2.refl (l := y.toList.flatMap (·.outs.zipIdx)) fun _ _ => rfl) t.sim
  rw [show (y.map (reP F')).toList.flatMap (·.outs.zipIdx) = y.toList.flatMap (·.outs.zipIdx) by cases y <;> rfl]
  erw [e]
  generalize foldl _ w _ = v at u
  rw [put_plan]
  refine Sim.emit' ?_ (by cases y <;> rfl) rfl
  rw [show (((v.plan? r).map (reP F')).toList.map fun x => (x.tip, x.req)) = (v.plan? r).toList.map fun x => (x.tip, x.req) by cases v.plan? r <;> rfl,
    show (y.map (reP F')).isNone = y.isNone by cases y <;> rfl]
  refine (fun {a b} (s : Sim B a b) => by rw [s.note]; exact s.name _ _ _ : ∀ {a b}, Sim B a b → Sim B (a.name (noteAt a (.chg r 0)).toList _ _) (b.name (noteAt b (.chg r 0)).toList _ _)) ?_
  exact u.sim.plans (map_set ..).symm _
theorem s_plan (p d tip q tape) : Goal B E l w (tl w kf pk dk) (.plan p d tip q tape) := OR.img (t.node tip) fun n e => OR.guard .rfl fun _ =>
    OR.same fun outs _ => OR.same fun chg _ => by
  have k := t.disk p d
  have s : ∀ a b, F'.part (keys c E p) a n.chain = F.part (keys c E p) b n.chain := fun a b => h.disk a b ▸ ((h.same (t.chain e)).1 _ _).2.1
  dsimp only
  generalize hk : List.eraseDups (w.hkeys ++ _) = hks
  erw [hk]
  have t' : Tight B { w with hkeys := hks } (tl w kf pk dk) := { t with }
  erw [show noteAt (put { w with hkeys := hks } (tl w kf pk dk)) = noteAt { w with hkeys := hks } from funext put_note, put_len]
  generalize hi : mapM (m := Option) _ q.ins = ins
  erw [hi]
  rcases ins with _ | ins
  · exact .some (Sim.emit (t'.sim.plans (map_append ..).symm _) _ _)
  · dsimp only
    generalize hz : F.part _ _ _ _ _ = z
    generalize hy : F'.part _ _ _ _ _ = y
    obtain rfl : y = z := by rw [← hz, ← hy]; exact congrFun (congrFun (s _ _) _) _
    rcases y with _ | ⟨pl, pt, dk'⟩
    · exact .some (Sim.emit (t'.sim.plans (map_append ..).symm _) _ _)
    · obtain ⟨X, e, u⟩ := Sim.fold (B := B) (R := fun a b => b = a) (f := fun v (x : Option c.Note × Nat) => v.name x.1.toList (some w.plans.length) (some (.out w.plans.length x.2)))
        (g := fun v x => v.name x.1.toList (some w.plans.length) (some (.out w.plans.length x.2)))
        (fun _ _ _ _ q s => q ▸ s.name _ _ _) (F2.refl (l := (align (c := alt c F) (c.made pl 0).1 outs).zipIdx) fun _ _ => rfl) t'.sim
      refine .some ?_
      rw [show align (c := alt c F') (c.made pl 0).1 outs = align (c := alt c F) (c.made pl 0).1 outs by krfl]
      erw [e]
      exact Sim.emit (((u.sim.name _ _ _).save _ _ _ k).plans (map_append ..).symm _) _ _
end DevicePrivacy.LedgerRules.Criterion.TwoOrders
