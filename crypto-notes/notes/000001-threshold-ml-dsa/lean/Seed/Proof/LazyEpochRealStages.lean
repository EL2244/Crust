import Seed.Statement.LazyEpochReal
import Seed.Proof.LazyEpochRealTools
import Seed.Proof.KeysOpen
/-! # The counts of the first stages, and the simulator for hashed seeds -/
noncomputable section
namespace Seed.Lz.ER
open Classical Common Finset Seed.Keys Seed.EpochReal Seed.EpochReal.World Seed.Cells
variable (w : EpochReal.World)

theorem stages : w.Stages := fun N h1 hN => by
  refine ⟨fun 𝒜 n => ⟨fun h c ψ own => session_some hN h1 own (fun y hy => ?_) (fun y => ?_) h,
    fun h seeds => open_rounds hN h1 seeds h,
    fun h => ⟨fun c ψ own => session_all hN h1 own h, fun seeds => open_all hN h1 seeds h⟩⟩,
    fun α 𝒜 s v t n => ⟨fun h => one_mul n ▸ KeysOpen.rest_calls 1 (fun u => ?_) h v t,
      fun h => KeysOpen.rest_calls 2 (fun _ => le_rfl) h v t⟩⟩
  · unfold Own OwnAt at hy
    split at hy <;> first | rfl | exact hy.elim
  · rcases y with y | _ | _ | _ | _ | _ | _ <;> first | rfl | (cases y <;> rfl)
  · rcases u with (_ | _ | _ | _) | _ | _ | _ | _ <;> exact le_rfl

theorem brief_mapM {Q ι α : Type} {R : Q → Type} {g : ι → Prog Q R α} (h : ∀ i, Brief 1 (g i)) (l : List ι) :
    Brief l.length (l.mapM g) := by
  induction l with
  | nil => exact brief_pure _
  | cons i l ih =>
    rw [List.mapM_cons, List.length_cons, Nat.add_comm]
    exact brief_bind (h i) fun a => brief_bind (b := 0) ih fun _ => brief_pure _
theorem drawn (Φ : Type) [Fintype Φ] [Nonempty Φ] : w.DrawnLazy Φ := fun L hL => by
  have len : ∀ a i, (atPoint (w := w) a i).length ≤ L := fun a i => by
    rw [atPoint, length_toList]; convert hL.2 a i
  have kn : ∀ (φ : w.Pr → Φ) a i v, Brief L (known φ a i v) := fun φ a i v =>
    brief_map (Brief.mono (brief_mapM (fun π => brief_map (brief_call _) _) _)
      ((List.length_filter_le _ _).trans (len a i))) _
  have first : Knows (w.drawnCells Φ) (Fintype.card w.Pr) fun e => (e.1, (none : Option w.Run)) := by
    have h1 : ∀ π, Knows (w.drawnCells Φ) 1 fun e => e.1 π := fun π => ((knows_one Φ).row π).fst
    exact ((knows_all h1).map (·, (none : Option w.Run))).mono (by simp)
  refine local_of ⟨(w.Pr → Φ) × Option w.Run, fun e => pure (e.1, none),
    fun e x u => (fun a => (a.1, u.1, a.2)) <$> drawnHost e.2.2 u.1 e.2.1 x u.2, fun _ r => pure r.1, fun _ => True,
    fun 𝒜 => ?_, ⟨Classical.arbitrary _, trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, first _ _,
    fun x u _ => Reads.map ?_ _, fun _ => reads_pure _⟩
  · refine congrArg (sample _ >>= ·) (funext fun e => ?_)
    rw [pure_bind, bind_pure_comp, ← serve_abs (fun s => (e.1, s)) (h := drawnHost e.2.2 e.1 e.2.1) (fun _ _ => rfl),
      Functor.map_map]
  obtain ⟨φ, s⟩ := u
  cases x with
  | play y => cases y <;> exact reads_const (brief_ask _ _)
  | phase a i u =>
    exact Reads.mapKnows (reads_const (Brief.mono (brief_mapM (fun π => brief_map (brief_call _) _) _) (len a i)))
      fun l => (((knows_one Φ).row (a, i, u)).fst.snd.snd).map fun t => ((l.findSome? id).getD t, s)
  | key a i v =>
    exact Reads.mapKnows (reads_const (kn φ a i v)) fun o => (((knows_one w.Ss).fst.row (a, i, v)).snd.snd.snd).map
      fun t => ((Option.map (fun x : w.Pr × w.Ss => x.2) o).getD t, s)
  | batch a i v n =>
    cases s with
    | none => exact reads_pure _
    | some r =>
      refine Reads.bind (reads_const (kn φ a i v)) fun o => ?_
      cases o with
      | none => exact ((((knows_one w.Bs).row n).snd.row (a, i, v)).snd.snd.snd).map (fun t => (some t, some r)) _ _
      | some o =>
        exact reads_ite _ (reads_const (brief_ask _ _))
          (((((knows_one w.Bs).row n).row o.1).fst.snd).map (fun t => (some t, some r)) _ _)
  | seedOf π => exact reads_const (brief_ask _ _)
end Seed.Lz.ER
