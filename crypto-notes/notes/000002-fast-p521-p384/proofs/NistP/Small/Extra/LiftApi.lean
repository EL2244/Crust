import NistP.Small.Check.ExtraLiftApi
import NistP.Small.Extra.Lift
import NistP.Small.ApiReal
import NistP.Small.ApiMap
/-! # lift for one point -/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace Expect

theorem lifting_map {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (H : SigHom S T φ g) (K : Consts) (byte same) {bad go bad' go'} (hb : RTree.map g bad = bad')
    (hg : ∀ l, (go l).map g = go' (l.map g)) : (lifting S K byte same bad go).map g = lifting T K (g <| byte ·) (g <| same ·) bad' go' := by
  have a := Lift.treeOn_map H (fun _ => same) K.size K.bits K.halfY (S.num K.b) 1
  rw [H.num] at a
  simp only [lifting, ← a, vals_map, needs_map, nth_map H, RTree.map, hb, hg, List.map_tail, f_map H, List.map_cons, List.map_nil, Lift.abscissa_map H, H.num]

variable [Routines] {C : Curve} {R : C.S} {ι : ℕ → List ℕ} {K : Consts}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

/-- STATUS: lift goes on with the point that the string names, and fails exactly if there is none. -/
theorem lifting_real (k : K.Of C R) (r : Rooted C) {b : Bytes} (l : b.length = C.bytes + 1) {byte same} (sp : ∀ j (h : j < b.length), byte j = [b[j].toNat]) (sq : ∀ j (h : j < b.length), same j = [b[j].toNat]) {bad go out}
    (no : C.decodeC b = none → RTree.Holds (D) bad out) (yes : ∀ P, C.decodeC b = some P → RTree.Holds (D) (go (shown (C.encodeXY P))) out) : (lifting (S) K byte same bad go).Holds (D) out := by
  obtain _ | ⟨t, x⟩ := b
  · simp at l
  have lx : x.length = C.bytes := by simpa using l
  have ab : Lift.abscissa (S) K.size (fun _ => byte) 0 = [beNat x] := by
    rw [k.size, ← lx]; exact Lift.abscissa_real K fun j h => (sp (1 + j) (by simp; omega)).trans (by simp [add_comm 1])
  simp only [lifting, ab, num_real, k.p, k.b]
  refine fork_if (c := beNat x < C.p) (by simp) (fun lt => ?_) fun ge => no ?_; swap
  · by_contra c
    obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨z, e⟩ := Curve.decodeC_eq_some_iff.1 hP
    obtain ⟨u, v, i⟩ := exists_isAff z
    rw [Curve.encodeC_of_isAff i, List.cons.injEq] at e
    exact ge (by rw [e.2, beNat_beBytes (Curve.val_lt_bytes u)]; exact ZMod.val_lt u)
  obtain ⟨v, h, s⟩ := Lift.treeOn_real (R := R) (ι := ι) (u := fun _ => same) (bs := [t :: x]) k r (by simp) (fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact sq) fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨l, lt⟩
  obtain ⟨e, N⟩ := vals_of h ⟨_, _, rfl⟩
  simp only [List.length_singleton] at e N
  rw [e]
  cases d : C.decodeC (t :: x) <;> simp only [Lift.Lifts, List.forall_mem_singleton, d, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true, List.flatMap_singleton, Option.getD_some] at s <;> subst s
  · exact fork_if (c := True) N (fun _ => no d) nofun
  · exact fork_if (c := False) N nofun fun _ => yes _ d

end NistP.Small
