import Refine.Nilas.Proof.Stock.Counts
/-! # The forgers of the standard and of the ideal game are quantum programs -/
noncomputable section
namespace Refine.Nilas.Code
open Common Common.Hop Fips204 Fips204.Derived Nilas.Layers Nilas.Plan
open _root_.Nilas (Bounded byOracle toEuf perMove)

section Aside
variable {Q Q' Z α : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (r : (x : Q) → Prog Q' R' (R x))
/-- The calls below go through `r`, and private calls stay. -/
def under : (x : Q ⊕ Z) → Prog (Q' ⊕ Z) (Two R' V) (Two R V x)
  | .inl x => (r x).via fun y => call (R := Two R' V) (.inl y)
  | .inr z => call (R := Two R' V) (.inr z)
theorem aside_via (ν : (z : Z) → PMF (V z)) (t : Prog (Q ⊕ Z) (Two R V) α) :
    (aside ν t).via r = aside ν (t.via (under r)) := by
  rw [aside, aside, Common.via_map, Common.via_serve, Common.serve_via]
  refine congrArg (fun h => Prod.fst <$> t.serve h _) (funext fun x => funext fun T => ?_)
  rcases x with x | z
  · rw [under, Common.serve_via]
    exact (Common.via_map ..).trans ((congrArg _ ((Common.via_call ..).trans (via_self _).symm)).trans (serve_still ..).symm)
  · rw [under, serve_call, keeps, keeps]; split <;> rfl
end Aside

variable {Y : Setting} {qI : ℕ} (hI : Bounded Y.I qI) (n p : ℕ)
include hI
theorem solves_under {J Q α : Type} {R : Q → Type} [Nonempty α] {o : Q → Bool} (sm : Hop.Small o R)
    (r : (x : Bytes ⊕ Bytes) → Prog Q R (Two (fun _ => Out) (fun _ => Option Bytes) x)) (key : J → Bytes) (out : Bytes × Bytes → α)
    {F : Nilas.Adversary Y.P Y.I → J → Prog Q R α} (hF : ∀ B i, F B i = out <$> (toEuf Y.P Y.I n p B (key i)).via r)
    (route : (x : Nilas.Point Bytes Y.P.b) → Prog (Q ⊕ Nilas.Point Bytes Y.P.b) (Two R Nilas.Point.Ans) x.Ans)
    (hr : ∀ x, (byOracle Y.P Y.I p [] (.inl x)).via (under r) = route x) {k w : ℕ} (c : ℕ → ℕ) (hc : c 1 = k)
    (hw : ∀ x j, Weigh o j (route x) (c j))
    (calls : ∀ x, (under (V := Nilas.Point.Ans (IK := Bytes) (b := Y.P.b)) r x).Calls (Sum.elim o fun _ => true)
      (k * (Sum.elim Sum.isLeft (fun _ => true) x).toNat)) (le : k * perMove Y.P n qI ≤ w) :
    Nilas.Solves Y.P Y.I Nilas.Point.law o F (fun _ : Unit => True) (fun _ => route) k w (2 * k) := by
  have one (keys x) : (byOracle Y.P Y.I p keys (.inl x)).Calls (Sum.elim Sum.isLeft fun _ => true) 1 := by
    cases x <;> exact Prog.Calls.call_one _
  have two (keys y) : (byOracle Y.P Y.I p keys (.inr y)).Calls (Sum.elim Sum.isLeft fun _ => true) qI := by
    unfold byOracle
    dsimp only
    refine Prog.Calls.ite (Prog.Calls.call_zero rfl _) ?_
    split
    · simpa using Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) (hI.2.1 _ _)
    · trivial
  have hp (s : Bytes × (Rho × Mat) × List (Bytes × Kept)) (x) (g : Nilas.State Y.P Y.I) :
      ((eufHost Y.P Y.I p s.2.1 (.point x) g).via (byOracle Y.P Y.I p s.2.2)).via (under r) = (·, g) <$> route x := by
    rw [← hr, ← Common.via_map]
    refine congrArg _ ((point_via _ s.2.1 x g).trans ?_); cases x <;> rfl
  let L := playing (fun i => (eufFirst Y.P Y.I n p (key i)).via (under r))
    (fun s x g => ((eufHost Y.P Y.I p s.2.1 x g).via (byOracle Y.P Y.I p s.2.2)).via (under r))
    fun s o => out <$> (eufEnd Y.P Y.I s o).via (under r)
  have run (B) : F B = L.run B := funext fun i => by
    rw [hF, toEuf_eq, eufLayer, playing_run, playing_run, aside_via, aside, aside, Functor.map_map, Common.via_bind]
    simp only [Common.via_bind, Common.via_serve, ← _root_.map_bind, serve_map, Functor.map_map]
  refine pinned L (fun _ => ()) (point_playing _ _ _ hp) (Shaped.reduction (c := c) (adds := False) (shaped_playing _ _ _
    (f := route) hp hw (fun a => ?_) (fun s x g hx => ?_) (fun s z => ?_) False.elim) run hc ⟨uniform_point, kinds_point⟩
    small_moves sm (.inl le_rfl))
  · refine (Prog.Calls.via calls ?_).mono le
    exact Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0) (Prog.Calls.each fun _ =>
      Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hI.1) (fun _ => trivial) (by unfold perMove; nlinarith)
  · refine (Prog.Calls.via calls ?_).mono le
    cases x with
    | corrupt q =>
      unfold eufHost
      dsimp only
      split
      · trivial
      · exact calls_answered (one _) (two _) s.2.1 hx g n
    | _ => exact calls_answered (one _) (two _) s.2.1 hx g n
  · refine ((Prog.Calls.via calls (m := perMove Y.P n qI) ?_).mono le).map.law
    exact ⟨by unfold perMove; simp; omega, fun _ => trivial⟩
omit hI

theorem forgersSolve : ForgersSolve := fun Y G Λ n p qI hI => by
  constructor
  · refine solves_under hI n p (small_of_kinds [Long] (fun _ h => List.mem_singleton.1 h ▸ inferInstance)
      fun | .inl _, _ => List.mem_singleton_self _ | .inr _, h => nomatch h) _ id id (fun B i => (id_map _).symm) _
      (fun x => by cases x <;> rfl) (max · 1) rfl (fun x j => ?_) ?_ (one_mul _).le
    · cases x with
      | h y => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · rintro ((y | m) | z) <;> exact ⟨le_rfl, fun _ => trivial⟩
  · have : Nonempty Sig := ⟨⟨[], 0, fun _ => false⟩⟩
    refine solves_under hI n p (small_of_kinds [Out, Tail] (by simp only [List.forall_mem_cons]; exact ⟨inferInstance, inferInstance, nofun⟩)
      fun | .inl (.inl _), _ => .head _ | .inl (.inr _), _ => .tail _ (.head _) | .inr _, h => nomatch h) _ (fun k => (pkOf false k).1)
      (fun r => (r.1, decodeSig r.2)) (fun B i => (congrFun (toIdeal_eq ..) i).trans (congrArg _ (Common.via_via ..))) _
      (fun x => by cases x <;> rfl) (fun j => max (2 * j) 1) rfl (fun x j => ?_) ?_ le_rfl
    · cases x with
      | h y => exact ⟨rfl, by omega, fun _ => ⟨rfl, by omega, fun _ => trivial⟩⟩
      | _ => exact ⟨le_max_right _ _, fun _ => trivial⟩
    · rintro ((y | m) | z)
      exacts [⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩]
end Refine.Nilas.Code
