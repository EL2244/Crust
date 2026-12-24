import Graupel.Adaptive.Keygen.Statement.Rounds
import Graupel.Adaptive.Keygen.Proof.Costs
import Graupel.Keygen.Program.Main
/-! # All rounds on real messages: the calls of a cell -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold Common.Hop MoulinUnaided.EngineWire
open Graupel.Keygen.Whole (Names)
open Graupel.Keygen.Whole.Counting (serve_one calls_aside)
open Graupel.Keygen.Program (netMark reduce)
open Net (Seat rivals)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} {n : ℕ}

theorem each_free {Q β : Type} {R : Q → Type} {m : Q → Bool} {k : ℕ} {f : Fin k → Prog Q R β} (u : ∀ i, Law.Calls m (f i) 0) :
    Law.Calls m (each k f) 0 := by
  induction k with
  | zero => trivial
  | succ k ih => exact calls_add (n := 0) (m := 0) (u 0) fun _ => calls_add (n := 0) (m := 0) (ih fun i => u i.succ) fun _ => trivial
theorem fewer {Q α : Type} {R : Q → Type} {o o' : Q → Bool} (i : ∀ x, (o x).toNat ≤ (o' x).toNat) {p : Prog Q R α} {k : ℕ}
    (u : Law.Calls o' p k) : Law.Calls o p k := by
  induction p generalizing k with
  | ret a => trivial
  | draw l f ih => exact fun b m => ih b (u b m)
  | ask x f ih => exact ⟨(i x).trans u.1, fun r => Law.calls_mono (ih r (u.2 r)) (Nat.sub_le_sub_left (i x) _)⟩
section
variable {Q : Type} {R : Q → Type} {m : Q → Bool} {P : Parts T J F R} {a : Wire.Call J.late T N F → Bool} {b : Bool}
  (later : ∀ x, Law.Calls m (P.later x) (a x).toNat) (toss : ∀ x, Law.Calls m (P.toss x) 0) (tag : ∀ x, Law.Calls m (P.tag x) 0)
  (begin : ∀ j i w, Law.Calls m (P.begin j i w) 0) (goes : ∀ j i r x y w, Law.Calls m (P.goes j i r x y w) 0)
  (enter : ∀ j i k, Law.Calls m (P.enter j i k) b.toNat) (order : ∀ i o o', a (.order i o) = a (.order i o'))
include tag in
theorem tested_free (C l i e d x t) : Law.Calls m (tested P.tag C l i e d x t) 0 :=
  Law.calls_map.2 (each_free fun _ => calls_ite (Law.calls_map.2 (tag _)) trivial)
include toss tag in
theorem emit_free (u j i l ns d y) : Law.Calls m (emit P u j i l ns d y) 0 := by
  refine calls_add (n := 0) (m := 0) ?_ fun x => calls_add (n := 0) (m := 0) ?_ fun _ => trivial
  · cases Option.filter (fun e => decide (Net.Opens e)) _
    exacts [trivial, Law.calls_map.2 (toss _)]
  · cases Option.bind _ _
    exacts [trivial, each_free fun _ => calls_ite (tag _) trivial]
/-- The mark on moves that a mark on the calls of the later rounds gives. -/
def marked (a : Wire.Call J.late T N F → Bool) (b : Bool) : Move T J F → Bool | .late x => a x | .pass .. => b | _ => false
include later toss tag begin goes enter order in
theorem moves_calls (C x u) : Law.Calls m (moves n P C x u) (marked a b x).toNat := by
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩
  · rcases x with x | x | x | ⟨i, _ | _⟩ | x | x | _
    case order.begin =>
      simp only [moves]
      cases u.went i
      exacts [trivial, Law.calls_map.2 (Law.calls_mono (later _) (congrArg Bool.toNat (order ..)).le)]
    case seat => trivial
    all_goals exact Law.calls_map.2 (later _)
  · exact calls_ite trivial (Law.calls_map.2 (begin ..))
  · exact calls_ite trivial (calls_add (n := 0) (m := 0) (toss _) fun _ => calls_add (n := 0) (m := 0) (toss _) fun _ =>
      calls_add (n := 0) (m := 0) (toss _) fun _ => trivial)
  · simp only [moves]
    rcases Option.bind _ _ with _ | ⟨y, e, ns⟩
    · trivial
    refine calls_ite trivial (calls_add (n := 0) (m := 0) ?_ fun _ => calls_ite trivial (calls_add (n := 0) (m := 0) ?_ fun o => ?_))
    · cases e; exacts [trivial, tested_free tag ..]
    · cases e.filter Net.Opens; exacts [trivial, toss _]
    · cases o; exacts [trivial, calls_add (n := 0) (m := 0) (goes ..) fun _ => emit_free toss tag ..]
  · simp only [moves]
    rcases Option.bind _ _ with _ | ⟨y, k⟩
    · trivial
    exact calls_ite trivial (calls_le (n := 0) (tested_free tag ..) (fun _ => calls_ite trivial (Law.calls_map.2 (enter ..))) (zero_add _).le)
  · exact Law.calls_map.2 (toss _)
  · exact calls_ite (Law.calls_map.2 (tag _)) trivial
  · trivial
  · exact calls_ite (Law.calls_map.2 (toss _)) trivial
end
variable {loads : Table → Prop} {c : Count} {h : Seat N} {a : Wire.Call J.late T N F → Bool} {b : Bool}
theorem cell_calls (seat : ∀ j x, a (.seat j x) = b) (order : ∀ i o o', a (.order i o) = a (.order i o')) {A : Adversary T J F} {k : ℕ}
    (u : ∀ s, Law.Calls (marked a b) (A s) k) (y) : Law.Calls (netMark (H := after T J loads F c h) a b) (cell T J loads F c n h A y) k := by
  let m₁ : Upper T J loads F c h → Bool := onBelow (netMark (H := after T J loads F c h) a b)
  let m : Upper T J loads F c h ⊕ Toss J → Bool := onBelow m₁
  have watch' (i d w y) : Law.Calls m (watch T J loads F c h i d w y) 0 := ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have up (x) : Law.Calls m (onward T J loads F c h x) (a x).toNat := Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  have all (s C x v) : Law.Calls m (moves n (far T J loads F c h s) C x v) (marked a b x).toNat := moves_calls (P := far T J loads F c h s) up
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ => ⟨le_rfl, fun _ => trivial⟩)
    (fun _ _ _ => calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => watch' ..⟩)
    (fun _ _ _ _ _ _ => calls_ite (fun _ _ => trivial) ⟨le_rfl, fun _ => watch' ..⟩)
    (fun _ _ _ => calls_ite (Law.calls_mono (up _) (congrArg Bool.toNat (seat ..)).le) (Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩)) order ..
  refine calls_aside _ (Law.calls_map.2 (serve_one (o := m) (fun x z => ?_) (serve_one (h := tracked n (far T J loads F c h _))
    (fun x v => Law.calls_map.2 (all _ v.2 x v.1)) (u _) _) _))
  rcases x with x | x
  · exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  cases x with
  | reveal s j d =>
    rw [tossing]
    split
    exacts [⟨le_rfl, fun _ _ _ => trivial⟩, fun _ _ => trivial]
  | _ => exact fun _ _ => trivial
attribute [local irreducible] Law.Calls reduce cell
/-- The adversary of the later rounds over the ideal engine keeps the counts. -/
theorem counted {A : Adversary T J F} {qH q M m : ℕ} (u : Counted T J F A qH q M m) :
    Wire.Counted J.late T N F (reduce (after T J loads F c h) N N (rivals N h) 0 n (cell T J loads F c n h A)) qH q M := by
  have go {o : Wire.Call J.late T N F ⊕ Names → Bool} {b k} (e : ∀ σ, o (.inr σ) = b) (seat : ∀ j x, o (.inl (.seat j x)) = b)
      (order : ∀ i x x', o (.inl (.order i x)) = o (.inl (.order i x'))) (v : ∀ s, Law.Calls (marked (o ∘ .inl) b) (A s) k) :
      Law.Calls o (reduce (after T J loads F c h) N N (rivals N h) 0 n (cell T J loads F c n h A) ()) k := by
    obtain ⟨a, rfl⟩ : ∃ a, o = Sum.elim a fun _ => b := ⟨o ∘ .inl, funext fun | .inl _ => rfl | .inr σ => e σ⟩
    exact Keygen.Program.Main.network_counts _ (after T J loads F c h) N N _ 0 n _ a b _ (cell_calls seat order v) ()
  refine ⟨go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_, go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_,
    go (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) fun s => ?_⟩
  · convert u.oracles s using 2 with x; cases x <;> rfl
  · refine fewer (fun x => ?_) (u.hashes s)
    rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [marked, Wire.isHash]
  · convert u.later s using 2 with x; cases x <;> rfl
theorem costs_of (w : Wire.Costs) : Costs := fun T N J loads E F c _ _ qH q M _ h1 h2 h3 u h =>
  w J.late T N loads E F c _ qH q M h1 h2 h3 (counted u) h.party false
end Graupel.Adaptive.Keygen.Rounds
