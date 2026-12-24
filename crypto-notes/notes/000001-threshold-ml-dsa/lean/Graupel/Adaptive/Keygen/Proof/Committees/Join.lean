import Graupel.Adaptive.Keygen.Proof.Committees.Splits
import Graupel.Adaptive.Keygen.Proof.Many.Join
/-! # Many committees: the calls of the layer, and the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Committees
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole.Counting (serve_one)
open Counting

section
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ}
theorem later_calls {α : Type} {p : Keygen.Code α} {j} (u : Law.Calls (fun _ => true) p j) :
    Law.Calls (onBelow fun _ => true) (Net.later N p) j := (one_mul j) ▸ calls_via (k := 1) u fun _ => calls_one _
theorem loosely_calls (s x) (u : Many.Stand T N D F) : Law.Calls (onBelow fun _ => true) (loosely loads c n s x u)
    (1 * (Many.isOracle T N F x).toNat + 16384 * (Many.isLate T N F x).toNat) := by
  have go (C y w) := Net.engine_calls (m := onBelow (Z := Moulin.Engine.Echo × Net.Digest N) fun _ : Ask => true) (n := n) (C := C)
    (toss := fun e d => (call (Sum.inr (e, Net.root d)) : Net.Code N _)) (begin := fun j i w => sample (Net.begin N s j i w))
    (goes := fun j i r x a w => sample (Net.goes N j i r x a w)) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) y w
  obtain ⟨w, L, S⟩ := u
  rcases x with z | i | ⟨j, x⟩ | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  · exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · show Law.Calls _ (Many.plainly loads c n s (.within j x) (w, L, S)) _
    rw [Many.plainly_within]
    rcases S[j]?.filter _ with _ | y
    · trivial
    · refine Law.calls_map.2 (Law.calls_mono (later_calls (Many.real_calls x y.2)) ?_)
      simp only [Many.isOracle, Many.isLate]
      cases Keygen.isOracle T N F (.inl x) <;> simp
  · exact Law.calls_map.2 (Law.calls_mono (go ..) (Nat.zero_le _))
  · exact Law.calls_map.2 (Law.calls_mono (go ..) (Nat.zero_le _))
  · exact calls_ite (Law.calls_map.2 ⟨Nat.zero_le _, fun _ => trivial⟩) trivial
  · exact calls_ite (fun _ _ _ _ _ _ => trivial) trivial
  · trivial
theorem hall_calls (z x) (u : Hall T N loads D F c) : Law.Calls (fun _ => true) (inHall T N loads D F c n z x u)
    (1 * (Many.isOracle T N F x).toNat + 16384 * (Many.isLate T N F x).toNat) := by
  refine Law.calls_map.2 (serve_one (fun y t => ?_) (loosely_calls _ x u.1) _)
  rcases y with y | y
  · exact Law.calls_map.2 (calls_one _)
  · simp only [keeps]
    cases t y
    exacts [fun _ _ => trivial, trivial]
end
theorem draws_calls {Q α : Type} {R : Q → Type} {o : Q → Bool} (p : Moulin.Engine.M α) : Law.Calls o (Moulin.Engine.draws p : Prog Q R α) 0 := by
  induction p with
  | ret a => trivial
  | coin m k ih => exact fun b _ => ih b
  | ask x k ih => cases x with
    | hash y => exact ih _
    | gauss a b => exact fun y _ => ih y
    | pick μ => exact fun y _ => ih y
attribute [local irreducible] Moulin.Engine.crs in
theorem costs : Costs := fun K T N loads D E F c n A _ qH M k u s => by
  have one {o : Many.Move (T k) (N k) F → Bool} {a b : ℕ} (ask : ∀ y, (o (.ask y)).toNat ≤ a)
      (own : ∀ x, (o x).toNat ≤ a * (Many.isOracle _ _ F x).toNat + b * (Many.isLate _ _ F x).toNat) (step : a * 16384 ≤ b) :
      Law.Calls o (layer T N loads D F c n k A s) (a * qH + b * M) := by
    refine (zero_add (a * qH + b * M)) ▸ calls_add (draws_calls _) fun z => Law.calls_map.2 (serve_pair (fun x v => ?_) (u _).1 (u _).2 _)
    obtain ⟨j, x⟩ := x
    by_cases e : j = k
    · subst e
      rw [show serving T N loads D F c n j _ ⟨j, x⟩ v = (·, v) <$> call x from dif_pos rfl]
      exact Law.calls_map.2 (calls_call _ (own x))
    · rw [show serving T N loads D F c n k _ ⟨j, x⟩ v = (answer T N loads D F c n _ ⟨j, x⟩ v).via _ from dif_neg e]
      refine Law.calls_mono (calls_via (k := a) (Law.calls_map.2 (hall_calls ..)) fun y => calls_call _ ((ask y).trans (Nat.mul_one a).ge)) ?_
      rw [mul_add, one_mul, ← mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ step) _
  exact ⟨Law.calls_mono (one (a := 1) (b := 16384) (fun _ => le_rfl) (fun _ => by omega) le_rfl) (by omega),
    Law.calls_mono (one (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => by omega) (by norm_num)) (by omega)⟩
attribute [local irreducible] Law.Calls layer Many.cell Many.soloist in
theorem holds_of {b : Net.Bound} (many : Many.OnNetwork b) : Holds b := fun K T N loads D E F c n A fit ε qH M ε0 blind right u => by
  refine (splits K T N loads D E F c n A fit).trans (sum_le_sum fun k _ => ?_)
  have := many (T k) (N k) loads D E F c n _ ε _ M (fit k).1 (fit k).2.1 (fit k).2.2 ε0 blind right (costs K T N loads D E F c n A fit qH M k u)
  rwa [show qH + 16384 * M + 16387 * M = qH + 32771 * M by ring,
    show ((qH + 16384 * M : ℕ) : ℝ) + 16387 * M = qH + 32771 * M by push_cast; ring] at this
theorem plain : Holds Net.plain := holds_of Many.plain
theorem fromStandard : FromStandard := fun x q =>
  ⟨fun y l => holds_of ((Many.fromStandard x q).1 y l), fun p pre S a b => holds_of ((Many.fromStandard x q).2 p pre S a b)⟩

/-! ## Machines -/
theorem via_pair {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {a b : Q → Bool} {o : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} {k k' : ℕ}
    (hg : ∀ x, Law.Calls o (g x) (k * (a x).toNat + k' * (b x).toNat)) {p : Prog Q R α} {m m' : ℕ} (u : Law.Calls a p m)
    (u' : Law.Calls b p m') : Law.Calls o (p.via g) (k * m + k' * m') := by
  have := serve_pair (g := fun x (_ : Unit) => (·, ()) <$> g x) (fun x _ => Law.calls_map.2 (hg x)) u u' ()
  rw [serve_still] at this
  exact Law.calls_map.1 this
theorem seats : Seats := fun K T N D E F Machine place A qH M f u z => by
  constructor
  · refine Law.calls_mono (via_pair (k := 1) (k' := 0) (fun x => ?_) (u z).1 (u z).2.2) (by omega)
    rcases x with x | a
    · exact calls_call _ (by simp)
    · refine Law.calls_mono (calls_each (n := 0) fun k => ?_) (by simp)
      split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · refine Law.calls_mono (via_pair (k := 1) (k' := K) (fun x => ?_) (u z).2.1 (u z).2.2) (by omega)
    rcases x with x | a
    · exact calls_call _ (by simp)
    · refine Law.calls_mono (calls_each (n := 1) fun k => ?_) (by simp)
      split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
end Graupel.Adaptive.Keygen.Committees
