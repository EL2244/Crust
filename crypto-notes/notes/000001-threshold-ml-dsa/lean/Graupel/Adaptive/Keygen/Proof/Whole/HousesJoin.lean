import Graupel.Adaptive.Keygen.Statement.Houses
import Graupel.Adaptive.Keygen.Proof.Committees.Join
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Costs
/-! # Many committees on real messages: the calls of the layer, and the bound -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Houses
open Classical Finset Function Common Common.Threshold Common.Hop Common.Channels
open Graupel.Keygen.Whole.Counting (serve_one)
open Counting
open ManyRounds (Among marked)
set_option exponentiation.threshold 600

section
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {n Q : ℕ}
  {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}
/-- The calls of the shared oracles among the cells. -/
def onAsk {m : ℕ} : RoundsKeyed.Inner J m → Bool | .inl (.inl _) => true | _ => false
def among {m : ℕ} (o : Wire.Call (RoundsKeyed.joint J m).late T N F ⊕ Keygen.Whole.Names → Bool) : Among T (RoundsKeyed.joint J m) F → Bool
  | .within _ x => o (.inl x) | _ => false
theorem own_calls {m : ℕ} (s) {a : Among T (RoundsKeyed.joint J m) F → Bool} (o : Rounds.Below (RoundsKeyed.joint J m) → Bool) (seat : ∀ s j x, a (.seat s j x) = false)
    (order : ∀ s i x x', a (.within s (.order i x)) = a (.within s (.order i x'))) (tag : ∀ z, o (.inl (.inr z)) = false)
    (toss : ∀ z, o (.inr z) = false) (y u) : Law.Calls (Sum.elim a o) (ManyRounds.ownMoves T _ F n s y u) (marked a false y).toNat := by
  have tags (z) : Law.Calls (Sum.elim a o) ((ManyRounds.own T (RoundsKeyed.joint J m) F s).tag z) 0 := calls_call _ (congrArg Bool.toNat (tag z)).le
  refine ManyRounds.moves_calls (fun C x u => Law.calls_mono (Rounds.moves_calls (P := ManyRounds.own T (RoundsKeyed.joint J m) F s) (a := fun _ => false)
    (b := false) (fun _ => trivial) (fun z => calls_call _ (congrArg Bool.toNat (toss z)).le) tags (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => rfl) ..) (by cases x <;> rfl)) tags (fun _ => calls_call _ le_rfl)
    (fun _ _ _ _ => ?_) order y u
  exact ⟨(congrArg Bool.toNat (seat ..)).le, fun _ => trivial⟩
theorem inner_calls {m : ℕ} (s y v) : Law.Calls onAsk (SessionsKeyed.inner T J m loads F n Q s y v)
    (1 * (SessionsKeyed.marks y 0).toNat + 16384 * (SessionsKeyed.marks y 2).toNat) := by
  let o : Rounds.Below (RoundsKeyed.joint J m) → Bool := onBelow onAsk
  have wire (x : Wire.Call (RoundsKeyed.joint J m).late T N F) (w) : Law.Calls o (Rounds.cells _ (Wire.answer _ T N loads F (.inl x) w))
      (1 * (Wire.isOracle _ T N F (.inl x)).toNat + 16384 * (Wire.isMessage _ T N F (.inl x)).toNat) := by
    have := (ManyRounds.weighs_answer (loads := loads) (a := 1) (b := 0) (k := 16384) le_rfl x w).calls
      (c := fun z => z.isLeft) fun z => by rcases z with _ | _ <;> simp [Wire.cells]
    refine Law.calls_mono (calls_via (k := 1) this fun z => calls_call _ ?_) (by simp [Wire.rate])
    rcases z with _ | _ <;> exact le_rfl
  have one := own_calls (n := n) s (a := among (Wire.isOracle _ T N F)) o (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) y v.1.1
  have two := own_calls (n := n) s (a := among (Wire.isMessage _ T N F)) (fun _ => false) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) y v.1.1
  refine Law.calls_map.2 (serve_one (o := o) (fun x t => ?_) (Law.calls_mono (serve_pair (k := 1) (k' := 16384) (fun x w => ?_) one two _) ?_) _)
  · cases x; exacts [Law.calls_map.2 (calls_call _ le_rfl), fun _ _ => trivial]
  · obtain ⟨a, L, l⟩ := w
    rcases x with (⟨b, x⟩ | i | b | _) | z
    · have e {α β : Type} (f : α → β) (p : Wire.Code (RoundsKeyed.joint J m).late α) : Rounds.cells _ (f <$> p) = f <$> Rounds.cells _ p := Common.via_map ..
      simp only [ManyRounds.below, ManyRounds.halls]
      split_ifs
      · rw [e]; exact Law.calls_map.2 (wire ..)
      · cases Option.filter _ _
        · trivial
        · rw [Option.elim_some, e]; exact Law.calls_map.2 (wire ..)
    exacts [trivial, trivial, trivial, Law.calls_map.2 (calls_call _ (by simp))]
  · cases y <;> simp [marked, among, SessionsKeyed.marks]
/-- The marks of Counted on the calls of one committee. -/
def mark (i : Fin 4) : Entire.Call T J F n κ → Bool | .move x => SessionsKeyed.marks x i | .fall _ => i = 2 | _ => false
omit [Fintype K₀] [Inhabited K₀] in
theorem answer_calls (d own) (i : Fin 4) (order : ∀ s j x x', SessionsKeyed.marks (T := T) (J := J) (m := 2 * n) (F := F) (.within s (.order j x)) i =
      SessionsKeyed.marks (T := T) (J := J) (m := 2 * n) (F := F) (.within s (.order j x')) i)
    (fall : ∀ j, SessionsKeyed.marks (T := T) (J := J) (m := 2 * n) (F := F) (.fall j) i = decide (i = 2))
    (early : ∀ x, SessionsKeyed.marks (T := T) (J := J) (m := 2 * n) (F := F) (.early x) i = false) (x u) :
    Law.Calls (onBelow (SessionsKeyed.marks · i)) (Entire.answer T J F n κ d own x u) (mark i x).toNat := by
  obtain ⟨b, w⟩ := u
  cases x with
  | move x =>
    rcases x with ⟨a, x | x | x | ⟨j, _ | _⟩ | x | x | _⟩ | _ | _ | (_ | _ | _ | ⟨j, r, _⟩ | _ | _ | _ | _ | _) <;>
      first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | skip
    · exact ⟨(congrArg Bool.toNat (order ..)).le, fun _ => trivial⟩
    · simp only [Entire.answer, Entire.named]
      cases w j r
      exacts [trivial, ⟨(congrArg Bool.toNat (early _)).le.trans (Nat.zero_le _), fun _ => trivial⟩]
  | fall j => exact ⟨(congrArg Bool.toNat (fall _)).le, fun _ => trivial⟩
  | pair | tag => exact Law.calls_map.2 (calls_ite trivial ⟨le_rfl, fun _ => trivial⟩)
  | own | half => exact ⟨le_rfl, fun _ => trivial⟩
  | hand => exact calls_ite trivial (calls_le (m := 0) (calls_each (n := 0) fun _ => calls_ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
      (fun _ => trivial) le_rfl)
omit [Fintype K₀] [Inhabited K₀] in
theorem step_calls (d s x u) : Law.Calls (onBelow (onBelow fun _ => true)) (step T J loads F n Q κ d s x u)
    (1 * (mark 0 x).toNat + 16384 * (mark 2 x).toNat) := by
  refine Law.calls_map.2 (serve_pair (fun y v => ?_) (answer_calls _ _ 0 (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ..)
    (answer_calls _ _ 2 (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ..) _)
  rcases y with y | z | z
  · have : Law.Calls onAsk (loose T J loads F n Q s y v) (1 * (SessionsKeyed.marks y 0).toNat + 16384 * (SessionsKeyed.marks y 2).toNat) := by
      cases y <;> first | exact inner_calls .. | trivial
    refine Law.calls_mono (calls_via (k := 1) this ?_) (one_mul _).le
    rintro ((z | z | z | z) | z) <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
omit [Fintype K₀] [Inhabited K₀] in
theorem keeps_calls {X Z : Type} {R : X → Type} {V : Z → Type} {o : X → Bool} (μ : (z : Z) → PMF (V z)) (y t) :
    Law.Calls o (keeps (V := R) μ y t) (onBelow o y).toNat := by
  rcases y with y | y
  · exact Law.calls_map.2 (calls_call _ le_rfl)
  · simp only [keeps]
    cases t y
    exacts [fun _ _ => trivial, trivial]
omit [Fintype K₀] [Inhabited K₀] in
theorem kept_calls {α : Type} {p : Cells κ N α} {k} (u : Law.Calls (onBelow (onBelow fun _ => true)) p k) (t) :
    Law.Calls (fun _ => true) (kept κ p t) k := Law.calls_map.2 (serve_one (keeps_calls _) (serve_one (keeps_calls _) u _) _)
end

attribute [local irreducible] Moulin.Engine.crs in
theorem costs : Costs := fun K T N J loads E F c n Q K₀ _ _ κ A _ qH q qF qK M m' k u => by
  have around {o : Entire.Call (T k) (J k) F n κ → Bool} {l} (h : ∀ d z y, Law.Calls o
      ((A y).serve (serving T N J loads F n Q κ k d z) fun _ => .start ..) l) (s) : Law.Calls o (layer T N J loads F n Q κ k A s) l :=
    calls_le (n := 0) (fun _ _ => trivial) (fun d => calls_le (Committees.draws_calls _)
      (fun z => calls_le (m := 0) (h ..) (fun _ => trivial) le_rfl) (zero_add l).le) (zero_add l).le
  have mine (d z x v) : serving T N J loads F n Q κ k d z ⟨k, x⟩ v = (·, v) <$> call x := dif_pos rfl
  have far (d z) {j} (e : j ≠ k) (x v) {o : Entire.Call (T k) (J k) F n κ → Bool} {a} (ask : ∀ y, Law.Calls o (asking (T k) (J k) F n κ y) a) :
      Law.Calls o (serving T N J loads F n Q κ k d z ⟨j, x⟩ v) (a * (1 * (mark 0 x).toNat + 16384 * (mark 2 x).toNat)) := by
    rw [show serving T N J loads F n Q κ k d z ⟨j, x⟩ v = (answer T N J loads F n Q κ d z ⟨j, x⟩ v).via _ from dif_neg e]
    exact calls_via (Law.calls_map.2 (kept_calls (step_calls ..) _)) fun y => Law.calls_mono (ask y) (Nat.mul_one a).ge
  have free {o : Entire.Call (T k) (J k) F n κ → Bool} {o' : Move T N J F n κ → Bool} {l} (h : ∀ s, Law.Calls o' (A s) l)
      (own : ∀ x, o x = o' ⟨k, x⟩) (ask : ∀ y, Law.Calls o (asking (T k) (J k) F n κ y) 0) (s) :
      Law.Calls o (layer T N J loads F n Q κ k A s) l := by
    refine around (fun d z y => serve_one (fun ⟨j, x⟩ v => ?_) (h y) _) s
    by_cases e : j = k
    · subst e; rw [mine]; exact Law.calls_map.2 (calls_call _ (congrArg Bool.toNat (own x)).le)
    · exact Law.calls_mono (far d z e x v ask) (by simp)
  refine ⟨fun i => ?_, free u.keyed (fun x => by cases x <;> rfl) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩,
    free u.halves (fun x => by cases x <;> rfl) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩⟩
  match i with
  | 0 =>
    refine fun s => Law.calls_mono (around (fun d z y => serve_pair (k := 1) (k' := 16384) (fun ⟨j, x⟩ v => ?_) (u.moves 0 y) (u.moves 2 y) _) s)
      (by simp)
    by_cases e : j = k
    · subst e; rw [mine]; exact Law.calls_map.2 (calls_call _ (by cases x <;> simp))
    · refine Law.calls_mono (far d z e x v (a := 1) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) ?_
      cases x <;> simp [mark]
  | 1 => exact free (u.moves 1) (fun x => by cases x <;> rfl) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
  | 2 => exact free (u.moves 2) (fun x => by cases x <;> rfl) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
  | 3 => exact free (u.moves 3) (fun x => by cases x <;> rfl) fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
attribute [local irreducible] Law.Calls layer in
theorem holds_of (splits : Splits) {b : Net.Bound} (whole : Entire.Holds b) : Holds b :=
  fun K T N J loads E F c n Q K₀ _ _ κ A fit ε qH q qF qK M m' ε0 blind right few u =>
  (splits K T N J loads E F c n Q K₀ κ A fit).trans (sum_le_sum fun k _ => whole (T k) (N k) (J k) loads E F c n Q K₀ κ _ _ q qF qK M m'
    (fit k).2.2 few (costs K T N J loads E F c n Q K₀ κ A fit qH q qF qK M m' k u) ε (fit k).1 (fit k).2.1 ε0 blind right)
theorem fromStandard_of (splits : Splits) (whole : Entire.FromStandard) : FromStandard := fun x l =>
  ⟨fun y l' => holds_of splits ((whole x l).1 y l'), fun p pre S a b => holds_of splits ((whole x l).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.Houses
