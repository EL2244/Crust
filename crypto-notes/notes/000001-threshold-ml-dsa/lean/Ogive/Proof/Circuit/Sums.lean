import Ogive.Proof.Circuit.Run
/-! # The pieces sum to the values -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ} {C : Circuit}

theorem twice (a : Bits J) : a + a = 0 := funext fun n => CharTwo.add_self_eq_zero (a n)
theorem square (a : Bits J) : a * a = a := funext fun n => (by decide : ∀ b : ZMod 2, b * b = b) (a n)
theorem three (c : Fin 3) : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧ c + 1 + 2 = c ∧ c + 2 + 2 = c + 1 ∧ c + 1 + 1 = c + 2 ∧ c + 2 + 1 = c := by
  revert c; decide
theorem cases₃ (c g : Fin 3) : g = c ∨ g = c + 1 ∨ g = c + 2 := by revert c g; decide
theorem sum_from {M : Type} [AddCommMonoid M] (c : Fin 3) (a : Fin 3 → M) : ∑ g, a g = a c + a (c + 1) + a (c + 2) := by
  fin_cases c <;> simp [Fin.sum_univ_three] <;> abel
theorem sum_pieces (x : Fin 3 → Store J) (w : Wire) : ∑ g, w.piece g (x g) = w.value (fun g => (x g).bit) fun t => ∑ g, (x g).z t := by
  induction w with
  | add a b ha hb => simp only [Wire.piece, Wire.value, sum_add_distrib, ha, hb]
  | _ => simp [Wire.piece, Wire.value]
theorem sum_cross (x : Fin 3 → Store J) (t : ℕ) :
    ∑ i, C.cross i (x i) (x (i + 2)) t = Gate.value (fun g => (x g).bit) (fun t => ∑ g, (x g).z t) (C.gates.getD t []) := by
  unfold Circuit.cross Gate.value
  induction C.gates.getD t [] with
  | nil => simp
  | cons p G ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib (f := fun i => _ + _ + _), ih, ← sum_pieces]
    congr 1
    simp only [Fin.sum_univ_three, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring
theorem sum_term (x : Fin 3 → Store J) (t : ℕ) :
    ∑ i, C.term i (x i) (x (i + 2)) t = Gate.value (fun g => (x g).bit) (fun t => ∑ g, (x g).z t) (C.gates.getD t []) := by
  simp only [Circuit.term_eq, sum_add_distrib, sum_cross]
  rw [show ∑ i, (x (i + 2)).blind t = _ from Equiv.sum_comp (Equiv.addRight 2) fun i => (x i).blind t, twice, zero_add]
theorem sums : Sums := fun C ord J x h w hw => by
  rw [sum_pieces]
  exact Wire.value_congr (hw.reads (ord.unique (fun t ht => (sum_congr rfl fun i _ => h i t ht).trans (sum_term x t)) (ord.plain _)))

theorem Store.ext' {a b : Store J} (h₁ : a.bit = b.bit) (h₂ : a.blind = b.blind) (h₃ : a.z = b.z) : a = b := by
  cases a; cases b; cases h₁; cases h₂; cases h₃; rfl
/-- Stores on given streams, with nothing past the last gate. -/
def Circuit.On (C : Circuit) (s : Fin 3 → C.Streams J) (x : Fin 3 → Store J) : Prop :=
  ∀ g, (x g).bit = ext (s g).1 ∧ (x g).blind = ext (s g).2 ∧ ∀ t, ¬ t < C.size → (x g).z t = 0
/-- The relations have one solution. -/
theorem Circuit.On.unique (ord : C.Ordered) {s : Fin 3 → C.Streams J} {x y : Fin 3 → Store J} (hx : C.On s x) (hy : C.On s y)
    (mx : ∀ i, C.Meets i (x i) (x (i + 2))) (my : ∀ i, C.Meets i (y i) (y (i + 2))) : x = y := by
  have key (t) : ∀ i, (x i).z t = (y i).z t := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i
      by_cases ht : t < C.size
      · rw [mx i t ht, my i t ht, Circuit.term_eq, Circuit.term_eq, (hx _).2.1, (hx _).2.1, (hy _).2.1, (hy _).2.1,
          Circuit.cross_congr ((hx _).1.trans (hy _).1.symm) ((hx _).1.trans (hy _).1.symm) (ord.reads ht fun u hu => ⟨ih u hu _, ih u hu _⟩)]
      · rw [(hx i).2.2 t ht, (hy i).2.2 t ht]
  exact funext fun i => Store.ext' ((hx i).1.trans (hy i).1.symm) ((hx i).2.1.trans (hy i).2.1.symm) (funext (key · i))

namespace Circuit.Settled
variable {net : Net J} {s : Fin 3 → C.Streams J} {x : Places J} (h : C.Settled net s x)
include h
theorem meets (i : Fin 3) : C.Meets i (x i).1 (x i).2 := fun t ht => (h.sent i t).trans (if_pos ht)
theorem agree {i : Fin 3} (e : (x (i + 1)).2.z = (x i).1.z) : (x (i + 1)).2 = (x i).1 := by
  have a := h.heldBit (i + 1); have b := h.heldBlind (i + 1)
  rw [(three i).2.2.2.1, ← h.ledBit] at a; rw [(three i).2.2.2.1, ← h.ledBlind] at b
  revert a b e; rcases (x (i + 1)).2 with ⟨_, _, _⟩; rcases (x i).1 with ⟨_, _, _⟩; rintro rfl rfl rfl; rfl
/-- A link that the network leaves alone. -/
theorem arrives {i : Fin 3} (e : ∀ m z t, net m z i t = z i t) : (x (i + 1)).2.z = (x i).1.z := funext fun t => by
  rw [h.got, (three i).2.2.2.1, e, Circuit.cut, if_pos le_rfl, h.sent]; split_ifs <;> rfl
theorem bits (c g : Fin 3) : (beside c x g).bit = ext (s g).1 := by
  unfold beside; split_ifs with e
  · rw [h.heldBit, (three c).2.2.2.1, e]
  · exact h.ledBit g
theorem checked {c : Fin 3} (k : C.Tested c x) : (x (c + 2)).2 = (x (c + 1)).1 ∧ ∀ i, C.Meets i (beside c x i) (beside c x (i + 2)) := by
  obtain ⟨a, b, -, d, e, f, -⟩ := three c
  have one : (x (c + 2)).2 = (x (c + 1)).1 := f ▸ h.agree (f ▸ k.1)
  refine ⟨one, fun i => ?_⟩
  rcases cases₃ c i with rfl | rfl | rfl
  · simpa only [beside, if_true, if_neg b] using k.2
  · simpa only [beside, if_neg a, d, if_true] using h.meets (c + 1)
  · simpa only [beside, if_neg a, if_neg b, e, one] using h.meets (c + 2)
theorem on_led : C.On s fun g => (x g).1 := fun g => ⟨h.ledBit g, h.ledBlind g, fun t ht => (h.sent g t).trans (if_neg ht)⟩
theorem on_beside (c : Fin 3) : C.On s (beside c x) := fun g => by
  refine ⟨h.bits c g, ?_⟩
  unfold beside; split_ifs with e
  · exact ⟨by rw [h.heldBlind, (three c).2.2.2.1, e], fun t ht => (h.got _ t).trans (if_neg ht)⟩
  · exact (h.on_led g).2
theorem held (a : Arrived x) (i : Fin 3) : (x i).2 = (x (i + 2)).1 := by
  have := h.agree (a (i + 2))
  rwa [(three i).2.2.2.2.2.2] at this
end Circuit.Settled
theorem Circuit.Settled.faithful_held {s : Fin 3 → C.Streams J} {x : Places J} (h : C.Settled faithful s x) (i : Fin 3) : (x i).2 = (x (i + 2)).1 :=
  h.held (fun _ => h.arrives fun _ _ _ => rfl) i
theorem Circuit.On.faithful (ord : C.Ordered) {s : Fin 3 → C.Streams J} {x : Fin 3 → Store J} (hx : C.On s x) (mx : ∀ i, C.Meets i (x i) (x (i + 2))) :
    x = fun g => (C.run faithful s g).1 := let h := settles C ord J Wires.faithful s; hx.unique ord h.on_led mx fun i => h.faithful_held i ▸ h.meets i
theorem runs : Runs := fun C ord J s c => by
  have y := settles C ord J faithful s
  refine ⟨fun net => ?_, ?_⟩
  · have h := settles C ord J net s
    refine ⟨h.meets c, fun a => funext fun i => ?_, fun k => ⟨(h.on_beside c).faithful ord (h.checked k).2, fun w hw =>
      ⟨by rw [(h.checked k).1], by rw [sums C ord J _ (h.checked k).2 w hw, funext (h.bits c)]⟩⟩⟩
    have e := congrFun (h.on_led.faithful ord fun i => h.held a i ▸ h.meets i)
    exact Prod.ext (e i) (by rw [h.held a, y.faithful_held, e])
  · have a (i) := y.agree (y.arrives (i := i) fun _ _ _ => rfl)
    obtain ⟨-, -, -, -, -, f, g⟩ := three c
    refine ⟨⟨congrArg Store.z (f ▸ a (c + 1)), ?_⟩, a c⟩
    rw [a c, ← a (c + 2), g]; exact y.meets c
end Ogive.Wires
