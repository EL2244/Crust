-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.PkDealEntry`.
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealPoly
import MoulinMajority.Adaptive.Counted.Proof.Code.PkDealSize
open Cost MoulinMajority.Check MoulinMajority.Adaptive.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.PkDeal
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Adaptive.Code.Early
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {t : Task G} {x : Ctx G} {y : Bool} {i : Party G}

def dealings (t : Task G) (y : Bool) : ℕ := ceilDiv (count t y).1 (Packed.width t)
theorem dealings_made : Made 300 fun g => ∀ (G : Setup) E (t : Task G) (y : Bool) N u₁ u₂, most y ≤ N → Has pview t u₁ → Has (_root_.Cost.sized 2) y u₂ →
    Ev E (pair u₁ u₂) (dealings t y) (upto N) g 400 :=
  ⟨_, fun _ E t y N u₁ u₂ e h _ => ((Ev.wantCode (e := ((count t y).1 + Packed.width t - 1) / Packed.width t)).upto
    ((dealings_le h.out.ok.facts y).trans e)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def entryCell (z : (ℕ → Prop) × ℕ × Vals × ℕ) (a : Twin) (g : ℕ) : Twin :=
  (fun b : Twin => (b.1, if g < z.2.2.2 then b.2 else 0)) (if z.1 (g % z.2.1) then a - z.2.2.1 g else 0)
abbrev entryParts : _root_.Cost.Rep ((ℕ → Prop) × ℕ × Vals × ℕ) := _root_.Cost.both (lower 128 (_root_.Cost.sized 2)) (_root_.Cost.both (upto 128) (_root_.Cost.both deals (upto (2 ^ 17))))
theorem entryCell_made : Made 800 fun g => ∀ E z (a : Twin) (n : ℕ) u₁ u₂ u₃, n % z.2.1 < 128 → Has entryParts z u₁ → Has twin a u₂ →
    Has dealing n u₃ → Ev E (pair (pair u₁ u₂) u₃) (entryCell z a n) twin g 9000 :=
  ⟨_, fun E z a n u₁ u₂ u₃ l _ _ _ =>
    have := ev_at (E := E) (v := pair (pair u₁ u₂) u₃) (seek _ _ z.1) (Ev.wantCode (e := n % z.2.1)) l
    (hold (p := twin) (fun b : Twin => (b.1, if n < z.2.2.2 then b.2 else 0)) (seekAs _ _ _ _) fun b => seekAs _ _ _ twin).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem entry_cell (j : Party G) {g : ℕ} (l : g < dealings x.t y) : entry x.t x.i x.o y j g = entryCell (fun g => j ∈ toldParties x.t y x.i g,
    (holders x.t y).length, nth ((x.o.streams j).1 (.point y)), ceilDiv (count x.t y).2 (Packed.width x.t)) (Packed.poly x.t x.i x.o y (G.point j) g) g := by
  simp only [entry, cut, entryCell, told_mod, if_pos (show g < ceilDiv _ _ from l)]
theorem entry_made : Made 22000 fun g => ∀ (G : Setup) E (x : Ctx G) (y : Bool) (j : Party G) N u₁ u₂ u₃, most y ≤ N → N ≤ 524287 →
    Has pk0 x u₁ → Has (_root_.Cost.sized 2) y u₂ → Has (seatOf x.t) j u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (entry x.t x.i x.o y j) vals g (42500000000 + N * 803200) := by
  apply Exists.intro; refine ⟨fun G E x y j N u₁ u₂ u₃ e hN h h₂ h₃ => ?_, ?_⟩
  · have ⟨l0, l1⟩ := seats_le h.out.ok y
    have F := h.out.ok.facts
    have le : ceilDiv (count x.t y).2 (Packed.width x.t) ≤ dealings x.t y := Nat.div_le_div_right (by have := second_le F y; omega)
    have h0 := use2 (Ev.want (E := E) (v := pair (pair u₁ u₂) u₃) (e := x.t) (r := pview)) (seek _ _ y) fun _ _ p q => dealings_made.spec G E x.t y N _ _ e ⟨p⟩ ⟨q⟩
    have h1 := ev_poly hN (seek E (pair (pair u₁ u₂) u₃) x) (seek _ _ y) (seekAs _ _ (G.point j) _) h0
    have h2 := (ev_lower (E := E) (v := pair (pair u₁ u₂) u₃) (f := fun g => j ∈ toldParties x.t y x.i g) (n := 128) (N := 128)
      (ev_upto (by decide)) fun i _ => seek _ _ _).le (n := 130000000) (by decide +kernel)
    have h3 : Ev E (pair (pair u₁ u₂) u₃) (holders x.t y).length (upto 128) _ 7000 := Ev.want.le (by decide +kernel)
    have h4 := (seekAs E (pair (pair u₁ u₂) u₃) (nth ((x.o.streams j).1 (.point y))) deals).le (n := 1000) (by decide +kernel)
    have h5 : Ev E (pair (pair u₁ u₂) u₃) (ceilDiv (count x.t y).2 (Packed.width x.t)) (upto (2 ^ 17)) _ 1000 := Ev.want.le (by decide +kernel)
    have h6 := (h0.two (h1.two (h2.two (h3.two (h4.two h5))))).comp fun w ⟨a, _, e₁, p₁, b, z, e₂, p₂, p₃⟩ =>
      have p₃ : entryParts (fun g => j ∈ toldParties x.t y x.i g, _, _, _) z := by
        obtain ⟨_, _, rfl, q₁, _, _, rfl, q₂, _, _, rfl, q₃⟩ := p₃; exact ⟨q₁, q₂, q₃⟩
      ev_vals (E := E) (v := w) (x := entry x.t x.i x.o y j) (N := N) (ev_part .fst 1 p₁ (by rw [e₁]; rfl)) (hN.trans (by decide)) (fun i l =>
        (use3 (ev_part (.comp .snd (.comp .snd .fst)) 5 p₃ (by rw [e₁, e₂]; rfl))
          (ev_at (b := 20) (ev_part (.comp .fst (.comp .snd .fst)) 5 p₂ (by rw [e₁, e₂]; rfl))
            (ev_snd (sized_le (show wd 524287 ≤ 20 by decide +kernel) (upto_sized ⟨i.ok.1, i.ok.2.trans hN⟩))) l)
          (ev_snd (r := dealing) ⟨i.ok.1, i.ok.2.trans hN⟩) fun _ _ _ q₁ q₂ q₃ =>
          entryCell_made.spec E _ _ i.a _ _ _ ((Nat.mod_lt _ l0).trans_le l1) ⟨q₁⟩ ⟨q₂⟩ ⟨q₃⟩).as fun _ u => by rw [entry_cell j l]; exact u)
        fun i l => cut_zero l (le.trans l)
    exact h6.le (by omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.PkDeal
