-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimLastPure`.
import Moulin.Counted.Math
import MoulinMajority.Adaptive.Counted.Proof.Code.SeatTask
import MoulinMajority.Adaptive.Counted.Proof.Code.SimPure
import MoulinMajority.Counted.Proof.Programs.BoxBase
open Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
variable {α : Type} {E : Library} {m m' n b β : ℕ}

theorem pairsOf_made : Made 300 fun g => ∀ E b (x : Pair) w, _root_.Cost.both (table (sized b)) (table (sized b)) x w → Ev E w x (pairs b) g (2 ^ 19) := by
  apply Exists.intro; refine ⟨fun E b x w h => ?_, ?_⟩
  · refine (((Box.refit (ev_fst' h.1)).two (Box.refit (ev_snd'' h.2))).as ?_).le (by decide +kernel)
    rintro _ ⟨u, u', rfl, p, p'⟩
    have := p.2; have := p'.2
    rw [show wd (5 * 256) = 12 by decide +kernel] at *; rw [show wd (6 * 256) = 12 by decide +kernel] at *
    exact ⟨⟨p.1, p'.1⟩, by simp only [Val.size]; omega⟩
  · exact Sized.out.trans (by decide +kernel)
theorem tables_le {a : ℕ} {x : Pair} {w : Val} (e : a ≤ b) (h : _root_.Cost.both (table (sized a)) (table (sized a)) x w) :
    _root_.Cost.both (table (sized b)) (table (sized b)) x w := ⟨fun k => sized_le e (h.1 k), fun k => sized_le e (h.2 k)⟩
theorem parts_sized {γ : Type} [Data α] [Data γ] {x : α × γ} {w : Val} (h : sized b x w) : _root_.Cost.both (sized b) (sized b) x w := by
  obtain ⟨rfl, h⟩ := h
  change (code x.1).size + (code x.2).size + 1 ≤ b at h
  exact ⟨⟨rfl, by change (code x.1).size ≤ b; omega⟩, rfl, by change (code x.2).size ≤ b; omega⟩
theorem listed_ofFn [Data α] {f : Fin n → α} {r : _root_.Cost.Rep α} {w : Val} (e : w = code (List.ofFn f)) (h : w.size ≤ b)
    (H : ∀ y, (code y).size ≤ b → r y (code y)) : listed r f w := listed_of_code ⟨e, h⟩ H
theorem loadBoth_made : Made 300 fun g => ∀ E b (α : Type) [Data α] (r : _root_.Cost.Rep α) (x : (Fin (5 * 256) → α) × (Fin (6 * 256) → α)) w,
    w.fst = code (List.ofFn x.1) → w.snd = code (List.ofFn x.2) → w.fst.size ≤ b → w.snd.size ≤ b → (∀ y, (code y).size ≤ b → r y (code y)) →
    Ev E w x (_root_.Cost.both (table r) (table r)) g (2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E b α _ r x w e e' h h' H => ?_, ?_⟩
  · exact (ev_pair ((ev_fst' (listed_ofFn e h H)).load fun z => ev_id z.ok)
      ((ev_snd'' (listed_ofFn e' h' H)).load fun z => ev_id z.ok)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def keyP (z : Fp) (x : Both Fp) (y : Vals) : Pair := both fun k => (z * (flat x k - (y k).1)).valMinAbs
theorem centreP_made : Made 300 fun g => ∀ E (z : Held fp), Ev E z.w z.a.valMinAbs (sized 50) g 1000 := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · exact ((inferInstance : Ev E z.w z.a.valMinAbs (sized _) _ _).as fun _ => sized_le (by decide +kernel)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem cellP_made : Made 1500 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both fp (_root_.Cost.both (_root_.Cost.both (table fp) (table fp) : _root_.Cost.Rep (Both Fp)) vals)) (sized 13 : _root_.Cost.Rep ℕ))),
    Ev E z.w (z.a.1.1 * (flat z.a.1.2.1 z.a.2 - (z.a.1.2.2 z.a.2).1)).valMinAbs (sized 50) g (2 ^ 15) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · exact (call1 (f := ZMod.valMinAbs) (centreP_made.spec E) (ev_fp inferInstance)).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem keyP_made : Made 4000 fun g => ∀ E (z : Held (_root_.Cost.both fp (_root_.Cost.both (_root_.Cost.both (table fp) (table fp) : _root_.Cost.Rep (Both Fp)) vals))),
    Ev E z.w (keyP z.a.1 z.a.2.1 z.a.2.2) (_root_.Cost.both (table (sized 50)) (table (sized 50))) g (2 ^ 28) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have A := fun i : Held (sized (wd (5 * 256)) : _root_.Cost.Rep (Fin (5 * 256))) =>
      call2 (f := fun (x : Fp × Both Fp × Vals) (k : ℕ) => (x.1 * (flat x.2.1 k - (x.2.2 k).1)).valMinAbs) (cellP_made.spec E)
        (ev_fst' z.ok : Ev E (pair z.w i.w) _ _ _ _) ((Ev.wantCode : Ev E (pair z.w i.w) (i.a : ℕ) _ _ _).tight
          (size_le_of_lt (d := 12) (by have := i.a.isLt; omega)))
    have B := fun i : Held (sized (wd (6 * 256)) : _root_.Cost.Rep (Fin (6 * 256))) =>
      call2 (f := fun (x : Fp × Both Fp × Vals) (k : ℕ) => (x.1 * (flat x.2.1 k - (x.2.2 k).1)).valMinAbs) (cellP_made.spec E)
        (ev_fst' z.ok : Ev E (pair z.w i.w) _ _ _ _) ((Ev.wantCode : Ev E (pair z.w i.w) (1280 + (i.a : ℕ)) _ _ _).tight
          (size_le_of_lt (d := 12) (by have := i.a.isLt; omega)))
    exact (ev_pair (evTable (s := fun _ => sized 50) (e₀ := ⟨rfl⟩) (h := A))
      (evTable (s := fun _ => sized 50) (e₀ := ⟨rfl⟩) (h := B))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
def keyQ (z : Fq) (x : Vec 5 Fq) (y : Vals) (T : Vec 6 Fq) (A : Mat) : Pair :=
  let s1 : Vec 5 Fq := fun k => z * (x k - (y k).2); (centred s1, centred (T - A.app s1))
theorem keyQ_made : Made 4000 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both fq (_root_.Cost.both (vec 5) (_root_.Cost.both vals (vec 6)))) mat)),
    Ev E z.w (keyQ z.a.1.1 z.a.1.2.1 z.a.1.2.2.1 z.a.1.2.2.2 z.a.2) (_root_.Cost.both (table (sized 26)) (table (sized 26))) g (2 ^ 34) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · exact (Ev.once (x := ((fun k => z.a.1.1 * (z.a.1.2.1 k - (z.a.1.2.2.1 k).2) : Vec 5 Fq), z.a.1.2.2.2, z.a.2))
      (f := fun y => (centred y.1, centred (y.2.1 - y.2.2.app y.1))) inferInstance fun _ => inferInstance).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Simulator
