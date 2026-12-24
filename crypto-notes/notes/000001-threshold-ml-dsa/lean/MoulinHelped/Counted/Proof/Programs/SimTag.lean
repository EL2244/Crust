import MoulinHelped.Counted.Proof.Programs.AlgWide
import MoulinHelped.Counted.Proof.Programs.SimAim
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinHelped.Counted.Programs.Simulator
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def gapped (z : (Vals × Vals) × Vals × Vals) : Vals :=
  cat (5912, 2608) (z.1.1 - z.1.2) (narrow (element z.2.1 2 + element z.2.2 0))
theorem gapped_made : Made (2 ^ 12) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both vals vals) (_root_.Cost.both cellsT cellsT))),
    Ev E z.w (gapped z.a) (short 5928) g (2 ^ 32) :=
  ⟨_, fun E z => by
    have e : element z.a.2.2 0 = wide z.a.2.2 := by simp only [element, wide, skip, Nat.mul_zero, Nat.zero_add]
    have A : Ev E z.w (narrow (wide (skip (16, 32) z.a.2.1) + wide z.a.2.2)) _ _ _ := inferInstance
    have B : Ev E z.w (z.a.1.1 - z.a.1.2) _ _ _ := inferInstance
    have C : Ev E z.w (cat (5912, 2608) (z.a.1.1 - z.a.1.2) (narrow (wide (skip (16, 32) z.a.2.1) + wide z.a.2.2))) _ _ _ :=
      inferInstance
    rw [gapped, e]; exact (C.as fun _ p => p.le (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem element_cut (s : Vals) : element (cut (16, 32) s) 0 = element s 0 := by
  simp only [element, wide, skip, cut, Nat.mul_zero, Nat.zero_add]
  congr 2 <;> funext c <;> rw [if_pos (by omega)]
def drawnAt (k : ℕ) (hand : Prop) : List ℕ := if k = 3 then if hand then [0, 1, 6] else [0, 1] else [k]
theorem mem_drawnAt {k n : ℕ} {hand : Prop} : n ∈ drawnAt k hand ↔ if k = 3 then n < 2 ∨ n = 6 ∧ hand else n = k := by
  unfold drawnAt; split_ifs with e e' <;> simp [*] <;> omega
theorem drawnAt_made : Made (2 ^ 8) fun g => ∀ E (z : Held (_root_.Cost.both (upto 5) (sized 2 : _root_.Cost.Rep Prop))), Ev E z.w (drawnAt z.a.1 z.a.2) marksOf g (2 ^ 7) :=
  have : Sized (quote (code [0, 1, 6])) 30 := ⟨(size_quote _).trans_le (by decide +kernel)⟩
  have : Sized (quote (code [0, 1])) 30 := ⟨(size_quote _).trans_le (by decide +kernel)⟩
  ⟨_, fun E z => by
    have A := ev_marks (E := E) (v := z.w) [0, 1, 6] (by decide +kernel)
    have B := ev_marks (E := E) (v := z.w) [0, 1] (by decide +kernel)
    have C : Ev E z.w [z.a.1] marksOf (.pair .fst (.num 0)) 3 := ⟨_, _, rfl, (many.cons (r := sized 4) (k := 0)
      ⟨z.ok.1.1, z.ok.1.1 ▸ size_le_of_lt (d := 3) (z.ok.1.2.trans_lt (by decide))⟩ (many_nil.2 rfl)).le (by simp), le_rfl⟩
    unfold drawnAt; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def picked (z : (ℕ × Prop) × Vals × Vals) : Vals := let l := drawnAt z.1.1 z.1.2
  onlyIn (if z.1.1 = 5 → ∃ g, (z.2.1 g).1 ≠ 0 then l else []) (if z.1.1 = 5 → ∃ g, (z.2.1 g).2 ≠ 0 then l else []) z.2.2
theorem picked_made : Made (2 ^ 11) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both (upto 5) (sized 2 : _root_.Cost.Rep Prop)) (_root_.Cost.both (short 5928) cellsT))),
    Ev E z.w (picked z.a) (short 128) g (2 ^ 22) :=
  ⟨_, fun E z => by
    have L := call2 (f := drawnAt) (drawnAt_made.spec E) (inferInstance : Ev E z.w z.a.1.1 _ _ _) (inferInstance : Ev E z.w z.a.1.2 _ _ _)
    have N : Ev E z.w ([] : List ℕ) marksOf (.num 0) 1 := ⟨_, _, rfl, many_nil.2 rfl, le_rfl⟩
    have P := (Ev.want (E := E) (v := z.w) (e := ¬ z.a.1.1 = 5 ∨ ¬ ∀ g < 5928, (z.a.2.1 g).1 = 0) (r := sized 2)).test
      (p' := z.a.1.1 = 5 → ∃ g, (z.a.2.1 g).1 ≠ 0) (by
        rw [imp_iff_not_or]; refine or_congr_right ?_; push Not
        exact ⟨fun ⟨g, _, e⟩ => ⟨g, e⟩, fun ⟨g, e⟩ => ⟨g, lt_of_not_ge fun l => e (by rw [z.ok.2.1.2 g l]; rfl), e⟩⟩)
    have Q := (Ev.want (E := E) (v := z.w) (e := ¬ z.a.1.1 = 5 ∨ ¬ ∀ g < 5928, (z.a.2.1 g).2 = 0) (r := sized 2)).test
      (p' := z.a.1.1 = 5 → ∃ g, (z.a.2.1 g).2 ≠ 0) (by
        rw [imp_iff_not_or]; refine or_congr_right ?_; push Not
        exact ⟨fun ⟨g, _, e⟩ => ⟨g, e⟩, fun ⟨g, e⟩ => ⟨g, lt_of_not_ge fun l => e (by rw [z.ok.2.1.2 g l]; rfl), e⟩⟩)
    have I {p : Prop} [Decidable p] {c m} (h : Ev E z.w p (sized 2) c m) := h.branch (p := p) (e := if p then drawnAt z.a.1.1 z.a.1.2 else [])
      (r := marksOf) (fun _ => test_zero) (fun e => by rw [if_pos e]; exact L) fun e => by rw [if_neg e]; exact N
    exact (ev_onlyIn (I P) (I Q) (inferInstance : Ev E z.w z.a.2.2 _ _ _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def kept (z : (ℕ × Prop) × Vals × Vals) : Vals := if z.1.2 ∧ z.1.1 ≠ 3 then
  z.2.2 - cat (48, 96) 0 (fitSum (5960, 2704) (element z.2.1 7) (cat (5912, 2608) 0 z.2.2)) else z.2.2
theorem kept_made : Made (2 ^ 14) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both (upto 5) (sized 2 : _root_.Cost.Rep Prop)) (_root_.Cost.both cellsT (short 128)))),
    Ev E z.w (kept z.a) vals g (2 ^ 34) :=
  ⟨_, fun E z => by
    have A : Ev E z.w (cat (5912, 2608) 0 z.a.2.2) _ _ _ := inferInstance
    have B : Ev E z.w (fitSum (5960, 2704) (wide (skip (56, 112) z.a.2.1)) (cat (5912, 2608) 0 z.a.2.2)) _ _ _ := inferInstance
    have C := ev_into (E := E) (v := z.w) (r := vals) (e := z.a.2.2 - cat (48, 96) 0 (fitSum (5960, 2704)
      (wide (skip (56, 112) z.a.2.1)) (cat (5912, 2608) 0 z.a.2.2)))
    have D := ev_into (E := E) (v := z.w) (r := vals) (e := z.a.2.2)
    have T : Ev E z.w (z.a.1.2 ∧ ¬ z.a.1.1 = 3) _ _ _ := inferInstance
    exact (T.branch (e := kept z.a) (p := z.a.1.2 ∧ z.a.1.1 ≠ 3) (fun _ => test_zero) (fun e => by rw [kept, if_pos e]; exact C)
      fun e => by rw [kept, if_neg e]; exact D).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def gained (z : (ℕ × Prop) × ((Vals × Vals) × Vals × Vals) × (Fin 128 → Twin)) : Vals :=
  kept (z.1, z.2.1.2.1, picked (z.1, gapped z.2.1, nth z.2.2))
theorem gained_made : Made (2 ^ 15) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both (upto 5) (sized 2 : _root_.Cost.Rep Prop))
    (_root_.Cost.both (_root_.Cost.both (_root_.Cost.both vals vals) (_root_.Cost.both cellsT cellsT)) (table twin : _root_.Cost.Rep (Fin 128 → Twin))))), Ev E z.w (gained z.a) vals g (2 ^ 35) :=
  ⟨_, fun E z => (call1 (f := kept) (kept_made.spec E) (ev_pair (x := z.a.1) inferInstance (ev_pair (x := z.a.2.1.2.1) inferInstance
    (call1 (f := picked) (picked_made.spec E) (ev_pair (x := z.a.1) inferInstance (ev_pair (call1 (f := gapped) (gapped_made.spec E)
      (inferInstance : Ev E z.w z.a.2.1 _ _ _)) (Ev.want (e := nth z.a.2.2) (r := cellsT)))))))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs.Simulator
