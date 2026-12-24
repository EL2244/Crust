import MoulinHelped.Counted.Proof.Programs.AlgVals
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {E : Library} {v w : Val}

abbrev gateNums : _root_.Cost.Rep ((ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) :=
  _root_.Cost.both (_root_.Cost.both (upto (2 ^ 16)) (upto (2 ^ 16))) (_root_.Cost.both (upto (2 ^ 16)) (_root_.Cost.both (upto (2 ^ 16)) (_root_.Cost.both (upto 128) (upto 128))))
theorem gateTest_made : Made (2 ^ 10) fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both gateNums cellsT) cellsT)), Ev E z.w
    (∀ k < z.a.1.1.2.2.1, k % z.a.1.1.2.2.2.1 = z.a.1.1.2.2.2.2 → (z.a.1.2 k).2 + (z.a.2 k).2 = 0) (sized 2) g (2 ^ 27) :=
  ⟨_, fun E z => by
    have f₀ : Ev E z.w z.a.1 (_root_.Cost.both gateNums cellsT) _ _ := inferInstance
    have f₁ : Ev E z.w z.a.1.1 gateNums _ _ := inferInstance
    have f₂ : Ev E z.w z.a.1.1.2.2 _ _ _ := inferInstance
    have f₃ : Ev E z.w z.a.1.1.2.2.2 _ _ _ := inferInstance
    have g (i : Held (upto (2 ^ 16))) : Ev E (pair z.w i.w) (¬ i.a % z.a.1.1.2.2.2.1 = z.a.1.1.2.2.2.2 ∨ (z.a.1.2 i.a).2 + (z.a.2 i.a).2 = 0) (sized 2) _ _ :=
      have := f₀.inRound (s := i.w); have := f₃.inRound (s := i.w); Ev.want
    exact ((evAllBelow (hn := ⟨(inferInstance : Ev E z.w z.a.1.1.2.2.1 (upto (2 ^ 16)) _ _)⟩) (h := g)
      (f := fun i => ¬ i % z.a.1.1.2.2.2.1 = z.a.1.1.2.2.2.2 ∨ (z.a.1.2 i).2 + (z.a.2 i).2 = 0)).test
      (forall₂_congr fun _ _ => imp_iff_not_or.symm)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gateCut_made : Made (2 ^ 10) fun g => ∀ E (z : Held (_root_.Cost.both gateNums cellsT)), Ev E z.w
    (cut z.a.1.1 fun k => ((z.a.2 k).1, if k < z.a.1.2.1 ∧ k % z.a.1.2.2.2.1 = z.a.1.2.2.2.2 then 0 else (z.a.2 k).2)) vals g (2 ^ 27) :=
  ⟨_, fun E z => by
    have f₁ : Ev E z.w z.a.1 gateNums _ _ := inferInstance
    have f₂ : Ev E z.w z.a.1.2 _ _ _ := inferInstance
    have f₃ : Ev E z.w z.a.1.2.2.2 _ _ _ := inferInstance
    have g (i : Held (upto (max (2 ^ 16) (2 ^ 16)))) : Ev E (pair z.w i.w)
        ((z.a.2 i.a).1, if i.a < z.a.1.2.1 ∧ i.a % z.a.1.2.2.2.1 = z.a.1.2.2.2.2 then 0 else (z.a.2 i.a).2) twin _ _ :=
      have := f₂.inRound (s := i.w); have := f₃.inRound (s := i.w); ev_twin inferInstance
    exact ((ev_cutBy (x := fun k => ((z.a.2 k).1, if k < z.a.1.2.1 ∧ k % z.a.1.2.2.2.1 = z.a.1.2.2.2.2 then 0 else (z.a.2 k).2))
      (inferInstance : Ev E z.w z.a.1.1 _ _ _) (by decide) g).as fun _ q => q.le (by decide)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gate_nums {c : ℕ × ℕ} {N N' n i : ℕ} (h : c.1 ≤ 2 ^ 16 ∧ c.2 ≤ 2 ^ 16 ∧ N ≤ 2 ^ 16 ∧ N' ≤ 2 ^ 16 ∧ n ≤ 128 ∧ i ≤ 128) :
    gateNums (c, N, N', n, i) (code (c, N, N', n, i)) :=
  ⟨⟨⟨rfl, h.1⟩, rfl, h.2.1⟩, ⟨rfl, h.2.2.1⟩, ⟨rfl, h.2.2.2.1⟩, ⟨rfl, h.2.2.2.2.1⟩, rfl, h.2.2.2.2.2⟩
theorem gateHolds_made : Made (2 ^ 11) fun g => ∀ E holds shown (x : Vals) u w, gated holds shown u → vals x w →
    Ev E (pair u w) (holds x) (sized 2) g (2 ^ 28) :=
  ⟨.ite .fst gateTest_made.code (.num 1), fun E holds shown x u w h h' => by
    have f : Ev E (pair u w) () (fun _ t => t = u) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    obtain ⟨rfl, p, -⟩ | ⟨c, N, N', n, i, y, t, rfl, p₀, p₁, p₂, -⟩ := h
    · exact (f.branch (p := False) (m' := 0) (by simp) False.elim fun _ => ev_true (p x)).le (by omega)
    · exact (f.branch (p := True) (m'' := 0) (by simp) (fun _ => (gateTest_made.spec E ⟨(((c, N, N', n, i), y), x), pair (pair (code (c, N, N', n, i)) t) w, ⟨gate_nums p₀, p₁.1.1⟩, h'.1.1⟩).test
        (by rw [p₂]; exact forall_congr' fun k => by simp [ownAt])) fun g => (g trivial).elim).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem gateShown_made : Made (2 ^ 11) fun g => ∀ E holds shown (x : Vals) u w, gated holds shown u → vals x w →
    Ev E (pair u w) (shown x) vals g (2 ^ 28) :=
  ⟨.ite .fst (.comp gateCut_made.code (.pair (.comp .fst .fst) .snd)) .snd, fun E holds shown x u w h h' => by
    have f : Ev E (pair u w) () (fun _ t => t = u) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    obtain ⟨rfl, -, rfl⟩ | ⟨c, N, N', n, i, y, t, rfl, p₀, p₁, -, p₂⟩ := h
    · exact (f.branch (p := False) (m' := 0) (by simp) False.elim fun _ => ev_snd h').le (by omega)
    · exact (f.branch (p := True) (m'' := 0) (m' := 5 + 2 ^ 27 + 1) (by simp) (fun _ => Ev.comp (e := ()) (r := fun _ t => t = pair (code (c, N, N', n, i)) w) (m := 5)
        ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => by
          rw [e]; exact (gateCut_made.spec E ⟨((c, N, N', n, i), x), pair (code (c, N, N', n, i)) w, gate_nums p₀, h'.1.1⟩).as fun _ q => by
            rw [p₂]; convert q using 4; exact if_congr Iff.rfl rfl rfl)
        fun g => (g trivial).elim).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs
