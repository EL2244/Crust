import Rime.Counted.Proof.Answers.ShaLay
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
namespace Rime.Counted.Answers
open Cost.Val
variable {kw : ℕ → ℕ} {D : ℕ} {m : Val → Bool} {n : ℕ} {up sis : Bool} {P : Pars} {x : Caps} {test : Code}

instance plain_drop : ∀ D, Plain m (down D) 0 | 0 => inferInstanceAs (Plain m .id 0) | D + 1 => by have := plain_drop D; unfold down; infer_instance
instance plain_walk : ∀ p, Plain m (pathC p) 0
  | [] => inferInstanceAs (Plain m .id 0)
  | true :: p => by have := plain_walk p; exact inferInstanceAs (Plain m (.comp (pathC p) .snd) (0 + 0))
  | false :: p => by have := plain_walk p; exact inferInstanceAs (Plain m (.comp (pathC p) .fst) (0 + 0))
instance {p} : Plain m (atC p) 0 := by unfold atC stateC; infer_instance
instance {l} : Plain m (var D l) 0 := by unfold var; infer_instance
instance {i} : Plain m ((cx up).atom i) 0 := by change Plain m (atom up i) 0; unfold atom; split_ifs <;> infer_instance
instance {i} : Plain m ((cx up).read i) 0 := by change Plain m (readAt up i) 0; unfold readAt; split_ifs <;> infer_instance
instance plain_x (e : X) : Plain m (e.code (cx up) D) 0 := by induction e <;> unfold X.code <;> infer_instance
instance plain_line : ∀ s : Line, Plain m (s.code (cx up) D) s.calls
  | .set e => plain_x e | .dig false .. => inferInstanceAs (Plain m (.num 0) 0) | .dig true .. => by unfold Line.code; exact Plain.mono inferInstance le_rfl
instance plain_prog : ∀ (l : List Line) D, Plain m (progC (cx up) D l) (progN l)
  | [], _ => inferInstanceAs (Plain m .id 0)
  | s :: l, D => by have := plain_prog l (D + 1); unfold progC; exact Plain.mono inferInstance (by simp [progN])
instance plain_lows : ∀ l, Plain m (lows D l) 0 | [] => inferInstanceAs (Plain m (.num 0) 0) | _ :: l => by have := plain_lows l; unfold lows; infer_instance
instance plain_highs : ∀ l, Plain m (highs D l) 0 | [] => inferInstanceAs (Plain m .snd 0) | _ :: l => by have := plain_highs l; unfold highs; infer_instance
theorem plain_sha (hs : sis → ∀ v, m v) (h : Plain m test 0) : Plain m (shaC n up sis P test) (2 + progN (prog n up sis P)) := by
  have b : Plain m (if sis then askC else .num 0) 1 := by
    split_ifs with c
    · have : Plain m .ask 1 := ⟨fun _ v => ⟨hs c v, Nat.one_pos, fun _ => trivial⟩⟩
      unfold askC; exact Plain.mono inferInstance le_rfl
    · exact Plain.mono inferInstance (by decide)
  have r : Plain m (restOf n up sis P) 1 := by unfold restOf; exact Plain.mono inferInstance le_rfl
  have a : Plain m (altOf n up sis P) 1 := by unfold altOf; split_ifs; exacts [Plain.mono inferInstance le_rfl, r]
  unfold shaC; exact Plain.mono inferInstance (by omega)

def X.bulk (D : ℕ) : X → ℕ
  | var l => 2 * (D - 1 - l) + 3 | st _ => 2 * D + 40 | lit _ k => k + 1 | low e .. | shr e .. | shl e .. => e.bulk D + 24
  | add a b | sub a b | mod a b | shv a b | eq a b => a.bulk D + b.bulk D + 3 | is e _ k _ => e.bulk D + k + 4
  | ite c a b => c.bulk D + a.bulk D + b.bulk D + 1 | look _ k e => e.bulk D + k + 4 * D + 140
def Line.text (D : ℕ) : Line → ℕ | set e => e.bulk D | dig _ f e => f.bulk D + e.bulk D + 1530
def progText : ℕ → List Line → ℕ | _, [] => 1 | D, s :: l => s.text D + 3 + progText (D + 1) l
theorem size_down : ∀ D, (down D).size = 2 * D + 1 | 0 => rfl | D + 1 => by rw [down, Code.size, size_down D]; rfl
theorem size_path : ∀ p, (pathC p).size = 2 * p.length + 1
  | [] => rfl | true :: p => by rw [pathC, Code.size, size_path p]; rfl | false :: p => by rw [pathC, Code.size, size_path p]; rfl
theorem size_at (p) : (atC p).size = 2 * p.length + 9 := by rw [atC, Code.size, size_path]; rfl
theorem size_atom (i) : (atom up i).size ≤ 38 := by
  unfold atom; split_ifs with _ _ _ c
  exacts [by decide, by decide, by decide, by have := place_le (up := up) c; rw [size_at]; omega, by decide, by decide]
theorem size_read (t) : (readAt up t).size ≤ 50 := by unfold readAt; split_ifs; exacts [by cases up <;> decide, by decide, by decide]
theorem X.size_code : ∀ e : X, e.Ok kw D → (e.code (cx up) D).size ≤ e.bulk D := fun e => by
  have a : ∀ i, ((cx up).atom i).size ≤ 38 := size_atom
  have r : ∀ i, ((cx up).read i).size ≤ 50 := size_read
  induction e <;> intro o <;> simp only [code, bulk, Code.size, size_down, Ok, Nat.size_one, Nat.size_pow] at *
  case st i => have := a i; omega
  case lit => exact Nat.succ_le_succ (Nat.size_le.2 o)
  case low ih => have := ih o.1; have := sz (o.2.1.trans_lt o.2.2); omega
  case shr ih => have := ih o.1; have := sz o.2.2; omega
  case shl ih => have := ih o.1; have := sz (o.2.1.trans_lt o.2.2); omega
  case is ih => have := ih o.1; have := Nat.size_le.2 o.2.1; omega
  case ite i1 i2 i3 => have := i1 o.1; have := i2 o.2.1; have := i3 o.2.2; omega
  case look t k _ ih => have := ih o.1; have := a 0; have := r t; have : k.size ≤ 14 := Nat.size_le.2 o.2.2; omega
  case var => omega
  all_goals rename_i i1 i2; have := i1 o.1; have := i2 o.2; omega
theorem size_prog : ∀ (l : List Line) D, ProgOk kw D l → (progC (cx up) D l).size ≤ progText D l
  | [], _, _ => le_rfl
  | s :: l, D, o => by
    have := size_prog l (D + 1) o.2
    have : (s.code (cx up) D).size ≤ s.text D := match s, o.1 with
      | .set e, o => e.size_code o
      | .dig false .., _ => by simp only [Line.code, Line.text, Code.size, Nat.size_zero]; omega
      | .dig true f e, o => by
        have := f.size_code (up := up) o.1; have := e.size_code (up := up) o.2.1
        have : Nat.size 1488 = 11 ∧ Nat.size 512 = 10 ∧ Nat.size 3 = 2 := by decide +kernel
        simp only [Line.code, Line.text, Code.size, Nat.size_zero, Nat.size_pow]; omega
    simp only [progC, progText, Code.size]; omega
theorem text_erase : ∀ (l : List Line) D, progText D (l.map Line.erase) = progText D l
  | [], _ => rfl
  | s :: l, D => by
    have e (e : X) : e.erase.bulk D = e.bulk D := by induction e <;> simp_all only [X.erase, X.bulk]
    rw [List.map_cons, progText, progText, text_erase l]; cases s <;> simp only [Line.erase, Line.text, e]
theorem text_le (h : 2 ≤ n ∧ n ≤ 5) : progText 0 ((prog n up sis .zero).map Line.erase) ≤ 60000 := by
  obtain ⟨h1, h2⟩ := h
  interval_cases n <;> cases up <;> cases sis <;> decide +kernel
theorem size_var {l : ℕ} : (var 51 l).size ≤ 103 := by simp only [var, Code.size, size_down]; omega
theorem size_cuts : ∀ l : List (ℕ × ℕ), (∀ c ∈ l, c.2 < 2 ^ 23) → (lows 51 l).size ≤ 134 * l.length + 1 ∧ (highs 51 l).size ≤ 161 * l.length + 1
  | [], _ => ⟨le_rfl, le_rfl⟩
  | c :: l, h => by
    have := size_cuts l fun c hc => h c (List.mem_cons_of_mem _ hc)
    have := size_var (l := c.1); have : c.2.size ≤ 23 := Nat.size_le.2 (h c List.mem_cons_self)
    simp only [lows, highs, Code.size, List.length_cons]; omega
theorem size_sha (r : x.ρ ∈ Rime.rows) : (shaC x.ρ.n up sis (pars x) test).size ≤ test.size + 66000 := by
  have l := long_facts r; have o := pars_ok r
  have p := (size_prog (up := up) _ 0 (prog_ok (up := up) (sis := sis) o)).trans (show _ ≤ 60000 by rw [← text_erase, prog_erase o.row]; exact text_le o.row)
  have c := size_cuts (spec x.ρ.n up (pars x)).cuts fun c hc => by
    have := l.2.2.2; have : (pars x).cm = cmCut x := rfl
    cases up <;> simp only [spec, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false, if_true, Bool.false_eq_true, if_false] at hc
    · rcases hc with (rfl | rfl | rfl | rfl | rfl) | rfl <;> first | omega | exact (l.2.2.2 _).trans (by omega)
    · rcases hc with (rfl | rfl | rfl | rfl | rfl) | ⟨j, -, rfl⟩ <;> first | omega | exact (l.2.2.2 _).trans (by omega)
  have len : (spec x.ρ.n up (pars x)).cuts.length ≤ 10 := by have := o.row.2; cases up <;> simp [spec]; omega
  have s : Nat.size 6657 = 13 ∧ Nat.size 512 = 10 ∧ Nat.size 3 = 2 := by decide +kernel
  have v (l) := size_var (l := l)
  have rest : (restOf x.ρ.n up sis (pars x)).size ≤ 1600 := by
    have : (if sis then askC else .num 0).size ≤ 120 := by cases sis <;> decide +kernel
    have : (base up ++ nth 6 ++ [true]).length ≤ 9 := by cases up <;> decide
    have := v 38; have := v 39; have := v 32; have := v 36; have := v 41; have := v 40; have := v 43; have := v 44; have := v 45; have := v 46; have := v 47
    simp only [restOf, spec, Code.size, size_down, size_at, Nat.size_zero]; omega
  have alt : (altOf x.ρ.n up sis (pars x)).size ≤ 2300 := by
    have := v 42; have := v 48; have := v 49
    unfold altOf; split_ifs; swap; omega
    simp only [spec, Code.size, size_down, size_at, Nat.size_zero, Nat.size_one, List.length_cons, List.length_nil]; omega
  simp only [shaC, Code.size, Nat.size_zero]; omega
end Rime.Counted.Answers
