import Cost.Proof.Leak.WalkCode
/-! # The walk as code: the first state -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Cost.Short (forthBy idx rev sized_up sqrt_made asIs_eq)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}

/-! ## The first state -/
theorem frac_le (x : ℤ) : |frac x| ≤ 2 ^ 511 := by
  have a := Int.emod_add_mul_ediv (x + 2 ^ 511) (2 ^ 512); have b := Int.emod_nonneg (x + 2 ^ 511) (show (2 : ℤ) ^ 512 ≠ 0 by positivity)
  have c := Int.emod_lt_of_pos (x + 2 ^ 511) (show (0 : ℤ) < 2 ^ 512 by positivity)
  have e : (2 : ℤ) ^ 512 = 2 * 2 ^ 511 := by rw [← pow_succ']
  unfold frac; rw [abs_le]; constructor <;> linarith
theorem frac_made : Made 2000 fun k => ∀ E (x : ℤ) w, sized 530 x w → Ev E w (frac x) (sized 530) k 620000 :=
  ⟨_, fun E x w p => have : Has _ x w := ⟨p⟩
    (Ev.tight (a := _) (by unfold frac; infer_instance) ((fits (frac_le x)).trans (by decide))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x s} [g : Ev E v x s c m] [e : Sub s (sized 530)] : Ev E v (frac x) (sized 530) (.comp frac_made.code c) (m + 620000 + 1) :=
  g.comp fun u p => frac_made.spec E x u (e.out _ _ p)
attribute [local irreducible] frac
def lessFrac (j g : Fin 256 → ℤ) : Fin 256 → ℤ := fun k => j k * 2 ^ 512 - frac (g k)
theorem lessFrac_made : Made 2900 fun k => ∀ E j g u w, ints 20 j u → ints 530 g w → Ev E (pair u w) (lessFrac j g) (ints 540) k 170000000 :=
  ⟨_, fun E j g u w p p' => have : Has _ j u := ⟨p⟩; have : Has _ g w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold lessFrac; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def scaled (a d : ℕ) (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun r => asIs (clip (loose 1720 (f r * d / (a * 2 ^ 516 : ℕ))))
theorem scaled_made : Made 4600 fun k => ∀ E (Z : ℕ × ℕ × (Fin 256 → ℤ)) w, both (sized 12) (both (sized 5) (ints 1326)) Z w →
    Ev E w (scaled Z.1 Z.2.1 Z.2.2) (ints 855) k 270000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    have : Fact (1326 + (5 + 2) + 1 ≤ 1720) := ⟨by decide⟩
    Ev.mono (r := table (sized _)) (by unfold scaled; infer_instance) (fun _ y i => y i) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
abbrev Opening (n : ℕ) := (Fin 512 → ℤ) × ℕ × ℕ × Vec n ℤ × Vec n ℤ
def openBy (Z : Opening n) : Vec n ℤ := flat fun i => scaled Z.2.1 Z.2.2.1 (forthBy Z.1 (lessFrac (poly Z.2.2.2.1 i) (poly Z.2.2.2.2 i)))
theorem open_made : ∀ n ∈ [5, 6], Made 8800 fun k => ∀ E (Z : Opening n) w,
    both casRep (both (sized 12) (both (sized 5) (both (table (sized 20)) (table (sized 530))))) Z w → Ev E w (openBy Z) (table (sized 855)) k 181000000000 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor <;> exact ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.le (Ev.once (f := flat) (evTable (f := fun i => scaled Z.2.1 Z.2.2.1 (forthBy Z.1 (lessFrac (poly Z.2.2.2.1 i) (poly Z.2.2.2.2 i)))) (s := fun _ => ints 855)
      (h := fun i => (ev_pair (inferInstance : Ev E _ Z.2.1 _ _ _) (ev_pair (inferInstance : Ev E _ Z.2.2.1 _ _ _) ((inferInstance : Ev E _ Z.1 _ _ _).via
        (Ev.via (s := poly Z.2.2.2.1 i.a) (t := poly Z.2.2.2.2 i.a) (r := ints 20) (r' := ints 530) (by unfold poly; infer_instance) (by unfold poly; infer_instance)
          (lessFrac_made.spec E _ _)) (forth_made.spec E _ _)))).comp (scaled_made.spec E (Z.2.1, Z.2.2.1, _))))
      fun y => by unfold flat; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem same_made (β : ℕ) (h : β.size + 1 ≤ 770) : Made 900 fun k => ∀ E v, Ev E v (fun _ : Fin 256 => β) (nats 770) k 220000 :=
  have : Sized (.num β) 770 := ⟨h⟩
  ⟨_, fun E v => (evTable (N := 256) (f := fun _ : Fin 256 => β) (r := sized 770) (s := fun _ => sized 770) (h := fun _ => ev_num β 770 h)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem opened_eq (a d m : ℕ) (j g : Vec n ℤ) : (openBy (casInt, a, d, j, g), fun _ => 2 ^ 768 * (4096 * m * d - 25 * a) / (4096 * m * a)) = opened a d m j g := by
  simp only [openBy, opened, scaled]; rfl
theorem ev_part {W : Vec n ℤ} {β} (h : Ev E v W (table (sized 855)) c m) (h' : Ev E v β (nats 770) c' m') : Ev E v (W, β) part (.pair c c') (m + m' + 1) := ev_pair h h'
attribute [local irreducible] openBy opened casInt
theorem begunCode : BegunCode := fun large => by
  refine ⟨⟨_, fun g w p => have : Has _ g w := ⟨p⟩; Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩, ?_⟩
  have P := open_made 5 (by simp); have P' := open_made 6 (by simp)
  have f : (left large).1.size + 1 ≤ 12 ∧ (left large).2.size + 1 ≤ 5 ∧
      (2 ^ 768 * (4096 * 10 * (left large).2 - 25 * (left large).1) / (4096 * 10 * (left large).1)).size + 1 ≤ 770 := by cases large <;> decide +kernel
  have B := same_made (2 ^ 768 * (4096 * 50 * 1 - 25 * 625) / (4096 * 50 * 625)) (by decide +kernel); have B' := same_made _ f.2.2
  have : Sized (.num (left large).1) 12 := ⟨f.1⟩; have : Sized (.num (left large).2) 5 := ⟨f.2.1⟩
  apply Exists.intro
  refine ⟨fun j g u w p p' => ?_, ?_⟩
  · have last := fun t (q : casRep casInt t) =>
      let v := pair (pair u w) t
      have T : Ev lib v casInt casRep .snd 1 := ⟨_, _, rfl, q, le_rfl⟩
      have j₁ : Ev lib v j.1 (table (sized 20)) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1, le_rfl⟩
      have j₂ : Ev lib v j.2 (table (sized 20)) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.2, le_rfl⟩
      have g₁ : Ev lib v g.1 (table (sized 530)) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p'.1, le_rfl⟩
      have g₂ : Ev lib v g.2 (table (sized 530)) (.comp .snd (.comp .snd .fst)) 5 := ⟨_, _, rfl, p'.2, le_rfl⟩
      ev_pair (ev_eq (ev_part ((ev_pair T (ev_pair (ev_num 625 12) (ev_pair (ev_num 1 5) (ev_pair j₁ g₁)))).comp (P.spec lib (casInt, 625, 1, j.1, g.1))) (B.spec lib v))
          (opened_eq 625 1 50 j.1 g.1))
        (ev_eq (ev_part ((ev_pair T (ev_pair (ev_num _ 12 f.1) (ev_pair (ev_num _ 5 f.2.1) (ev_pair j₂ g₂)))).comp
          (P'.spec lib (casInt, (left large).1, (left large).2, j.2, g.2))) (B'.spec lib v)) (opened_eq _ _ 10 j.2 g.2))
    exact ((basis_made.spec lib _).keep last).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Leak
