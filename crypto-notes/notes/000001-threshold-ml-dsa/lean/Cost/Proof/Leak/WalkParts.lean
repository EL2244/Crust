import Cost.Proof.Leak.Plan
import Cost.Proof.Short.SamplerCode
/-! # The walk as code: the parts on one polynomial -/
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
open Cost.Short (forthBy idx rev sized_up sqrt_made)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ} {x : ℤ}

/-! ## Sizes -/
theorem abs_lt_of {w} (h : sized (a + 3) x w) : |x| < 2 ^ a := by
  have := (size_int x).1; have s := h.1 ▸ h.2
  have : x.natAbs < 2 ^ a := Nat.size_le.1 (by omega)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this
theorem fits (h : |x| ≤ 2 ^ a) : (code x).size ≤ a + 5 := code_int (b := a + 1) (by
  rw [Int.abs_eq_natAbs] at h
  have : x.natAbs ≤ 2 ^ a := by exact_mod_cast h
  exact this.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
theorem abs_div_le {d B : ℤ} (hd : 0 < d) (h : |x| ≤ B * d) : |x / d| ≤ B := by
  rw [abs_le] at h ⊢
  exact ⟨Int.le_ediv_of_mul_le hd (by linarith), Int.ediv_le_of_le_mul hd h.2⟩
theorem ev_pow (k : ℕ) : Ev E v ((2 : ℤ) ^ k) (sized (k + 5)) (.pair (.num 0) (.num (2 ^ k))) (k + 5) :=
  ((ev_int (2 ^ k)).as (e' := (2 : ℤ) ^ k) (r' := sized (k + 5)) fun _ u => ⟨u.1.trans (by norm_cast), u.2.trans (by
    rw [wd_eq, Nat.size_pow]; omega)⟩).le (by rw [wd_eq, Nat.size_pow]; omega)
instance (priority := 1100) [Numeral k] : Ev E v ((2 : ℤ) ^ k) (sized (k + 5)) (.pair (.num 0) (.num (2 ^ k))) (k + 5) := ev_pow k
instance (priority := 1200) [Numeral k] [h : Ev E v x (sized a) c m] : Ev E v (x / (2 : ℤ) ^ k) (sized (a - k + 5))
    (.comp div_made.code (.pair c (.pair (.num 0) (.num (2 ^ k))))) (m + (k + 5) + 1 + ((a + (k + 5) + 1) * (k + 5) + 2 * (a + (k + 5)) + 90) + 1) :=
  (h.via (ev_pow k) (div_made.spec a _ E x _)).tight (fits (abs_div_le (by positivity) (by
    have := abs_lt_of (a := a) (w := code x) ⟨rfl, h.bound.trans (by omega)⟩
    rw [← pow_add]; exact this.le.trans (pow_le_pow_right₀ one_le_two (by omega)))))
instance {j : Fin 256} [h : Ev E v (255 - j.val) (sized a) c m] : Ev E v (rev j) (sized a) c m := h.fin rfl
theorem clip_made : Made 3700 fun k => ∀ E (x : ℤ) w, sized 1720 x w → Ev E w (clip x) (sized 855) k 30000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have h := (inferInstance : Ev E w (if x < -2 ^ 848 then -2 ^ 848 else if 2 ^ 848 < x then 2 ^ 848 else x) _ _ _)
    have e : (if x < -2 ^ 848 then -2 ^ 848 else if 2 ^ 848 < x then 2 ^ 848 else x) = clip x := by
      unfold clip; generalize hB : (2 : ℤ) ^ 848 = B; have : 0 < B := hB ▸ by positivity
      split_ifs <;> omega
    rw [e] at h
    refine (h.tight ((fits (a := 848) ?_).trans (by decide))).le (by decide +kernel)
    unfold clip; generalize hB : (2 : ℤ) ^ 848 = B; have : 0 < B := hB ▸ by positivity
    rw [abs_le]; omega, Sized.out.trans (by decide +kernel)⟩
instance {s} [h : Ev E v x s c m] [e : Sub s (sized 1720)] : Ev E v (clip x) (sized 855) (.comp clip_made.code c) (m + 30000 + 1) :=
  h.comp fun w p => clip_made.spec E x w (e.out _ _ p)
/-- A looser bound, for search to read. -/
def loose (b : ℕ) (x : ℤ) : ℤ := x
instance [h : Ev E v x (sized a) c m] [Fact (a ≤ b)] : Ev E v (loose b x) (sized b) c m := h.as fun _ u => ⟨u.1, u.2.trans Fact.out⟩

/-! ## The basis -/
abbrev casRep : Rep (Fin 512 → ℤ) := table (sized 774)
abbrev ints (b : ℕ) : Rep (Fin 256 → ℤ) := table (sized b)
abbrev nats (b : ℕ) : Rep (Fin 256 → ℕ) := table (sized b)
theorem casInt_le (t : Fin 512) : |casInt t| ≤ 2 ^ 769 := by
  have a := Real.abs_cos_le_one (Real.pi * t / 256); have b := Real.abs_sin_le_one (Real.pi * t / 256)
  rw [abs_le] at a b ⊢
  exact ⟨Int.le_floor.2 (by rw [Short.cas]; push_cast; nlinarith [(by positivity : (0 : ℝ) < 2 ^ 768), pow_succ (2 : ℝ) 768]),
    Int.floor_le_iff.2 (by rw [Short.cas]; push_cast; nlinarith [(by positivity : (0 : ℝ) < 2 ^ 768), pow_succ (2 : ℝ) 768])⟩
theorem basis_made : Made 397200 fun c => ∀ E v, Ev E v casInt casRep c 450000 := by
  have fit (t) : sized 774 (casInt t) (code (casInt t)) := ⟨rfl, fits (casInt_le t)⟩
  have s : (code casInt).size ≤ 512 * 775 + 1 := by
    have := (code_of_many (many_code (l := List.ofFn casInt) (r := sized 774) fun x hx => by
      obtain ⟨t, rfl⟩ := (List.mem_ofFn ..).1 hx; exact fit t)).2
    rwa [List.length_ofFn] at this
  have : Sized (quote (code casInt)) (512 * 775 + 1) := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E v => ((⟨_, _, run_quote _ _ _, ⟨_, code_listed casInt, fit⟩, s⟩ : Ev E v casInt (listed (sized 774)) (quote (code casInt)) _).load
    fun z => ev_id z.ok).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem sum_le {T : Fin 512 → ℤ} (hT : ∀ t, |T t| ≤ 2 ^ 769) {z : Fin 256 → ℤ} {B : ℤ} (h : ∀ k, |z k| ≤ B) (f : Fin 256 → Fin 512) :
    |∑ k, z k * T (f k)| ≤ B * 2 ^ 777 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 2 ^ 769) fun k _ => ?_).trans (le_of_eq ?_))
  · rw [abs_mul]; exact mul_le_mul (h k) (hT _) (abs_nonneg _) ((abs_nonneg _).trans (h k))
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
theorem forthSmall_made : Made 600 fun k => ∀ E T z u w, casRep T u → ints 5 z w → Ev E (pair u w) (forthBy T z) (ints 791) k 1600000000 :=
  ⟨_, fun E T z u w p p' => have : Has _ T u := ⟨p⟩; have : Has _ z w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold forthBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem forth_made : Made 600 fun k => ∀ E T z u w, casRep T u → ints 540 z w → Ev E (pair u w) (forthBy T z) (ints 1326) k 29600000000 :=
  ⟨_, fun E T z u w p p' => have : Has _ T u := ⟨p⟩; have : Has _ z w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold forthBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def homeBy (T : Fin 512 → ℤ) (z : Fin 256 → ℤ) : Fin 256 → ℤ := fun k => asIs ((∑ j, z j * T (idx k j)) / 2 ^ 1028)
theorem home_made : Made 1800 fun k => ∀ E T z u w, (∀ t, |T t| ≤ 2 ^ 769) → casRep T u → ints 899 z w → Ev E (pair u w) (homeBy T z) (ints 650) k 49500000000 :=
  ⟨_, fun E T z u w hT p p' => have : Has _ T u := ⟨p⟩; have : Has _ z w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold homeBy; infer_instance) (fun _ y i => ⟨(y i).1, (y i).1 ▸ (fits (a := 645) (abs_div_le (by positivity)
      ((sum_le hT (fun j => (abs_lt_of (a := 896) (p' j)).le) _).trans (by norm_num)))).trans (by decide)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## One polynomial -/
def quotBy (W : Fin 256 → ℤ) (D : Fin 256 → ℕ) : Fin 256 → ℤ := fun j => W j * 2 ^ 768 / D j
theorem quot_made : Made 1200 fun k => ∀ E W D u w, (∀ j, 2 ^ 741 ≤ D j) → ints 855 W u → nats 770 D w → Ev E (pair u w) (quotBy W D) (ints 884) k 700000000 :=
  ⟨_, fun E W D u w hD p p' => have : Has _ W u := ⟨p⟩; have : Has _ D w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold quotBy; infer_instance) (fun _ y i => ⟨(y i).1, (y i).1 ▸ fits (a := 879) (by
      have d : (2 : ℤ) ^ 741 ≤ D i := by exact_mod_cast hD i
      refine abs_div_le (lt_of_lt_of_le (by positivity) d) ?_
      rw [abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ 768 by positivity)]
      calc _ ≤ (2 : ℤ) ^ 852 * 2 ^ 768 := mul_le_mul_of_nonneg_right (abs_lt_of (a := 852) (p i)).le (by positivity)
        _ = 2 ^ 879 * 2 ^ 741 := by rw [← pow_add, ← pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left d (by positivity))⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def cutBy (f : Fin 256 → ℤ) : Fin 256 → ℤ := fun j => f j / 2 ^ 516
theorem cut_made : Made 800 fun k => ∀ E f w, ints 1326 f w → Ev E w (cutBy f) (ints 815) k 260000000 :=
  ⟨_, fun E f w p => have : Has _ f w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold cutBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- What the polynomials of a part share: the basis, the two parts of the challenge at the roots, its load, the variance, the precision and the roots. -/
abbrev Shared := (Fin 512 → ℤ) × (Fin 256 → ℤ) × (Fin 256 → ℤ) × (Fin 256 → ℕ) × ℕ × (Fin 256 → ℕ) × (Fin 256 → ℕ)
abbrev shared : Rep Shared := both casRep (both (ints 783) (both (ints 783) (both (nats 805) (both (sized 45) (both (nats 770) (nats 801))))))
def mixBy (A B : Fin 256 → ℤ) (R : Fin 256 → ℕ) (y g : Fin 256 → ℤ) : Fin 256 → ℤ := fun j =>
  (A j * y j + B j * y (rev j)) / 2 ^ 769 + R j * g j / 2 ^ 768
theorem mix_made : Made 2700 fun k => ∀ E (Z : Shared × (Fin 256 → ℤ) × (Fin 256 → ℤ)) w, both shared (both (ints 884) (ints 815)) Z w →
    Ev E w (mixBy Z.1.2.1 Z.1.2.2.1 Z.1.2.2.2.2.2.2 Z.2.1 Z.2.2) (ints 899) k 1500000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold mixBy; infer_instance) (fun _ y i => ⟨(y i).1, (y i).1 ▸ fits (a := 894) (by
      have A := (abs_lt_of (a := 780) (p.1.2.1 i)).le; have B := (abs_lt_of (a := 780) (p.1.2.2.1 i)).le
      have y₁ := (abs_lt_of (a := 881) (p.2.1 i)).le; have y₂ := (abs_lt_of (a := 881) (p.2.1 (rev i))).le
      have g := (abs_lt_of (a := 812) (p.2.2 i)).le
      have r : |(Z.1.2.2.2.2.2.2 i : ℤ)| ≤ 2 ^ 800 := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (Nat.size_le.1 (by have := (sized_num.1 (p.1.2.2.2.2.2.2 i)).2; omega)).le
      have m {s t S T : ℤ} (h : |s| ≤ S) (h' : |t| ≤ T) : |s * t| ≤ S * T := by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
      have e₁ : |(Z.1.2.1 i * Z.2.1 i + Z.1.2.2.1 i * Z.2.1 (rev i)) / 2 ^ 769| ≤ 2 ^ 893 :=
        abs_div_le (by positivity) ((abs_add_le _ _).trans ((add_le_add (m A y₁) (m B y₂)).trans (by norm_num)))
      have e₂ : |(Z.1.2.2.2.2.2.2 i : ℤ) * Z.2.2 i / 2 ^ 768| ≤ 2 ^ 844 := abs_div_le (by positivity) ((m r g).trans (by norm_num))
      exact (abs_add_le _ _).trans ((add_le_add e₁ e₂).trans (by norm_num)))⟩) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def dropBy (A B : Fin 256 → ℤ) (L : Fin 256 → ℕ) (w : ℕ) (R : Fin 256 → ℕ) (W y g : Fin 256 → ℤ) : Fin 256 → ℤ := fun j => asIs (clip (loose 1720 (W j -
  (L j * y j + R j * ((A j * g j - B j * g (rev j)) / 2 ^ 769)) * 25 / (max w 1 * 2 ^ 768 : ℕ))))
theorem drop_made : Made 6800 fun k => ∀ E (Z : Shared × (Fin 256 → ℤ) × (Fin 256 → ℤ) × (Fin 256 → ℤ)) w, both shared (both (ints 855) (both (ints 884) (ints 815))) Z w →
    Ev E w (dropBy Z.1.2.1 Z.1.2.2.1 Z.1.2.2.2.1 Z.1.2.2.2.2.1 Z.1.2.2.2.2.2.2 Z.2.1 Z.2.2.1 Z.2.2.2) (ints 855) k 1900000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    have : Fact (max 855 (max (805 + 2 + 884) (801 + 2 + (max (783 + 815) (783 + 815) + 2 - 769 + 5)) + 2 + (wd 25 + 2) + 1) + 2 ≤ 1720) := ⟨by decide +kernel⟩
    Ev.mono (r := table (sized _)) (by unfold dropBy; infer_instance) (fun _ y i => y i) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def Good (S : Shared) : Prop := (∀ t, |S.1 t| ≤ 2 ^ 769) ∧ ∀ j, 2 ^ 741 ≤ S.2.2.2.2.2.1 j
def polyBy (S : Shared) (W g : Fin 256 → ℤ) : (Fin 256 → ℤ) × (Fin 256 → ℤ) :=
  let y := quotBy W S.2.2.2.2.2.1; let e := cutBy (forthBy S.1 g)
  (homeBy S.1 (mixBy S.2.1 S.2.2.1 S.2.2.2.2.2.2 y e), dropBy S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2.2 W y e)
theorem ev_pair {α β : Type} {s : α} {t : β} {r r'} (h : Ev E v s r c m) (h' : Ev E v t r' c' m') : Ev E v (s, t) (both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem poly_made : Made 15000 fun k => ∀ E (Z : Shared × (Fin 256 → ℤ) × (Fin 256 → ℤ)) w, Good Z.1 → both shared (both (ints 855) (ints 530)) Z w →
    Ev E w (polyBy Z.1 Z.2.1 Z.2.2) (both (ints 650) (ints 855)) k 83500000000 :=
  ⟨_, fun E Z w hG p => by
    have : Has _ Z w := ⟨p⟩
    have y := (inferInstance : Ev E w Z.2.1 _ _ _).via (inferInstance : Ev E w Z.1.2.2.2.2.2.1 _ _ _) fun u u' => quot_made.spec E _ _ u u' hG.2
    have e := ((inferInstance : Ev E w Z.1.1 _ _ _).via (inferInstance : Ev E w Z.2.2 _ _ _) fun u u' q q' =>
      forth_made.spec E _ _ u u' q fun i => sized_up (by decide) (q' i)).comp (cut_made.spec E _)
    let Y := (quotBy Z.2.1 Z.1.2.2.2.2.2.1, cutBy (forthBy Z.1.1 Z.2.2))
    have last := fun u (q : both (ints 884) (ints 815) Y u) =>
      have S : Ev E (pair w u) Z.1 shared (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
      have T : Ev E (pair w u) Z.1.1 casRep (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1.1, le_rfl⟩
      have W : Ev E (pair w u) Z.2.1 (ints 855) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p.2.1, le_rfl⟩
      have U : Ev E (pair w u) Y (both (ints 884) (ints 815)) .snd 1 := ⟨_, _, rfl, q, le_rfl⟩
      ev_pair (T.via ((ev_pair S U).comp (mix_made.spec E (Z.1, Y))) fun a a' => home_made.spec E _ _ a a' hG.1)
        ((ev_pair S (ev_pair W U)).comp (drop_made.spec E (Z.1, Z.2.1, Y)))
    exact ((ev_pair y e).keep last).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end Cost.Leak
