import Glaze.Game.Proof.Line.Plan
import Glaze.Game.Proof.Argument.LiftTools
/-! # Shifts of integers, bounds on constants, and rules for draws -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Cheater
open Common hiding Vec
open MeasureTheory Real Classical JointTest Heavy Cost Cost.Val
open Cost.Leak (fits abs_lt_of abs_div_le held_lt below expNeg ev_pair scaled_le ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x : ℤ} {r : Rep α} {r' : Rep β}


/-! ## Rules -/
/-- A part of the input. -/
theorem rd {y : α} {u : Val} (c : Cost.Code) (k : ℕ) (h : r y u) (e : run E c v = pure (u, k) := by rfl) : Ev E v y r c k := ⟨_, _, e, h, le_rfl⟩
theorem ev_toNat (h : Ev E v x (sized a) c m) : Ev E v x.toNat (sized a) (.comp (.ite .fst (.num 0) .snd) c) (m + 3 + 1) := inferInstance
theorem ev_cast (h : Ev E v n (sized b) c m) : Ev E v (n : ℤ) (sized (b + 2)) (.pair (.num 0) c) (1 + m + 1) := inferInstance
/-- A code that reads a number runs on the result of another. -/
theorem ev_at {y : β} (h : Ev E v n (sized b) c m) (h' : Ev E (num n) y r' c' m') : Ev E v y r' (.comp c' c) (m + m' + 1) :=
  h.comp fun u q => by rw [(sized_num.1 q).1]; exact h'
theorem ex_keep {y : α} {p : Prog Q R β} (h : Ev E v y r c m) (h' : ∀ u, r y u → Ex E 0 J (.pair v u) p r' c' m') :
    Ex E 0 J v p r' (.comp c' (.pair .id c)) (1 + m + 1 + m' + 1) :=
  Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ u => u = v) .id 1).two h) fun _ ⟨_, u, e, e', t⟩ => e ▸ e' ▸ h' u t
theorem ex_draw {l : PMF α} {f : α → PMF β} (h : Ex E 0 J v (sample l) r c m) (h' : ∀ z : Cost.Held r, Ex E 0 J (.pair v z.w) (sample (f z.a)) r' c' m') :
    Ex E 0 J v (sample (l >>= f)) r' (.comp c' (.pair .id c)) (m + m' + 3) := Ex.alike (alike_bind l f) (ex_bind' h h')
/-- A draw on the results of two codes. -/
theorem ex_via {γ : Type} {s : α} {t : β} {p : Prog Q R γ} {r'' : Rep γ} {g : Cost.Code} (h : Ev E v s r c m) (h' : Ev E v t r' c' m')
    (hg : ∀ u u', r s u → r' t u' → Ex E 0 J (.pair u u') p r'' g k) : Ex E 0 J v p r'' (.comp g (.pair c c')) (m + m' + 1 + k + 1) :=
  Ex.from (h.two h') fun _ ⟨u, u', e, q, q'⟩ => e ▸ hg u u' q q'

/-! ## Sizes -/
theorem abs_le_pow (h : x.natAbs ≤ 2 ^ k) : |x| ≤ 2 ^ k := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
theorem natAbs_le_pow (h : |x| ≤ 2 ^ k) : x.natAbs ≤ 2 ^ k := by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
theorem fix_lt {y : ℝ} (h : |y| ≤ 2 ^ a) : (fix k y).natAbs < 2 ^ (k + a + 1) := by
  refine (natAbs_le_pow (k := k + a) ?_).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  rw [abs_le] at h ⊢
  have s : (0 : ℝ) < 2 ^ k := by positivity
  exact ⟨Int.le_floor.2 (by push_cast; rw [pow_add]; nlinarith), Int.floor_le_iff.2 (by push_cast; rw [pow_add]; nlinarith)⟩

/-! ## Shifts -/
theorem ediv_pow (x : ℤ) (k : ℕ) : Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k) = x / 2 ^ k := by
  have := ediv_nat x (2 ^ k)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  rw [← this]
  congr 1
  split_ifs with h
  · rw [← Nat.add_div_right _ (by positivity)]; have := Nat.two_pow_pos k; congr 1; omega
  · rfl
theorem shr_made : Cost.Made 80 fun g => ∀ a b E (x : ℤ) (k : ℕ) u w, sized a x u → sized b k w →
    Ev E (.pair u w) (x / 2 ^ k) (sized (a - k + 5)) g (3 * a + b + 60) :=
  ⟨_, fun a b E x k u w p p' => by
    have : Has _ x u := ⟨p⟩
    have K : Ev E (.pair u w) k (sized b) .snd 1 := ev_snd p'
    have A := (inferInstance : Ev E (.pair u w) (x.natAbs - 1) (sized _) _ _).shr K
    have B := (inferInstance : Ev E (.pair u w) x.natAbs (sized _) _ _).shr K
    have h := (inferInstance : Ev E (.pair u w) (Cost.signed (x < 0) (if x < 0 then (x.natAbs - 1) / 2 ^ k + 1 else x.natAbs / 2 ^ k)) (sized _) _ _)
    rw [ediv_pow] at h
    refine (h.tight (fits (abs_div_le (by positivity) ?_))).le (by omega)
    have := abs_lt_of (a := a) (w := u) (sized_le (by omega) p)
    rw [← pow_add]; exact this.le.trans (pow_le_pow_right₀ one_le_two (by omega)),
    Sized.out.trans (by decide +kernel)⟩
/-- Division by a fixed power of two is a shift. -/
scoped instance (priority := 1300) shrInt [Fixed k] [h : Ev E v x (sized a) c m] : Ev E v (x / (2 : ℤ) ^ k) (sized (a - k + 5))
    (.comp shr_made.code (.pair c (.num k))) (m + wd k + 1 + (3 * a + wd k + 60) + 1) := h.via evFixed (shr_made.spec a _ E x k)
theorem ev_negPow (k : ℕ) : Ev E v (-2 ^ k : ℤ) (int (k + 5)) (.pair (.num 1) (ap .shl (.num 1) (.num k))) (k + 2 * wd k + 9) :=
  have : Fixed k := ⟨⟩
  (((ev_num 1 2).two ((ev_num 1 2).shl (evFixed (n := k)) le_rfl)).as fun _ ⟨_, _, e, q, q'⟩ => by
    have z : (-2 ^ k : ℤ) < 0 := neg_lt_zero.2 (by positivity)
    have s : code (-2 ^ k : ℤ) = .pair (num 1) (num (1 * 2 ^ k)) := by
      simp only [code, z, if_true, Int.natAbs_neg, Int.natAbs_pow, one_mul]; rfl
    rw [e, q.1, q'.1]
    exact ⟨s.symm, (congrArg Val.size s).ge.trans (fits (by rw [abs_neg, abs_of_pos (by positivity)]))⟩).le (by omega)

/-! ## The cosine at 640 places -/
theorem short_le (h : x.natAbs ≤ 2 ^ P) : |short x| ≤ 2 ^ 640 :=
  abs_div_le (pow_pos two_pos _) ((abs_le_pow h).trans_eq ((congrArg (2 ^ ·) (show P = 640 + (P - 640) by decide)).trans (pow_add ..)))
theorem short_made : Cost.Made 120 fun g => ∀ E (x : ℤ) w, int (P + 16) x w → x.natAbs ≤ 2 ^ P → Ev E w (short x) (int 645) g 300000 :=
  ⟨_, fun E x w p h => have : Fixed (P - 640) := ⟨⟩
    ((shrInt (k := P - 640) (h := ev_id p)).tight (fits (short_le h))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem less_made : Cost.Made 200 fun g => ∀ E (u : ℤ) w, int 645 u w → Ev E w (2 ^ 640 - (u ^ 2 / 2 ^ 640).toNat : ℕ) (sized 642) g 450000 :=
  ⟨_, fun E u w p => have : Has _ u w := ⟨p⟩
    Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cap_made : Cost.Made 700 fun g => ∀ E (x : ℤ) w, int (P + 16) x w → x.natAbs ≤ 2 ^ P → Ev E w (cap x) (sized 642) g 6800000 :=
  ⟨_, fun E x w p h => by
    have A := ((short_made.spec E x w p h).comp (less_made.spec E _)).comp fun u q => power127_made.spec E _ u q (Nat.sub_le ..)
    rw [cap]; exact A.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Cheater
