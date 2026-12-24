import Glaze.Game.Proof.Line.Plan
/-! # Code for the columns of the printed rotation -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Scoring
open Common hiding Vec
open Classical Cost Cost.Val JointTest Heavy Spec
open Finset hiding image
open Cost.Leak (fits abs_lt_of abs_div_le ev_pair ev_eq)
open Cost.Short (sized_up asIs_eq)
open Cost.Nilas (lib)
open Data (code)
variable {E : Library} {v : Val} {c c' : Cost.Code} {a b k m m' n : ℕ}

/-! ## The mirrors -/
theorem tdiv_made : Cost.Made 60 fun g => ∀ a b E (x y : ℤ) u w, 0 ≤ y → int a x u → int b y w →
    Ev E (.pair u w) (x.tdiv y) (int (a + 3)) g (a * b + 60) :=
  ⟨_, fun a b E x y u w hy p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (.pair u w) (Cost.signed (x < 0) (x.natAbs / y.natAbs)) _ _ _)
    rw [show Cost.signed (x < 0) (x.natAbs / y.natAbs) = x.tdiv y by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      unfold Cost.signed; split_ifs with e
      · rw [show x = -(x.natAbs : ℤ) by omega, Int.neg_tdiv]; simp [Int.tdiv_eq_ediv_of_nonneg]
      · rw [show x = (x.natAbs : ℤ) by omega]; simp [Int.tdiv_eq_ediv_of_nonneg]] at h
    exact h.le (by omega), Sized.out.trans (by decide +kernel)⟩
def signOf (x : Ints 257) (t : Fin 257) : ℤ := if 0 ≤ x t then 1 else -1
def normOf (x : Ints 257) : ℤ := (((4 * ∑ i, x i ^ 2).toNat.sqrt : ℤ) + 1) / 2
theorem norm_made : Cost.Made 1000 fun g => ∀ E (x : Ints 257) w, table (int 48) x w → Ev E w (normOf x) (int 64) g 2000000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have s := (inferInstance : Ev E w (4 * ∑ i, x i ^ 2).toNat (sized _) _ _)
    have r := (ev_num 58 7).via s fun u u' q q' => (show u = num 58 from q.1).symm ▸ root_made.spec E 58 _ u' (by norm_num) (sized_le (by decide +kernel) q')
    exact (r.once (f := fun y : ℕ => ((y : ℤ) + 1) / 2) (r' := sized _) fun _ => inferInstance).mono (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def thirdOf (x : Ints 257) (t : Fin 257) (s : ℤ) : Ints 257 := fun i => asIs ((x i + (if i = t then s else 0) + 4) / 8)
theorem third_made : Cost.Made 600 fun g => ∀ E (Z : (Ints 257 × Fin 257) × ℤ) w, both (both (table (int 48)) (sized 10)) (int 70) Z w →
    Ev E w (thirdOf Z.1.1 Z.1.2 Z.2) (table (int 76)) g 2000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold thirdOf; infer_instance) (fun _ y i => sized_le (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- A mirror, the sum of its squares and the sign. -/
abbrev Mirror := Ints 257 × ℤ × ℤ
abbrev held : Rep Mirror := both (table (int 76)) (both (int 170) (int 6))
def mirrorOf (ω : Fin 257 → Fin 129 → Words) (t : Fin 257) : Mirror :=
  (fun i => (mirror ω t i + 4) / 8, ∑ i, ((mirror ω t i + 4) / 8) ^ 2, Spec.sign ω t)
theorem pack_made : Cost.Made 500 fun g => ∀ E (Z : Ints 257 × ℤ) w, both (table (int 76)) (int 6) Z w → Ev E w (Z.1, ∑ i, Z.1 i ^ 2, Z.2) held g 2800000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := both (table (sized _)) (both (sized _) (sized _))) inferInstance (fun _ z => ⟨z.1, sized_le (by decide +kernel) z.2.1, z.2.2⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem mirror_made (V : VectorCode) : Cost.Made 11000 fun g => ∀ E ω (t : Fin 257) w, table pairs ω w →
    Ev E (.pair w (num t)) (mirrorOf ω t) held g 4310000000 :=
  have V : Cost.Made (2 ^ 13) _ := V
  ⟨_, fun E ω t w p => by
    have : Has _ ω w := ⟨p⟩; have ht : Has (sized 10) t (num t) := ⟨(size_fin t le_rfl).1, (size_fin t le_rfl).2.trans (by decide +kernel)⟩
    have x := (inferInstance : Ev E (.pair w (num t)) (ω t) pairs _ _).via (ev_snd ht.out) fun u u' q q' => (show u' = num t from q'.1).symm ▸ V.spec E (ω t) t u q
    generalize hx : vector t (ω t) = X at x
    have two := fun u (q : table (int 48) X u) =>
      have : Has _ X u := ⟨q⟩
      have s : Ev E (.pair (.pair w (num t)) u) (signOf X t) (int 6) _ _ :=
        Ev.mono (r := sized _) (by unfold signOf; infer_instance) (fun _ => sized_le (by decide +kernel)) le_rfl
      s.keep fun u' (q' : int 6 (signOf X t) u') =>
        have : Has _ (signOf X t) u' := ⟨q'⟩
        have : Ev E (.pair (.pair (.pair w (num t)) u) u') (normOf X) (int 64) _ _ := (inferInstance : Ev E _ X _ _ _).comp (norm_made.spec E X)
        have d := ((inferInstance : Ev E (.pair (.pair (.pair w (num t)) u) u') ((X, t), signOf X t * normOf X) (both (both _ (sized _)) (sized _)) _ _).comp
          (third_made.spec E ((X, t), signOf X t * normOf X)))
        (ev_pair d (ev_snd q')).comp (pack_made.spec E (_, _))
    have e : thirdOf X t (signOf X t * normOf X) = fun i => (mirror ω t i + 4) / 8 := by subst hx; rfl
    refine (ev_eq (x.keep two) ?_).le (by decide +kernel)
    rw [e]; subst hx; rfl, Sized.out.trans (by decide +kernel)⟩

/-! ## One reflection -/
def factor (W : Mirror) (col : Ints 257) : ℤ := (2 * (∑ i, W.1 i * col i) * 2 ^ 20).tdiv W.2.1
def moved (w col : Ints 257) (a : ℤ) : Ints 257 := fun i => col i - (a * w i + 2 ^ 19) / 2 ^ 20
theorem moved_le {W : Mirror} {col : Ints 257} {M : ℤ} (hW : W.2.1 = ∑ i, W.1 i ^ 2) (hM : 1 ≤ M) (h : ∀ i, |col i| ≤ M) (i) :
    |moved W.1 col (factor W col) i| ≤ 64 * M := by
  obtain ⟨w, n, s⟩ := W
  simp only [moved, factor] at *
  generalize hs : ∑ i, w i * col i = S
  have n0 : 0 ≤ n := hW ▸ sum_nonneg fun _ _ => sq_nonneg _
  have k1 : |(2 * S * 2 ^ 20).tdiv n| * n ≤ 2 ^ 21 * |S| := by
    have := Nat.div_mul_le_self (2 * S * 2 ^ 20).natAbs n.natAbs
    rw [show _ / n.natAbs = _ from (Int.natAbs_tdiv _ n).symm] at this
    zify at this
    rw [abs_of_nonneg n0, abs_mul, abs_mul] at this
    norm_num at this ⊢; linarith
  have k2 : 32 * (|S| * |w i|) ≤ 513 * M * n := by
    have a : |S| * |w i| ≤ ∑ k, M * (|w k| * |w i|) := by
      rw [← hs]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
      rw [sum_mul]; refine sum_le_sum fun k _ => ?_
      rw [abs_mul]; have := h k; have := mul_nonneg (abs_nonneg (w k)) (abs_nonneg (w i)); nlinarith
    have b : ∑ k, 32 * (M * (|w k| * |w i|)) ≤ ∑ k, M * (256 * w k ^ 2 + w i ^ 2) := sum_le_sum fun k _ => by
      have : 32 * (|w k| * |w i|) ≤ 256 * w k ^ 2 + w i ^ 2 := by nlinarith [sq_nonneg (16 * |w k| - |w i|), sq_abs (w k), sq_abs (w i)]
      nlinarith
    simp only [← mul_sum, sum_add_distrib, ← hW, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a b
    have d : w i ^ 2 ≤ n := hW ▸ single_le_sum (f := fun k => w k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    push_cast at b; nlinarith
  generalize hA : (2 * S * 2 ^ 20).tdiv n = A at k1
  have k3 : |A * w i| ≤ 33 * M * 2 ^ 20 := by
    rcases n0.eq_or_lt with rfl | pos
    · rw [← hA, Int.tdiv_zero, zero_mul, abs_zero]; positivity
    · rw [abs_mul]
      refine le_of_mul_le_mul_right (a := n) ?_ pos
      have := mul_le_mul_of_nonneg_right k1 (abs_nonneg (w i))
      have : 0 ≤ M * n := by positivity
      nlinarith
  have k4 : |(A * w i + 2 ^ 19) / 2 ^ 20| ≤ 34 * M := abs_div_le (by positivity) ((abs_add_le _ _).trans (by
    rw [abs_of_pos (show (0 : ℤ) < 2 ^ 19 by positivity)]; nlinarith))
  exact (abs_sub _ _).trans (by have := h i; linarith)
theorem factor_made : Cost.Made 800 fun g => ∀ E (Z : Mirror × Ints 257) w, 0 ≤ Z.1.2.1 → both held (table (int 1590)) Z w → Ev E w (factor Z.1 Z.2) (int 1720) g 43000000 :=
  ⟨_, fun E Z w h p => have : Has _ Z w := ⟨p⟩
    Ev.mono ((inferInstance : Ev E w (2 * (∑ i, Z.1.1 i * Z.2 i) * 2 ^ 20) (sized _) _ _).via (inferInstance : Ev E w Z.1.2.1 (sized _) _ _)
      fun u u' => tdiv_made.spec _ _ E _ _ u u' h) (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem moved_made : Cost.Made 800 fun g => ∀ E (Z : (Mirror × Ints 257) × ℤ) w, both (both held (table (int 1590))) (int 1720) Z w →
    Ev E w (moved Z.1.1.1 Z.1.2 Z.2) (table (int 1800)) g 63000000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold moved; infer_instance) (fun _ y i => sized_le (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem reflect_made : Cost.Made 1700 fun g => ∀ E ω t col w, both held (table (int 1590)) (mirrorOf ω t, col) w →
    Ev E w (reflect ω t col) (table (int 1800)) g 106000100 :=
  ⟨_, fun E ω t col w p => ((factor_made.spec E (mirrorOf ω t, col) w (show 0 ≤ ∑ i, ((mirror ω t i + 4) / 8) ^ 2 from sum_nonneg fun _ _ => sq_nonneg _) p).keep fun u q =>
    moved_made.spec E ((_, _), _) (.pair w u) ⟨p, q⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## A column, and all columns -/
def first (s : ℤ) (j : Fin 257) : Ints 257 := fun i => asIs (if i = j then -s * 2 ^ 40 else 0)
/-- The column after the last `k` reflections. -/
def after (ω : Fin 257 → Fin 129 → Words) (j : Fin 257) (k : ℕ) : Ints 257 :=
  ((List.finRange 257).drop (257 - k)).foldr (fun t col => if t ≤ j then reflect ω t col else col) (first (Spec.sign ω j) j)
theorem after_succ (ω) (j : Fin 257) {k : ℕ} (h : k < 257) : after ω j (k + 1) =
    if 256 - k ≤ j.val then reflect ω ⟨256 - k, by omega⟩ (after ω j k) else after ω j k := by
  rw [after, List.drop_eq_getElem_cons (by simp; omega), List.foldr_cons, show 257 - (k + 1) + 1 = 257 - k by omega, List.getElem_finRange]
  simp only [show 257 - (k + 1) = 256 - k by omega]; rfl
theorem after_le (ω) (j : Fin 257) : ∀ k ≤ 257, ∀ i, |after ω j k i| ≤ 2 ^ (40 + 6 * k)
  | 0, _, i => by
    have : after ω j 0 i = if i = j then -Spec.sign ω j * 2 ^ 40 else 0 := by rw [after, List.drop_eq_nil_of_le (by simp)]; rfl
    rw [this, Spec.sign]; split_ifs <;> norm_num
  | k + 1, h, i => by
    have ih := after_le ω j k (by omega)
    have p : (1 : ℤ) ≤ 2 ^ (40 + 6 * k) := one_le_pow₀ one_le_two
    rw [after_succ ω j h, show (2 : ℤ) ^ (40 + 6 * (k + 1)) = 64 * 2 ^ (40 + 6 * k) by ring]
    split_ifs
    · exact moved_le (W := mirrorOf ω _) rfl p ih i
    · linarith [ih i]
theorem after_fits {ω} {j : Fin 257} {k b : ℕ} (h : k ≤ 257) {s} (p : table (int b) (after ω j k) s) : table (int 1590) (after ω j k) s := fun i =>
  ⟨(p i).1, (p i).1 ▸ (fits (after_le ω j k h i)).trans (by omega)⟩
theorem first_made : Cost.Made 400 fun g => ∀ E (Z : ℤ × Fin 257) w, both (int 6) (sized 10) Z w → Ev E w (first Z.1 Z.2) (table (int 60)) g 200000 :=
  ⟨_, fun E Z w p => have : Has _ Z w := ⟨p⟩
    Ev.mono (r := table (sized _)) (by unfold first; infer_instance) (fun _ y i => sized_le (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem step_made : Cost.Made 1800 fun g => ∀ E ω (j : Fin 257) k w s, k < 257 → table held (mirrorOf ω) w → table (int 1590) (after ω j k) s →
    Ev E (.pair (.pair (.pair w (num j)) (num k)) s) (after ω j (k + 1)) (table (int 1800)) g 106001000 :=
  ⟨_, fun E ω j k w s hk p p' => by
    have : Has (sized 10) j.val (num j) := ⟨Cost.Leak.held_lt (k := 9) (by omega)⟩
    have : Has (sized 10) k (num k) := ⟨Cost.Leak.held_lt (k := 9) (by omega)⟩
    let z := Val.pair (.pair (.pair w (num j)) (num k)) s
    have M : Ev E z (mirrorOf ω) (table held) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p, le_rfl⟩
    have t := (inferInstance : Ev E z (256 - k) (sized _) _ _).fin (i := (⟨256 - k, by omega⟩ : Fin 257)) rfl
    rw [after_succ ω j hk]
    exact ((inferInstance : Ev E z (256 - k ≤ j.val) (sized _) _ _).branch (fun _ => test_zero)
      (fun e => ev_eq ((ev_pair (Cost.Short.ev_at M t) (ev_snd p')).comp (reflect_made.spec E ω _ _)) (if_pos e).symm)
      fun e => ev_eq (ev_snd fun i => sized_le (by decide) (p' i)) (if_neg e).symm).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem column_made : Cost.Made 2400 fun g => ∀ E ω (j : Fin 257) w, table held (mirrorOf ω) w →
    Ev E (.pair w (num j)) (column ω j) (table (int 1590)) g 27243000000 :=
  ⟨_, fun E ω j w p => by
    have J : Ev E (.pair w (num j)) j (sized 10) .snd 1 := ev_snd ⟨rfl, (Cost.Leak.held_lt (k := 9) (x := j.val) (by omega)).2⟩
    have M := Cost.Short.ev_at (Cost.Short.ev_fst p) J
    have S : Ev E (.pair w (num j)) (Spec.sign ω j) (int 6) _ _ := M.comp fun u q => (⟨_, _, rfl, q.2.2, le_rfl⟩ : Ev E u _ _ (.comp .snd .snd) 3)
    exact (Ev.upTo (n := 257) (fun k => table (int 1590) (after ω j k)) ((ev_pair S J).comp (first_made.spec E (_, _)))
      (fun s q => after_fits (by decide) (b := 60) (by rw [after, List.drop_eq_nil_of_le (by simp)]; exact q))
      (fun k hk s q => (step_made.spec E ω j k w s hk p q).as fun _ => after_fits hk) fun _ q => q).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem columns_made (V : VectorCode) : Cost.Made 14000 fun g => ∀ E ω w, table pairs ω w → Ev E w (column ω) (table (table (int 1590))) g 8200000000000 :=
  ⟨_, fun E ω w p => ((evTable (f := mirrorOf ω) (s := fun _ => held) (hn := ⟨evFixedUpto⟩)
      (h := fun i => (show i.w = num i.a from i.ok.1).symm ▸ (mirror_made V).spec E ω i.a w p)).comp fun u q =>
    evTable (f := column ω) (s := fun _ => table (int 1590)) (hn := ⟨evFixedUpto⟩)
      (h := fun i => (show i.w = num i.a from i.ok.1).symm ▸ column_made.spec E ω i.a u q)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Glaze.Game.Line.Scoring
