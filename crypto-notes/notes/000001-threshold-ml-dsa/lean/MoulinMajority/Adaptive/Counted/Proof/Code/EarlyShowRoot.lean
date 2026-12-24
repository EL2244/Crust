-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowRoot`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyView
import MoulinMajority.Proof.RunCodePow
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

theorem mulF_made : Made 100 fun c => ∀ E (z : Held (_root_.Cost.both fp fp)), Ev E z.w (z.a.1 * z.a.2) fp c 6140 :=
  ⟨_, fun _ _ => (ev_fp inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem mulsF : Muls fp fp (.num 1) 2 mulF_made.code 6140 := ⟨inferInstance, fun _ _ => oneP, mulF_made.spec⟩
theorem square_iter (x : Fp) : ∀ n, (fun y : Fp => y * y)^[n] x = x ^ 2 ^ n
  | 0 => (pow_one x).symm
  | n + 1 => by rw [Function.iterate_succ_apply', square_iter x n, pow_succ 2, pow_mul, sq]
theorem eighth_made : Made 200 fun c => ∀ E (z : Held fp), Ev E z.w (z.a ^ 256) fp c 49500 :=
  ⟨_, fun E z => ((ev_iter (f := fun y : Fp => y * y) fp (ev_upto (N := 8) (by decide)) (ev_id z.ok) fun y =>
    call2 (f := (· * ·)) (mulF_made.spec E) (ev_id y.ok) (ev_id y.ok)).as fun _ p => by rwa [square_iter] at p).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_eighth {x : Fp} (h : Ev E v x fp c m) : Ev E v (x ^ 256) fp (.comp eighth_made.code c) (m + 49500 + 1) :=
  call1 (f := (· ^ 256)) (eighth_made.spec E) h
theorem ev_isOne {x : Fp} (h : Ev E v x fp c m) : Ev E v (x = 1) (sized 2) (ap .eq c (.num 1)) (m + 100) :=
  have := oneP (E := E) (v := v); Ev.le inferInstance (by omega)
irreducible_def halfway (x : Fp) : Fp := x ^ 62853127
theorem odd_made : Made 400 fun c => ∀ E (z : Held fp), Ev E z.w (z.a ^ 62853127) fp c 340000 :=
  ⟨_, fun E z => (evPow (h := ev_id z.ok) (h' := ev_num 62853127 27 (by decide +kernel)) (A := mulsF)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem halfway_made : Made 400 fun c => ∀ E (z : Held fp), Ev E z.w (halfway z.a) fp c 340000 :=
  ⟨_, fun E z => by rw [halfway_def]; exact odd_made.spec E z, Sized.out⟩
theorem square_iff {x : Fp} (h : x ≠ 0) : IsSquare x ↔ ((halfway x * (x * halfway x)) ^ 256) ^ 256 = 1 := by
  rw [halfway_def, ZMod.euler_criterion P h, ← pow_succ', ← pow_add, ← pow_mul, ← pow_mul, show P / 2 = (62853127 + (62853127 + 1)) * (256 * 256) by decide]
theorem squareF_made : Made 1500 fun c => ∀ E (z : Held fp), Ev E z.w (z.a ≠ 0 ∧ IsSquare z.a) (sized 2) c 452000 :=
  ⟨_, fun E z => ((seek E z.w (¬ z.a = 0)).andThen fun h => (ev_isOne (ev_eighth (ev_eighth
    (hold (fun y : Fp => y * (z.a * y)) (halfway_made.spec E z) fun y => seekAs E _ _ fp)))).test (square_iff h).symm).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def undo : Fp := 10194288790816
def turn : Fp := 10447158049360
theorem turn_undo : turn * undo ^ 512 = 1 := by rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel
theorem turn_root : IsPrimitiveRoot turn 256 := by
  have : orderOf turn = 2 ^ (7 + 1) := orderOf_eq_prime_pow (by rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel)
    (by rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel)
  exact (show orderOf turn = 256 from this) ▸ IsPrimitiveRoot.orderOf turn
def turns (n : ℕ) (w : Val) : Prop := ∀ j < n, _root_.Cost.both fp fp (undo ^ j, undo ^ (256 * j)) (w.get (code (turn ^ j)).path)
theorem turns_made : Made 2000 fun c => ∀ E v, Ev E v () (fun _ => turns 256) c (2 ^ 28) := by
  apply Exists.intro; refine ⟨fun E v => ?_, ?_⟩
  · have h1 := fun i : Held (upto 256) => show Ev E (pair v i.w) (turn ^ i.a, undo ^ i.a, undo ^ (256 * i.a)) (_root_.Cost.both fp (_root_.Cost.both fp fp)) _ _ by
      unfold turn undo; exact seekAs E _ _ _
    refine (Ev.upToBy (x := ()) (r := fun _ s => s = num 0) (m' := 1) (c' := .num 0) (e := ()) (r' := fun _ => turns 256) (fun i => turns i) (ev_upto (N := 256) (by decide)) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun _ _ _ l => absurd l (Nat.not_lt_zero _)) (fun i l s p => (ev_snd (x := ()) (r := fun _ t => t = s) rfl).op .put
        (h1 ⟨i, num i, rfl, l.le⟩).inRound (k := 90) fun s' u e q => ⟨fun j g => ?_, Nat.mul_le_mul_left 2 q.1.2⟩) fun _ => id).le (by decide +kernel)
    subst e
    show _root_.Cost.both fp fp _ ((s'.put u.fst.path u.snd).get _)
    rw [q.1.1, get_put]; split_ifs with e'
    · obtain rfl := turn_root.pow_inj (by omega) l (Inj.out e'); exact q.2
    · exact p j (lt_of_le_of_ne (by omega) fun e => e' (by rw [e]))
  · exact Sized.out.trans (by decide +kernel)
theorem root_of {x y s : Fp} (h : y * (x * y) * s ^ 2 = 1) :
    (sqrtLow x)⁻¹ = if (x * y * s).val ≤ lit 8238285127680 then y * s else -(y * s) := by
  have e : x * y * s * (x * y * s) = x := by linear_combination x * h
  have := ZMod.val_lt (x * y * s)
  split_ifs with g <;> simp only [lit] at g
  · rw [Run.root_eq x _ e (by unfold P; omega)]; exact inv_eq_of_mul_eq_one_right (by linear_combination h)
  · rw [Run.root_eq x (-(x * y * s)) (by rw [neg_mul_neg, e]) (by
      rw [ZMod.neg_val, if_neg fun q => g (by simp [q])]; unfold P at *; omega)]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h)
theorem unroot_made : Made 2000 fun c => ∀ E (x y t : Fp) u₀ u₁ u₂ u₃ u₄, turns 256 u₀ → Has fp x u₁ → Has fp y u₂ → Has fp t u₃ →
    Has fp (t ^ 256) u₄ → t = y * (x * y) → (t ^ 256) ^ 256 = 1 → Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) (sqrtLow x)⁻¹ fp c 45000 := by
  apply Exists.intro; refine ⟨fun E x y t u₀ u₁ u₂ u₃ u₄ T _ _ _ p e h => ?_, ?_⟩
  · obtain ⟨j, hj, e₁⟩ := turn_root.eq_pow_of_pow_eq_one h
    have inv (k : ℕ) : turn ^ k * (undo ^ 512) ^ k = 1 := by rw [← mul_pow, turn_undo, one_pow]
    have h2 : (t * (undo ^ j * undo ^ j)) ^ 256 = 1 := by
      rw [mul_pow, ← e₁, ← pow_add, ← pow_mul, show (j + j) * 256 = 512 * j by omega, pow_mul, inv]
    obtain ⟨i, hi, e₂⟩ := turn_root.eq_pow_of_pow_eq_one h2
    have a1 : Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) (undo ^ j) fp (.comp .fst (ap .get (.comp .fst (.comp .fst (.comp .fst .fst))) .snd)) 102 :=
      ((⟨_, 7, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) () (fun _ s => s = u₀) (.comp .fst (.comp .fst (.comp .fst .fst))) 7).op .get (ev_snd p.out) (k := 90)
        (r'' := _root_.Cost.both fp fp) (z := (undo ^ j, undo ^ (256 * j))) fun _ _ q q' => ⟨by subst q; rw [q'.1, ← e₁]; exact T j hj,
          Nat.mul_le_mul_left 2 q'.2⟩).comp (m' := 1) fun _ q => ⟨_, _, rfl, q.1, le_rfl⟩
    have a2 := fun s : Held fp => seekAs E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) s.w) (t * (s.a * s.a)) fp
    have a3 := fun w (q : fp (undo ^ j) w) => (((⟨_, 9, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) w) ()
      (fun _ s => s = u₀) (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9).op .get (a2 ⟨_, w, q⟩) (k := 90)
        (r'' := _root_.Cost.both fp fp) (z := (undo ^ i, undo ^ (256 * i))) fun _ _ q q' => ⟨by subst q; rw [q'.1, ← e₂]; exact T i hi,
          Nat.mul_le_mul_left 2 q'.2⟩).comp (c' := .snd) (m' := 1) (e' := undo ^ (256 * i)) (r' := fp) fun _ q => ⟨_, _, rfl, q.2, le_rfl⟩)
    have a4 := fun w (s : Held fp) => seekAs E (pair (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) w) s.w)
      (if (x * y * s.a).val ≤ lit 8238285127680 then y * s.a else -(y * s.a)) fp
    refine (a1.keep fun w q => (call2 (f := (· * ·)) (mulF_made.spec E) (ev_snd q) (a3 w q)).keep fun w' q' =>
      (a4 w ⟨_, w', q'⟩).as fun _ g => ?_).le (by decide +kernel)
    rw [root_of (y := y) (s := undo ^ j * undo ^ (256 * i)) (by
      rw [← e, mul_pow, ← mul_assoc, sq (undo ^ j), ← e₂, ← pow_mul, show 256 * i * 2 = 512 * i by omega, pow_mul, inv])]
    exact g
  · exact Sized.out.trans (by decide +kernel)
theorem unrootAny_made : Made 3500 fun c => ∀ E (x d : Fp) u₀ u₁ u₂, turns 256 u₀ → Has fp d u₁ → Has fp x u₂ → (∀ y, ¬ IsSquare y → (sqrtLow y)⁻¹ = d) →
    Ev E (pair (pair u₀ u₁) u₂) (sqrtLow x)⁻¹ fp c 497000 := by
  apply Exists.intro; refine ⟨fun E x d u₀ u₁ u₂ T _ p hd => ?_, ?_⟩
  · have a1 := fun y : Held fp => seekAs E (pair (pair (pair u₀ u₁) u₂) y.w) (y.a * (x * y.a)) fp
    have a2 := fun w w' (z : Held fp) => ev_isOne (ev_eighth (ev_snd (E := E) (v := pair (pair (pair (pair u₀ u₁) u₂) w) w') z.ok))
    have a3 := fun w w' w'' => seekAs E (pair (pair (pair (pair (pair u₀ u₁) u₂) w) w') w'') d fp
    refine ((seek E _ (x = 0)).branch (fun _ => test_zero) (fun g => Ev.blank.as fun _ q => by
      rw [g, Run.root_eq 0 0 (mul_zero _) (by decide), inv_zero]; exact q) fun g =>
      (call1 (f := halfway) (halfway_made.spec E) (ev_snd p.out)).keep fun w q => (a1 ⟨_, w, q⟩).keep fun w' q' =>
        (ev_eighth (ev_snd q')).keep fun w'' q'' => (a2 w w' ⟨_, w'', q''⟩).branch (fun _ => test_zero)
          (fun g' => Ev.comp (e := ()) (r := fun _ s => s = pair (pair (pair (pair u₀ u₂) w) w') w'') (m := 30)
            (c := .pair (.pair (.pair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.comp .snd (.comp .fst (.comp .fst .fst))))
              (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)) .snd) ⟨_, _, rfl, rfl, by decide⟩ fun _ e => e ▸
            unroot_made.spec E x _ _ u₀ u₂ w w' w'' T p ⟨q⟩ ⟨q'⟩ ⟨q''⟩ rfl g')
          fun g' => (a3 w w' w'').as fun _ z => by rw [hd x fun s => g' ((square_iff g).1 s)]; exact z).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem root_other {x y : Fp} (h : ¬ IsSquare x) (h' : ¬ IsSquare y) : sqrtLow x = sqrtLow y := by
  have e (x : Fp) (h : ¬ IsSquare x) : (fun s : Fp => 2 * s.val < P ∧ s * s = x) = fun _ => False :=
    funext fun s => eq_false fun e => h ⟨s, e.2.symm⟩
  rw [sqrtLow, sqrtLow, e x h, e y h']
theorem undo_other : ¬ IsSquare undo := by
  rw [ZMod.euler_criterion P (by decide +kernel), ← Run.powF_eq 64 _ _ (by decide +kernel)]; decide +kernel
end MoulinMajority.Adaptive.Code.Early
