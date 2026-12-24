-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.AlgRoot`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Rep
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeVal
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Proof.Game.Run.CodePow
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

instance [NeZero n] {x : ZMod n} : Ev E v (lit x) (sized (wd n)) (.num x.val) (wd n) :=
  ⟨_, _, rfl, ⟨rfl, Small.out x⟩, Small.out x⟩

theorem square_made : Made 500 fun g => ∀ E (z : Held fp), Ev E z.w (IsSquare z.a) (sized 2) g (2 ^ 20) :=
  ⟨_, fun _ z => ((inferInstance : Ev _ z.w (z.a = 0 ∨ z.a ^ lit 8238285127680 = lit 1) _ _ _).test (by
    rcases eq_or_ne z.a 0 with e | e
    · simp [e]
    · rw [ZMod.euler_criterion P e, show P / 2 = lit 8238285127680 by decide]; simp [e, lit])).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Fp} [h : Ev E v x (sized a) c m] : Ev E v (IsSquare x) (sized 2) (.comp square_made.code c) (m + 2 ^ 20 + 1) :=
  call1 (square_made.spec E) h
def halve (s : Fp × Fp × Fp × ℕ) : Fp × Fp × Fp × ℕ := let u := s.2.2.1
  if s.2.1 ^ s.2.2.2 = lit 1 then (s.1, s.2.1, u * u, s.2.2.2 / 2) else (s.1 * u, s.2.1 * (u * u), u * u, s.2.2.2 / 2)
theorem halve_iter (a : Fp) : ∀ (n : ℕ) (s : Fp × Fp × Fp × ℕ), s.2.2.2 = 2 ^ n / 2 → s.1 * s.1 = a * s.2.1 → s.2.2.1 ^ 2 ^ n = -1 →
    (a = 0 ∨ s.2.1 ^ 2 ^ n = 1) → (halve^[n] s).1 * (halve^[n] s).1 = a
  | 0, s, _, h, _, e => by rcases e with e | e <;> simp_all
  | n + 1, (x, t, u, k), h0, h1, h2, e => by
    obtain rfl : k = 2 ^ n := by rw [pow_succ] at h0; simpa using h0
    have hu : (u * u) ^ 2 ^ n = -1 := by rw [← sq, ← pow_mul, ← pow_succ']; exact h2
    rw [Function.iterate_succ_apply, halve]; dsimp only at *; split_ifs with q
    · exact halve_iter a n _ rfl h1 hu (.inr q)
    · refine halve_iter a n _ rfl (by dsimp only; linear_combination u * u * h1) hu (e.imp id fun e => ?_)
      rw [pow_succ, pow_mul, sq, mul_self_eq_one_iff] at e
      dsimp only; rw [mul_pow, hu, e.resolve_left q]; ring
def rounds16 (a : Fp) : Fp × Fp × Fp × ℕ := halve^[16] (a ^ lit 62853128, a ^ lit 125706255, lit 148483674554, lit 32768)
theorem unity : (lit 148483674554 : Fp) ^ 2 ^ 16 = -1 := by rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel
theorem shanks_sq {a : Fp} (h : IsSquare a) : (rounds16 a).1 * (rounds16 a).1 = a := by
  have h1 : a ^ lit 62853128 * a ^ lit 62853128 = a * a ^ lit 125706255 := by
    rw [← pow_add, ← pow_succ', show lit 62853128 + lit 62853128 = lit 125706255 + 1 by decide]
  have h2 : a = 0 ∨ (a ^ lit 125706255) ^ 2 ^ 16 = 1 := (eq_or_ne a 0).imp id fun e => by
    rw [← pow_mul, show lit 125706255 * 2 ^ 16 = P / 2 by decide]; exact (ZMod.euler_criterion P e).1 h
  unfold rounds16
  generalize a ^ lit 62853128 = x at *; generalize a ^ lit 125706255 = t at *
  exact halve_iter a 16 (x, t, _, _) rfl h1 unity h2
theorem root_shanks {a : Fp} (h : IsSquare a) : sqrtLow a = if (rounds16 a).1.val ≤ lit 8238285127680 then (rounds16 a).1 else -(rounds16 a).1 := by
  have := ZMod.val_lt (rounds16 a).1
  split_ifs with e <;> simp only [lit] at e
  · exact Run.root_eq a _ (shanks_sq h) (by unfold P; omega)
  · refine Run.root_eq a _ (by rw [neg_mul_neg, shanks_sq h]) ?_
    rw [ZMod.neg_val, if_neg fun q => e (by simp [q])]; unfold P at *; omega
abbrev shanksState : _root_.Cost.Rep (Fp × Fp × Fp × ℕ) := _root_.Cost.both fp (_root_.Cost.both fp (_root_.Cost.both fp (sized 17)))
theorem shanksStep_made : Made 1200 fun g => ∀ E (z : Held shanksState), Ev E z.w (halve z.a) shanksState g 320000 :=
  ⟨_, fun _ z => Ev.le (Ev.into' (by unfold halve; infer_instance)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem shanks_made : Made 2500 fun g => ∀ E (z : Held fp), Ev E z.w (rounds16 z.a).1 fp g (6 * 2 ^ 20) :=
  ⟨_, fun E z => by
    have h0 : Ev E z.w (z.a ^ lit 62853128, z.a ^ lit 125706255, (lit 148483674554 : Fp), lit 32768) shanksState _ _ := ev_into
    have h1 := ev_iter shanksState (ev_upto (N := 16) (by decide)) h0 (shanksStep_made.spec E)
    unfold rounds16
    generalize halve^[16] _ = s at *
    exact Ev.le (inferInstance : Ev E z.w s.1 _ _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem rootOfSquare_made : Made 3000 fun g => ∀ E (z : Held fp), IsSquare z.a → Ev E z.w (sqrtLow z.a) fp g (6 * 2 ^ 20 + 2 ^ 13) :=
  ⟨_, fun E z h => by
    rw [root_shanks h]
    exact ((shanks_made.spec E z).once (f := fun s : Fp => if s.val ≤ lit 8238285127680 then s else -s)
      fun _ => ev_fp inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem noRoot_made : Made 45 fun g => ∀ E v (x : Fp), ¬ IsSquare x → Ev E v (sqrtLow x) fp g 45 :=
  ⟨.num (epsilon fun _ : Fp => False).val, fun E v x h => by
    rw [sqrtLow, show (fun s : Fp => 2 * s.val < P ∧ s * s = x) = fun _ => False from funext fun s => eq_false fun e => h ⟨s, e.2.symm⟩]
    exact ⟨_, _, rfl, ⟨rfl, size_fp _⟩, size_fp _⟩, size_fp _⟩
theorem root_made : Made 4000 fun g => ∀ E (z : Held fp), Ev E z.w (sqrtLow z.a) fp g (2 ^ 23) :=
  ⟨_, fun E z => ((square_made.spec E z).branch (fun _ => test_zero) (rootOfSquare_made.spec E z) (noRoot_made.spec E _ _)).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {x : Fp} [h : Ev E v x (sized a) c m] : Ev E v (sqrtLow x) fp (.comp root_made.code c) (m + 2 ^ 23 + 1) := call1 (root_made.spec E) h
theorem centreP_made : Made 200 fun g => ∀ E (z : Held fp), Ev E z.w z.a.valMinAbs (sized 48) g 400 :=
  ⟨_, fun _ z => Ev.mono inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {x : Fp} [h : Ev E v x (sized a) c m] : Ev E v x.valMinAbs (sized 48) (.comp centreP_made.code c) (m + 400 + 1) :=
  call1 (f := ZMod.valMinAbs) (centreP_made.spec E) h

theorem psi_lit : psi = lit 11602859195429 := by unfold psi; rw [← Run.powF_eq 64 _ _ (by norm_num)]; decide +kernel
instance : Ev E v psi fp (.num (lit 11602859195429 : Fp).val) 45 := by rw [psi_lit]; exact (ev_fp inferInstance).le (by decide +kernel)
def horner (x : ℕ → Fp) (o : ℕ) (u : Fp) : Fp := ∑ i ∈ range 256, u ^ i * x (o + i)
theorem hornerStep : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both fp fp) (_root_.Cost.both fp fp))),
    Ev E z.w (z.a.1.1 + z.a.1.2 * z.a.2.1, z.a.1.2 * z.a.2.2) (_root_.Cost.both fp fp) g 20000 :=
  ⟨_, fun _ _ => ev_into.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem horner_made : Made 600 fun g => ∀ E n (z : Held (_root_.Cost.both (lower n fp) (_root_.Cost.both (sized 32) fp))), z.a.2.1 + 256 ≤ n →
    Ev E z.w (horner z.a.1 z.a.2.1 z.a.2.2) fp g (5 * 2 ^ 20) :=
  ⟨_, fun E n z e => ((ev_loop (f := fun i => (∑ k ∈ range i, z.a.2.2 ^ k * z.a.1 (z.a.2.1 + k), z.a.2.2 ^ i)) (_root_.Cost.both fp fp)
      (ev_upto (N := 256) (by decide)) (by simp only [range_zero, sum_empty, pow_zero]; exact ev_pair Ev.blank oneP) fun i l s p => by
        have h1 : Ev E (pair (pair z.w i.w) s) (z.a.1 (z.a.2.1 + i.a)) fp _ _ := ev_at (n := n) Ev.want Ev.wantCode (by omega)
        have h2 : Ev E (pair (pair z.w i.w) s) z.a.2.2 fp _ _ := Ev.want
        exact (call2 (f := fun (a b : Fp × Fp) => (a.1 + a.2 * b.1, a.2 * b.2)) (hornerStep.spec E) (ev_snd p) (ev_pair h1 h2)).as
          fun _ q => by rw [sum_range_succ, pow_succ]; exact q).comp (m' := 1) (c' := .fst) fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ev_horner {x : ℕ → Fp} {o : ℕ} {u : Fp} (h : Ev E v (x, o, u) (_root_.Cost.both (lower n fp) (_root_.Cost.both (sized 32) fp)) c m) (e : o + 256 ≤ n) :
    Ev E v (horner x o u) fp (.comp horner_made.code c) (m + 5 * 2 ^ 20 + 1) := h.comp fun w p => horner_made.spec E n ⟨_, w, p⟩ e
theorem slot_eq (x : ℕ → Fp) (b k : ℕ) : slot x b k = horner x (256 * b) (psi ^ (2 * (k % lit 256) + 1)) := by
  rw [slot, ntt, horner, sum_range]; exact sum_congr rfl fun i _ => by rw [pow_mul]; rfl
theorem slotAt_made : Made 1200 fun g => ∀ E n (z : Held (_root_.Cost.both (lower n fp) (_root_.Cost.both (sized 20) (sized 20)))), 256 * z.a.2.1 + 256 ≤ n →
    Ev E z.w (slot z.a.1 z.a.2.1 z.a.2.2) fp g (6 * 2 ^ 20) :=
  ⟨_, fun E n z e => by
    rw [slot_eq]; exact (ev_horner (ev_pair Ev.want ev_into) e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
