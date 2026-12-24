import MoulinHelped.Counted.Proof.Programs.AlgQuad
open Cost MoulinMajority MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

abbrev broad : _root_.Cost.Rep (Kp × Kq) := _root_.Cost.both four eight
theorem widen_made : Made 300 fun g => ∀ E (z : Held cellsT), Ev E z.w (wide z.a) broad g (2 ^ 14) :=
  ⟨_, fun _ z => Ev.le (by unfold wide; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem wideSkip_made : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both counts cellsT)), Ev E z.w (wide (skip z.a.1 z.a.2)) broad g (2 ^ 14) :=
  ⟨_, fun _ z => Ev.le (by unfold wide; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem narrow_made : Made 400 fun g => ∀ E (z : Held broad), Ev E z.w (narrow z.a) (short 16) g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_short (ev_upto (by decide)) (by decide) (fun i _ => ev_twin (x := nth (coords z.a.1) i.a) (y := nth (coordsq z.a.2) i.a)
    inferInstance) fun i e => Prod.ext (Ends.out (x := nth _) i (by omega)) (Ends.out (x := nth _) i e)).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
section
variable {x : Vals} {y y' : Kp × Kq} {p : ℕ × ℕ}
instance {r} [h : Ev E v x r c m] [_root_.Cost.Sub r cellsT] : Ev E v (wide x) broad (.comp widen_made.code c) (m + 2 ^ 14 + 1) :=
  call1 (widen_made.spec E) h
instance (priority := 1100) {r t} [h : Ev E v p t c m] [_root_.Cost.Sub t counts] [h' : Ev E v x r c' m'] [_root_.Cost.Sub r cellsT] :
    Ev E v (wide (skip p x)) broad (.comp wideSkip_made.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) :=
  call2 (f := fun p x => wide (skip p x)) (wideSkip_made.spec E) h h'
instance [h : Ev E v y broad c m] : Ev E v (narrow y) (short 16) (.comp narrow_made.code c) (m + 2 ^ 14 + 1) := call1 (narrow_made.spec E) h
theorem addB : Made 700 fun g => ∀ E (z : Held (_root_.Cost.both broad broad)), Ev E z.w (z.a.1 + z.a.2) broad g (2 ^ 16) :=
  ⟨_, fun _ z => Ev.le (e := (z.a.1.1 + z.a.2.1, z.a.1.2 + z.a.2.2)) inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem eqB : Made 500 fun g => ∀ E (z : Held (_root_.Cost.both broad broad)), Ev E z.w (z.a.1 = z.a.2) (sized 2) g (2 ^ 14) :=
  ⟨_, fun _ z => ((inferInstance : Ev _ z.w (z.a.1.1 = z.a.2.1 ∧ z.a.1.2 = z.a.2.2) _ _ _).test Prod.ext_iff.symm).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v y broad c m] [h' : Ev E v y' broad c' m'] :
    Ev E v (y + y') broad (.comp addB.code (.pair c c')) (m + m' + 1 + 2 ^ 16 + 1) := call2 (f := (· + ·)) (addB.spec E) h h'
instance [h : Ev E v y broad c m] [h' : Ev E v y' broad c' m'] :
    Ev E v (y = y') (sized 2) (.comp eqB.code (.pair c c')) (m + m' + 1 + 2 ^ 14 + 1) := call2 (f := (· = ·)) (eqB.spec E) h h'
theorem step4 : Made 2700 fun g => ∀ E (z : Held (_root_.Cost.both counts (_root_.Cost.both broad cellsT))) (i : Index) (u : Held (_root_.Cost.both four four)),
    Ev E (pair (pair z.w i.w) u.w) (u.a.1 + (z.a.2.2 i.a).1 • u.a.2, u.a.2 * z.a.2.1.1) (_root_.Cost.both four four) g 700000 :=
  ⟨_, fun _ _ _ _ => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem powers4 : Made 2800 fun g => ∀ E N (z : Held (_root_.Cost.both counts (_root_.Cost.both broad cellsT))), z.a.1.1 ≤ N → N ≤ longer →
    Ev E z.w (∑ k ∈ range z.a.1.1, (z.a.2.2 k).1 • z.a.2.1.1 ^ (k + 1)) four g (N * 2 ^ 20 + 100) :=
  ⟨_, fun E N z e l => ((ev_loop (f := fun i => (∑ k ∈ range i, (z.a.2.2 k).1 • z.a.2.1.1 ^ (k + 1), z.a.2.1.1 ^ (i + 1)))
      (_root_.Cost.both four four) (Ev.upto Ev.wantCode e) (by simp only [range_zero, sum_empty, zero_add, pow_one]; exact Ev.want) fun i _ u p =>
        (step4.spec E z (i.place l) ⟨_, u, p⟩).as fun _ q => by rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q).comp (m' := 1) (c' := .fst)
      fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le (by
    have : N.size ≤ 23 := Nat.size_le.2 (l.trans_lt (by decide))
    have := Nat.mul_le_mul_left N (show 700000 + 2 * N.size + 17 ≤ 2 ^ 20 by omega)
    omega), Sized.out.trans (by decide +kernel)⟩
theorem step8 : Made 2700 fun g => ∀ E (z : Held (_root_.Cost.both counts (_root_.Cost.both broad cellsT))) (i : Index) (u : Held (_root_.Cost.both eight eight)),
    Ev E (pair (pair z.w i.w) u.w) (u.a.1 + (z.a.2.2 i.a).2 • u.a.2, u.a.2 * z.a.2.1.2) (_root_.Cost.both eight eight) g 900000 :=
  ⟨_, fun _ _ _ _ => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem powers8 : Made 2800 fun g => ∀ E N (z : Held (_root_.Cost.both counts (_root_.Cost.both broad cellsT))), z.a.1.2 ≤ N → N ≤ longer →
    Ev E z.w (∑ k ∈ range z.a.1.2, (z.a.2.2 k).2 • z.a.2.1.2 ^ (k + 1)) eight g (N * 2 ^ 20 + 100) :=
  ⟨_, fun E N z e l => ((ev_loop (f := fun i => (∑ k ∈ range i, (z.a.2.2 k).2 • z.a.2.1.2 ^ (k + 1), z.a.2.1.2 ^ (i + 1)))
      (_root_.Cost.both eight eight) (Ev.upto Ev.wantCode e) (by simp only [range_zero, sum_empty, zero_add, pow_one]; exact Ev.want) fun i _ u p =>
        (step8.spec E z (i.place l) ⟨_, u, p⟩).as fun _ q => by rw [sum_range_succ, pow_succ _ (i.a + 1)]; exact q).comp (m' := 1) (c' := .fst)
      fun _ p => ⟨_, _, rfl, p.1, le_rfl⟩).le (by
    have : N.size ≤ 23 := Nat.size_le.2 (l.trans_lt (by decide))
    have := Nat.mul_le_mul_left N (show 900000 + 2 * N.size + 17 ≤ 2 ^ 20 by omega)
    omega), Sized.out.trans (by decide +kernel)⟩
theorem fitSum_made : Made 7500 fun g => ∀ E a b (z : Held (_root_.Cost.both counts (_root_.Cost.both broad cellsT))), z.a.1.1 ≤ a → z.a.1.2 ≤ b →
    max a b ≤ longer → Ev E z.w (fitSum z.a.1 z.a.2.1 z.a.2.2) (short 16) g ((a + b) * 2 ^ 20 + 2 ^ 17) :=
  ⟨_, fun E a b z e e' l => by
    have := powers4.spec E a z e (by omega); have := powers8.spec E b z e' (by omega)
    exact Ev.le (by unfold fitSum; infer_instance) (by omega), Sized.out.trans (by decide +kernel)⟩
instance {r} [h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m] [e : Le (max a b) longer] [h' : Ev E v y broad c' m'] [h'' : Ev E v x r c'' m'']
    [q : _root_.Cost.Sub r cellsT] : Ev E v (fitSum p y x) (short 16) (.comp fitSum_made.code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + ((a + b) * 2 ^ 20 + 2 ^ 17) + 1) :=
  have ⟨h1, h2, h3⟩ := counts_of h e.out
  (ev_pair h1 (ev_pair h' (h''.as (q.out _)))).comp fun u p => fitSum_made.spec E a b ⟨_, u, p⟩ h2 h3 e.out
end
end MoulinHelped.Counted.Programs
