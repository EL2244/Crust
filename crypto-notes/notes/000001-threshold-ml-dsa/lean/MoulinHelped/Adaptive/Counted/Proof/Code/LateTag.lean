-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateTag`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgTag
import MoulinHelped.Adaptive.Counted.Proof.Code.LateSpread
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatNarrow
open Cost MoulinMajority MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

theorem slim_made : Made (2 ^ 9) fun c => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both (upto 5912) (upto 5912)) cellsT)),
    Ev E z.w (cut z.a.1 z.a.2) (fits (2 ^ 20) vals) c (2 ^ 23) :=
  ⟨_, fun E z => ((ev_canon (x := cut z.a.1 z.a.2) (ev_upto (N := 5912) (by decide)) (by decide) fun _ _ => ev_cell).as fun _ e => e ▸
    ⟨(short_canon (by decide) fun _ l => cut_zero (z.ok.1.1.2.trans l) (z.ok.1.2.2.trans l)).le (by decide),
      (size_laid' (N := 5912) (k := 14) (s := 70) (by decide +kernel) le_rfl fun _ _ => size_twin _).trans (by decide)⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_slim (a b : ℕ) {x : Vals} [h : Want E v x cellsT c m] (e : a ≤ 5912 ∧ b ≤ 5912 := by decide) :
    Ev E v (cut (a, b) x) (fits (2 ^ 20) vals) (.comp slim_made.code (.pair (.pair (.num a) (.num b)) c)) (m + 2 ^ 23 + 51) :=
  ((ev_pair (ev_pair (ev_upto (e.1.trans (by decide))) (ev_upto (e.2.trans (by decide)))) h.out).comp fun u p =>
    slim_made.spec E ⟨((a, b), x), u, ⟨⟨p.1.1.1, e.1⟩, p.1.2.1, e.2⟩, p.2⟩).le (by omega)
theorem step_tag (hand : Bool) {of : ℕ} {x : OutputShares → Vals} {r s : Vals} (e : x = recordOn hand r) (h : Ev E v of cnt c m)
    (h' : Ev E v r (fits (2 ^ 20) vals) c' m') (h'' : Ev E v (cut (16, 32) s) (fits (2 ^ 20) vals) c'' m'') :
    Ev E v (Step.tag 2 of x s) (fits (2 ^ 24) step) (.pair (.num 6) (.pair (.num 2) (.pair c (.pair (.num hand.toNat) (.pair c' (.pair c'' (.num 0)))))))
      (m + m' + m'' + 20) :=
  (((evTag 6).two ((evTag 2).two (h.two ((ev_bool hand).two (h'.two (h''.two evEnd)))))).as (by
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, g₁, _, _, rfl, g₂, _, _, rfl, g₃, _, _, rfl, g₄, rfl⟩
    have := g₁.2; have := g₂.2; have := g₃.2; have := g₄.2
    exact ⟨⟨by simp only [Val.size, tags]; omega, hand, r, _, _, _, by rw [g₂.1]; rfl, by decide, g₁, e, g₃.1, g₄.1⟩,
      by simp only [Val.size, tags]; omega⟩)).le (by simp only [tags]; omega)
theorem retag (n : ℕ) {of : ℕ} {x : OutputShares → Vals} {s : Vals} [h : Want E v (Step.tag 2 of x s) (fits (2 ^ 24) step) c m]
    (e : 2 ≤ n ∧ n ≤ 5 := by decide) :
    Ev E v (Step.tag n of x s) step (.comp (.pair (.num 6) (.pair (.num n) (.comp .snd .snd))) c) (m + 14) :=
  (h.out.comp (m' := 13) fun _ ⟨⟨_, hand, r, a, b, d, g, _, p⟩, q⟩ => by
    have : n.size ≤ 3 := Nat.size_le.2 (by omega)
    subst g
    exact ⟨_, _, rfl, ⟨by simp only [tuple, List.foldr, Val.size, Val.snd, tags] at q ⊢; omega, hand, r, a, b, d, rfl, e, p⟩,
      by simp only [tags]; omega⟩).le (by omega)

def moreOf (hand : Bool) (r : Kp × Kq) (y : Vals) : Vals := if hand then fitSum (5960, 2704) r y else 0
theorem more_made : Made (2 ^ 13) fun c => ∀ E (x : Bool) (r : Kp × Kq) (y : Vals) w,
    _root_.Cost.both (sized 2) (_root_.Cost.both broad (_root_.Cost.both cellsT any)) (x, r, y, ()) w →
    Ev E w (moreOf x r y) (short 16) c (2 ^ 33 + 2 ^ 29) := by
  apply Exists.intro
  refine ⟨fun E x r y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold moreOf
      exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem third_made : Made (2 ^ 14) fun c => ∀ E (r : Kp × Kq) (x T y : Vals) w,
    _root_.Cost.both broad (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both (short 16) any))) (r, x, T, y, ()) w →
    Ev E w (cat (8, 16) (narrow (tagKey x - element T 0)) (cat (8, 16) (narrow (combineBy r (shareBlock x) - element T 1)) y)) vals c (2 ^ 30 + 2 ^ 25) := by
  apply Exists.intro
  refine ⟨fun E r x T y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    apply Ev.le
    · apply evHave (ev_weighedBy (r := r) (y := shareBlock x) Ev.want fun _ => Ev.want); intro _
      exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem fourth_made : Made (2 ^ 15) fun c => ∀ E (r : Kp × Kq) (x T s l : Vals) w,
    _root_.Cost.both broad (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both cellsT any)))) (r, x, T, s, l, ()) w →
    Ev E w (narrow (element l 0 * (element l 1 + element T 1) + element l 1 * element T 0 + (element T 2 + element s 0) -
      combineBy r (tagAt x) - element T 4)) vals c (2 ^ 30 + 2 ^ 25) := by
  apply Exists.intro
  refine ⟨fun E r x T s l w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · apply evHave (ev_weighedBy (r := r) (y := tagAt x) Ev.want fun _ => Ev.want); intro _
      exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem fifth_made : Made (2 ^ 14) fun c => ∀ E (T s y : Vals) w,
    _root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both cellsT any)) (T, s, y, ()) w →
    Ev E w (narrow (wide y * element T 3 + (element T 5 + element s 1))) vals c (2 ^ 21) := by
  apply Exists.intro
  refine ⟨fun E T s y w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem second_made : Made (2 ^ 11) fun c => ∀ E (T : Vals) (n : ℕ) w,
    _root_.Cost.both cellsT (_root_.Cost.both (sized 20) any) (T, n, ()) w →
    Ev E w (narrow (element T n)) vals c (34000) := by
  apply Exists.intro
  refine ⟨fun E T n w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem passed_made : Made (2 ^ 11) fun c => ∀ E (z : Vals) w,
    _root_.Cost.both cellsT any (z, ()) w →
    Ev E w (wide z = 0) (sized 2) c (33000) := by
  apply Exists.intro
  refine ⟨fun E z w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · have : Ev E w (0 : Kp × Kq) broad _ _ := Ev.blank
      exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)

def tested (t : Task G) (i : Party G) (y : OutputShares → Vals) (st : Step) : PostCommit G Vals := do
  pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y st)) 0)
theorem tested_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (x : OutputShares → Vals) (st : Step), t.Ok → ∀ w, _root_.Cost.both seen (_root_.Cost.both vals (_root_.Cost.both step any)) (see t i, x o, st, ()) w →
    PlaysLate β E t o w (tested t i x st) vals c (201 * 2 ^ 38 + 2 ^ 22 + 256 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o x st ht w h => ?_, ?_⟩
  · have := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1
    apply Plays.le
    · apply playThen (Plays.listing Ev.wantCode (fun _ => h1.out E) Ev.want testers_seats (h2.out E)); intro l
      apply playThen (Plays.fitted (ev_fit (testers_fit ht).1 (testers_fit ht).2)); intro z
      exact Plays.done ev_low
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem tagTest_eq (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Kp × Kq → OutputShares → Vals) : tagTest t i of n x s more = (do
    let r ← tested t i (fun o => narrow (element (o .tagTest) n)) (.tag 2 of x s)
    let l ← tested t i (fun o => cat (8, 16) (narrow (tagKey (x o) - element (o .tagTest) 0))
      (cat (8, 16) (narrow (combineBy (wide r) (shareBlock (x o)) - element (o .tagTest) 1)) (more (wide r) o))) (.tag 3 of x s)
    let y ← tested t i (fun o => narrow (element l 0 * (element l 1 + element (o .tagTest) 1) + element l 1 * element (o .tagTest) 0 +
      (element (o .tagTest) 2 + element s 0) - combineBy (wide r) (tagAt (x o)) - element (o .tagTest) 4)) (.tag 4 of x s)
    let z ← tested t i (fun o => narrow (wide y * element (o .tagTest) 3 + (element (o .tagTest) 5 + element s 1))) (.tag 5 of x s)
    require (wide z = 0)) := rfl
theorem tagTest_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Kp × Kq → OutputShares → Vals) (hand : Bool) (y : Vals), t.Ok → (∀ r, more r o = moreOf hand r y) → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both cellsT (_root_.Cost.both (sized 20) (_root_.Cost.both cellsT (_root_.Cost.both cellsT (_root_.Cost.both (fits (2 ^ 24) step) (_root_.Cost.both (sized 2) (_root_.Cost.both cellsT any)))))))
      (see t i, o .tagTest, n, x o, s, .tag 2 of x s, hand, y, ()) w →
    PlaysLate β E t o w (tagTest t i of n x s more) any c (804 * 2 ^ 38 + 3 * 2 ^ 32 + 1024 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o of n x s more hand y ht hm w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1
    have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; have h7 := var 7 h.2.2.2.2.2.2.2.1
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    rw [tagTest_eq]
    apply Plays.le
    · apply playThen
      · apply playHave (calls (second_made.spec E (o .tagTest) n)); intro _
        apply playHave (retag 2 (of := of) (x := x) (s := s)); intro _
        exact playOn ((tested_made k).spec E β π t i o _ _ ht)
      intro r
      apply playOnce (x := wide r.a) (call1 (f := wide) (wide_made.spec E) (ev_snd r.ok)); intro _ _
      apply playThen
      · apply playHave (calls (more_made.spec E hand (wide r.a) y)); intro g
        rw [← hm] at g
        apply playHave (calls (third_made.spec E (wide r.a) (x o) (o .tagTest) (more (wide r.a) o))); intro _
        apply playHave (retag 3 (of := of) (x := x) (s := s)); intro _
        exact playOn ((tested_made k).spec E β π t i o _ _ ht)
      intro l
      apply playThen
      · apply playHave (calls (fourth_made.spec E (wide r.a) (x o) (o .tagTest) s l.a)); intro _
        apply playHave (retag 4 (of := of) (x := x) (s := s)); intro _
        exact playOn ((tested_made k).spec E β π t i o _ _ ht)
      intro z
      apply playThen
      · apply playHave (calls (fifth_made.spec E (o .tagTest) s z.a)); intro _
        apply playHave (retag 5 (of := of) (x := x) (s := s)); intro _
        exact playOn ((tested_made k).spec E β π t i o _ _ ht)
      intro u
      exact (Plays.require (calls (passed_made.spec E u.a))).mono (fun _ _ _ => trivial) le_rfl
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
