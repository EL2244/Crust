import MoulinMajority.Counted.Proof.Programs.ByteWord
import MoulinMajority.Proof.BytePack
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y B D N W : ℕ}
attribute [local irreducible] dig
open MoulinMajority.Byte (size_cons span_cons pack_length)

abbrev vector : _root_.Cost.Rep (Bool × ℕ) := _root_.Cost.both (sized 2) (upto long)
instance {h : Bool} [g : Ev E v (if h = true then lit 23 else lit 44) (sized a) c m] : Ev E v (width h) (upto 44) c m :=
  Ev.upto (g.as fun _ => id) (by cases h <;> decide)
theorem size_one (x : Bool × ℕ) : Form.size [x] = hi (x.2 * width x.1 + 7) 3 := by simp [Form.size, hi]
theorem sizeOne_made : Made 60 fun g => ∀ E (z : Held vector), Ev E z.w (Form.size [z.a]) (upto (2 ^ 25)) g 400 := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have : Form.size [z.a] ≤ 2 ^ 25 := (Form.Ok.size_lt (f := [z.a]) ⟨by simp, by simpa using z.ok.2.2⟩).trans (by decide)
    exact (Ev.upto (by rw [size_one]; infer_instance) this).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance {x : Bool × ℕ} [h : Ev E v x vector c m] : Ev E v (Form.size [x]) (upto (2 ^ 25)) (.comp sizeOne_made.code c) (m + 400 + 1) :=
  h.once (f := fun x => Form.size [x]) (sizeOne_made.spec E)
theorem size_append (f g : Form) : Form.size (f ++ g) = Form.size f + Form.size g := by simp [Form.size]
theorem span_append (f g : Form) : Form.span (f ++ g) = Form.span f + Form.span g := by simp [Form.span]
theorem span_sum : ∀ f : Form, (Form.span f).1 + (Form.span f).2 = (f.map (·.2)).sum
  | [] => rfl
  | x :: f => by have := span_sum f; rw [span_cons]; unfold span; split_ifs <;> simp <;> omega
theorem ok_front {f d t : Form} {y} (h : Form.Ok f) (e : f = d ++ y :: t) : Form.Ok (d ++ [y]) := by
  subst e; obtain ⟨h1, h2⟩ := h; simp [Form.Ok] at *; omega
theorem size_made : Made 150 fun g => ∀ E (f : Form) w, form f w → Ev E w f.size (upto (2 ^ 25)) g (2 ^ 12) := by
  apply Exists.intro; refine ⟨fun E f w h => ?_, ?_⟩
  · have S : ∀ (s : Held (upto (2 ^ 25))) (y : Held vector), Ev E (pair (pair w s.w) y.w) (s.a + Form.size [y.a]) (sized _) _ _ :=
      fun _ _ => inferInstance
    exact ((ev_id h.1).walk (fun d => upto (2 ^ 25) (Form.size d)) (ev_num 0 1) (fun _ p => ⟨p.1, Nat.zero_le _⟩)
      (fun d y t e u s p q => (S ⟨_, s, q⟩ ⟨y, u, p⟩).as fun _ g =>
        ⟨by rw [size_append]; exact g.1, (ok_front h.2 e).size_lt.trans (by decide)⟩) fun _ => id).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem skip_skip (p q : ℕ × ℕ) (x : Vals) : skip q (skip p x) = skip (p + q) x := by funext i; simp [skip, add_assoc]
theorem pack_append : ∀ (f g : Form) (x : Vals), pack (f ++ g) x = pack f x ++ pack g (skip (Form.span f) x)
  | [], g, x => by rw [show skip (Form.span []) x = x by funext i; simp [skip, Form.span]]; rfl
  | y :: f, g, x => by simp only [List.cons_append, pack, pack_append f g, skip_skip, span_cons, List.append_assoc]
def valAt (x : Vals) (p : ℕ × ℕ) (y : Bool × ℕ) (i : ℕ) : ℕ :=
  if i < y.2 then if y.1 = true then (x (p.2 + i)).2.val else (x (p.1 + i)).1.val else 0
def dig3 (w : ℕ) (f : ℕ → ℕ) : ℕ := dig (w * 128 * 128) 256 fun a => dig (w * 128) 128 fun b => dig w 128 fun c => f (128 * (128 * a + b) + c)
theorem dig3_eq {w n : ℕ} {f : ℕ → ℕ} (h : n ≤ long) (h0 : ∀ i, n ≤ i → f i = 0) : dig3 w f = dig w n f := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show n ≤ 128 * (128 * 256) from h)
  have : dig w k (fun i => f (n + i)) = 0 := by unfold dig; exact sum_eq_zero fun i _ => by simp [h0, up, lo]
  rw [dig3, ← dig_mul (w * 128) 128 fun i => dig w 128 fun j => f (128 * i + j), ← dig_mul, e, dig_add, this]; simp [up]
theorem pack_one (x : Vals) (p : ℕ × ℕ) (y : Bool × ℕ) (h : y.2 ≤ long) :
    pack [y] (skip p x) = le (Form.size [y]) (dig3 (width y.1) (valAt x p y)) := by
  rw [dig3_eq (f := valAt x p y) h fun i e => if_neg (not_lt.2 e), pack, pack, List.append_nil]
  unfold dig; congr 1
  refine sum_congr rfl fun i e => ?_
  rw [valAt, if_pos (mem_range.1 e), up]
  exact congrArg (· * _) (lo_of_lt (Byte.val_lt y (skip p x) i)).symm
abbrev places : _root_.Cost.Rep (ℕ × ℕ) := _root_.Cost.both (upto long) (upto long)
theorem digits_made : Made 600 fun g => ∀ E (z : Held (_root_.Cost.both (table twin) (_root_.Cost.both places vector))),
    Ev E z.w (dig3 (width z.a.2.2.1) (valAt z.a.1 z.a.2.1 z.a.2.2)) (sized (44 * 128 * 128 * 256 + 1)) g (2 ^ 38 + 2 ^ 37) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · exact Ev.le (by unfold dig3 valAt; infer_instance) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
attribute [local irreducible] dig3 valAt
theorem pack_made : Made 1200 fun g => ∀ E (f : Form) (x : Vals) u w, form f u → table twin x w →
    Ev E (pair u w) (pack f x) (sized (2 ^ 28)) g (2 ^ 41) := by
  apply Exists.intro; refine ⟨fun E f x u w h h' => ?_, ?_⟩
  · have : Has (table twin) x w := ⟨h'⟩
    have S : ∀ (s : Held (_root_.Cost.both places (sized (2 ^ 28) : _root_.Cost.Rep Bytes))) (y : Held vector), Ev E (pair (pair (pair u w) s.w) y.w)
        ((if y.a.1 = true then s.a.1.1 else s.a.1.1 + y.a.2, if y.a.1 = true then s.a.1.2 + y.a.2 else s.a.1.2),
          s.a.2 ++ le (Form.size [y.a]) (dig3 (width y.a.1) (valAt x s.a.1 y.a))) (_root_.Cost.both (_root_.Cost.both (sized _) (sized _)) (sized _)) _ _ := fun s y =>
      have := (Ev.want : Ev E (pair (pair (pair u w) s.w) y.w) (x, s.a.1, y.a) (_root_.Cost.both (table twin) (_root_.Cost.both places vector)) _ _).once
        (f := fun z => dig3 (width z.2.2.1) (valAt z.1 z.2.1 z.2.2)) (digits_made.spec E)
      inferInstance
    refine (Ev.comp (e := ()) (c' := .snd) (m' := 1) (r := fun _ s => sized (2 ^ 28) (pack f x) s.snd)
      ((⟨_, _, rfl, h.1, le_rfl⟩ : Ev E (pair u w) f _ .fst 1).walk (fun d => _root_.Cost.both places (sized (2 ^ 28)) (Form.span d, pack d x))
        (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 1)) (c' := .pair (.num 0) (.num 1)) ⟨_, _, rfl, rfl, le_rfl⟩
        (fun _ e => e ▸ ⟨⟨⟨rfl, Nat.zero_le _⟩, rfl, Nat.zero_le _⟩, rfl, by decide⟩)
        (fun d y t e u s p q => (S ⟨_, s, q⟩ ⟨y, u, p⟩).as fun _ g => ?_) fun _ p => p.2) fun _ p => ⟨_, _, rfl, p, le_rfl⟩).le (by decide +kernel)
    have ok := ok_front h.2 e
    have := span_sum (d ++ [y]); have := ok.2; have := ok.size_lt
    refine ⟨⟨⟨g.1.1.1.trans ?_, by dsimp only; omega⟩, g.1.2.1.trans ?_, by dsimp only; omega⟩, sized_pack.2 ⟨g.2.1.trans ?_, by rw [pack_length]; omega⟩⟩
    · rw [span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
    · rw [span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
    · rw [pack_append, pack_one _ _ _ p.2.2]; rfl
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
