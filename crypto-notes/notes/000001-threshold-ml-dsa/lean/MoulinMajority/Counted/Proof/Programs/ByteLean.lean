import MoulinMajority.Counted.Proof.Programs.WireLongWalk
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
variable {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n A : ℕ}
open MoulinMajority.Byte (span_cons pack_length)
open MoulinMajority.Counted.Programs.Wire (walkOwed)

def lots (n : ℕ) : ℕ := hi (n + 16383) 14
def heft (f : Form) : ℕ := (f.map fun x => lots x.2).sum
theorem lots_spec (n : ℕ) : n ≤ 16384 * lots n ∧ 16384 * lots n ≤ n + 16383 := by unfold lots hi; omega
theorem lots_le (h : n ≤ long) : lots n ≤ 256 := by have := lots_spec n; unfold long at h; omega
theorem heft_append (f g : Form) : heft (f ++ g) = heft f + heft g := by simp [heft]
theorem heft_one (y : Bool × ℕ) : heft [y] = lots y.2 := by simp [heft]
theorem heft_count : ∀ f : Form, 16384 * heft f ≤ (f.map (·.2)).sum + 16383 * f.length ∧ (f.map (·.2)).sum ≤ 16384 * heft f
  | [] => by simp [heft]
  | y :: f => by
    have := heft_count f; have := lots_spec y.2
    simp only [heft, List.map_cons, List.sum_cons, List.length_cons] at *; omega
theorem heft_le {f : Form} (h : Form.Ok f) : heft f ≤ 260 := by
  have := heft_count f; have := h.1; have := h.2; unfold long at *; omega
theorem size_lots (y : Bool × ℕ) : Form.size [y] ≤ 90112 * lots y.2 := by
  have := lots_spec y.2; rw [size_one, hi]; unfold width; split_ifs <;> omega
theorem size_heft : ∀ f : Form, Form.size f ≤ 90112 * heft f
  | [] => by simp [Form.size]
  | y :: f => by
    have := size_heft f; have := size_lots y
    rw [MoulinMajority.Byte.size_cons y f, show y :: f = [y] ++ f from rfl, heft_append, heft_one]; omega
theorem heft_size : ∀ f : Form, 47104 * heft f ≤ Form.size f + 47104 * f.length
  | [] => by simp [heft]
  | y :: f => by
    have := heft_size f; have := lots_spec y.2
    have : 23 * y.2 ≤ 8 * Form.size [y] := by rw [size_one, hi]; unfold width; split_ifs <;> omega
    rw [MoulinMajority.Byte.size_cons y f, show y :: f = [y] ++ f from rfl, heft_append, heft_one, List.length_append, List.length_singleton]; omega
theorem ev_lots (h : Ev E v n (upto long) c m) : Ev E v (lots n) (upto (lots n)) (ap .shr (ap .add c (.num 16383)) (.num 14)) (m + 100) := by
  have A : Ev E v n (sized 24) c m := h.as fun _ u => sized_le (by decide +kernel) (upto_sized u)
  have B := ev_num (E := E) (v := v) 16383 15
  exact (((inferInstance : Ev E v (n + 16383) (sized _) _ _).shr (ev_num 14 5)).upto le_rfl).le (by omega)
theorem wd_most (h : a ≤ b) : wd a ≤ wd b := by rw [wd_eq, wd_eq]; exact Nat.succ_le_succ (Nat.size_le_size h)

attribute [local irreducible] dig
def chunk (w : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ := dig (w * 128) 128 fun b => dig w 128 fun c => f (128 * (128 * a + b) + c)
theorem chunks_eq {w n : ℕ} {f : ℕ → ℕ} (h : n ≤ 16384 * A) (h0 : ∀ i, n ≤ i → f i = 0) : dig (w * 128 * 128) A (chunk w f) = dig w n f := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show n ≤ 128 * (128 * A) by omega)
  have : dig w k (fun i => f (n + i)) = 0 := by unfold dig; exact sum_eq_zero fun i _ => by simp [h0, up, lo]
  unfold chunk
  rw [← dig_mul (w * 128) 128 fun i => dig w 128 fun j => f (128 * i + j), ← dig_mul, e, dig_add, this]; simp [up]
abbrev source : _root_.Cost.Rep (Vals × (ℕ × ℕ) × Bool × ℕ) := _root_.Cost.both (table twin) (_root_.Cost.both places vector)
theorem chunk_made : Made 500 fun g => ∀ E (z : Held (_root_.Cost.both source (upto 256))),
    Ev E z.w (chunk (width z.a.1.2.2.1) (valAt z.a.1.1 z.a.1.2.1 z.a.1.2.2) z.a.2) (sized (44 * 128 * 128 + 1)) g (2 ^ 29 + 2 ^ 26) :=
  ⟨_, fun E z => Ev.le (by unfold chunk valAt; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
attribute [local irreducible] chunk valAt
theorem packLot_made : Made 1000 fun g => ∀ E (z : Held source), Ev E z.w (pack [z.a.2.2] (skip z.a.2.1 z.a.1))
    (sized (720896 * lots z.a.2.2.2 + 2)) g (lots z.a.2.2.2 * (2 ^ 30 + 2 ^ 26 + 2 ^ 25) + 1000) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · have l := lots_le z.ok.2.2.2.2
    have W : Up E z.w (width z.a.2.2.1 * 128 * 128) _ _ _ := inferInstance
    have D := ev_dig (f := chunk (width z.a.2.2.1) (valAt z.a.1 z.a.2.1 z.a.2.2)) (ev_lots (inferInstance : Ev E z.w z.a.2.2.2 _ _ _)) W.ev
      fun i => chunk_made.spec E ⟨(z.a, i.a), pair z.w i.w, z.ok, i.ok.1, i.ok.2.trans l⟩
    have h1 := wd_most l; have h2 := wd_most (show 44 * 128 * 128 * lots z.a.2.2.2 ≤ 2 ^ 28 by omega); have h3 := Nat.size_le_size l
    replace D := D.le (show _ ≤ lots z.a.2.2.2 * (2 ^ 30 + 2 ^ 26 + 2 ^ 24 + 2 ^ 23) + 200 from
      (add_assoc ..).trans_le (Nat.add_le_add (Nat.mul_le_mul_left _ (by
        simp only [show wd 256 = 10 ∧ wd (2 ^ 28) = 30 ∧ wd (44 * 128 * 128) = 21 ∧ Nat.size 256 = 9 ∧ wd 128 = 9 ∧ wd 44 = 7 ∧ wd (44 * 128) = 14 ∧
          wd 23 = 6 by decide +kernel] at *
        omega)) (by decide)))
    rw [chunks_eq (lots_spec _).1 fun i e => by unfold valAt; exact if_neg (not_lt.2 e)] at D
    have S : Up E z.w (Form.size [z.a.2.2]) (90112 * lots z.a.2.2.2) _ _ :=
      ⟨(inferInstance : Ev E z.w (Form.size [z.a.2.2]) (upto _) _ _).as fun _ u => ⟨u.1, size_lots _⟩⟩
    rw [pack_one _ _ _ z.ok.2.2.2.2, dig3_eq z.ok.2.2.2.2 fun i e => by unfold valAt; exact if_neg (not_lt.2 e)]
    refine Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by omega)) ?_
    omega
  · exact Sized.out.trans (by decide +kernel)
theorem packBy_made : Made 1200 fun g => ∀ E (f : Form) (x : Vals) u w, form f u → table twin x w →
    Ev E (pair u w) (pack f x) (sized (720896 * heft f + 2)) g (heft f * (2 ^ 30 + 2 ^ 27) + 2 ^ 14) := by
  apply Exists.intro; refine ⟨fun E f x u w h h' => ?_, ?_⟩
  · have : Has (table twin) x w := ⟨h'⟩
    have S : ∀ a (s : Held (_root_.Cost.both places (sized a : _root_.Cost.Rep Bytes))) (y : Held vector), Ev E (pair (pair (pair u w) s.w) y.w)
        ((if y.a.1 = true then s.a.1.1 else s.a.1.1 + y.a.2, if y.a.1 = true then s.a.1.2 + y.a.2 else s.a.1.2),
          s.a.2 ++ pack [y.a] (skip s.a.1 x)) (_root_.Cost.both (_root_.Cost.both (sized _) (sized _)) (sized _)) _ _ := fun a s y =>
      have := (Ev.want : Ev E (pair (pair (pair u w) s.w) y.w) (x, s.a.1, y.a) source _ _).comp
        (e' := pack [y.a] (skip s.a.1 x)) (r' := sized (720896 * lots y.a.2 + 2)) (c' := packLot_made.code)
        (m' := lots y.a.2 * (2 ^ 30 + 2 ^ 26 + 2 ^ 25) + 1000) fun t p => packLot_made.spec E ⟨_, t, p⟩
      inferInstance
    refine (Ev.comp (e := ()) (c' := .snd) (m' := 1) (r := fun _ s => sized (720896 * heft f + 2) (pack f x) s.snd)
      (walkOwed (n := 6 * 720896 * heft f + 1500) (fun d => _root_.Cost.both places (sized (720896 * heft d + 2)) (Form.span d, pack d x))
        (fun d => heft d * (2 ^ 30 + 2 ^ 26 + 2 ^ 25 + 2 ^ 21)) (by decide) (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E (pair u w) f _ .fst 1)
        (x := ()) (s₀ := fun _ s => s = pair (num 0) (num 1)) (c' := .pair (.num 0) (.num 1)) (m' := 4) ⟨_, _, rfl, rfl, le_rfl⟩
        (fun _ e => e ▸ ⟨⟨⟨rfl, Nat.zero_le _⟩, rfl, Nat.zero_le _⟩, rfl, by decide⟩)
        (fun d y t e u s p q => ⟨_, (S _ ⟨_, s, q⟩ ⟨y, u, p⟩).as fun _ g => ?_, ?_⟩) fun _ p => p.2) fun _ p => ⟨_, _, rfl, p, le_rfl⟩).le ?_
    · have ok := ok_front h.2 e
      have := span_sum (d ++ [y]); have := ok.2; have := size_heft (d ++ [y])
      refine ⟨⟨⟨g.1.1.1.trans ?_, by dsimp only; omega⟩, g.1.2.1.trans ?_, by dsimp only; omega⟩, sized_pack.2 ⟨g.2.1.trans ?_, by rw [pack_length]; omega⟩⟩
      · rw [span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
      · rw [span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
      · rw [pack_append]; rfl
    · have h1 : heft d ≤ heft f := by rw [e, heft_append]; omega
      have h2 := wd_most (show 720896 * heft d + 2 ≤ 2 ^ 28 by have := heft_le h.2; omega)
      simp only [heft_append, heft_one, show wd (2 ^ 28) = 30 ∧ wd long = 24 by decide +kernel] at *
      omega
    · have := Nat.mul_le_mul_right (6 * 720896 * heft f + 1500 + 280) h.1.1; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
