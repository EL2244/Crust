import MoulinMajority.Counted.Proof.Programs.AlgShort
import MoulinMajority.Counted.Proof.Programs.ByteLean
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
open MoulinMajority.Byte (span_cons)
open MoulinMajority.Counted.Programs.Wire (walkOwed)

theorem ev_two {α β : Type} {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (_root_.Cost.both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
theorem unpack_ends : ∀ (f : Form) (d : Bytes) (i : ℕ),
    ((Form.span f).1 ≤ i → (unpack f d i).1 = 0) ∧ ((Form.span f).2 ≤ i → (unpack f d i).2 = 0)
  | [], _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | y :: f, d, i => by
    rw [span_cons, unpack, cat, Prod.fst_add, Prod.snd_add]
    exact ⟨fun e => (if_neg (by omega)).trans ((unpack_ends f _ _).1 (by omega)), fun e => (if_neg (by omega)).trans ((unpack_ends f _ _).2 (by omega))⟩
def setIn (h : Bool) (y : Twin) (t : ℕ) : Twin := if h = true then (y.1, (t : Fq)) else ((t : Moulin.Fp), y.2)
def fillIn (x : Vals) (h : Bool) (p : ℕ) (g : ℕ → ℕ) (i : ℕ) : Vals := fun j => if p ≤ j ∧ j < p + i then setIn h (x j) (g (j - p)) else x j
theorem fillIn_succ (x : Vals) (h : Bool) (p : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    fillIn x h p g (i + 1) = Function.update (fillIn x h p g i) (p + i) (setIn h (fillIn x h p g i (p + i)) (g i)) := by
  funext j; by_cases e : j = p + i
  · subst e; simp [fillIn]
  · rw [Function.update_of_ne e]; exact if_congr (by omega) rfl rfl
theorem cat_fill {p : ℕ × ℕ} {x : Vals} (y : Bool × ℕ) (d : Bytes) (h : ∀ i, (p.1 ≤ i → (x i).1 = 0) ∧ (p.2 ≤ i → (x i).2 = 0)) :
    cat p x (unpack [y] d) =
      fillIn x y.1 (if y.1 = true then p.2 else p.1) (digit (integer (d.take (Form.size [y]))) (width y.1)) y.2 := by
  funext i; rw [cat_one]; obtain ⟨h1, h2⟩ := h i; obtain ⟨q, n⟩ := y
  cases q <;> simp only [grown, fillIn, setIn, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, true_and, false_and] <;>
    split_ifs <;> first | rfl | (ext <;> simp_all <;> omega)
theorem chunksBy_made : Made 300 fun g => ∀ E A (z : Held (_root_.Cost.both (sized (720896 * A + 2)) (_root_.Cost.both (upto 44) (upto A)))), A ≤ 256 →
    Ev E z.w (digit z.a.1 (z.a.2.1 * 128)) (lower (128 * z.a.2.2) (sized (44 * 128 + 1))) g (A * (2 ^ 29 + 2 ^ 24 + 2 ^ 20) + 200) := by
  apply Exists.intro; refine ⟨fun E A z l => ?_, ?_⟩
  · have h1 := wd_most l; have h3 := Nat.size_le_size l; have h4 := Nat.size_le_size (show 128 * A ≤ 2 ^ 15 by omega)
    have h2 := wd_most (show 44 * 128 * 128 * A ≤ 2 ^ 28 by omega); have h5 := wd_most (show 128 * A ≤ 2 ^ 15 by omega)
    have e : wd 256 = 10 ∧ wd (2 ^ 28) = 30 ∧ wd (44 * 128 * 128) = 21 ∧ Nat.size 256 = 9 ∧ wd 128 = 9 ∧ wd 44 = 7 ∧ wd (44 * 128) = 14 ∧
      Nat.size (2 ^ 15) = 16 ∧ wd (2 ^ 15) = 17 := by decide +kernel
    have T := (ev_lower (E := E) (v := z.w) (n := z.a.2.2) (N := A) (f := digit z.a.1 (z.a.2.1 * 128 * 128)) (r := sized _) inferInstance
      fun i _ => by unfold digit; infer_instance).le (show _ ≤ A * (2 * 184549378 + 1000) + 20 from
        (add_assoc ..).trans_le (Nat.add_le_add (Nat.mul_le_mul_left _ (by simp only [e] at *; omega)) (by decide)))
    rw [← inChunk_eq]
    refine (T.keep fun u p => (ev_lower (n := 128 * z.a.2.2) (N := 128 * A) (inferInstance : Up E _ (128 * z.a.2.2) _ _ _).ev
      fun i l => ev_inChunk ((ev_snd p).inRound) (inferInstance : Up E _ (z.a.2.1 * 128) _ _ _).ev (ev_snd (upto_sized i.ok)) l).le
        (show _ ≤ 128 * A * (2 * 720897 + 700) + 150 from
          (add_assoc ..).trans_le (Nat.add_le_add (Nat.mul_le_mul_left _ (by simp only [e] at *; omega)) (by simp only [e] at *; omega)))).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem setIn_made : Made 200 fun g => ∀ E (z : Held (_root_.Cost.both (sized 2) (_root_.Cost.both twin (sized 45)))), Ev E z.w (setIn z.a.1 z.a.2.1 z.a.2.2) twin g 2200 :=
  ⟨_, fun E z => by unfold setIn; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem growBy_made : Made 1200 fun g => ∀ E a (z : Held (_root_.Cost.both (_root_.Cost.both places (table twin)) (_root_.Cost.both vector (sized a)))),
    (∀ i, (z.a.1.1.1 ≤ i → (z.a.1.2 i).1 = 0) ∧ (z.a.1.1.2 ≤ i → (z.a.1.2 i).2 = 0)) →
    Ev E z.w (cat z.a.1.1 z.a.1.2 (unpack [z.a.2.1] z.a.2.2)) (table twin) g
      (lots z.a.2.1.2 * (2 ^ 29 + 2 ^ 28 - 2 ^ 22) + 16 * a + 2000) := by
  apply Exists.intro; refine ⟨fun E a z far => ?_, ?_⟩
  · have l := lots_le z.ok.2.1.2.2; have s := lots_spec z.a.2.1.2
    have A : Ev E z.w (z.a.2.2.take (Form.size [z.a.2.1])) (sized (720896 * lots z.a.2.1.2 + 2)) _ _ :=
      (inferInstance : Ev E z.w (z.a.2.2.take (Form.size [z.a.2.1])) (sized _) _ _).as fun _ p =>
        sized_pack.2 ⟨p.1, by have := List.length_take_le (Form.size [z.a.2.1]) z.a.2.2; have := size_lots z.a.2.1; omega⟩
    have B := (ev_two (inferInstance : Ev E z.w (integer (z.a.2.2.take (Form.size [z.a.2.1]))) _ _ _) (ev_two
      (inferInstance : Ev E z.w (width z.a.2.1.1) (upto 44) _ _) (ev_lots (inferInstance : Ev E z.w z.a.2.1.2 _ _ _)))).comp
      (e' := digit (integer (z.a.2.2.take (Form.size [z.a.2.1]))) (width z.a.2.1.1 * 128)) (r' := lower (128 * lots z.a.2.1.2) (sized (44 * 128 + 1)))
      (c' := chunksBy_made.code) (m' := lots z.a.2.1.2 * (2 ^ 29 + 2 ^ 24 + 2 ^ 20) + 200) fun t p => chunksBy_made.spec E _ ⟨_, t, p⟩ l
    rw [cat_fill _ _ far, ← inChunk_eq]
    have N : ∀ u, Ev E (pair z.w u) z.a.2.1.2 (upto z.a.2.1.2) _ _ := fun u =>
      (inferInstance : Ev E (pair z.w u) z.a.2.1.2 (upto long) _ _).as fun _ p => ⟨p.1, le_rfl⟩
    have h1 : z.a.2.1.2.size ≤ 23 := Nat.size_le.2 (z.ok.2.1.2.2.trans_lt (by decide))
    have C := B.keep fun u p => (ev_loop (f := fillIn z.a.1.2 z.a.2.1.1 (if z.a.2.1.1 = true then z.a.1.1.2 else z.a.1.1.1)
      (inChunk (digit (integer (z.a.2.2.take (Form.size [z.a.2.1]))) (width z.a.2.1.1 * 128)) (width z.a.2.1.1))) (table twin) (N u)
      ((inferInstance : Ev E (pair z.w u) z.a.1.2 (table twin) _ _).as fun _ q => by
        rwa [show fillIn _ _ _ _ 0 = z.a.1.2 from funext fun j => if_neg (by omega)]) (m := 14400) fun i e t q => by
        have I : Ev E (pair (pair (pair z.w u) i.w) t) i.a (sized 24) (.comp .snd .fst) 3 :=
          ⟨_, _, rfl, ⟨i.ok.1, i.ok.1 ▸ Nat.succ_le_succ (Nat.size_le.2 (show i.a < 2 ^ 23 by have := z.ok.2.1.2.2; unfold long at this; omega))⟩, le_rfl⟩
        have K := ev_inChunk ((ev_snd (E := E) (v := z.w) p).inRound.inRound (s := t)) (inferInstance : Up E _ (width z.a.2.1.1) _ _ _).ev
          I (by omega)
        have Q := ev_snd (E := E) (v := pair (pair z.w u) i.w) q
        have P : Ev E (pair (pair (pair z.w u) i.w) t) ((if z.a.2.1.1 = true then z.a.1.1.2 else z.a.1.1.1) + i.a) (sized _) _ _ := Ev.wantCode
        rw [fillIn_succ]
        have R := call1 (f := fun y : _ × _ × _ => setIn y.1 y.2.1 y.2.2) (setIn_made.spec E)
          (ev_two (inferInstance : Ev E _ z.a.2.1.1 _ _ _) (ev_two (Q.op .get P fun _ _ g g' => ⟨g'.1 ▸ g _, Nat.mul_le_mul_left 2 g'.2⟩) K))
        exact Ev.le inferInstance (by decide +kernel)).le
      (show _ ≤ z.a.2.1.2 * 14463 + 30 from (add_assoc ..).trans_le ((add_assoc ..).trans_le
        (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by decide))))
    have := wd_half a; have := wd_most (show 720896 * lots z.a.2.1.2 + 2 ≤ 2 ^ 28 by omega)
    refine C.le ?_
    simp only [show wd (2 ^ 28) = 30 ∧ wd (2 ^ 25) = 27 ∧ wd 23 = 6 ∧ wd 44 = 7 by decide +kernel] at *; omega
  · exact Sized.out.trans (by decide +kernel)
attribute [local irreducible] cat
theorem unpackBy_made : Made 1800 fun g => ∀ E a (f : Form) (d : Bytes) u w, form f u → sized a d w →
    Ev E (pair u w) (unpack f d) vals g (heft f * (2 ^ 29 + 2 ^ 28) + 128 * a + 2 ^ 14) := by
  apply Exists.intro; refine ⟨fun E a f x u w h h' => ?_, ?_⟩
  · have S : ∀ (s : Held (_root_.Cost.both (_root_.Cost.both places (table twin)) (sized a : _root_.Cost.Rep Bytes))) (y : Held vector),
        (∀ i, (s.a.1.1.1 ≤ i → (s.a.1.2 i).1 = 0) ∧ (s.a.1.1.2 ≤ i → (s.a.1.2 i).2 = 0)) → Ev E (pair (pair (pair u w) s.w) y.w)
        (((if y.a.1 = true then s.a.1.1.1 else s.a.1.1.1 + y.a.2, if y.a.1 = true then s.a.1.1.2 + y.a.2 else s.a.1.1.2),
          cat s.a.1.1 s.a.1.2 (unpack [y.a] s.a.2)), s.a.2.drop (Form.size [y.a]))
          (_root_.Cost.both (_root_.Cost.both (_root_.Cost.both (sized _) (sized _)) (table twin)) (sized a)) _ _ := fun s y far =>
      have : Ev E (pair (pair (pair u w) s.w) y.w) (cat s.a.1.1 s.a.1.2 (unpack [y.a] s.a.2)) (table twin) _ _ :=
        (Ev.want : Ev E (pair (pair (pair u w) s.w) y.w) (s.a.1, y.a, s.a.2) (_root_.Cost.both (_root_.Cost.both places (table twin)) (_root_.Cost.both vector (sized a))) _ _).comp
          (c' := growBy_made.code) (m' := lots y.a.2 * (2 ^ 29 + 2 ^ 28 - 2 ^ 22) + 16 * a + 2000) fun t p => growBy_made.spec E a ⟨_, t, p⟩ far
      inferInstance
    have := wd_half a; have sp := span_sum f; have ct := heft_count f; have ok := h.2.2
    have W := walkOwed (E := E) (n := 22 * a + 2700) (e := (Form.span f, unpack f x)) (s₁ := fun y s => _root_.Cost.both places (table twin) y s.fst)
      (fun d => _root_.Cost.both (_root_.Cost.both places (table twin)) (sized a) ((Form.span d, unpack d x), x.drop (Form.size d)))
      (fun d => heft d * (2 ^ 29 + 2 ^ 28 - 2 ^ 22)) (by decide) (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E (pair u w) f _ .fst 1)
      (x := ()) (s₀ := fun _ s => s = pair (num 0) w) (c' := .pair (.num 0) .snd) (m' := 3) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun _ e => e ▸ ⟨⟨⟨⟨rfl, Nat.zero_le _⟩, rfl, Nat.zero_le _⟩, fun i => (get_zero _).symm ▸ ⟨⟨rfl, by decide⟩, rfl, by decide⟩⟩, h'⟩)
      (fun d y t e u s p q => ⟨_, (S ⟨_, s, q⟩ ⟨y, u, p⟩ (unpack_ends d x)).as fun _ g => by
        have ok := ok_front h.2 e
        have := span_sum (d ++ [y]); have := ok.2
        refine ⟨⟨⟨⟨g.1.1.1.1.trans ?_, by dsimp only; omega⟩, g.1.1.2.1.trans ?_, by dsimp only; omega⟩, ?_⟩, ?_⟩
        · rw [span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
        · rw [span_append]; cases e : y.1 <;> simp [Form.span, span, e, code]
        · rw [unpack_append]; exact g.1.2
        · rw [size_append, ← List.drop_drop]; exact g.2, by
        simp only [heft_append, heft_one, show wd long = 24 ∧ wd (2 ^ 25) = 27 by decide +kernel]; omega⟩) fun _ p => p.1
    apply Ev.le
    · apply W.comp (m' := (f.map (·.2)).sum * 200 + 100); intro s p
      have A : Ev E s (Form.span f).1 (sized 24) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized p.1.1), le_rfl⟩
      have B : Ev E s (Form.span f).2 (sized 24) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, sized_le (by decide +kernel) (upto_sized p.1.2), le_rfl⟩
      have N := (inferInstance : Ev E s ((Form.span f).1 + (Form.span f).2) (sized _) _ _).upto sp.le
      refine (ev_vals N ok (c := ap .get (.comp .snd (.comp .fst .fst)) .snd) (m := 60) (fun i _ => ⟨_, 5 + 1 + 1 + 2 * i.w.size + 1, rfl,
        i.ok.1 ▸ p.2 i.a, ?_⟩) fun i e => unpack_far f x i (sp ▸ e)).le (by omega)
      have := Nat.size_le.2 (show i.a < 2 ^ 23 by have := i.ok.2; unfold long at ok; omega)
      rw [i.ok.1, Val.size]; omega
    · have := Nat.mul_le_mul_right (22 * a + 2700 + 280) h.1.1; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
