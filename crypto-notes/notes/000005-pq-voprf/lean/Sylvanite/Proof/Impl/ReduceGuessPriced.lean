import Sylvanite.Proof.Impl.ReduceGuessSim
import Sylvanite.Proof.Leak.Bound.Oracle
import Sylvanite.Proof.Leak.Bounds.P192T.Guess
import Sylvanite.Proof.Leak.Bounds.V192.Guess
import Sylvanite.Proof.Leak.Bounds.V192T.Guess
import Sylvanite.Proof.Leak.Bounds.B192.Guess
/-! The steps of `guess::step` are within `Priced`, with the same numbers in all suites. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl.Guess
open Final Cost Leak Leak.Bound

def steps : ℕ → ℕ
  | 0 => 8 | 1 => 2 ^ 51 | 2 => 2 ^ 28 | 3 | 4 => 2 ^ 22 | 7 => 2 ^ 30 | _ => 2 ^ 39
def hashes : ℕ → ℕ | 0 | 2 | 3 | 4 => 0 | 1 => 2 ^ 41 | 7 => 2 ^ 7 | _ => 2 ^ 20
def hashed : ℕ → ℕ | 0 | 2 | 3 | 4 => 0 | 1 => 2 ^ 47 | 7 => 2 ^ 23 | _ => 2 ^ 26
def perByte : ℕ → ℕ | 0 | 1 => 0 | _ => 2 ^ 11

def readyCost (l : ℕ) : ℕ → Bound.Cost
  | 2 => ⟨2 ^ 27 + 2 ^ 11 * l, 2 ^ 25 + 2 * l, 0, 0⟩
  | 3 | 4 => ⟨2 ^ 21 + 2 ^ 11 * l, 2 ^ 25 + l, 0, 0⟩
  | 7 => ⟨2 ^ 29 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 7, 2 ^ 23 + 2 ^ 11 * l⟩
  | _ => ⟨2 ^ 38 + 2 ^ 11 * l, 2 ^ 25 + l, 2 ^ 20, 2 ^ 26 + 2 ^ 11 * l⟩

def Five (l : ℕ) (x : RMsg) : Prop := x.val.length ≤ 5 ∧ All (fun v => v.val.length ≤ l) x.val

/-- What the analysis gives for a suite. -/
structure Pieces (id : U8) : Prop where
  ready : ∀ O col st (op : U8) msg l, Wf 0 st → op.val ≤ 10 → Five l msg →
    @B Wt.steps _ (@guess.ready (Hasher.oracle O) id col st op msg)
      (@Of.sylvanite_reduce.guess.ready.tr (Hasher.oracle O) oracleTr id col st op msg) (fun _ => True)
      (readyCost l op.val)
  reply : ∀ O col st op msg p x, Wf 0 st → Five (2 ^ 30) msg →
    @guess.ready (Hasher.oracle O) id col st op msg = .ok (p, .Return x) → Five (2 ^ 24) x
  seeded : ∀ O st w, Wf 0 st → @B Wt.steps _ (@guess.seeded (Hasher.oracle O) id st w)
    (@Of.sylvanite_reduce.guess.seeded.tr (Hasher.oracle O) oracleTr id st w)
    (fun o => ∀ x, o.2 = .Return x → Five (2 ^ 24) x) ⟨2 ^ 50, 2 ^ 25, 2 ^ 41, 2 ^ 47⟩
  mint : ∀ O w x, @guess.mint (Hasher.oracle O) id w = .ok (some x) → Fit x.1

theorem Five.size {x} (h : Five (2 ^ 24) x) : size (ofMsg x) ≤ 2 ^ 27 := by
  have := List.sum_le_card_nsmul ((ofMsg x).map (·.length + 1)) (2 ^ 24 + 1) (by
    simp only [ofMsg, List.map_map, List.mem_map]
    rintro _ ⟨v, hv, rfl⟩; have := h.2 v hv; simp only [Function.comp, bytesV, List.length_map] at this ⊢; omega)
  rw [List.length_map, smul_eq_mul, show (ofMsg x).length = x.val.length from List.length_map _] at this
  exact this.trans ((Nat.mul_le_mul_right _ h.1).trans (by norm_num))

theorem Brief.five {m} (h : Brief (ofMsg m)) : Five (min (size (ofMsg m)) (2 ^ 30)) m := by
  refine ⟨by simpa [ofMsg] using h.1, fun v hv => ?_⟩
  have e : bytesV v.val ∈ ofMsg m := List.mem_map_of_mem hv
  have a := h.2 _ e
  have b : (bytesV v.val).length + 1 ≤ size (ofMsg m) :=
    List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun b : Bytes => b.length + 1) e)
  simp only [bytesV, List.length_map] at a b; omega

theorem Pieces.priced {id} (h : Pieces id) (col) : Priced id col steps hashes hashed perByte where
  lens := h.mint
  few k := by unfold hashes; split <;> norm_num [Env.fuel]
  reply O p op m w p' x hp hm e := by
    have f := hm.five
    replace e : @guess.step (Hasher.oracle O) id col p op m w = .ok (p', .Return x) := e
    rcases p with _ | st | st | st <;> unfold guess.step at e <;>
      dsimp only at e
    · cases Result.ok_injective e; simp [size, ofMsg]
    · split at e
      · cases Result.ok_injective e; omega
      · exact le_add_right (h.reply O col st op m p' x hp ⟨f.1, f.2.mono fun _ a => a.trans (min_le_right ..)⟩ e).size
    · exact le_add_right ((h.seeded O st _ hp _ e).1 x rfl).size
    · cases Result.ok_injective e; omega
  cost O p op m w hp _ hm hv := by
    obtain ⟨a, e⟩ : ∃ a, @guess.step (Hasher.oracle O) id col p op m w = .ok a := by
      simp only [code, Run.of, Option.ofResult] at hv
      split at hv
      exacts [⟨_, Result.match.isOk.1 ‹_›⟩, by cases hv]
    have fin : ∀ {t : Trace} {c k n}, Within t c → c.s ≤ steps k + perByte k * n → c.h ≤ hashes k →
        c.b ≤ hashed k + perByte k * n → (c.h = 0 ∨ c.a < 2 ^ 31) → t.length ≤ steps k + perByte k * n ∧
        (asked t).length ≤ hashes k ∧ ((asked t).map List.length).sum ≤ hashed k + perByte k * n ∧
        ∀ x ∈ asked t, x.length < 2 ^ 31 := fun w a b c d =>
      ⟨w.steps.trans a, w.calls.trans b, w.bytes.trans c, fun x hx => d.elim
        (fun d => by have := w.calls; have := List.length_pos_of_mem hx; omega)
        fun d => (w.each x hx).trans_lt d⟩
    letI := Wt.steps
    have l1 := min_le_left (size (ofMsg m)) (2 ^ 30)
    have l2 := min_le_right (size (ofMsg m)) (2 ^ 30)
    rcases p with _ | st | st | st <;> unfold guess.step at e <;> dsimp only at e <;>
      simp only [code, Run.of, Of.sylvanite_reduce.guess.step.tr, kind]
    · simp [Tr.arm, Tr.pre, asked, steps, perByte]
    · split
      · simp [Tr.arm, asked, steps, perByte]
      · rename_i c
        rw [if_neg c] at e
        have c : op.val ≤ 10 := by scalar_tac
        have b := ((B.arm 1 (B.arm 1 (h.ready O col st op m _ hp c hm.five).call)).within e).2
        generalize min (size (ofMsg m)) (2 ^ 30) = l at *
        generalize op.val = k at *
        interval_cases k <;> refine fin b ?_ ?_ ?_ ?_ <;>
          simp [readyCost, Bound.Cost.add, one, steps, hashes, hashed, perByte] <;> omega
    · refine fin ((B.arm 2 (h.seeded O st _ hp).call).within e).2 ?_ ?_ ?_ ?_ <;>
        simp [Bound.Cost.add, one, steps, hashes, hashed, perByte]
    · simp [Tr.arm, asked, steps, perByte]

theorem u8_cases {op : U8} (h : op.val ≤ 10) : op = 0#u8 ∨ op = 1#u8 ∨ op = 2#u8 ∨ op = 3#u8 ∨ op = 4#u8 ∨
    op = 5#u8 ∨ op = 6#u8 ∨ op = 7#u8 ∨ op = 8#u8 ∨ op = 9#u8 ∨ op = 10#u8 := by
  simp only [UScalar.eq_equiv]; scalar_tac

open Bounds.P192T in
theorem pieces_P192T : Pieces suites.P192T.id := by
  rw [show suites.P192T.id = 2#u8 by unfold suites.P192T; rfl]
  refine ⟨fun O col ⟨c, t, n, ks, ls⟩ op msg l w ho f => ?_, fun O col ⟨c, t, n, ks, ls⟩ op msg p x w f e =>
    (@guess_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) op col c t n ks ls msg w.vals w.chal.1 w.chal.2 f.1 f.2 _ e).1.2,
    fun O ⟨c, t, n, ks, ls⟩ ws w => @B.mono Wt.steps _ _ _ _ _ _
      (@guess_seeded Wt.steps (Hasher.oracle O) _ (HB.oracle O) c t n ks ls ws w.vals w.chal.1 w.chal.2) ?_, fun O w x e => ?_⟩
  · rcases u8_cases ho with h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [@guess_ready0 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready1 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready2 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready3 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready4 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready5 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready6 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2]
  · rintro ⟨p, _⟩ h x ⟨⟩
    exact ⟨h.2.1.le.trans (by norm_num), All.mono h.2.2 fun _ a => a.trans (by norm_num)⟩
  · have := @minted Wt.steps (Hasher.oracle O) _ (HB.oracle O) x.1 x.2 (@guess_mint Wt.steps (Hasher.oracle O) _ (HB.oracle O) w _ e).1
    exact ⟨this.1, this.2.1, this.2.2.1⟩

open Bounds.V192 in
theorem pieces_V192 : Pieces suites.V192.id := by
  rw [show suites.V192.id = 3#u8 by unfold suites.V192; rfl]
  refine ⟨fun O col ⟨c, t, n, ks, ls⟩ op msg l w ho f => ?_, fun O col ⟨c, t, n, ks, ls⟩ op msg p x w f e =>
    (@guess_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) op col c t n ks ls msg w.vals w.chal.1 w.chal.2 f.1 f.2 _ e).1.2,
    fun O ⟨c, t, n, ks, ls⟩ ws w => @B.mono Wt.steps _ _ _ _ _ _
      (@guess_seeded Wt.steps (Hasher.oracle O) _ (HB.oracle O) c t n ks ls ws w.vals w.chal.1 w.chal.2) ?_, fun O w x e => ?_⟩
  · rcases u8_cases ho with h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [@guess_ready0 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready1 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready2 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready3 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready4 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready5 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready6 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2]
  · rintro ⟨p, _⟩ h x ⟨⟩
    exact ⟨h.2.1.le.trans (by norm_num), All.mono h.2.2 fun _ a => a.trans (by norm_num)⟩
  · have := @minted Wt.steps (Hasher.oracle O) _ (HB.oracle O) x.1 x.2 (@guess_mint Wt.steps (Hasher.oracle O) _ (HB.oracle O) w _ e).1
    exact ⟨this.1, this.2.1, this.2.2.1⟩

open Bounds.V192T in
theorem pieces_V192T : Pieces suites.V192T.id := by
  rw [show suites.V192T.id = 4#u8 by unfold suites.V192T; rfl]
  refine ⟨fun O col ⟨c, t, n, ks, ls⟩ op msg l w ho f => ?_, fun O col ⟨c, t, n, ks, ls⟩ op msg p x w f e =>
    (@guess_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) op col c t n ks ls msg w.vals w.chal.1 w.chal.2 f.1 f.2 _ e).1.2,
    fun O ⟨c, t, n, ks, ls⟩ ws w => @B.mono Wt.steps _ _ _ _ _ _
      (@guess_seeded Wt.steps (Hasher.oracle O) _ (HB.oracle O) c t n ks ls ws w.vals w.chal.1 w.chal.2) ?_, fun O w x e => ?_⟩
  · rcases u8_cases ho with h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [@guess_ready0 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready1 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready2 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready3 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready4 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready5 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready6 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2]
  · rintro ⟨p, _⟩ h x ⟨⟩
    exact ⟨h.2.1.le.trans (by norm_num), All.mono h.2.2 fun _ a => a.trans (by norm_num)⟩
  · have := @minted Wt.steps (Hasher.oracle O) _ (HB.oracle O) x.1 x.2 (@guess_mint Wt.steps (Hasher.oracle O) _ (HB.oracle O) w _ e).1
    exact ⟨this.1, this.2.1, this.2.2.1⟩

open Bounds.B192 in
theorem pieces_B192 : Pieces suites.B192.id := by
  rw [show suites.B192.id = 5#u8 by unfold suites.B192; rfl]
  refine ⟨fun O col ⟨c, t, n, ks, ls⟩ op msg l w ho f => ?_, fun O col ⟨c, t, n, ks, ls⟩ op msg p x w f e =>
    (@guess_any Wt.steps (Hasher.oracle O) _ (HB.oracle O) op col c t n ks ls msg w.vals w.chal.1 w.chal.2 f.1 f.2 _ e).1.2,
    fun O ⟨c, t, n, ks, ls⟩ ws w => @B.mono Wt.steps _ _ _ _ _ _
      (@guess_seeded Wt.steps (Hasher.oracle O) _ (HB.oracle O) c t n ks ls ws w.vals w.chal.1 w.chal.2) ?_, fun O w x e => ?_⟩
  · rcases u8_cases ho with h | h | h | h | h | h | h | h | h | h | h <;> subst h
    exacts [@guess_ready0 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready1 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready2 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready3 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready4 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready5 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready6 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2,
      @guess_ready10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals w.chal.1 w.chal.2 f.1 f.2]
  · rintro ⟨p, _⟩ h x ⟨⟩
    exact ⟨h.2.1.le.trans (by norm_num), All.mono h.2.2 fun _ a => a.trans (by norm_num)⟩
  · have := @minted Wt.steps (Hasher.oracle O) _ (HB.oracle O) x.1 x.2 (@guess_mint Wt.steps (Hasher.oracle O) _ (HB.oracle O) w _ e).1
    exact ⟨this.1, this.2.1, this.2.2.1⟩

end Sylvanite.Impl.Guess
