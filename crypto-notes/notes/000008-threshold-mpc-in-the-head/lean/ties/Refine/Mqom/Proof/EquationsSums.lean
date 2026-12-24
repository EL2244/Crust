import Mathlib.Tactic.IntervalCases
import Refine.Mqom.Proof.FieldWords
/-! Sums, matrices and nibbles. -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}
variable {l d r : List U16} {n a k m : Nat} {new old g : Nat → L P}

theorem Words.take (h : Words l n g) (ha : a ≤ n) : Words (l.take a) a g := by simpa using h.slice (a := 0) (k := a) (by omega)
theorem Words.drop (h : Words l n g) (ha : a ≤ n) : Words (l.drop a) (n - a) fun i => g (a + i) := by
  have := h.slice (a := a) (k := n - a) (by omega)
  rwa [List.take_of_length_le (by simp [h.length])] at this
theorem Words.join {old' : Nat → L P} (hd : Words d a new) (hr : Words r m (upto k (fun i => new (a + i)) old'))
    (ho : ∀ i, k ≤ i → old' i = old (a + i)) : Words (d ++ r) (a + m) (upto (a + k) new old) :=
  (hd.congr fun i hi => (upto_lt (by omega)).symm).append (hr.congr fun i _ => by grind [upto])

theorem total_add (a k : Nat) (f : Nat → L P) : total (a + k) f = total a f + total k fun i => f (a + i) := by
  induction k with
  | zero => exact (L.add_zero _).symm
  | succ k ih => rw [← Nat.add_assoc, total_succ, total_succ, ih, L.add_assoc]
theorem total_split (h : a ≤ n) (f : Nat → L P) : total n f = total a f + total (n - a) fun i => f (a + i) := by
  rw [← total_add, Nat.add_sub_cancel' h]
theorem total_zeros {f : Nat → L P} (h : ∀ i < k, f i = 0) : total k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total_succ, ih fun i hi => h i (by omega), h k (by omega), L.add_zero]
theorem total_mul (k : Nat) (f : Nat → L P) (x : L P) : total k f * x = total k fun i => f i * x := by
  simp only [L.mul_comm _ x]; exact (sum_map_mul ..).symm
theorem total_swap (a k : Nat) (f : Nat → Nat → L P) :
    (total a fun i => total k (f i)) = total k fun j => total a (f · j) := by
  induction a with
  | zero => exact (total_zeros fun _ _ => rfl).symm
  | succ a ih => simp only [total_succ, ih]; exact (sum_map_add ..).symm

/-- A loop that adds `f i` to a list at turn `i`. -/
theorem sum_loop {σ : Type} (val : σ → List U16) (f : Nat → Nat → L P)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : Words (val s) n old)
    (hn : ∀ e < n, old e + total (b.val - a.val) (fun i => f (a.val + i) e) = new e)
    (hs : ∀ (i : Usize) it it' r y, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → Words (val r) n y →
      body (it, r) ⦃ x => ∃ r', x = .cont (it', r') ∧ Words (val r') n fun e => y e + f i.val e ⦄)
    (hd : ∀ it it' r, nextOf it = ok (none, it') → body (it, r) = ok (.done r)) :
    loop body (⟨a, b⟩, s) ⦃ r => Words (val r) n new ⦄ := by
  refine index_loop body (fun i r => a.val ≤ i ∧ Words (val r) n fun e => old e + total (i - a.val) fun j => f (a.val + j) e)
    _ a b s hab ⟨le_rfl, h0.congr fun e _ => by rw [Nat.sub_self, total_zero, L.add_zero]⟩ ?_
    fun it it' r e hr => hd it it' r e ▸ (spec_ok _).2 ⟨_, rfl, hr.2.congr hn⟩
  rintro i it it' r hi e ⟨ha, hr⟩
  refine spec_mono (hs i it it' r _ ha hi e hr) ?_
  rintro _ ⟨r', rfl, h⟩
  refine ⟨_, rfl, by omega, h.congr fun e _ => ?_⟩
  rw [Nat.sub_add_comm ha, total_succ, L.add_assoc, Nat.add_sub_cancel' ha]

/-- An entry of a matrix. -/
def entry (A : Vector (Vector (L P) n) n) (r c : Nat) : L P := if h : r < n ∧ c < n then A[r][c] else 0

def mulVecT {n : Nat} (A : Vector (Vector (L P) n) n) (v : Vector (L P) n) : Vector (L P) n :=
  .ofFn fun c => Selection.Mqom.dot (A.map (·[c])) v

theorem mulVec_at (A : Vector (Vector (L P) n) n) (v : Vector (L P) n) {r : Nat} (h : r < n) :
    (mulVec A v).getD r 0 = total n fun c => entry A r c * v.getD c 0 := by
  simp only [mulVec, Vector.getD, Vector.toArray_map, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rw [Array.getElem?_eq_getElem (by simpa)]
  exact (dot_total ..).trans (total_congr fun c hc => by simp [entry, h, hc, Vector.getD])
theorem mulVecT_at (A : Vector (Vector (L P) n) n) (v : Vector (L P) n) {c : Nat} (h : c < n) :
    (mulVecT A v).getD c 0 = total n fun r => entry A r c * v.getD r 0 := by
  simp only [mulVecT, Vector.getD, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h, dite_eq_left]
  exact (dot_total ..).trans (total_congr fun r hr => by simp [entry, h, hr, Vector.getD])

theorem dot_mulVecT {n : Nat} (A : Vector (Vector (L P) n) n) (u v : Vector (L P) n) :
    Selection.Mqom.dot (mulVecT A u) v = Selection.Mqom.dot (mulVec A v) u := by
  rw [dot_total, dot_total, total_congr fun c hc => by rw [mulVecT_at A u hc, total_mul], total_swap]
  exact total_congr fun r hr => by rw [mulVec_at A v hr, total_mul]; exact total_congr fun c _ => by grind

/-- The element with nibble `x` at position `j`. -/
def nibble (P : Params) (x j : Nat) : L P := ⟨BitVec.ofNat _ (x * 16 ^ j)⟩

theorem nibble_zero (j : Nat) : nibble P 0 j = 0 := by simp [nibble, L.ext_iff]
theorem nibble_add (h : Set P p) : ∀ x < 16, ∀ j < P.b / 4,
    nibble P (x &&& (x - 1)) j + nibble P (x - (x &&& (x - 1))) j = nibble P x j := by cases h <;> decide +kernel
theorem nibble_word (h : Set P p) : ∀ x < 16, ∀ j < P.b / 4, BitVec.ofNat 16 x <<< (4 * j) = (word (nibble P x j)).bv := by
  cases h <;> decide +kernel
theorem nibbles (h : Set P p) (x : L P) : (total (P.b / 4) fun j => nibble P ((word x).val >>> (4 * j) % 16) j) = x := by
  have e (y j : Nat) : y % 16 * 16 ^ j = (y % 2 ^ 4) <<< (4 * j) := by rw [Nat.shiftLeft_eq, Nat.pow_mul]; rfl
  refine L.ext (bv_ext fun i hi => ?_)
  obtain ⟨hb, hn⟩ | ⟨hb, hn⟩ : (P.b = 8 ∧ P.b / 4 = 2) ∨ (P.b = 16 ∧ P.b / 4 = 4) := by cases h <;> decide
  all_goals
    simp only [hn, total_succ, total_zero, nibble, e, show (word x).val = (x.val.setWidth 16).toNat from rfl,
      L.val_add, L.val_zero, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, BitVec.testBit_toNat, BitVec.getLsbD_setWidth, hi]
    rw [hb] at hi
    interval_cases i <;> simp

theorem lane {count e : Nat} (he : e < count) (q : Nat) : (q * count + e) / count = q ∧ (q * count + e) % count = e := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he, Nat.mul_add_mod, Nat.mod_eq_of_lt he]; simp

theorem getD_blocks (l : List K) (j : Nat) :
    (l.flatMap (toBits ·.val)).getD j false = (l.getD (j / 128) 0).val.getLsbD (j % 128) := by
  induction l generalizing j with
  | nil => simp
  | cons u l ih =>
    by_cases c : j < 128
    · rw [List.flatMap_cons, List.getD_append _ _ _ _ (by simpa), toBits_getD, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by simpa using c), toBits_length, ih,
        show j / 128 = (j - 128) / 128 + 1 by omega, show (j - 128) % 128 = j % 128 by omega]; rfl

theorem elem_blocks (h : Set P p) (l : List K) (t : Nat) :
    (⟨ofBits P.b ((l.flatMap (toBits ·.val)).drop (P.b * t))⟩ : L P) = elem (l.getD (t / P.eta) 0).val (t % P.eta) := by
  refine L.ext (bv_ext fun i hi => ?_)
  have e : (P.b * t + i) / 128 = t / P.eta ∧ (P.b * t + i) % 128 = P.b * (t % P.eta) + i := by
    cases h <;> simp only [Mqom.Params.b, Mqom.Params.eta] at * <;> omega
  rw [elem, getLsbD_ofBits, BitVec.getLsbD_extractLsb', ← e.1, ← e.2, ← getD_blocks]
  simp [List.getD]

end Refine.Mqom
