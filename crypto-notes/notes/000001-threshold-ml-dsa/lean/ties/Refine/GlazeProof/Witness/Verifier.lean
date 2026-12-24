import Refine.GlazeProof.Statement
import Refine.GlazeProof.Proof.Field
import Refine.GlazeProof.Proof.Runs
import Fips204.Proof.Keccak
/-! # Witnesses for the verifier: the premises are met, and two verdicts are reached -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Rust glaze_proof Finset Classical
open Common (Bytes)

/-! ## The premises -/

theorem premises : Premises := by
  have big := @usize_big
  refine ⟨fun L hL => ?_, ?_⟩
  · simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact ⟨⟨192#u32, 48#usize, 24#usize, 16#usize, 6#usize, 5#usize, 16#usize, 4#usize, 13#u32, 27#usize, 20#usize, 12#u32,
        3#usize⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨228#u32, 64#usize, 32#usize, 16#usize, 7#usize, 6#usize, 16#usize, 4#usize, 13#u32, 32#usize, 22#usize, 12#u32,
        3#usize⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 1035 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 66049 := ⟨_, rfl⟩
    let e : Slice U8 := .from [] (by simp)
    refine ⟨⟨e, e, 0#u64, .repeat _ 0#i8, .from (List.replicate b 0#i16) (by simp; omega), .repeat _ 0#u8, .repeat _ 0#u32,
      .repeat _ 0#u32, .repeat _ field.Fp.ZERO, field.Fp.ZERO, .repeat _ field.Fp.ZERO, 0#u64, field.Fp.ZERO, 0#u64, e,
      .repeat _ 0#u8, .from (List.replicate a field.Fp.ZERO) (by simp; omega)⟩, ⟨fun w hw => ?_, ?_⟩, ?_⟩
    · have : w = field.Fp.ZERO := by
        simp only [List.mem_append, Array.repeat_val, Slice.from_val, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hw
        tauto
      exact this ▸ zero_canon
    · simp only [e, Slice.length, Slice.from_val, List.length_nil, List.length_replicate]
      omega
    · simp only [WellFormed, input, ints, nats, Slice.from_val, Array.repeat_val, List.map_replicate, List.length_replicate,
        List.mem_replicate]
      refine ⟨ha, hb, by simp, by simp, ?_, by simp, by simp⟩
      rintro c ⟨-, rfl⟩
      simp

/-! ## Draws in a row -/

theorem many_of {α : Type} (p : Reads α) (w : ℕ) (f : ℕ → α) (n a : ℕ)
    (h : ∀ i < n, p (a + w * i) = some (f i, a + w * (i + 1))) : many n p a = some ((List.range n).map f, a + w * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    unfold many at this ⊢
    simp [draws, this, h n (by omega), List.range_succ]
theorem then_eq {α β : Type} {p : Reads α} {f : α → Reads β} {k k' : ℕ} {x : α} (h : p k = some (x, k')) :
    (p >>= f) k = f x k' := by
  show (p k).bind _ = _
  rw [h]; rfl
theorem fresh_of {α : Type} (keep : α → Prop) (g : ℕ → α) (n : ℕ) (hk : ∀ i < n, keep (g i))
    (hg : ∀ i < n, ∀ j < n, g i = g j → i = j) : fresh keep ((List.range n).map g) = (List.range n).map g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (fun i hi => hk i (by omega)) fun i hi j hj => hg i (by omega) j (by omega)
    unfold fresh at this ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, this, List.map_singleton, List.foldl_cons, List.foldl_nil, if_pos]
    refine ⟨hk n (by omega), fun c => ?_⟩
    obtain ⟨i, hi, e⟩ := List.mem_map.1 c
    have hi := List.mem_range.1 hi
    have := hg i (by omega) n (by omega) e
    omega
theorem distinct_of {α : Type} (p : Reads α) (keep : α → Prop) (w : ℕ) (g : ℕ → α) (n : ℕ)
    (h : ∀ i < n, p (w * i) = some (g i, w * (i + 1))) (hk : ∀ i < n, keep (g i)) (hg : ∀ i < n, ∀ j < n, g i = g j → i = j) :
    distinct p keep n = some ((List.range n).map g) := by
  have run : ∀ m ≤ n, many m p 0 = some ((List.range m).map g, 0 + w * m) := fun m hm =>
    many_of p w g m 0 fun i hi => by simpa using h i (by omega)
  have fr : ∀ m ≤ n, fresh keep ((List.range m).map g) = (List.range m).map g := fun m hm =>
    fresh_of keep g m (fun i hi => hk i (by omega)) fun i hi j hj => hg i (by omega) j (by omega)
  have ex : ∃ m, ∃ q ∈ many m p 0, (fresh keep q.1).length = n := ⟨n, _, run n le_rfl, by simp [fr n le_rfl]⟩
  have : Nat.find ex = n := (Nat.find_eq_iff ex).2 ⟨⟨_, run n le_rfl, by simp [fr n le_rfl]⟩, fun m hm ⟨q, hq, e⟩ => by
    rw [run m hm.le, Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp [fr m hm.le] at e
    omega⟩
  rw [distinct, dif_pos ex, this, run n le_rfl, Option.map_some, fr n le_rfl]

/-! ## The two proofs -/

/-- The count of nodes, 10, lies at bit 321,904. With d, the first value of Q1, at bit 102,948, is one. All else is zero. -/
def word (d : Bool) (a q : ℕ) : ℕ := 2 ^ (a + 1) ||| 2 ^ (a + 3) ||| if d then 2 ^ q else 0
theorem word_bit (d : Bool) (a q k : ℕ) : (word d a q).testBit k = (decide (a + 1 = k) || decide (a + 3 = k) || (d && decide (q = k))) := by
  cases d <;> simp [word, Nat.testBit_two_pow]
theorem word_lt (d : Bool) (a q : ℕ) (h : q < a) : word d a q < 2 ^ (a + 4) :=
  Nat.lt_pow_two_of_testBit _ fun k hk => by
    rw [word_bit]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp]
    omega
theorem word_read (d : Bool) (a q k w v : ℕ) (h : ∀ j, v.testBit j = (decide (j < w) && (word d a q).testBit (j + k))) :
    word d a q / 2 ^ k % 2 ^ w = v :=
  Nat.eq_of_testBit_eq fun j => by rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, h]

/-- The bytes of a proof. -/
structure Text (d : Bool) (B : Bytes) (a q : ℕ) : Prop where
  (ha : a = 321904) (hq : q = 102948) (length : B.length = 40720) (value : number B = word d a q)
theorem text (d : Bool) : ∃ B a q, Text d B a q := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 321904 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ a : ℕ, a = 102948 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ a : ℕ, a = 40720 := ⟨_, rfl⟩
  refine ⟨le n (word d a q), a, q, ha, hq, by simp [hn], ?_⟩
  rw [number_le, Nat.mod_eq_of_lt]
  rw [show 256 = 2 ^ 8 by norm_num, ← pow_mul]
  exact (word_lt d a q (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

variable {d : Bool} {B : Bytes} {a q : ℕ}
theorem Text.zero (h : Text d B a q) (k w : ℕ) (hk : k + w ≤ 102948 ∨ 102948 < k ∧ k + w ≤ 321904 ∨ 321908 ≤ k ∧ k + w ≤ 325760) :
    bits B w k = some (0, k + w) := by
  have h1 := h.ha
  have h2 := h.hq
  rw [bits, if_pos (by rw [h.length]; omega), h.value, word_read d a q k w 0 fun j => ?_]
  rw [word_bit, Nat.zero_testBit]
  by_cases c : j < w
  · simp [show a + 1 ≠ j + k by omega, show a + 3 ≠ j + k by omega, show q ≠ j + k by omega]
  · simp [c]
theorem Text.first (h : Text d B a q) : bits B 44 102948 = some (if d then 1 else 0, 102948 + 44) := by
  have h1 := h.ha
  have h2 := h.hq
  rw [bits, if_pos (by rw [h.length]; omega), h.value, word_read d a q _ _ _ fun j => ?_]
  rw [word_bit]
  by_cases c : j < 44
  · cases d
    · simp
      omega
    · have := Nat.testBit_two_pow (n := 0) (m := j)
      rw [pow_zero] at this
      simp [this, c, h2]
      omega
  · cases d
    · simp [c]
    · have := Nat.testBit_two_pow (n := 0) (m := j)
      rw [pow_zero] at this
      simp [this, c]
      omega
theorem Text.count (h : Text d B a q) : bits B 16 321904 = some (10, 321904 + 16) := by
  have h1 := h.ha
  have h2 := h.hq
  rw [bits, if_pos (by rw [h.length]; omega), h.value, word_read d a q _ _ _ fun j => ?_]
  rw [word_bit, show 10 = 2 ^ 1 ||| 2 ^ 3 by decide, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases c1 : 1 = j
  · simp [← c1, h1]
  by_cases c3 : 3 = j
  · simp [← c3, h1]
  simp [c1, c3, show q ≠ j + 321904 by omega]
  omega

/-- n zeros. -/
def zeros (α : Type) [Zero α] (n : ℕ) : List α := (List.range n).map fun _ => 0
theorem Text.octets (h : Text d B a q) (n k : ℕ)
    (hk : k + 8 * n ≤ 102948 ∨ 102948 < k ∧ k + 8 * n ≤ 321904 ∨ 321908 ≤ k ∧ k + 8 * n ≤ 325760) :
    many n (octet B) k = some (zeros (Fin 256) n, k + 8 * n) :=
  many_of _ 8 _ n k fun i hi => by
    show (bits B 8 (k + 8 * i)).bind _ = _
    rw [h.zero (k + 8 * i) 8 (by omega)]
    rfl
theorem element_of {k v : ℕ} (h : bits B 44 k = some (v, k + 44)) (hv : v < Moulin.P) : element B k = some ((v : F), k + 44) := by
  rw [element, then_eq h, if_pos hv]
  rfl
theorem Text.elements (h : Text d B a q) (n k : ℕ) (hk : k + 44 * n ≤ 102948 ∨ 102948 < k ∧ k + 44 * n ≤ 321904) :
    many n (element B) k = some (zeros F n, k + 44 * n) :=
  many_of _ 44 _ n k fun i hi => by
    simpa [mul_add, add_assoc] using element_of (h.zero (k + 44 * i) 44 (by omega)) (by decide)
/-- The rows of Q1. -/
def firstQ (d : Bool) : List (List F) :=
  (List.range 5).map fun j => (List.range 174).map fun i => if d ∧ j = 0 ∧ i = 0 then 1 else 0
theorem Text.q1 (h : Text d B a q) : many 5 (many 174 (element B)) 102948 = some (firstQ d, 102948 + 7656 * 5) :=
  many_of _ 7656 _ 5 _ fun j hj => by
    rw [show 102948 + 7656 * (j + 1) = 102948 + 7656 * j + 44 * 174 by omega]
    refine many_of _ 44 _ 174 _ fun i hi => ?_
    by_cases c : j = 0 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := c
      cases d <;> simpa using element_of h.first (by decide)
    · simpa [mul_add, add_assoc, c] using element_of (h.zero (102948 + 7656 * j + 44 * i) 44 (by omega)) (by decide)

/-- The message of both proofs, apart from Q1. -/
def message (d : Bool) : Message :=
  ⟨zeros _ 48, zeros _ 1660, zeros _ 671, firstQ d, (List.range 5).map fun _ => zeros _ 57, zeros _ 1326, zeros _ 648, 0,
    zeros _ 1728, zeros _ 648, (List.range 10).map fun _ => zeros _ 48⟩
theorem numbers : level192.nu = 221 ∧ level192.nc = 56 ∧ level192.d1 = 173 ∧ level192.d2 = 57 ∧ level192.nr = 88 := by
  have : level192.nu = 221 := by decide +kernel
  exact ⟨this, by rw [Level.nc, this], rfl, rfl, rfl⟩
theorem Text.decodes (h : Text d B a q) : decode level192 B = some (message d) := by
  obtain ⟨n1, n2, n3, n4, -⟩ := numbers
  have q2 : many 5 (many 57 (element B)) 141228 = some ((List.range 5).map fun _ => zeros F 57, 141228 + 2508 * 5) :=
    many_of _ 2508 _ 5 _ fun j hj => by
      rw [h.elements 57 _ (by omega), show 141228 + 2508 * (j + 1) = 141228 + 2508 * j + 44 * 57 by omega]
  have nodes : many 10 (many 48 (octet B)) 321920 = some ((List.range 10).map fun _ => zeros (Fin 256) 48, 321920 + 384 * 10) :=
    many_of _ 384 _ 10 _ fun j hj => by
      rw [h.octets 48 _ (by omega), show 321920 + 384 * (j + 1) = 321920 + 384 * j + 8 * 48 by omega]
  have p : parse level192 B 0 = some (message d, 325760) := by
    unfold parse
    rw [n1, n2, n3, n4]
    simp only [level192, Nat.reduceAdd, Nat.reduceMul]
    rw [then_eq (h.octets 48 0 (by omega)), then_eq (h.elements 1660 384 (by omega)), then_eq (h.elements 671 73424 (by omega)),
      then_eq h.q1, then_eq q2, then_eq (h.elements 1326 153768 (by omega)), then_eq (h.elements 648 212112 (by omega)),
      then_eq (h.zero 240624 64 (by omega)), then_eq (h.elements 1728 240688 (by omega)), then_eq (h.octets 648 316720 (by omega)),
      then_eq h.count]
    exact then_eq nodes
  have top : number B / 2 ^ (a + 3856) = 0 := by
    have h1 := h.ha
    have h2 := h.hq
    rw [h.value]
    exact Nat.div_eq_of_lt ((word_lt d a q (by omega)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 325760 := ⟨_, rfl⟩
  rw [← he] at p
  rw [show a + 3856 = e by have := h.ha; omega] at top
  show (parse level192 B 0).bind _ = _
  rw [p]
  exact if_pos ⟨by rw [h.length, he], top⟩

/-! ## The hash -/

/-- Candidate t of six bytes is (t + 1) 2^24, and candidate t of four bytes is t. -/
def pointFlow : Flow := fun j => if j % 6 = 3 then .ofNat 256 (j / 6 + 1) else 0
def placeFlow : Flow := fun j => if j % 4 = 0 then .ofNat 256 (j / 4) else 0
/-- Zero, apart from the streams of the transcript whose tags end in ts or ns. -/
def plain : Hash := fun l x =>
  if l = "glaze-proof/transcript" then
    if x.reverse.take 2 = [115, 116] then pointFlow else if x.reverse.take 2 = [115, 110] then placeFlow else 0
  else 0
theorem tag_end (T : Bytes) (t : String) (h : 2 ≤ (label t).length) :
    (T ++ strings [label "challenge", label t]).reverse.take 2 = (label t).reverse.take 2 := by
  simp only [strings, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fips204.Keccak.encodeString, List.reverse_append,
    List.append_assoc]
  rw [List.take_append_of_le_length (by simpa using h)]
theorem streams (T : Bytes) : challenges plain "glaze-proof/transcript" T "combination" = 0 ∧
    challenges plain "glaze-proof/transcript" T "points" = pointFlow ∧ challenges plain "glaze-proof/transcript" T "grind" = 0 ∧
    challenges plain "glaze-proof/transcript" T "positions" = placeFlow ∧
    challenges plain "glaze-proof/block" T "degree test" = 0 := by
  unfold challenges plain
  rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, tag_end _ _ (by decide), tag_end _ _ (by decide), tag_end _ _ (by decide),
    tag_end _ _ (by decide)]
  exact ⟨by rw [if_neg (by decide), if_neg (by decide)], if_pos (by decide), by rw [if_neg (by decide), if_neg (by decide)],
    by rw [if_neg (by decide), if_pos (by decide)], if_neg (by decide)⟩
theorem digest_zero (l : String) (h : l ≠ "glaze-proof/transcript") (x : Bytes) : digest plain level192 l x = zeros _ 48 := by
  rw [digest, plain, if_neg h]
  decide
theorem sample_of (f : Flow) (k v : ℕ) (h : number (Mldsa.read f k 6) = v) (hv : v < Moulin.P) : sample f k = some ((v : F), k + 6) := by
  have : v % 2 ^ 44 = v := Nat.mod_eq_of_lt (hv.trans (by decide))
  exact firstKept_first (by simp only [h, this, if_pos hv])
theorem matrix_zero (r n : ℕ) : matrix 0 r n = some ((List.range r).map fun _ => zeros F n) := by
  have : many r (many n (sample 0)) 0 = some ((List.range r).map fun _ => zeros F n, 0 + 6 * n * r) :=
    many_of _ (6 * n) _ r 0 fun j _ => by
      rw [show 0 + 6 * n * (j + 1) = 0 + 6 * n * j + 6 * n by ring]
      refine many_of _ 6 _ n _ fun i _ => ?_
      simpa [mul_add, add_assoc] using sample_of 0 (0 + 6 * n * j + 6 * i) 0 (by simp [Mldsa.read, number, Nat.ofDigits]) (by decide)
  rw [matrix, this]; rfl
/-- The points. -/
def chosen : List F := (List.range 6).map fun t => (((t + 1) * 2 ^ 24 : ℕ) : F)
theorem chosen_val (t : ℕ) (h : t < 6) : (((t + 1) * 2 ^ 24 : ℕ) : F).val = (t + 1) * 2 ^ 24 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [P_eq]; omega)]
theorem points_drawn : distinct (sample pointFlow) (2 ^ 20 ≤ ·.val) 6 = some chosen := by
  refine distinct_of _ _ 6 _ 6 (fun i hi => ?_) (fun i hi => by rw [chosen_val i hi]; omega) fun i hi j hj e => ?_
  · refine sample_of _ _ _ ?_ (by rw [P_eq]; omega)
    revert i
    decide
  · have := congrArg ZMod.val e
    rw [chosen_val i hi, chosen_val j hj] at this
    omega
theorem places_drawn : distinct (position placeFlow) (fun _ => True) 27 = some ((List.range 27).map id) := by
  refine distinct_of _ _ 4 _ 27 (fun i hi => ?_) (fun _ _ => trivial) fun _ _ _ _ e => e
  have : number (Mldsa.read placeFlow (4 * i) 4) % 2 ^ 13 = i := by
    revert i
    decide
  rw [position, this]; rfl
theorem sorted (n k : ℕ) : (List.range (n + k)).filter (· ∈ (List.range n).map id) = List.range n := by
  rw [List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp), List.append_nil]

/-! ## The verdicts -/

theorem leads (Z : Bytes) : LeadsTo (fun _ _ => Z) ((List.range 27).zipIdx.map fun x => (x.1, Z))
    ((List.range 10).map fun _ => Z) Z := rfl
theorem opens (c : Bytes) (d : Bool) (γ : List (List F)) (e : List F) :
    Opens plain level192 c (message d) γ e (List.range 27) := by
  unfold Opens
  simp only [digest_zero _ (show "glaze-proof/node" ≠ "glaze-proof/transcript" by decide),
    digest_zero _ (show "glaze-proof/leaf" ≠ "glaze-proof/transcript" by decide)]
  exact leads _

theorem getD_zero {l : List F} (h : ∀ x ∈ l, x = 0) (i : ℕ) : l.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => rfl
  | some x => exact h x (List.mem_of_getElem? e)
theorem eval_zero {l : List F} (h : ∀ x ∈ l, x = 0) (x : F) : eval l x = 0 :=
  sum_eq_zero fun i _ => by rw [getD_zero h, zero_mul]
theorem combine_zero {l : List F} (h : ∀ x ∈ l, x = 0) (x : List F) : combine l x = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x
      unfold combine at this ⊢
      rw [List.zipWith_cons_cons, List.sum_cons, this, h a List.mem_cons_self, zero_mul, add_zero]
theorem zeros_mem {n : ℕ} : ∀ x ∈ zeros F n, x = 0 := fun x hx => by
  obtain ⟨_, _, e⟩ := List.mem_map.1 hx
  exact e.symm
theorem row_zero (r n k : ℕ) : ∀ x ∈ ((List.range r).map fun _ => zeros F n).getD k [], x = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : ((List.range r).map fun _ => zeros F n)[k]? with
  | none => simp
  | some l =>
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    exact zeros_mem
theorem value_zero (d : Bool) (e : List F) (i j : ℕ) : value level192 (message d) e i j = 0 := by
  have : ∀ x ∈ (message d).v, x = 0 := by simp only [message]; exact zeros_mem
  simp only [value, part]
  rw [eval_zero fun x hx => this x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), getD_zero this]
  simp
/-- With zero challenges, masks and Q2, the relations ask that Q1 vanish at the point. -/
theorem relations_iff (s : Input) (γ q1 q2 : List F) (hγ : ∀ x ∈ γ, x = 0) (h2 : ∀ x ∈ q2, x = 0) (x : F) (row : ℕ → F) :
    Relations s γ q1 q2 x row 0 0 ↔ (∏ h ∈ range 16, (x - (h + 1 : ℕ))) * eval q1 x = 0 := by
  have drop : ∀ y ∈ γ.drop 103, y = 0 := fun y hy => hγ y (List.mem_of_mem_drop hy)
  simp only [Relations, combine_zero hγ, combine_zero drop, eval_zero h2, zero_mul, sum_const_zero, sub_zero, zero_div, add_zero,
    and_true]
theorem checks (s : Input) (d : Bool) :
    Checks level192 s (message d) ((List.range 5).map fun _ => zeros F 762) chosen ↔ d = false := by
  have h2 : ∀ k, ∀ x ∈ (message d).q2.getD k [], x = 0 := row_zero 5 57
  simp only [Checks, value_zero, relations_iff s _ _ _ (row_zero 5 762 _) (h2 _)]
  cases d
  · refine iff_of_true (fun k _ i _ => ?_) rfl
    have : (message false).q1 = (List.range 5).map fun _ => zeros F 174 := by
      simp only [message, firstQ, zeros, Bool.false_eq_true, false_and, if_false]
    rw [this, eval_zero (row_zero 5 174 k), mul_zero]
  · refine iff_of_false (fun h => ?_) (by decide)
    have := h 0 (by decide) 0 (by decide)
    have one : ∀ x, eval ((message true).q1.getD 0 []) x = 1 := fun x => by
      have e : (message true).q1.getD 0 [] = (List.range 174).map fun i => if i = 0 then (1 : F) else 0 := by
        simp [message, firstQ, List.range_succ_eq_map (n := 4)]
      rw [e, eval, sum_eq_single 0 (fun i hi c => ?_) (by simp)]
      · simp
      · have : i < 174 := by simpa using hi
        simp [List.getD_eq_getElem?_getD, this, c]
    rw [one, mul_one, prod_eq_zero_iff] at this
    obtain ⟨j, hj, e⟩ := this
    have hj := mem_range.1 hj
    have := congrArg ZMod.val (sub_eq_zero.1 e)
    rw [show chosen.getD 0 0 = (((0 + 1) * 2 ^ 24 : ℕ) : F) from rfl, chosen_val 0 (by omega), ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [P_eq]; omega)] at this
    omega

theorem Text.verdict (h : Text d B a q) (s : Input) (hs : WellFormed s) (hb : s.block = zeros _ 48) :
    verify plain level192 s B = some (if d then .Err .Relation else .Ok ()) := by
  have e1 : level192.points = 6 := rfl
  have e2 : level192.queries = 27 := rfl
  have e3 : level192.reps = 5 := rfl
  rw [verify, if_neg (not_not.2 hs), h.decodes]
  dsimp only
  rw [if_neg (by rw [digest_zero _ (by decide), hb]; decide)]
  simp only [(streams _).1, (streams _).2.1, (streams _).2.2.1, (streams _).2.2.2.1, (streams _).2.2.2.2, matrix_zero, e1, e2, e3,
    points_drawn, places_drawn, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg (by decide), show 2 ^ 13 = 27 + 8165 by norm_num, sorted, if_neg (not_not.2 (opens _ _ _ _)), checks]
  cases d <;> simp

theorem reached : Reached := by
  obtain ⟨B, a, q, h⟩ := text false
  obtain ⟨B', a', q', h'⟩ := text true
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 257 * 257 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 1035 := ⟨_, rfl⟩
  let s : Input := ⟨[], [], 0, [], List.replicate n 0, [], [], [], [], 0, [], 0, 0, 0, [], zeros _ 48, List.replicate m 0⟩
  have hs : WellFormed s := ⟨List.length_replicate.trans hm, List.length_replicate.trans hn, by simp [s], by simp [s], nofun,
    by simp [s], by simp [s]⟩
  refine ⟨plain, s, B, B', message false, firstQ true, h.decodes, ?_, h.verdict s hs rfl, h'.verdict s hs rfl⟩
  rw [h'.decodes]
  simp only [message]
end Refine.Glaze.Argument
