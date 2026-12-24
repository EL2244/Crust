import Spec.X86Statements
import Witness.FrodoSample
import Witness.Start

/-!
# Calls that meet the hypotheses of the x86-64 statements

Each statement of `Spec/X86Statements.lean` is applied to the state of `Witness/Start.lean`, at
every count that the contracts of `code/src/frodo/kernel.rs` allow. From `_correct` follows
`_runs`: the call returns with the postcondition. From `_safe` follows `_quiet`: the call has one
list of events, in bounds, whatever memory and the other registers hold. The theorems `_in_use`
have the counts and tables of the three dimensions.
-/

namespace FrodoAsm.Witness.X86Calls

open FrodoAsm.X86 Spec.X86 Keccak Frodo Isa.Core Caller Start

variable {mc T U : List (BitVec 8)} {args : List (BitVec 64)} {ra : BitVec 64} {s : State}
  {Left : (Loc → BitVec 64) → Prop}

theorem returned {ws pre post} (hm : fits mc) (hT : fits T) (hU : fits U)
    (h : call_correct convention mc (page 1) stack ra args ws pre post)
    (hp : pre (start x86 mc T U args ra s).mem) (ha : args.length ≤ 6 := by simp) :
    Returns x86 ws stack ra (fun t _ => post t.reg t.mem) (start x86 mc T U args ra s) :=
  runs_of_correct (.inl ⟨rfl, rfl⟩) ha hm hT hU h hp

theorem quiet_of {rr ws} {f : BitVec 64 → List Event} (hm : fits mc) (ha : args.length ≤ 6)
    (h : ∀ ra, call_safe convention mc (page 1) stack ra args rr ws (f ra)) :
    quiet x86 mc args rr ws :=
  quiet_of_safe (.inl ⟨rfl, rfl⟩) ha hm h

/-! ## The sampler -/

def sample_counts (len : Nat) : Prop := 0 < len ∧ len % 128 = 0 ∧ len ≤ 0x10000

def sample_table (T : List (BitVec 8)) : Prop := T.length = 24 ∧ ∀ i, i < 12 → word T i ≤ 32767

def sample_runs (mc : List (BitVec 8)) : Prop :=
  ∀ len T, sample_counts len → sample_table T →
    runs x86 mc T [] [page 6, page 2, .ofNat 64 len] [(page 6, len)] fun m _ m' =>
      samples T (load_list (page 6) len m) (load_list (page 6) len m')

def sample_quiet (mc : List (BitVec 8)) : Prop :=
  ∀ len, sample_counts len →
    quiet x86 mc [page 6, page 2, .ofNat 64 len] [(page 2, 24), (page 6, len)] [(page 6, len)]

theorem sample_in_use : (∀ k, k < 512 → sample_counts (128 * (k + 1))) ∧
    ∀ T ∈ [FrodoTests.table_640, FrodoTests.table_976, FrodoTests.table_1344], sample_table T := by
  unfold sample_counts sample_table
  decide +kernel

theorem sample_runs_of (h : sample_correct mc) (hm : fits mc) : sample_runs mc :=
  fun len T ⟨_, _, _⟩ ⟨hT, hw⟩ ra s =>
    returned hm (by omega) (by decide)
      (h _ _ len _ T _ _ ra ⟨‹_›, ‹_›⟩ (by regions))
      ⟨rfl, hT ▸ start_first hm (by omega), hw⟩

theorem sample_quiet_of (h : sample_safe mc) (hm : fits mc) : sample_quiet mc :=
  fun len ⟨_, _, _⟩ => h.elim fun _ h =>
    quiet_of hm (by simp) fun ra => h _ _ len _ _ ra _ ⟨‹_›, ‹_›⟩ (by regions) rfl

/-! ## Products with stored rows -/

def rows_as_counts (n stride count : Nat) : Prop :=
  valid_n n ∧ (count = 4 ∨ count = 8) ∧ 2 * n ≤ stride ∧ stride ≤ 4096

def rows_as_runs (mc : List (BitVec 8)) (Left : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ n stride count, rows_as_counts n stride count →
    runs x86 mc [] [] [page 6, page 7, page 8, .ofNat 64 n, .ofNat 64 stride, .ofNat 64 count]
      [(page 6, 16 * count)] fun m z m' => Left z ∧
        is_as n (stored (load_list (page 8) (count * stride) m) stride) 0 count
          (load_list (page 7) (16 * n) m) (load_list (page 6) (16 * count) m')

def rows_as_quiet (mc : List (BitVec 8)) : Prop :=
  ∀ n stride count, rows_as_counts n stride count →
    quiet x86 mc [page 6, page 7, page 8, .ofNat 64 n, .ofNat 64 stride, .ofNat 64 count]
      [(page 7, 16 * n), (page 8, count * stride)] [(page 6, 16 * count)]

def rows_sa_counts (count first n stride : Nat) : Prop :=
  valid_n n ∧ first + count ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096

def rows_sa_runs (mc : List (BitVec 8)) (count : Nat) (Left : (Loc → BitVec 64) → Prop) :
    Prop :=
  ∀ first n stride, rows_sa_counts count first n stride →
    runs x86 mc [] [] [page 6, page 7 + .ofNat 64 (2 * first), page 8, .ofNat 64 n, .ofNat 64 stride]
      [(page 6, 16 * n)] fun m z m' => Left z ∧
        adds_rows false n (stored (load_list (page 8) (count * stride) m) stride) first count
          (load_list (page 7) (16 * n) m) (load_list (page 6) (16 * n) m)
          (load_list (page 6) (16 * n) m')

def rows_sa_quiet (mc : List (BitVec 8)) (count : Nat) : Prop :=
  ∀ first n stride, rows_sa_counts count first n stride →
    quiet x86 mc [page 6, page 7 + .ofNat 64 (2 * first), page 8, .ofNat 64 n, .ofNat 64 stride]
      [(page 7, 16 * n), (page 8, count * stride), (page 6, 16 * n)] [(page 6, 16 * n)]

/-- The dimension, the blocks of a row and the stride of `code/src/frodo/rows.rs`. -/
def shapes : List (Nat × Nat × Nat) := [(640, 8, 1472), (976, 12, 2112), (1344, 16, 2752)]

theorem rows_as_in_use : ∀ p ∈ shapes,
    rows_as_counts p.1 (2 * p.1) 8 ∧ ∀ count ∈ [4, 8], rows_as_counts p.1 p.2.2 count := by
  unfold rows_as_counts valid_n
  decide +kernel

theorem rows_sa_in_use : ∀ p ∈ shapes, ∀ count ∈ [4, 8], ∀ i, i < p.1 / count →
    rows_sa_counts count (count * i) p.1 p.2.2 := by
  unfold rows_sa_counts valid_n
  decide +kernel

theorem rows_as_separate {n stride count : Nat} (hm : fits mc) (c : rows_as_counts n stride count) :
    separate convention mc (page 1) stack [(page 7, 16 * n), (page 8, count * stride)]
      [(page 6, 16 * count)] := by
  obtain ⟨hn, rfl | rfl, _, _⟩ := c <;> unfold valid_n at hn <;> regions

theorem rows_as_runs_of (h : rows_as_correct mc Left) (hm : fits mc) : rows_as_runs mc Left :=
  fun n stride count c ra _ => returned hm (by decide) (by decide)
    (h _ _ _ n stride count _ _ _ _ ra c (rows_as_separate hm c)) ⟨rfl, rfl⟩

theorem rows_as_quiet_of (h : rows_as_safe mc) (hm : fits mc) : rows_as_quiet mc :=
  fun n stride count c => h.elim fun _ h => quiet_of hm (by simp) fun ra =>
    h _ _ _ n stride count _ _ ra _ c (rows_as_separate hm c) rfl

theorem rows_sa_separate {count first n stride : Nat} (hm : fits mc) (hc : count = 4 ∨ count = 8)
    (c : rows_sa_counts count first n stride) :
    separate convention mc (page 1) stack [(page 7, 16 * n), (page 8, count * stride)]
      [(page 6, 16 * n)] := by
  obtain ⟨hn, _, _, _⟩ := c
  rcases hc with rfl | rfl <;> unfold valid_n at hn <;> regions

theorem rows_sa_runs_of {count : Nat} (h : rows_sa_correct mc count Left) (hm : fits mc)
    (hc : count = 4 ∨ count = 8) : rows_sa_runs mc count Left :=
  fun first n stride c ra _ => returned hm (by decide) (by decide)
    (h _ _ _ first n stride _ _ _ _ _ ra c (rows_sa_separate hm hc c)) ⟨rfl, rfl, rfl⟩

theorem rows_sa_quiet_of {count : Nat} (h : rows_sa_safe mc count) (hm : fits mc)
    (hc : count = 4 ∨ count = 8) : rows_sa_quiet mc count :=
  fun first n stride c => h.elim fun _ h => quiet_of hm (by simp) fun ra =>
    h _ _ _ first n stride _ _ ra _ c (rows_sa_separate hm hc c) rfl

/-! ## Rows of SHAKE128 -/

def shake_rows_counts (L first blocks stride : Nat) : Prop :=
  1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧ first + L ≤ 0x10000

def shake_rows_runs (mc : List (BitVec 8)) (L k : Nat) (Left : (Loc → BitVec 64) → Prop) :
    Prop :=
  ∀ first blocks stride, shake_rows_counts L first blocks stride →
    runs x86 mc (bytes_of round_constants) []
      [page 6, page 7, page 2, .ofNat 64 first, .ofNat 64 blocks, .ofNat 64 stride]
      [(page 6, L * stride), (stack - .ofNat 64 k, k)]
      fun m z m' => Left z ∧ ∀ r, r < L →
        subrange (load_list (page 6) (L * stride) m') (r * stride)
            (r * stride + 168 * blocks) =
          shake128 (row_input (load_list (page 7) 16 m) (first + r)) (168 * blocks)

def shake_rows_quiet (mc : List (BitVec 8)) (L k : Nat) : Prop :=
  ∀ first blocks stride, shake_rows_counts L first blocks stride →
    quiet x86 mc [page 6, page 7, page 2, .ofNat 64 first, .ofNat 64 blocks, .ofNat 64 stride]
      [(page 7, 16), (page 2, 192), (page 6, L * stride), (stack - .ofNat 64 k, k)]
      [(page 6, L * stride), (stack - .ofNat 64 k, k)]

theorem shake_rows_in_use : ∀ p ∈ shapes, ∀ L ∈ [4, 8], ∀ i, i < p.1 / L →
    shake_rows_counts L (L * i) p.2.1 p.2.2 := by
  unfold shake_rows_counts
  decide +kernel

theorem shake_rows_separate {L k first blocks stride : Nat} (hm : fits mc)
    (hL : (L, k) ∈ [(4, 1696), (4, 0), (8, 0)]) (c : shake_rows_counts L first blocks stride) :
    separate convention mc (page 1) stack [(page 7, 16), (page 2, 192)]
      [(page 6, L * stride), (stack - .ofNat 64 k, k)] := by
  obtain ⟨_, _, _, _, _⟩ := c
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hL
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hL <;> regions

theorem shake_rows_runs_of {L k : Nat} (h : shake_rows_correct mc L k Left) (hm : fits mc)
    (hL : (L, k) ∈ [(4, 1696), (4, 0), (8, 0)]) : shake_rows_runs mc L k Left :=
  fun first blocks stride c ra _ => returned hm (by decide +kernel) (by decide)
    (h _ _ _ first blocks stride _ _ _ ra c (shake_rows_separate hm hL c))
    ⟨rfl, start_constants hm⟩

theorem shake_rows_quiet_of {L k : Nat} (h : shake_rows_safe mc L k) (hm : fits mc)
    (hL : (L, k) ∈ [(4, 1696), (4, 0), (8, 0)]) : shake_rows_quiet mc L k :=
  fun first blocks stride c => h.elim fun _ h => quiet_of hm (by simp) fun ra =>
    h _ _ _ first blocks stride _ _ ra _ c (shake_rows_separate hm hL c) rfl

/-! ## Two sponges -/

def sponge2_counts (blocks rin rout : Nat) : Prop :=
  1 ≤ blocks ∧ blocks ≤ 1024 ∧ (rin = 0 ∨ rin = 136 ∨ rin = 168) ∧
    (rout = 0 ∨ rout = 136 ∨ rout = 168)

def sponge2_runs (mc : List (BitVec 8)) : Prop :=
  ∀ blocks rin rout, sponge2_counts blocks rin rout →
    runs x86 mc (bytes_of sponge2_table) []
      [page 6, page 2, page 7, page 8, .ofNat 64 blocks, .ofNat 64 (rin + 2 ^ 16 * rout)]
      [(page 6, 400), (page 8, blocks * rout)] fun m z m' => high_zero z ∧
        (rin ≠ 0 → group (memory_words (page 6) 50 m') 0 =
          absorb_blocks (group (memory_words (page 6) 50 m) 0)
            (load_list (page 7) (blocks * rin) m) rin) ∧
        (rout ≠ 0 → load_list (page 8) (blocks * rout) m' =
          squeezed (group (memory_words (page 6) 50 m) 1) rout (blocks * rout)) ∧
        group (memory_words (page 6) 50 m') 1 = iter_p (group (memory_words (page 6) 50 m) 1) blocks

def sponge2_quiet (mc : List (BitVec 8)) : Prop :=
  ∀ blocks rin rout, sponge2_counts blocks rin rout →
    quiet x86 mc [page 6, page 2, page 7, page 8, .ofNat 64 blocks, .ofNat 64 (rin + 2 ^ 16 * rout)]
      [(page 2, 1088), (page 7, blocks * rin), (page 6, 400)]
      [(page 6, 400), (page 8, blocks * rout)]

theorem sponge2_in_use : ∀ rate ∈ [136, 168], ∀ p ∈ [(rate, 0), (0, rate), (rate, rate)],
    ∀ i, i < 1024 → sponge2_counts (i + 1) p.1 p.2 := by
  unfold sponge2_counts
  decide +kernel

theorem sponge2_separate {blocks rin rout : Nat} (hm : fits mc)
    (c : sponge2_counts blocks rin rout) :
    separate convention mc (page 1) stack [(page 2, 1088), (page 7, blocks * rin)]
      [(page 6, 400), (page 8, blocks * rout)] := by
  obtain ⟨_, _, rfl | rfl | rfl, rfl | rfl | rfl⟩ := c <;> regions

theorem sponge2_runs_of (h : sponge2_correct mc) (hm : fits mc) : sponge2_runs mc :=
  fun blocks rin rout c ra _ => returned hm (by decide +kernel) (by decide)
    (h _ _ _ _ blocks rin rout _ _ _ _ ra c (sponge2_separate hm c))
    ⟨rfl, rfl, words_of_bytes (start_first hm (by decide +kernel)) (by decide +kernel)⟩

theorem sponge2_quiet_of (h : sponge2_safe mc) (hm : fits mc) : sponge2_quiet mc :=
  fun blocks rin rout c => h.elim fun _ h => quiet_of hm (by simp) fun ra =>
    h _ _ _ _ blocks rin rout _ _ ra _ c (sponge2_separate hm c) rfl

/-! ## Products with the matrix from AES -/

def aes_counts (n blocks rate : Nat) : Prop :=
  valid_n n ∧ (rate = 136 ∨ rate = 168) ∧ blocks ≤ riding_blocks n

def aes_runs (mc : List (BitVec 8))
    (product : Nat → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop)
    (Left : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ n blocks rate, aes_counts n blocks rate →
    runs x86 mc [] []
      [page 6, page 7, page 8, page 9, page 10, .ofNat 64 (n + 2 ^ 16 * blocks + 2 ^ 32 * rate)]
      [(page 6, 16 * n), (page 9, blocks * rate), (page 10, 30976 + 16 * n), (stack - 144#64, 144)]
      fun m z m' => Left z ∧
        product n (load_list (page 8) 176 m) (load_list (page 7) (16 * n) m)
          (load_list (page 6) (16 * n) m') ∧
        load_list (page 9) (blocks * rate) m' =
          squeezed (lanes_of (load_list (page 10) (30976 + 16 * n) m)) rate (blocks * rate)

def aes_quiet (mc : List (BitVec 8)) : Prop :=
  ∀ n blocks rate, aes_counts n blocks rate →
    quiet x86 mc
      [page 6, page 7, page 8, page 9, page 10, .ofNat 64 (n + 2 ^ 16 * blocks + 2 ^ 32 * rate)]
      [(page 7, 16 * n), (page 8, 176),
        (page 6, 16 * n), (page 10, 30976 + 16 * n), (stack - 144#64, 144)]
      [(page 6, 16 * n), (page 9, blocks * rate), (page 10, 30976 + 16 * n), (stack - 144#64, 144)]

theorem aes_in_use : ∀ p ∈ [(640, 168, 46), (976, 136, 116), (1344, 136, 159)],
    ∀ blocks, blocks ≤ p.2.2 → aes_counts p.1 blocks p.2.1 := by
  unfold aes_counts valid_n
  decide +kernel

theorem aes_separate {n blocks rate : Nat} (hm : fits mc) (c : aes_counts n blocks rate) :
    separate convention mc (page 1) stack [(page 7, 16 * n), (page 8, 176)]
      [(page 6, 16 * n), (page 9, blocks * rate), (page 10, 30976 + 16 * n),
        (stack - 144#64, 144)] := by
  obtain ⟨rfl | rfl | rfl, rfl | rfl, hb⟩ := c <;>
    simp only [riding_blocks, Nat.reduceEqDiff, ite_true, ite_false] at hb <;> regions

theorem aes_runs_of {product} (h : aes_correct mc product Left) (hm : fits mc) :
    aes_runs mc product Left :=
  fun n blocks rate c ra _ => returned hm (by decide) (by decide)
    (h _ _ _ _ _ n blocks rate _ _ _ _ _ ra c (aes_separate hm c)) ⟨rfl, rfl, rfl⟩

theorem aes_quiet_of (h : aes_safe mc) (hm : fits mc) : aes_quiet mc :=
  fun n blocks rate c => h.elim fun _ h => quiet_of hm (by simp) fun ra =>
    h _ _ _ _ _ n blocks rate _ _ ra _ c (aes_separate hm c) rfl

/-! ## Keccak permutations -/

def keccak_runs (mc : List (BitVec 8)) : Prop :=
  runs x86 mc (bytes_of round_constants) [] [page 6, page 2] [(page 6, 200), (stack - 256#64, 256)]
    fun m _ m' => memory_words (page 6) 25 m' = keccak_f (memory_words (page 6) 25 m)

def keccak_pair_runs (mc : List (BitVec 8)) : Prop :=
  runs x86 mc (bytes_of round_constants) (bytes_of keccak_pair_counts) [page 6, page 2, page 3]
    [(page 6, 400), (stack - 832#64, 832)]
    fun m _ m' => permuted (memory_words (page 6) 50 m) (memory_words (page 6) 50 m')

def keccak_quiet (mc : List (BitVec 8)) : Prop :=
  quiet x86 mc [page 6, page 2] [(page 2, 192), (page 6, 200), (stack - 256#64, 256)]
    [(page 6, 200), (stack - 256#64, 256)]

def keccak_pair_quiet (mc : List (BitVec 8)) : Prop :=
  quiet x86 mc [page 6, page 2, page 3]
    [(page 2, 192), (page 3, 640), (page 6, 400), (stack - 832#64, 832)]
    [(page 6, 400), (stack - 832#64, 832)]

theorem keccak_runs_of (h : keccak_correct mc) (hm : fits mc) : keccak_runs mc :=
  fun ra _ => returned hm (by decide +kernel) (by decide)
    (h _ _ _ _ _ ra (by regions)) ⟨rfl, start_constants hm⟩

theorem keccak_quiet_of (h : keccak_safe mc) (hm : fits mc) : keccak_quiet mc :=
  h.elim fun _ h => quiet_of hm (by simp) fun ra => h _ _ _ _ ra _ (by regions) rfl

theorem keccak_pair_runs_of (h : keccak_pair_correct mc) (hm : fits mc) : keccak_pair_runs mc :=
  fun ra _ => returned hm (by decide +kernel) (by decide +kernel)
    (h _ _ _ _ _ _ ra (by regions)) ⟨rfl, start_constants hm, words_of_bytes
      (start_second hm (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩

theorem keccak_pair_quiet_of (h : keccak_pair_safe mc) (hm : fits mc) : keccak_pair_quiet mc :=
  h.elim fun _ h => quiet_of hm (by simp) fun ra => h _ _ _ _ _ ra _ (by regions) rfl

def keccak_vector_runs (mc : List (BitVec 8)) : Prop :=
  runs x86 mc (bytes_of round_constants) [] [page 6, page 2] [(page 6, 200)] fun m z m' =>
    high_zero z ∧ memory_words (page 6) 25 m' = keccak_f (memory_words (page 6) 25 m)

def keccak_vector_quiet (mc : List (BitVec 8)) : Prop :=
  quiet x86 mc [page 6, page 2] [(page 6, 200), (page 2, 192)] [(page 6, 200)]

theorem keccak_vector_runs_of (h : keccak_vector_correct mc) (hm : fits mc) :
    keccak_vector_runs mc :=
  fun ra _ => returned hm (by decide +kernel) (by decide)
    (h _ _ _ _ _ ra (by regions)) ⟨rfl, start_constants hm⟩

theorem keccak_vector_quiet_of (h : keccak_vector_safe mc) (hm : fits mc) :
    keccak_vector_quiet mc :=
  h.elim fun _ h => quiet_of hm (by simp) fun ra => h _ _ _ _ ra _ (by regions) rfl

end FrodoAsm.Witness.X86Calls
