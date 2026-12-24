import Proof.Frodo.Contracts
import Spec.ArmStatements
import Witness.FrodoSample
import Witness.Start

/-!
# Calls that meet the hypotheses of the aarch64 statements

As `Witness/X86Calls.lean`, for `Spec/ArmStatements.lean`. The counts range over all that the
contracts of `code/src/frodo/kernel.rs` allow. `table` is a table for each operand and key schedule.
-/

namespace FrodoAsm.Witness.ArmCalls

open FrodoAsm.Arm Spec.Arm Keccak Frodo Isa.Core Caller Start

abbrev Bytes := List (BitVec 8)

variable {mc T U S K : Bytes} {args : List (BitVec 64)} {ra : BitVec 64} {s : State}
  {layout : Layout} {c : Bool} {n first p count stride blocks L k : Nat}

theorem returned {ws pre post} (hm : fits mc) (hT : fits T) (hU : fits U)
    (h : call_correct convention mc (page 1) stack ra args ws pre post)
    (hp : pre (start arm mc T U args ra s).mem) (ha : args.length ≤ 8 := by simp) :
    Returns arm ws stack ra (fun t _ => post t.reg t.mem) (start arm mc T U args ra s) :=
  runs_of_correct (.inr ⟨rfl, rfl⟩) ha hm hT hU h hp

theorem quiet_of {rr ws} {f : BitVec 64 → List Event} (hm : fits mc)
    (h : ∀ ra, call_safe convention mc (page 1) stack ra args rr ws (f ra))
    (ha : args.length ≤ 8 := by simp) : quiet arm mc args rr ws :=
  quiet_of_safe (.inr ⟨rfl, rfl⟩) ha hm h

/-! ## Tables -/

/-- Byte `o` of a table that holds `S` and the terms of `K`. -/
def table_byte (layout : Layout) (c : Bool) (n : Nat) (S K : Bytes) (o : Nat) : BitVec 8 :=
  match layout with
  | .Mla =>
    if o % 32 < 16 then nth (o % 32) (index_term K c (o / 32))
    else nth (2 * ((o % 32 / 2 - 8) * n + o / 32) + o % 2) S
  | .Dot =>
    if 32 * n + 240 ≤ o then
      let w := 128 * sum n fun i => word S ((o / 2 - (16 * n + 120)) * n + i)
      .ofInt 8 (if o % 2 = 0 then w else w / 256)
    else if o % 128 < 64 then nth (o % 16) (index_term K c (4 * (o / 128) + o % 128 / 16))
    else .ofInt 8 (word S ((o % 128 / 4 - 16) * n + (4 * (o / 128) + o % 4)))

def table (layout : Layout) (c : Bool) (n : Nat) (S K : Bytes) : Bytes :=
  (List.range (32 * n + 256)).map (table_byte layout c n S K)

theorem length_table : (table layout c n S K).length = 32 * n + 256 := by simp [table]

theorem cast_ofInt (x : Int) : ((BitVec.ofInt 8 x).toNat : Int) = x % 256 := by
  rw [BitVec.toNat_ofInt]; omega

theorem table_operand (hn : valid_n n) : holds_operand layout (table layout c n S K) S n := by
  have h4 : n % 4 = 0 := by rcases hn with rfl | rfl | rfl <;> rfl
  cases layout
  · intro k i hk hi
    rw [word, table, nth_map_range _ (by omega), nth_map_range _ (by omega)]
    simp only [table_byte]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), word]
    rw [(by omega : 2 * (16 * i + 8 + k) % 32 / 2 - 8 = k), (by omega : 2 * (16 * i + 8 + k) / 32 = i),
      (by omega : (2 * (16 * i + 8 + k) + 1) % 32 / 2 - 8 = k),
      (by omega : (2 * (16 * i + 8 + k) + 1) / 32 = i), (by omega : 2 * (16 * i + 8 + k) % 2 = 0),
      (by omega : (2 * (16 * i + 8 + k) + 1) % 2 = 1)]
    rfl
  · refine ⟨fun k i hk hi => ?_, fun k hk => ?_⟩
    · rw [table, nth_map_range _ (by omega)]
      simp only [table_byte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), cast_ofInt]
      congr 4 <;> omega
    · rw [word, table, nth_map_range _ (by omega), nth_map_range _ (by omega)]
      simp only [table_byte]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), cast_ofInt,
        cast_ofInt, (by omega : 2 * (16 * n + 120 + k) / 2 - (16 * n + 120) = k),
        (by omega : (2 * (16 * n + 120 + k) + 1) / 2 - (16 * n + 120) = k)]
      omega

theorem table_terms (hn : valid_n n) : holds_terms layout (table layout c n S K) K c n := by
  have h4 : n % 4 = 0 := by rcases hn with rfl | rfl | rfl <;> rfl
  intro i hi
  have hat : term_at layout i + 16 ≤ 32 * n := by cases layout <;> simp only [term_at] <;> omega
  have hsub := length_subrange (l := table layout c n S K) (i := term_at layout i) (k := 16)
    (by rw [length_table]; omega)
  refine ext_nth (hsub.trans (by simp [index_term])) fun t ht => ?_
  rw [hsub] at ht
  rw [nth_subrange _ ht, table, nth_map_range _ (by omega)]
  cases layout <;> simp only [term_at] at hat ⊢ <;> simp only [table_byte]
  · rw [ite_eq_left (by omega)]; congr 2 <;> omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2 <;> omega

theorem start_table (hm : fits mc) (hn : valid_n n) :
    B (start arm mc (table layout c n S K) U args ra s).mem (page 2) (32 * n + 256) =
      table layout c n S K :=
  length_table (layout := layout) ▸ start_first hm (by unfold fits valid_n at *; rw [length_table]; omega)

theorem start_operand (hm : fits mc) (hn : valid_n n) :
    holds_operand layout
      (B (start arm mc (table layout c n S K) U args ra s).mem (page 2) (32 * n + 256)) S n := by
  rw [start_table hm hn]
  exact table_operand hn

theorem fits_table (hn : valid_n n) : fits (table layout c n S K) := by
  unfold fits valid_n at *; rw [length_table]; omega

/-- An operand that the contracts allow. -/
def operand (S : Bytes) (n : Nat) : Prop := S.length = 16 * n ∧ all_small S

theorem operand.suits (h : operand S n) : suits layout S n := by
  cases layout
  · trivial
  · exact h

/-- An operand of entries 12 and -12 in turn. -/
def extreme (n : Nat) : Bytes := (List.range (16 * n)).map fun i => nth (i % 4) [12, 0, 0xf4, 0xff]

theorem extreme_operand (n : Nat) : operand (extreme n) n := by
  refine ⟨by simp [extreme], fun i hi => ?_⟩
  have h : 2 * i + 1 < 16 * n := by
    simp only [extreme, List.length_map, List.length_range] at hi; omega
  rw [word, extreme, nth_map_range _ (by omega), nth_map_range _ h]
  rcases (by omega : 2 * i % 4 = 0 ∧ (2 * i + 1) % 4 = 1 ∨ 2 * i % 4 = 2 ∧ (2 * i + 1) % 4 = 3) with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> unfold small <;> decide

/-! ## The sampler -/

def sample_counts (len : Nat) : Prop := 0 < len ∧ len % 128 = 0 ∧ len ≤ 0x10000

def sample_runs (mc : Bytes) : Prop :=
  ∀ len T, sample_counts len → T.length = 24 → (∀ i, i < 12 → word T i ≤ 32767) →
    runs arm mc T [] [page 6, N len, page 2] [(page 6, len)] fun m _ m' =>
      samples T (B m (page 6) len) (B m' (page 6) len)

def sample_quiet (mc : Bytes) : Prop :=
  ∀ len, sample_counts len →
    quiet arm mc [page 6, N len, page 2] [(page 6, len), (page 2, 24)] [(page 6, len)]

theorem sample_in_use : ∀ k, k < 512 → sample_counts (128 * (k + 1)) := by
  unfold sample_counts
  omega

theorem sample_runs_of (h : sample_correct mc) (hm : fits mc) : sample_runs mc :=
  fun len T ⟨_, _, _⟩ hT hw ra _ =>
    returned hm (by omega) (by decide) (h _ _ len _ T _ _ ra ⟨‹_›, ‹_›⟩ (by regions))
      ⟨rfl, hT ▸ start_first hm (by omega), hw⟩

theorem sample_quiet_of (h : sample_safe mc) (hm : fits mc) : sample_quiet mc :=
  fun len ⟨_, _, _⟩ => h.elim fun _ h =>
    quiet_of hm fun ra => h _ _ len _ _ ra ⟨‹_›, ‹_›⟩ (by regions)

/-! ## `prep` -/

def prep_runs (mc : Bytes) (layout : Layout) : Prop :=
  ∀ n (c : Bool) S, valid_n n → operand S n →
    runs arm mc S [] [page 6, page 2, page 7, N n, if c then 65536#64 else 1#64]
      [(page 6, 32 * n + 256)] fun m _ m' =>
        holds_operand layout (B m' (page 6) (32 * n + 256)) S n ∧
          holds_terms layout (B m' (page 6) (32 * n + 256)) (B m (page 7) 176) c n

def prep_quiet (mc : Bytes) : Prop :=
  ∀ n step, valid_n n →
    quiet arm mc [page 6, page 2, page 7, N n, step]
      [(page 6, 32 * n + 256), (page 2, 16 * n), (page 7, 176)] [(page 6, 32 * n + 256)]

theorem prep_separate (hm : fits mc) (hn : valid_n n) :
    separate convention mc (page 1) stack [(page 2, 16 * n), (page 7, 176)]
      [(page 6, 32 * n + 256)] := by
  unfold valid_n at hn
  regions

theorem prep_runs_of (h : prep_correct mc layout) (hm : fits mc) : prep_runs mc layout :=
  fun n c S hn ⟨hS, hs⟩ ra _ =>
    have : fits S := by unfold fits valid_n at *; omega
    returned hm this (by decide) (h _ _ _ n c S _ _ _ ra hn (prep_separate hm hn))
      ⟨hS ▸ start_first hm this, rfl, hs⟩

theorem prep_quiet_of (h : prep_safe mc) (hm : fits mc) : prep_quiet mc :=
  fun n step hn => h.elim fun _ h =>
    quiet_of hm fun ra => h _ _ _ step n _ _ ra hn (prep_separate hm hn)

/-! ## Products with AES -/

/-- The address of the round keys, after the round constants. -/
def keys : BitVec 64 := page 3 + 192#64

abbrev tile_args (n first p : Nat) : List (BitVec 64) :=
  [page 6, page 2, keys, N n, N first, page 7, N p, page 3]

theorem start_tile (hm : fits mc) (hn : valid_n n) (hS : operand S n) (hK : K.length = 176) :
    let m := (start arm mc (table layout c n S K) (bytes_of round_constants ++ K) args ra s).mem
    tile_pre layout c (page 2) keys (page 7) (page 3) n p S K (memory_words (page 7) (25 * p) m) m := by
  have hc : (bytes_of round_constants).length = 192 := by decide +kernel
  have h := (load_list_append _ _ _ _).1 (start_second (p := arm) (args := args) (ra := ra) (s := s)
    (U := bytes_of round_constants ++ K) hm (fits_table (layout := layout) (c := c) (S := S) (K := K) hn)
    (by unfold fits; rw [List.length_append]; omega))
  intro m
  refine ⟨?_, rfl, words_of_bytes h.1 (by decide +kernel), hS.suits, start_operand hm hn, ?_⟩
  · rw [hc, hK] at h; exact h.2
  · rw [show m.bytes _ _ = _ from start_table hm hn]
    exact table_terms hn

theorem fits_keys (hK : K.length = 176) : fits (bytes_of round_constants ++ K) := by
  have hc : (bytes_of round_constants).length = 192 := by decide +kernel
  unfold fits; rw [List.length_append]; omega

def as_tile_counts (count n first p : Nat) : Prop := valid_n n ∧ 4 * p ≤ count ∧ first + count ≤ n

def as_tile_runs (mc : Bytes) (layout : Layout) (count : Nat) : Prop :=
  ∀ n first p S K, as_tile_counts count n first p → operand S n → K.length = 176 →
    runs arm mc (table layout true n S K) (bytes_of round_constants ++ K) (tile_args n first p)
      [(page 6, 16 * count), (page 7, 200 * p), (stack - 464#64, 464)] fun m _ m' =>
        is_as n (aes_entry K) first count S (B m' (page 6) (16 * count)) ∧
          permuted (memory_words (page 7) (25 * p) m) (memory_words (page 7) (25 * p) m')

def as_tile_quiet (mc : Bytes) (count : Nat) : Prop :=
  ∀ n first p, as_tile_counts count n first p →
    quiet arm mc (tile_args n first p)
      [(page 2, 32 * n + 256), (keys, 176), (page 3, 192), (page 6, 16 * count), (page 7, 200 * p),
        (stack - 464#64, 464)]
      [(page 6, 16 * count), (page 7, 200 * p), (stack - 464#64, 464)]

theorem as_tile_in_use : ∀ n ∈ [640, 976, 1344], ∀ count ∈ [4, 8], ∀ i, i < n / count →
    ∀ p, p ≤ count / 4 → as_tile_counts count n (count * i) p := by
  unfold as_tile_counts valid_n
  decide +kernel

theorem as_tile_separate (hm : fits mc) (hc : count ≤ 8) (h : as_tile_counts count n first p) :
    separate convention mc (page 1) stack [(page 2, 32 * n + 256), (keys, 176), (page 3, 192)]
      [(page 6, 16 * count), (page 7, 200 * p), (stack - 464#64, 464)] := by
  obtain ⟨hn, _, _⟩ := h
  unfold valid_n at hn
  rw [show keys = 0x3000c0#64 from rfl]
  regions

theorem as_tile_runs_of (h : as_tile_correct mc layout count) (hm : fits mc) (hc : count ≤ 8) :
    as_tile_runs mc layout count := fun n first p S K c hS hK ra _ =>
  returned hm (fits_table c.1) (fits_keys hK)
    (h _ _ _ _ _ n first p S K _ _ _ ra c (as_tile_separate hm hc c)) (start_tile hm c.1 hS hK)

theorem as_tile_quiet_of (h : as_tile_safe mc count) (hm : fits mc) (hc : count ≤ 8) :
    as_tile_quiet mc count := fun n first p c => h.elim fun _ h =>
  quiet_of hm fun ra => h _ _ _ _ _ n first p _ _ ra c (as_tile_separate hm hc c)

def sa_tile_counts (n first p : Nat) : Prop := valid_n n ∧ p ≤ 2 ∧ first % 8 = 0 ∧ first < n

def sa_tile_runs (mc : Bytes) (layout : Layout) : Prop :=
  ∀ n first p S K, sa_tile_counts n first p → operand S n → K.length = 176 →
    runs arm mc (table layout false n S K) (bytes_of round_constants ++ K) (tile_args n first p)
      (sa_tile_writes layout (page 6) (page 2) (page 7) stack n p) fun m _ m' =>
        holds_operand layout (B m' (page 2) (32 * n + 256)) S n ∧
          holds_terms layout (B m' (page 2) (32 * n + 256)) K false n ∧
          is_sa_tile n (aes_entry K) first S (B m' (page 6) 128) ∧
          permuted (memory_words (page 7) (25 * p) m) (memory_words (page 7) (25 * p) m')

def sa_tile_quiet (mc : Bytes) (layout : Layout) : Prop :=
  ∀ n first p, sa_tile_counts n first p →
    quiet arm mc (tile_args n first p)
      (sa_tile_reads layout (page 2) keys (page 3) n ++
        sa_tile_writes layout (page 6) (page 2) (page 7) stack n p)
      (sa_tile_writes layout (page 6) (page 2) (page 7) stack n p)

theorem sa_tile_in_use : ∀ n ∈ [640, 976, 1344], ∀ i, i < n / 8 → ∀ p, p ≤ 2 →
    sa_tile_counts n (8 * i) p := by
  unfold sa_tile_counts valid_n
  decide +kernel

theorem sa_tile_separate (hm : fits mc) (h : sa_tile_counts n first p) :
    separate convention mc (page 1) stack (sa_tile_reads layout (page 2) keys (page 3) n)
      (sa_tile_writes layout (page 6) (page 2) (page 7) stack n p) := by
  obtain ⟨hn, _, _⟩ := h
  unfold valid_n at hn
  rw [show keys = 0x3000c0#64 from rfl]
  cases layout <;> simp only [sa_tile_reads, sa_tile_writes] <;> regions

theorem sa_tile_runs_of (h : sa_tile_correct mc layout) (hm : fits mc) : sa_tile_runs mc layout :=
  fun n first p S K c hS hK ra _ =>
    returned hm (fits_table c.1) (fits_keys hK)
      (h _ _ _ _ _ n first p S K _ _ _ ra c (sa_tile_separate hm c)) (start_tile hm c.1 hS hK)

theorem sa_tile_quiet_of (h : sa_tile_safe mc layout) (hm : fits mc) : sa_tile_quiet mc layout :=
  fun n first p c => h.elim fun _ h =>
    quiet_of hm fun ra => h _ _ _ _ _ n first p _ _ ra c (sa_tile_separate hm c)

/-! ## Products with stored rows -/

def rows_as_counts (n stride : Nat) : Prop := valid_n n ∧ 2 * n ≤ stride ∧ stride ≤ 4096

def rows_as_runs (mc : Bytes) (layout : Layout) (k : Nat) : Prop :=
  ∀ n stride S, rows_as_counts n stride → operand S n →
    runs arm mc (table layout true n S []) [] [page 6, page 7, N stride, page 2, N n]
      ((page 6, 64) :: frame stack k) fun m _ m' =>
        is_as n (stored (B m (page 7) (4 * stride)) stride) 0 4 S (B m' (page 6) 64)

def rows_as_quiet (mc : Bytes) (k : Nat) : Prop :=
  ∀ n stride, rows_as_counts n stride →
    quiet arm mc [page 6, page 7, N stride, page 2, N n]
      ((page 7, 4 * stride) :: (page 2, 32 * n + 256) :: (page 6, 64) :: frame stack k)
      ((page 6, 64) :: frame stack k)

/-- The dimensions and the blocks of a row of `code/src/frodo/rows.rs`. -/
def shapes : List (Nat × Nat) := [(640, 8), (976, 12), (1344, 16)]

theorem rows_as_in_use : ∀ x ∈ shapes, rows_as_counts x.1 (168 * x.2) := by
  unfold rows_as_counts valid_n
  decide

theorem rows_as_separate (hm : fits mc) (hk : k = 0 ∨ k = 64) (h : rows_as_counts n stride) :
    separate convention mc (page 1) stack [(page 7, 4 * stride), (page 2, 32 * n + 256)]
      ((page 6, 64) :: frame stack k) := by
  obtain ⟨hn, _, _⟩ := h
  unfold valid_n at hn
  rcases hk with rfl | rfl <;>
    simp only [frame, reduceIte, Nat.reduceEqDiff] <;> regions

theorem rows_as_runs_of (h : rows_as_correct mc layout k) (hm : fits mc) (hk : k = 0 ∨ k = 64) :
    rows_as_runs mc layout k := fun n stride S c hS ra _ =>
  returned hm (fits_table c.1) (by decide)
    (h _ _ _ stride n _ S _ _ ra c (rows_as_separate hm hk c))
    ⟨rfl, hS.suits, start_operand hm c.1⟩

theorem rows_as_quiet_of (h : rows_as_safe mc k) (hm : fits mc) (hk : k = 0 ∨ k = 64) :
    rows_as_quiet mc k := fun n stride c => h.elim fun _ h =>
  quiet_of hm fun ra => h _ _ _ stride n _ _ ra c (rows_as_separate hm hk c)

def rows_sa_runs (mc : Bytes) (layout : Layout) : Prop :=
  ∀ stride first n count S, rows_sa_counts stride first n count → operand S n →
    runs arm mc (table layout false n S []) []
      [page 6, page 7, N stride, page 2 + N (32 * first), N n, N count] [(page 6, 16 * n)]
      fun m _ m' => adds_rows true n (stored (B m (page 7) (count * stride)) stride) first count S
        (B m (page 6) (16 * n)) (B m' (page 6) (16 * n))

def rows_sa_quiet (mc : Bytes) : Prop :=
  ∀ stride first n count, rows_sa_counts stride first n count →
    quiet arm mc [page 6, page 7, N stride, page 2 + N (32 * first), N n, N count]
      [(page 6, 16 * n), (page 7, count * stride), (page 2, 32 * n + 256)] [(page 6, 16 * n)]

/-- Rows are stored 16, 12 or 24 at a time, and fewer at the end. -/
theorem rows_sa_in_use : ∀ x ∈ shapes, ∀ batch ∈ [16, 12, 24], ∀ i, i < x.1 → i * batch < x.1 →
    rows_sa_counts (168 * x.2) (i * batch) x.1 (min batch (x.1 - i * batch)) := by
  unfold rows_sa_counts valid_n
  decide +kernel

theorem rows_sa_separate (hm : fits mc) (h : rows_sa_counts stride first n count) :
    separate convention mc (page 1) stack [(page 7, count * stride), (page 2, 32 * n + 256)]
      [(page 6, 16 * n)] := by
  obtain ⟨hn, _, _, _, h1, _, _, h2⟩ := h
  have := Nat.mul_le_mul h1 h2
  unfold valid_n at hn
  regions

theorem rows_sa_runs_of (h : rows_sa_correct mc layout) (hm : fits mc) : rows_sa_runs mc layout :=
  fun stride first n count S c hS ra _ =>
    returned hm (fits_table c.1) (by decide)
      (h _ _ _ stride first n count _ _ S _ _ ra c (rows_sa_separate hm c))
      ⟨rfl, rfl, hS.suits, start_operand hm c.1⟩

theorem rows_sa_quiet_of (h : rows_sa_safe mc) (hm : fits mc) : rows_sa_quiet mc :=
  fun stride first n count c => h.elim fun _ h =>
    quiet_of hm fun ra => h _ _ _ stride first n count _ _ ra c (rows_sa_separate hm c)

/-! ## Keccak -/

def squeeze_counts (stride blocks : Nat) : Prop :=
  1 ≤ blocks ∧ 168 * blocks ≤ stride ∧ stride ≤ 4096

def squeeze_runs (mc : Bytes) (L k : Nat) : Prop :=
  ∀ stride blocks, squeeze_counts stride blocks →
    runs arm mc (bytes_of round_constants) [] [page 6, N stride, page 7, N blocks, page 2]
      [(page 6, L * stride), (stack - .ofNat 64 k, k)] fun m _ m' => ∀ r, r < L →
        subrange (B m' (page 6) (L * stride)) (r * stride) (r * stride + 168 * blocks) =
          squeezed (group (memory_words (page 7) (25 * L) m) r) 168 (168 * blocks)

def squeeze_quiet (mc : Bytes) (L k : Nat) : Prop :=
  ∀ stride blocks, squeeze_counts stride blocks →
    quiet arm mc [page 6, N stride, page 7, N blocks, page 2]
      [(page 7, 200 * L), (page 2, 192), (page 6, L * stride), (stack - .ofNat 64 k, k)]
      [(page 6, L * stride), (stack - .ofNat 64 k, k)]

theorem squeeze_in_use : ∀ x ∈ shapes, squeeze_counts (168 * x.2) x.2 := by
  unfold squeeze_counts
  decide

theorem squeeze_separate (hm : fits mc) (hL : (L, k) ∈ [(2, 224), (3, 224), (4, 624)])
    (h : squeeze_counts stride blocks) :
    separate convention mc (page 1) stack [(page 7, 200 * L), (page 2, 192)]
      [(page 6, L * stride), (stack - .ofNat 64 k, k)] := by
  obtain ⟨_, _, _⟩ := h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hL
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hL <;> regions

theorem squeeze_runs_of (h : squeeze_correct mc L k) (hm : fits mc)
    (hL : (L, k) ∈ [(2, 224), (3, 224), (4, 624)]) : squeeze_runs mc L k :=
  fun stride blocks c ra _ =>
    returned hm (by decide +kernel) (by decide)
      (h _ _ _ stride blocks _ _ _ ra c (squeeze_separate hm hL c)) ⟨rfl, start_constants hm⟩

theorem squeeze_quiet_of (h : squeeze_safe mc L k) (hm : fits mc)
    (hL : (L, k) ∈ [(2, 224), (3, 224), (4, 624)]) : squeeze_quiet mc L k :=
  fun stride blocks c => h.elim fun _ h =>
    quiet_of hm fun ra => h _ _ _ stride blocks _ _ ra c (squeeze_separate hm hL c)

def keccak_runs (mc : Bytes) (k : Nat) : Prop :=
  runs arm mc (bytes_of round_constants) [] [page 6, page 2] [(page 6, 200), (stack - .ofNat 64 k, k)]
    fun m _ m' => memory_words (page 6) 25 m' = keccak_f (memory_words (page 6) 25 m)

def keccak_quiet (mc : Bytes) (k : Nat) : Prop :=
  quiet arm mc [page 6, page 2] [(page 2, 192), (page 6, 200), (stack - .ofNat 64 k, k)]
    [(page 6, 200), (stack - .ofNat 64 k, k)]

theorem keccak_separate (hm : fits mc) (hk : k = 128 ∨ k = 64) :
    separate convention mc (page 1) stack [(page 2, 192)] [(page 6, 200), (stack - .ofNat 64 k, k)] := by
  rcases hk with rfl | rfl <;> regions

theorem keccak_runs_of (h : keccak_correct mc k) (hm : fits mc) (hk : k = 128 ∨ k = 64) :
    keccak_runs mc k := fun ra _ =>
  returned hm (by decide +kernel) (by decide) (h _ _ _ _ _ ra (keccak_separate hm hk))
    ⟨rfl, start_constants hm⟩

theorem keccak_quiet_of (h : keccak_safe mc k) (hm : fits mc) (hk : k = 128 ∨ k = 64) :
    keccak_quiet mc k := h.elim fun _ h =>
  quiet_of hm fun ra => h _ _ _ _ ra (keccak_separate hm hk)

/-- With no state, the region of the states is apart from every region, at any address. -/
theorem no_states (a b : BitVec 64) (n : Nat) :
    no_overlap (a, 200 * 0) (b, n) ∧ no_overlap (b, n) (a, 200 * 0) := by
  simp [no_overlap]

end FrodoAsm.Witness.ArmCalls
