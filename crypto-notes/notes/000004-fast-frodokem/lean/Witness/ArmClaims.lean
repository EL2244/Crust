import Challenge
import Witness.Caller
import Proof.Model.Memory

/-!
# What the aarch64 claims give a caller

A claim that was weakened would keep its proof. So each claim is taken here as a hypothesis, and what
a caller needs is derived from it: the contract of `code/src/frodo/kernel.rs` or
`code/src/sha3/mod.rs` on slices that are apart, and one list of events for all calls that differ in
memory and in the registers that hold no argument.
-/

namespace FrodoAsm.Witness.ArmClaims

open FrodoAsm.Arm Spec.Arm Frodo Keccak Challenge.Arm Isa.Core Caller

/-- The `k` bytes of stack and the slices `ws` are apart from each other, the code and the slices
`ro`. -/
structure Apart (mc : List (BitVec 8)) (k : Nat) (ro ws : List Region) (pc sp : BitVec 64) :
    Prop where
  written : ((sp - N k, k) :: ws).Pairwise no_overlap
  read_only : ∀ r ∈ (sp - N k, k) :: ws, ∀ q ∈ (pc, mc.length) :: ro, no_overlap q r

/-- From a memory in `pre`, `post` relates the memory before a call to the memory after it. -/
def Computes (mc : List (BitVec 8)) (args : List (BitVec 64)) (k : Nat) (ro ws : List Region)
    (pre : Memory → Prop) (post : Memory → Memory → Prop) : Prop :=
  ∀ pc sp ra s, Call arm mc args pc sp ra s → Apart mc k ro ws pc sp → pre s.mem →
    Returns arm ((sp - N k, k) :: ws) sp ra (fun t _ => post s.mem t.mem) s

/-- All calls have the same events, which are inside the stack and the slices. -/
def Oblivious (mc : List (BitVec 8)) (args : List (BitVec 64)) (k : Nat) (ro ws : List Region) :
    Prop :=
  ∀ pc sp ra, Apart mc k ro ws pc sp → ∃ E, ∀ s, Call arm mc args pc sp ra s →
    Returns arm ((sp - N k, k) :: ws) sp ra (fun _ es => es = E ∧
      inbounds es ((sp - N k, k) :: (ro ++ ws)) ((sp - N k, k) :: ws)) s

theorem no_slot (sp : BitVec 64) (r : Region) : no_overlap (sp, convention.pop) r :=
  fun _ h => nomatch h

attribute [local irreducible] call_correct call_safe

local macro "names" : tactic => `(tactic| try simp only [tile_pre, suits, sa_tile_reads,
  sa_tile_writes, frame, rows_sa_counts, reduceIte, Nat.reduceEqDiff])

local macro "unfold_lists" : tactic => `(tactic| (
  names
  try simp only [separate, List.pairwise_cons, List.forall_mem_cons, List.Pairwise.nil,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and, no_slot]))

/-- Gives the statement `h` its hypotheses on counts and regions. -/
local macro "apart " a:ident h:ident : tactic => `(tactic| (
  obtain ⟨hw, hr⟩ := $a
  simp only [List.pairwise_cons, List.forall_mem_cons, and_assoc] at hw hr
  parts hw
  parts hr
  repeat specialize $h (by unfold_lists; hypothesis)))

/-- `Computes`, from the claim at the memory of the state `s`. -/
local macro "computes " pc:ident sp:ident ra:ident s:ident " from " h:term : tactic => `(tactic| (
  intro $pc $sp $ra $s c a hp
  try dsimp only at hp
  parts hp
  have h := $h
  apart a h
  refine (returns_of_correct arm_served h c (by unfold_lists; hypothesis)).imp
    (by names; within) fun t _ hq => ?_
  try dsimp only at hq ⊢
  parts hq
  (repeat' with_reducible apply And.intro) <;> known))

/-- `Oblivious`, from the claim `h` at the arguments that `g` gives it. -/
local macro "oblivious " h:ident " at " g:term : tactic => `(tactic| (
  obtain ⟨f, h⟩ := $h
  intro pc sp ra a
  have h := $g h pc sp ra
  apart a h
  refine ⟨_, fun s c => (returns_of_safe arm_served h c).imp (by names; within)
    fun _ _ ⟨e, hb⟩ => ⟨e, inbounds_within hb (List.forall_mem_cons.2 ⟨.inl rfl, fun r hr =>
      .inr (?_ : Within _ r)⟩) (by names; within)⟩⟩
  revert r
  names
  within))

variable {x out tab rk st rc a rows : BitVec 64} {len n first p stride count blocks : Nat}
  {g : List (BitVec 8)} {col : Bool}

/-! ## `sample` -/

theorem of_sample_correct (h : FRODO_SAMPLE_SUBROUTINE_CORRECT)
    (h0 : 0 < len) (h1 : len % 128 = 0) :
    Computes (entry frodo_sample_mc)
      [x, N len, tab] 0
      [(tab, 24)] [(x, len)]
      (fun m => ∀ i, i < 12 → word (B m tab 24) i ≤ 32767)
      (fun m m' => samples (B m tab 24) (B m x len) (B m' x len)) := by
  computes pc sp ra s from
    h x tab len (B s.mem x len) (B s.mem tab 24) pc sp ra

theorem of_sample_safe (h : FRODO_SAMPLE_SUBROUTINE_SAFE)
    (h0 : 0 < len) (h1 : len % 128 = 0) :
    Oblivious (entry frodo_sample_mc)
      [x, N len, tab] 0
      [(tab, 24)] [(x, len)] := by
  oblivious h at fun h => h x tab len

/-! ## `prepare`, layout `Dot` -/

theorem of_prep_dot_correct (h : FRODO_PREP_DOT_SUBROUTINE_CORRECT)
    (hn : valid_n n) :
    Computes (entry frodo_prep_dot_mc)
      [tab, a, rk, N n, if col then 65536#64 else 1#64] 0
      [(a, 16 * n), (rk, 176)] [(tab, 32 * n + 256)]
      (fun m => all_small (B m a (16 * n)))
      (fun m m' => holds_operand .Dot (B m' tab (32 * n + 256)) (B m a (16 * n)) n ∧
        holds_terms .Dot (B m' tab (32 * n + 256)) (B m rk 176) col n) := by
  computes pc sp ra s from
    h tab a rk n col (B s.mem a (16 * n)) (B s.mem rk 176) pc sp ra

theorem of_prep_dot_safe (h : FRODO_PREP_DOT_SUBROUTINE_SAFE)
    (hn : valid_n n) :
    Oblivious (entry frodo_prep_dot_mc)
      [tab, a, rk, N n, if col then 65536#64 else 1#64] 0
      [(a, 16 * n), (rk, 176)] [(tab, 32 * n + 256)] := by
  oblivious h at fun h => h tab a rk (if col then 65536#64 else 1#64) n

/-! ## `prepare`, layout `Mla` -/

theorem of_prep_mla_correct (h : FRODO_PREP_MLA_SUBROUTINE_CORRECT)
    (hn : valid_n n) :
    Computes (entry frodo_prep_mla_mc)
      [tab, a, rk, N n, if col then 65536#64 else 1#64] 0
      [(a, 16 * n), (rk, 176)] [(tab, 32 * n + 256)]
      (fun m => all_small (B m a (16 * n)))
      (fun m m' => holds_operand .Mla (B m' tab (32 * n + 256)) (B m a (16 * n)) n ∧
        holds_terms .Mla (B m' tab (32 * n + 256)) (B m rk 176) col n) := by
  computes pc sp ra s from
    h tab a rk n col (B s.mem a (16 * n)) (B s.mem rk 176) pc sp ra

theorem of_prep_mla_safe (h : FRODO_PREP_MLA_SUBROUTINE_SAFE)
    (hn : valid_n n) :
    Oblivious (entry frodo_prep_mla_mc)
      [tab, a, rk, N n, if col then 65536#64 else 1#64] 0
      [(a, 16 * n), (rk, 176)] [(tab, 32 * n + 256)] := by
  oblivious h at fun h => h tab a rk (if col then 65536#64 else 1#64) n

/-! ## `sa_tile`, layout `Dot` -/

theorem of_sa_dot_correct (h : FRODO_SA_DOT_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : first % 8 = 0) (h1 : first < n) (hp : p ≤ 2) :
    Computes (entry frodo_sa_dot_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(rk, 176), (rc, 192)] [(out, 128), (tab, 32 * n + 256), (st, 200 * p)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ memory_words rc 24 m = round_constants ∧
        holds_operand .Dot (B m tab (32 * n + 256)) g n ∧
        holds_terms .Dot (B m tab (32 * n + 256)) (B m rk 176) false n)
      (fun m m' => holds_operand .Dot (B m' tab (32 * n + 256)) g n ∧
        holds_terms .Dot (B m' tab (32 * n + 256)) (B m rk 176) false n ∧
        is_sa_tile n (aes_entry (B m rk 176)) first g (B m' out 128) ∧
        permuted (memory_words st (25 * p) m) (memory_words st (25 * p) m')) := by
  computes pc sp ra s from
    h out tab rk st rc n first p g (B s.mem rk 176)
      (memory_words st (25 * p) s.mem) pc sp ra

theorem of_sa_dot_safe (h : FRODO_SA_DOT_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : first % 8 = 0) (h1 : first < n) (hp : p ≤ 2) :
    Oblivious (entry frodo_sa_dot_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(rk, 176), (rc, 192)] [(out, 128), (tab, 32 * n + 256), (st, 200 * p)] := by
  oblivious h at fun h => h out tab rk st rc n first p

/-! ## `sa_tile`, layout `Mla` -/

theorem of_sa_mla_correct (h : FRODO_SA_MLA_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : first % 8 = 0) (h1 : first < n) (hp : p ≤ 2) :
    Computes (entry frodo_sa_mla_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(tab, 32 * n + 256), (rk, 176), (rc, 192)] [(out, 128), (st, 200 * p)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ memory_words rc 24 m = round_constants ∧
        holds_operand .Mla (B m tab (32 * n + 256)) g n ∧
        holds_terms .Mla (B m tab (32 * n + 256)) (B m rk 176) false n)
      (fun m m' => holds_operand .Mla (B m' tab (32 * n + 256)) g n ∧
        holds_terms .Mla (B m' tab (32 * n + 256)) (B m rk 176) false n ∧
        is_sa_tile n (aes_entry (B m rk 176)) first g (B m' out 128) ∧
        permuted (memory_words st (25 * p) m) (memory_words st (25 * p) m')) := by
  computes pc sp ra s from
    h out tab rk st rc n first p g (B s.mem rk 176)
      (memory_words st (25 * p) s.mem) pc sp ra

theorem of_sa_mla_safe (h : FRODO_SA_MLA_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : first % 8 = 0) (h1 : first < n) (hp : p ≤ 2) :
    Oblivious (entry frodo_sa_mla_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(tab, 32 * n + 256), (rk, 176), (rc, 192)] [(out, 128), (st, 200 * p)] := by
  oblivious h at fun h => h out tab rk st rc n first p

/-! ## `as_tile`, layout `Dot` -/

theorem of_as_dot_correct (h : FRODO_AS_DOT_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : first + 4 ≤ n) (hp : p ≤ 1) :
    Computes (entry frodo_as_dot_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(tab, 32 * n + 256), (rk, 176), (rc, 192)] [(out, 64), (st, 200 * p)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ memory_words rc 24 m = round_constants ∧
        holds_operand .Dot (B m tab (32 * n + 256)) g n ∧
        holds_terms .Dot (B m tab (32 * n + 256)) (B m rk 176) true n)
      (fun m m' => is_as n (aes_entry (B m rk 176)) first 4 g (B m' out 64) ∧
        permuted (memory_words st (25 * p) m) (memory_words st (25 * p) m')) := by
  computes pc sp ra s from
    h out tab rk st rc n first p g (B s.mem rk 176)
      (memory_words st (25 * p) s.mem) pc sp ra

theorem of_as_dot_safe (h : FRODO_AS_DOT_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : first + 4 ≤ n) (hp : p ≤ 1) :
    Oblivious (entry frodo_as_dot_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(tab, 32 * n + 256), (rk, 176), (rc, 192)] [(out, 64), (st, 200 * p)] := by
  oblivious h at fun h => h out tab rk st rc n first p

/-! ## `as_tile`, layout `Mla` -/

theorem of_as_mla_correct (h : FRODO_AS_MLA_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : first + 8 ≤ n) (hp : p ≤ 2) :
    Computes (entry frodo_as_mla_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(tab, 32 * n + 256), (rk, 176), (rc, 192)] [(out, 128), (st, 200 * p)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ memory_words rc 24 m = round_constants ∧
        holds_operand .Mla (B m tab (32 * n + 256)) g n ∧
        holds_terms .Mla (B m tab (32 * n + 256)) (B m rk 176) true n)
      (fun m m' => is_as n (aes_entry (B m rk 176)) first 8 g (B m' out 128) ∧
        permuted (memory_words st (25 * p) m) (memory_words st (25 * p) m')) := by
  computes pc sp ra s from
    h out tab rk st rc n first p g (B s.mem rk 176)
      (memory_words st (25 * p) s.mem) pc sp ra

theorem of_as_mla_safe (h : FRODO_AS_MLA_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : first + 8 ≤ n) (hp : p ≤ 2) :
    Oblivious (entry frodo_as_mla_mc)
      [out, tab, rk, N n, N first, st, N p, rc] 464
      [(tab, 32 * n + 256), (rk, 176), (rc, 192)] [(out, 128), (st, 200 * p)] := by
  oblivious h at fun h => h out tab rk st rc n first p

/-! ## `table_rows_as`, layout `Dot` -/

theorem of_rows_as_dot_correct (h : FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : 2 * n ≤ stride) (h1 : stride ≤ 4096) :
    Computes (entry frodo_rows_as_dot_mc)
      [out, rows, N stride, tab, N n] 64
      [(rows, 4 * stride), (tab, 32 * n + 256)] [(out, 64)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ holds_operand .Dot (B m tab (32 * n + 256)) g n)
      (fun m m' => is_as n (stored (B m rows (4 * stride)) stride) 0 4 g (B m' out 64)) := by
  computes pc sp ra s from
    h out rows tab stride n (B s.mem rows (4 * stride)) g pc sp ra

theorem of_rows_as_dot_safe (h : FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : 2 * n ≤ stride) (h1 : stride ≤ 4096) :
    Oblivious (entry frodo_rows_as_dot_mc)
      [out, rows, N stride, tab, N n] 64
      [(rows, 4 * stride), (tab, 32 * n + 256)] [(out, 64)] := by
  oblivious h at fun h => h out rows tab stride n

/-! ## `table_rows_as`, layout `Mla` -/

theorem of_rows_as_mla_correct (h : FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : 2 * n ≤ stride) (h1 : stride ≤ 4096) :
    Computes (entry frodo_rows_as_mla_mc)
      [out, rows, N stride, tab, N n] 0
      [(rows, 4 * stride), (tab, 32 * n + 256)] [(out, 64)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ holds_operand .Mla (B m tab (32 * n + 256)) g n)
      (fun m m' => is_as n (stored (B m rows (4 * stride)) stride) 0 4 g (B m' out 64)) := by
  computes pc sp ra s from
    h out rows tab stride n (B s.mem rows (4 * stride)) g pc sp ra

theorem of_rows_as_mla_safe (h : FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : 2 * n ≤ stride) (h1 : stride ≤ 4096) :
    Oblivious (entry frodo_rows_as_mla_mc)
      [out, rows, N stride, tab, N n] 0
      [(rows, 4 * stride), (tab, 32 * n + 256)] [(out, 64)] := by
  oblivious h at fun h => h out rows tab stride n

/-! ## `table_rows_sa`, layout `Dot` -/

theorem of_rows_sa_dot_correct (h : FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : first % 4 = 0) (h1 : count % 4 = 0) (h2 : 4 ≤ count) (h3 : count ≤ 24)
    (h4 : first + count ≤ n) (h5 : 2 * n ≤ stride) (h6 : stride ≤ 4096) :
    Computes (entry frodo_rows_sa_dot_mc)
      [out, rows, N stride, tab + N (32 * first), N n, N count] 0
      [(rows, count * stride), (tab, 32 * n + 256)] [(out, 16 * n)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ holds_operand .Dot (B m tab (32 * n + 256)) g n)
      (fun m m' => adds_rows true n (stored (B m rows (count * stride)) stride) first count g
        (B m out (16 * n)) (B m' out (16 * n))) := by
  computes pc sp ra s from
    h out rows tab stride first n count (B s.mem out (16 * n))
      (B s.mem rows (count * stride)) g pc sp ra

theorem of_rows_sa_dot_safe (h : FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : first % 4 = 0) (h1 : count % 4 = 0) (h2 : 4 ≤ count) (h3 : count ≤ 24)
    (h4 : first + count ≤ n) (h5 : 2 * n ≤ stride) (h6 : stride ≤ 4096) :
    Oblivious (entry frodo_rows_sa_dot_mc)
      [out, rows, N stride, tab + N (32 * first), N n, N count] 0
      [(rows, count * stride), (tab, 32 * n + 256)] [(out, 16 * n)] := by
  oblivious h at fun h => h out rows tab stride first n count

/-! ## `table_rows_sa`, layout `Mla` -/

theorem of_rows_sa_mla_correct (h : FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT)
    (hn : valid_n n) (h0 : first % 4 = 0) (h1 : count % 4 = 0) (h2 : 4 ≤ count) (h3 : count ≤ 24)
    (h4 : first + count ≤ n) (h5 : 2 * n ≤ stride) (h6 : stride ≤ 4096) :
    Computes (entry frodo_rows_sa_mla_mc)
      [out, rows, N stride, tab + N (32 * first), N n, N count] 0
      [(rows, count * stride), (tab, 32 * n + 256)] [(out, 16 * n)]
      (fun m => g.length = 16 * n ∧ all_small g ∧ holds_operand .Mla (B m tab (32 * n + 256)) g n)
      (fun m m' => adds_rows true n (stored (B m rows (count * stride)) stride) first count g
        (B m out (16 * n)) (B m' out (16 * n))) := by
  computes pc sp ra s from
    h out rows tab stride first n count (B s.mem out (16 * n))
      (B s.mem rows (count * stride)) g pc sp ra

theorem of_rows_sa_mla_safe (h : FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE)
    (hn : valid_n n) (h0 : first % 4 = 0) (h1 : count % 4 = 0) (h2 : 4 ≤ count) (h3 : count ≤ 24)
    (h4 : first + count ≤ n) (h5 : 2 * n ≤ stride) (h6 : stride ≤ 4096) :
    Oblivious (entry frodo_rows_sa_mla_mc)
      [out, rows, N stride, tab + N (32 * first), N n, N count] 0
      [(rows, count * stride), (tab, 32 * n + 256)] [(out, 16 * n)] := by
  oblivious h at fun h => h out rows tab stride first n count

/-! ## `squeeze_rows`, 2 states -/

theorem of_squeeze2_correct (h : FRODO_SQUEEZE2_SUBROUTINE_CORRECT)
    (h0 : 1 ≤ blocks) (h1 : 168 * blocks ≤ stride) (h2 : stride ≤ 4096) :
    Computes (entry frodo_squeeze2_mc)
      [out, N stride, st, N blocks, rc] 224
      [(st, 400), (rc, 192)] [(out, 2 * stride)]
      (fun m => memory_words rc 24 m = round_constants)
      (fun m m' => ∀ r, r < 2 →
        subrange (B m' out (2 * stride)) (r * stride) (r * stride + 168 * blocks) =
          squeezed (group (memory_words st 50 m) r) 168 (168 * blocks)) := by
  computes pc sp ra s from
    h out st rc stride blocks (memory_words st 50 s.mem) pc sp ra

theorem of_squeeze2_safe (h : FRODO_SQUEEZE2_SUBROUTINE_SAFE)
    (h0 : 1 ≤ blocks) (h1 : 168 * blocks ≤ stride) (h2 : stride ≤ 4096) :
    Oblivious (entry frodo_squeeze2_mc)
      [out, N stride, st, N blocks, rc] 224
      [(st, 400), (rc, 192)] [(out, 2 * stride)] := by
  oblivious h at fun h => h out st rc stride blocks

/-! ## `squeeze_rows`, 3 states -/

theorem of_squeeze3_correct (h : FRODO_SQUEEZE3_SUBROUTINE_CORRECT)
    (h0 : 1 ≤ blocks) (h1 : 168 * blocks ≤ stride) (h2 : stride ≤ 4096) :
    Computes (entry frodo_squeeze3_mc)
      [out, N stride, st, N blocks, rc] 224
      [(st, 600), (rc, 192)] [(out, 3 * stride)]
      (fun m => memory_words rc 24 m = round_constants)
      (fun m m' => ∀ r, r < 3 →
        subrange (B m' out (3 * stride)) (r * stride) (r * stride + 168 * blocks) =
          squeezed (group (memory_words st 75 m) r) 168 (168 * blocks)) := by
  computes pc sp ra s from
    h out st rc stride blocks (memory_words st 75 s.mem) pc sp ra

theorem of_squeeze3_safe (h : FRODO_SQUEEZE3_SUBROUTINE_SAFE)
    (h0 : 1 ≤ blocks) (h1 : 168 * blocks ≤ stride) (h2 : stride ≤ 4096) :
    Oblivious (entry frodo_squeeze3_mc)
      [out, N stride, st, N blocks, rc] 224
      [(st, 600), (rc, 192)] [(out, 3 * stride)] := by
  oblivious h at fun h => h out st rc stride blocks

/-! ## `squeeze_rows`, 4 states -/

theorem of_squeeze4_correct (h : FRODO_SQUEEZE4_SUBROUTINE_CORRECT)
    (h0 : 1 ≤ blocks) (h1 : 168 * blocks ≤ stride) (h2 : stride ≤ 4096) :
    Computes (entry frodo_squeeze4_mc)
      [out, N stride, st, N blocks, rc] 624
      [(st, 800), (rc, 192)] [(out, 4 * stride)]
      (fun m => memory_words rc 24 m = round_constants)
      (fun m m' => ∀ r, r < 4 →
        subrange (B m' out (4 * stride)) (r * stride) (r * stride + 168 * blocks) =
          squeezed (group (memory_words st 100 m) r) 168 (168 * blocks)) := by
  computes pc sp ra s from
    h out st rc stride blocks (memory_words st 100 s.mem) pc sp ra

theorem of_squeeze4_safe (h : FRODO_SQUEEZE4_SUBROUTINE_SAFE)
    (h0 : 1 ≤ blocks) (h1 : 168 * blocks ≤ stride) (h2 : stride ≤ 4096) :
    Oblivious (entry frodo_squeeze4_mc)
      [out, N stride, st, N blocks, rc] 624
      [(st, 800), (rc, 192)] [(out, 4 * stride)] := by
  oblivious h at fun h => h out st rc stride blocks

/-! ## `kernel_permute`, variant `scalar` -/

theorem of_keccak_f1600_x1_scalar_correct (h : SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT) :
    Computes (entry sha3_keccak_f1600_x1_scalar_mc)
      [a, rc] 128
      [(rc, 192)] [(a, 200)]
      (fun m => memory_words rc 24 m = round_constants)
      (fun m m' => memory_words a 25 m' = keccak_f (memory_words a 25 m)) := by
  computes pc sp ra s from
    h a rc (memory_words a 25 s.mem) pc sp ra

theorem of_keccak_f1600_x1_scalar_safe (h : SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE) :
    Oblivious (entry sha3_keccak_f1600_x1_scalar_mc)
      [a, rc] 128
      [(rc, 192)] [(a, 200)] := by
  oblivious h at fun h => h a rc

/-! ## `kernel_permute`, variant `sha3` -/

theorem of_keccak_f1600_x1_sha3_correct (h : SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT) :
    Computes (entry sha3_keccak_f1600_x1_sha3_mc)
      [a, rc] 64
      [(rc, 192)] [(a, 200)]
      (fun m => memory_words rc 24 m = round_constants)
      (fun m m' => memory_words a 25 m' = keccak_f (memory_words a 25 m)) := by
  computes pc sp ra s from
    h a rc (memory_words a 25 s.mem) pc sp ra

theorem of_keccak_f1600_x1_sha3_safe (h : SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE) :
    Oblivious (entry sha3_keccak_f1600_x1_sha3_mc)
      [a, rc] 64
      [(rc, 192)] [(a, 200)] := by
  oblivious h at fun h => h a rc

end FrodoAsm.Witness.ArmClaims
