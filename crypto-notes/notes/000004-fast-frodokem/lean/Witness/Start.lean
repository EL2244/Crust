import Proof.Frodo.Mem
import Proof.Model.Memory
import Witness.Caller

/-!
# The state of a call

A statement whose hypotheses no state meets is true of any code. `start` is a state at a call, at
one layout of addresses, and `runs` and `quiet` say what follows for it from a statement of
correctness and from one of safety.
-/

namespace FrodoAsm.Witness.Start

open Keccak Frodo Isa.Core Caller

/-- The address of page `i` of `2 ^ 20` bytes. -/
def page (i : Nat) : BitVec 64 := BitVec.ofNat 64 (i * 2 ^ 20)

/-- The stack pointer, near the end of page 4. -/
def stack : BitVec 64 := 0x4ffff0#64

/-- The memory with the bytes `l` from `a`. -/
def put (a : BitVec 64) (l : List (BitVec 8)) : Memory → Memory := store_list a l.length l

/-- The state `s` at a call of the code `mc` in page 1, with the tables `T` and `U` in pages 2 and
3, the arguments in their registers, and the return address at the stack pointer and in the link
register, if there is one. All else is as in `s`. -/
def start (p : Cpu) (mc T U : List (BitVec 8)) (args : List (BitVec 64)) (ra : BitVec 64)
    (s : State) : State where
  rip := page 1
  reg l :=
    if l = p.sp then stack else if p.link = some l then ra
    else ((p.args.zip args).lookup l).getD (s.reg l)
  mem := put (page 1) mc (put (page 2) T (put (page 3) U (store64 stack ra s.mem)))

/-- From any state, a call returns with `post` of the memory before it and of the registers and the
memory after it. -/
def runs (p : Cpu) (mc T U : List (BitVec 8)) (args : List (BitVec 64)) (ws : List Region)
    (post : Memory → (Loc → BitVec 64) → Memory → Prop) : Prop :=
  ∀ ra s, Returns p ws stack ra (fun t _ => post (start p mc T U args ra s).mem t.reg t.mem)
    (start p mc T U args ra s)

/-- From any state, a call has the same events. Its loads are in `rr` or of the return address, and
its stores are in `ws`. -/
def quiet (p : Cpu) (mc : List (BitVec 8)) (args : List (BitVec 64)) (rr ws : List Region) : Prop :=
  ∀ ra, ∃ evs, inbounds evs ((stack, p.pop.toNat) :: rr) ws ∧
    ∀ s, Returns p ws stack ra (fun _ es => es = evs) (start p mc [] [] args ra s)

/-- The code or table fits its page. -/
abbrev fits (l : List (BitVec 8)) : Prop := l.length ≤ 2 ^ 20

variable {p : Cpu} {c : Convention} {mc T U : List (BitVec 8)} {args : List (BitVec 64)}
  {ra : BitVec 64} {s : State}

theorem outside {a b : BitVec 64} {k l : Nat}
    (h : a.toNat + k ≤ b.toNat ∧ b.toNat + l ≤ 2 ^ 64 ∨
      b.toNat + l ≤ a.toNat ∧ a.toNat + k ≤ 2 ^ 64) : no_overlap (a, k) (b, l) := by
  intro i hi j hj he
  have he := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hi hj he
  omega

/-- Closes `no_overlap` and `separate` at these addresses, from bounds on the lengths. -/
scoped macro "regions" : tactic => `(tactic| (
  try simp only [separate, X86.convention, Arm.convention, List.forall_mem_cons, List.pairwise_cons, List.Pairwise.nil,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and]
  repeat' apply And.intro
  all_goals
    apply outside
    simp only [page, stack, BitVec.reduceSub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul,
      Nat.reduceMod]
    first | (left; omega) | (right; omega)))

theorem read_put (a : BitVec 64) (l : List (BitVec 8)) (m : Memory) (h : fits l) :
    load_list a l.length (put a l m) = l := by
  have hn := le_value_le_bytes l.length (le_value l)
  rw [le_bytes_le_value] at hn
  refine (load_list_def _ _ _).trans ?_
  show le_bytes _ (load_nat a _ (store_nat a _ (le_value l) m)) = l
  rw [load_store_same _ _ _ _ (by omega), ← hn, le_bytes_le_value]

theorem read_put_outside {a b : BitVec 64} {k : Nat} {l : List (BitVec 8)} (m : Memory)
    (h : no_overlap (a, k) (b, l.length)) : load_nat a k (put b l m) = load_nat a k m :=
  load_store_nat_of_no_overlap _ _ _ _ _ _ h

/-- The memory of a call is that of `s` but for the code, the tables and the return address. -/
theorem start_data (a : BitVec 64)
    (h : ∀ r ∈ [(page 1, mc.length), (page 2, T.length), (page 3, U.length), (stack, 8)],
      no_overlap (a, 1) r) : (start p mc T U args ra s).mem a = s.mem a := by
  have h1 : load_nat a 1 (start p mc T U args ra s).mem = load_nat a 1 s.mem := by
    show load_nat _ _ (put _ _ (put _ _ (put _ _ (store_nat stack 8 _ _)))) = _
    rw [read_put_outside _ (h _ (by simp)), read_put_outside _ (h _ (by simp)),
      read_put_outside _ (h _ (by simp)),
      load_store_nat_of_no_overlap _ _ _ _ _ _ (h _ (by simp))]
  apply BitVec.eq_of_toNat_eq
  simpa [load_nat_succ, load_nat_zero] using h1

theorem start_first (hm : fits mc) (hT : fits T) :
    load_list (page 2) T.length (start p mc T U args ra s).mem = T := by
  refine (load_list_def _ _ _).trans ?_
  show le_bytes _ (load_nat _ _ (put _ _ _)) = _
  rw [read_put_outside _ (by regions)]
  exact (load_list_def ..).symm.trans (read_put _ _ _ hT)

theorem start_second (hm : fits mc) (hT : fits T) (hU : fits U) :
    load_list (page 3) U.length (start p mc T U args ra s).mem = U := by
  refine (load_list_def _ _ _).trans ?_
  show le_bytes _ (load_nat _ _ (put _ _ (put _ _ _))) = _
  rw [read_put_outside _ (by regions), read_put_outside _ (by regions)]
  exact (load_list_def ..).symm.trans (read_put _ _ _ hU)

/-- `start` has what every statement asks of the registers, the code and the return address. -/
theorem start_called (hp : p = x86 ∨ p = arm) (ha : args.length ≤ p.args.length) (hm : fits mc)
    (hT : fits T) (hU : fits U) : Call p mc args (page 1) stack ra (start p mc T U args ra s) := by
  refine ⟨read_put _ _ _ hm, ?_, rfl, ite_eq_left rfl, ?_, ?_⟩ <;> obtain rfl | rfl := hp
  · decide
  · decide
  · show BitVec.ofNat 64 (load_nat _ _ (put _ _ (put _ _ (put _ _ _)))) = _
    rw [read_put_outside _ (by regions), read_put_outside _ (by regions),
      read_put_outside _ (by regions)]
    exact load_store_bits (n := 64) _ _ _ rfl (by decide)
  · rfl
  all_goals
    rcases args with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      first | rfl | exact absurd ha (by simp [x86, arm])

/-- One of the two processors, with its convention. -/
abbrev known (c : Convention) (p : Cpu) : Prop :=
  c = X86.convention ∧ p = x86 ∨ c = Arm.convention ∧ p = arm

theorem known.serves (h : known c p) : Serves c p := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact x86_served
  · exact arm_served

theorem runs_of_correct {ws pre post} (hc : known c p) (ha : args.length ≤ p.args.length)
    (hm : fits mc) (hT : fits T) (hU : fits U)
    (h : call_correct c mc (page 1) stack ra args ws pre post)
    (hp : pre (start p mc T U args ra s).mem) :
    Returns p ws stack ra (fun t _ => post t.reg t.mem) (start p mc T U args ra s) :=
  returns_of_correct hc.serves h (start_called (hc.imp (·.2) (·.2)) ha hm hT hU) hp

theorem quiet_of_safe {rr ws} {f : BitVec 64 → List Event} (hc : known c p)
    (ha : args.length ≤ p.args.length) (hm : fits mc)
    (h : ∀ ra, call_safe c mc (page 1) stack ra args rr ws (f ra)) : quiet p mc args rr ws := by
  intro ra
  have run (s : State) := returns_of_safe hc.serves (h ra)
    (start_called (T := []) (U := []) (s := s) (hc.imp (·.2) (·.2)) ha hm (by decide) (by decide))
  refine ⟨f ra, ?_, fun s => (run s).imp within_self fun _ _ h => h.1⟩
  obtain ⟨_, _, _, _, _, _, _, _, rfl, h⟩ := run ⟨fun _ => 0, fun _ => 0, 0⟩ fun _ _ => 0
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hc <;> exact h

/-! ## Tables of words -/

/-- The bytes of a list of words. -/
def bytes_of (l : List (BitVec 64)) : List (BitVec 8) :=
  l.flatMap fun w => le_bytes 8 w.toNat

theorem words_of_bytes {a : BitVec 64} {m : Memory} {l : List (BitVec 64)} {k : Nat}
    (h : load_list a (bytes_of l).length m = bytes_of l)
    (hl : (bytes_of l).length = 8 * k ∧
      ((List.range k).map fun i => le64_at (bytes_of l) (8 * i)) = l) :
    memory_words a k m = l := by
  rw [← hl.2, ← h, hl.1, memory_words_def]
  exact List.map_congr_left fun i hi =>
    (le64_at_load_list a m (by have := List.mem_range.1 hi; omega)).symm

theorem start_constants (hm : fits mc) :
    memory_words (page 2) 24 (start p mc (bytes_of round_constants) U args ra s).mem =
      round_constants :=
  words_of_bytes (start_first hm (by decide +kernel)) (by decide +kernel)

end FrodoAsm.Witness.Start
