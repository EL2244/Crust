import Witness.Join.Controls
/-! # The calling convention and the side conditions of `Joined`, clause by clause -/
namespace PQ.Join.Controls
open Isa hiding Val
open Isa.Core Isa.X86
open NistP.Edge (Outside Val Ptr Cell)

def one (c : Cell) (writable := true) (past := 0) : NistP.Edge.Mem := #[⟨#[c], writable, 1, none, past⟩]

/-! ## Memory -/

theorem other_byte : ¬(place []).Holds (one (.byte 1)) fun _ => 0 := fun h => absurd (show (0 : Byte) = 1 from h 0 0) (by decide)

theorem other_address : ¬(place []).Holds (one (.part (.ptr ⟨0, 0, 1, 1⟩) 0)) fun _ => 0 :=
  fun h => absurd (show (0 : Byte) = byteOf [.ofNat 64 (4096 + 1)] 0 from h 0 0) (by decide)

theorem other_function : ¬Frame.Holds { place [] with fn _ := 1 } (one (.part (.fn "f") 0)) fun _ => 0 :=
  fun h => absurd (show (0 : Byte) = byteOf [1] 0 from h 0 0) (by decide)

theorem any_contents (ρ : Frame) (M) : ρ.Holds (one .unset) M
  | 0, 0 | 0, _ + 1 | _ + 1, _ => trivial

/-! ## Calls -/

def top : Nat := 2 ^ 64 - 2 ^ 32 - 2
def high (a64 : Bool) : Frame := ⟨⟨fun _ => none, fun _ => .ofNat 64 top⟩, fun _ => top, fun _ => 0, .ofNat 64 (top - 46 + if a64 then 0 else 8), 0⟩

/-- A call at the highest addresses, where constant data and a block that is only read overlap at an even address, the stack pointer has the least
alignment, and the other registers hold anything. -/
theorem anywhere (a64 : Bool) (r : Loc → W) : ∃ s, (high a64).Calls a64 ⟨[], [⟨2, 1, [0]⟩], []⟩ #[⟨#[.unset], false, 2, none, 0⟩] 0 [] s ∧
    ∀ l, l ≠ (Frame.abi a64).sp → l ≠ (if a64 then A64.link else Loc.mxcsr) → s.reg l = r l := by
  have spots {w a} (e : (high a64).spot a64 ⟨[], [⟨2, 1, [0]⟩], []⟩ #[⟨#[.unset], false, 2, none, 0⟩] w = some a) :
      w = .stack ∧ a = ((high a64).sp.toNat - 512, 512, true) ∨ a = ((high a64).sp.toNat, 8, false) ∨ a = (top, 1, false) := by
    rcases w with _ | _ | (_ | _) | (_ | _) <;> simp [Frame.spot] at e <;> simp [← e, high, top]
  refine ⟨⟨fun l => if l = (Frame.abi a64).sp then (high a64).sp else if l = (if a64 then A64.link else Loc.mxcsr) then (if a64 then 0 else 0x1fbf) else r l,
    fun _ => 0, _⟩, ⟨by simp [Loaded], fun w a e => ?_, fun w w' a a' ne e e' wr => ?_, fun b x e => ?_, fun j d e => ?_, fun b o => ?_, rfl, nofun,
    ⟨ite_eq_left rfl, by cases a64 <;> decide⟩, by cases a64 <;> rfl, by rintro rfl; rfl⟩, fun l a b => by simp [a, b]⟩
  · rcases spots e with ⟨-, rfl⟩ | rfl | rfl <;> cases a64 <;> decide
  · rcases spots e with ⟨rfl, rfl⟩ | rfl | rfl <;> try cases wr
    rcases spots e' with ⟨rfl, -⟩ | rfl | rfl <;> first | exact (ne rfl).elim | cases a64 <;> decide
  · rcases b with _ | b <;> cases e; exact (by decide : 2 ∣ top)
  · rcases j with _ | j <;> cases e
    exact ⟨(by decide : 2 ∣ (BitVec.ofNat 64 top).toNat), fun o h => by cases Nat.lt_one_iff.1 h; rfl⟩
  · match b, o with | 0, 0 | 0, _ + 1 | _ + 1, _ => trivial

/-- Constant data that leave room for one block of 2^32 bytes, but not for two. -/
def crowded : Build := ⟨false, [⟨[], [⟨1, 2 ^ 64 - 2 ^ 33 - 2 ^ 20, []⟩], []⟩], ⟨[], []⟩⟩

theorem unframed : ¬crowded.Framed := fun h => by
  let x : NistP.Edge.Block := ⟨.replicate (2 ^ 32) .unset, true, 1, none, 0⟩
  obtain ⟨ρ, s, c⟩ := h _ (.head _) 0 [] #[x, x] (by decide) (by simp) (by simp [x])
  have := And.intro (And.intro (c.low (.data 0) _ rfl) (And.intro (c.low (.block 0) _ rfl) (c.low (.block 1) _ rfl)))
    (And.intro (c.apart (.block 0) (.block 1) _ _ nofun rfl rfl rfl)
      (And.intro (c.apart (.block 0) (.data 0) _ _ nofun rfl rfl rfl) (c.apart (.block 1) (.data 0) _ _ nofun rfl rfl rfl)))
  simp [x] at this
  omega

theorem unjoined (api) : ¬crowded.Joined api := fun h => unframed h.1

/-! ## Returns -/

/-- At `rip`, where there is no code, with the stack pointer `sp` and 5 in rax. -/
def Stops (rip sp : W) (r : Val × NistP.Edge.Mem) : Prop :=
  ∃ t, (place []).Returns false ⟨[], [], []⟩ (one (.byte 0)) (fun _ _ => 0) ⟨fun l => if l = 4 then sp else 5, fun _ => 0, rip⟩ t r

theorem stays {u s s' t} (h : Steps (place []).env u s s' t) : s' = s := by
  cases h with
  | done => rfl
  | step e => simp [step, place] at e

theorem stops : ∀ v ∈ [Val.int 5, .unset], Stops 100 528 (v, one (.byte 0)) := fun v h =>
  ⟨_, _, .done, rfl, rfl, fun _ _ => rfl, show v = .unset ∨ v = .int 5 by simpa [or_comm] using h, fun | 0, 0 => rfl | 0, _ + 1 | _ + 1, _ => trivial, fun _ => rfl, nofun⟩

theorem elsewhere : ¬Stops 99 528 (.unset, one (.byte 0)) := fun ⟨_, _, h, k, _⟩ => by cases stays h; exact absurd k (by decide)
theorem unbalanced : ¬Stops 100 520 (.unset, one (.byte 0)) := fun ⟨_, _, h, _, k, _⟩ => by cases stays h; exact absurd k (by decide)
theorem other_value : ¬Stops 100 528 (.int 6, one (.byte 0)) := fun ⟨_, _, h, _, _, _, k, _⟩ => by cases stays h; exact absurd k (by decide)
theorem other_memory : ¬Stops 100 528 (.unset, one (.byte 1)) := fun ⟨_, _, h, _, _, _, _, k, _⟩ => by cases stays h; exact other_byte k
theorem freed : ¬Stops 100 528 (.unset, #[]) := fun ⟨_, _, _, _, _, _, _, _, k, _⟩ => absurd (k 0) (by decide)

def at' (base : Loc) (disp : Int) (size := 8) : Operand := .mem { base := some base, disp, size }
def load (a : Operand) : List Instr := [{ mn := .s .mov, ops := [.r 0 64, a] }, ret]
def store (a : Operand) : List Instr := [{ mn := .s .mov, ops := [a, .r 7 64] }, ret]

theorem ran {code : List Instr} {n t r} (h : (place code).Returns false ⟨code, [], [("routine", 0)]⟩ (held n) (fun _ _ => 0) (start n) t r)
    (len : code.length < 100) (e : (after code 2 n).1.rip = 100) : (after code 2 n).1.reg Loc.mxcsr = 0x1fbf ∧ ∀ e ∈ (after code 2 n).2, e.size = 0 ∨
      ∃ a ∈ [(8, 512, true), (520, 8, false), (4096, 8, false)], a.1 ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.1 + a.2.1 ∧ (e.isStore = true → a.2.2 = true) := by
  obtain ⟨s, st, rip, -, kept, -, -, -, safe⟩ := h
  have out {s : State} (e : s.rip = 100) : (place code).env.code s.rip = none := by simp [e, place, Nat.le_of_lt len]
  obtain ⟨rfl, rfl⟩ := steps_end (steps_iff.2 ⟨_, ends e⟩) st (out e) (out rip)
  refine ⟨kept _ (by decide), fun e he => (safe e he).imp_right fun ⟨_, a, sp, k⟩ => ⟨a, ?_, k⟩⟩
  rcases spots sp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

/-- Loads from no object, from before and across the end of a block; stores below the 512 bytes, to the return address and to a block that is not
writable, the last two of the value that is there; a change of MXCSR. -/
theorem strays : ∀ c ∈ [(load (at' 7 0), 2000), (load (at' 7 0), 4092), (load (at' 7 0), 4100), (store (at' 4 (-520)), 0), (store (at' 4 0), 100),
    (store (at' 7 0), 4096), ([{ mn := .v .ldmxcsr, ops := [at' 4 (-8) 4] }, ret], 0)],
    ∀ t r, ¬(place c.1).Returns false ⟨c.1, [], [("routine", 0)]⟩ (held c.2) (fun _ _ => 0) (start c.2) t r := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros <;> exact fun _ _ h => absurd (ran h (by decide) (by decide +kernel)) (by decide +kernel)

/-! ## The side conditions -/

variable {E : Results} {κ : Classes} {f : String} {args : List Val} {m : NistP.Edge.Mem} {r : Val × NistP.Edge.Mem}

theorem many_arguments {a64 asm text} (e : E "f" (.replicate (if a64 then 9 else 7) (.int 0)) m r) : ¬Build.Runs ⟨a64, asm, text⟩ E κ :=
  fun ⟨_, h⟩ => absurd (h _ _ _ (by decide) ⟨_, e⟩).1 (by cases a64 <;> simp)

theorem two_routines {text} (e : E "routine" args m r) :
    ¬Build.Runs ⟨false, [⟨[ret], [], [("routine", 0)]⟩, ⟨[move, ret], [], [("routine", 0)]⟩], text⟩ E κ := fun ⟨_, h⟩ => by
  obtain ⟨-, p, -, _, -, k, -⟩ := h _ _ _ (by decide) ⟨_, e⟩
  cases (k _ (.head _) (by decide)).trans (k _ (.tail _ (.head _)) (by decide)).symm

def first : Ptr := ⟨0, 0, 1, 0⟩
def pair (x y : Cell) : NistP.Edge.Mem := one x ++ one y
def both : List Val := [.ptr first, .ptr ⟨1, 0, 1, 0⟩, .int 1]

theorem compared (h : Compares E κ) : ∃ T : Nat → List Nat × Bytes × Bytes, ∀ p q x y r, E "memcmp" [.ptr p, .ptr q, .int 1] (pair x y) r →
    ∃ a b : Byte, (pair x y).cell p.blk p.off = .byte ⟨a⟩ ∧ (pair x y).cell q.blk q.off = .byte ⟨b⟩ ∧
      T (κ "memcmp" [.ptr p, .ptr q, .int 1] (pair x y)) = ([p.blk, p.off, q.blk, q.off], [a], [b]) :=
  let ⟨T, h⟩ := h
  ⟨T, fun _ _ _ _ _ e => by
    obtain ⟨p, q, a, b, ar, c, d, t, -⟩ := h _ _ ⟨_, e⟩
    simp only [List.cons.injEq, NistP.Edge.Val.ptr.injEq, Val.int.injEq, and_true] at ar
    obtain ⟨rfl, rfl, l⟩ := ar
    rw [← l] at c d
    obtain ⟨a, rfl, c'⟩ := List.map_eq_singleton_iff.1 c.symm
    obtain ⟨b, rfl, d'⟩ := List.map_eq_singleton_iff.1 d.symm
    exact ⟨a, b, c'.symm, d'.symm, t⟩⟩

theorem unset_string {x y} (u : x = .unset ∨ y = .unset) (e : E "memcmp" both (pair x y) r) : ¬Compares E κ := fun h => by
  obtain ⟨_, h⟩ := compared h
  obtain ⟨_, _, a, b, -⟩ := h _ _ _ _ _ e
  rcases u with rfl | rfl
  exacts [Cell.noConfusion (show Cell.unset = _ from a), Cell.noConfusion (show Cell.unset = _ from b)]

/-- One class for calls on other strings or at other places. -/
theorem one_class {p q x y p' q' x' y' r'} (e : E "memcmp" [.ptr p, .ptr q, .int 1] (pair x y) r) (e' : E "memcmp" [.ptr p', .ptr q', .int 1] (pair x' y') r')
    (ne : (pair x y).cell p.blk p.off ≠ (pair x' y').cell p'.blk p'.off ∨ (pair x y).cell q.blk q.off ≠ (pair x' y').cell q'.blk q'.off ∨
      (p.blk, p.off, q.blk, q.off) ≠ (p'.blk, p'.off, q'.blk, q'.off)) : ¬Compares E fun _ _ _ => 0 := fun h => by
  obtain ⟨_, h⟩ := compared h
  obtain ⟨_, _, a, b, t⟩ := h _ _ _ _ _ e
  obtain ⟨_, _, a', b', t'⟩ := h _ _ _ _ _ e'
  simp_all

/-- For different strings the result may be any value but 0. -/
theorem few_results (e : E "memcmp" both (pair (.byte 0) (.byte 1)) r) (n : ¬E "memcmp" both (pair (.byte 0) (.byte 1)) (.int (2 ^ 32 - 1), pair (.byte 0) (.byte 1))) :
    ¬Compares E κ := fun ⟨_, h⟩ => by
  obtain ⟨p, q, a, b, ar, c, d, -, k⟩ := h _ _ ⟨_, e⟩
  simp only [both, List.cons.injEq, NistP.Edge.Val.ptr.injEq, Val.int.injEq, and_true] at ar
  obtain ⟨rfl, rfl, l⟩ := ar
  refine n (k _ (by decide) (iff_of_false (by decide) fun s => ?_))
  subst s
  rw [← l] at c d
  exact absurd (c.trans d.symm) (by decide)

/-- `void f(x, y) { memcmp(x, y, 1); }` -/
def comparing : NistP.Edge.Program := ⟨[("f", ⟨2, 2, Top.calling "memcmp" [.get 0, .get 1, .num 1]⟩)], []⟩
def hidden : Meaning := { sig := { a64 := false, params := [.input 1, .input 1] }, pre _ := True, post _ _ := True }

theorem secret_comparison : ¬Build.Joined ⟨false, [], comparing⟩ fun f μ => f = "f" ∧ μ = hidden := by
  rintro ⟨-, E, κ, -, cmp, -, -, calm⟩
  classical
  obtain ⟨T, cmp⟩ := compared cmp
  obtain ⟨shown, h⟩ := calm (fun f a m => if e : ∃ r, E f a m r then some e.choose else none) (fun _ _ _ e => ⟨_, e.choose_spec, dite_eq_left e⟩)
    _ _ ⟨rfl, rfl⟩ hidden.sig ⟨rfl, rfl, by simp [hidden, isFree, Param.input]⟩
  have call (x : Byte) : ∃ c, (T c).2.1 = [x] ∧ [.word c, .call "memcmp" [], .call "f" []] = shown 2 (both.take 2) [] := by
    obtain ⟨_, _, _, D, t, -⟩ := h (pair (.byte ⟨x⟩) (.byte 0)) (both.take 2) [[x], [0]] nofun
      ⟨rfl, [[⟨first, 1, 1, false⟩], [⟨⟨1, 0, 1, 0⟩, 1, 1, false⟩]], rfl,
        by simp [widen, pair, one, first, NistP.Edge.Mem.ok, NistP.Edge.Block.aligned], by simp⟩
      (fun _ _ _ _ _ _ _ e k lt => by
        simp only [hidden, both, Param.input, List.take, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
          Param.buffer.injEq, NistP.Edge.Val.ptr.injEq] at e
        rcases e with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ <;> cases Nat.lt_one_iff.1 lt <;> exact .inr ⟨_, rfl⟩) rfl trivial
    obtain ⟨-, -, _, _, _, _, _, D', -, -, -, -, rfl⟩ := (call_iff rfl).1 D
    obtain ⟨_, _, _, _, c, -, x', -, -, rfl⟩ := (calling_iff (g := [.get 0, .get 1, .num 1]) rfl rfl).1 D'
    simp only [chain_get, chain_num, chain_nil] at c
    obtain ⟨_, _, p, -, rfl, _, _, q, -, rfl, _, rfl, rfl, rfl, rfl⟩ := c
    cases p; cases q
    obtain ⟨r, e⟩ : ∃ r, E "memcmp" both (pair (.byte ⟨x⟩) (.byte 0)) r := Classical.byContradiction fun e => nomatch (dite_eq_right e).symm.trans x'
    obtain ⟨_, _, a, -, k⟩ := cmp _ _ _ _ _ e
    cases (show Cell.byte ⟨x⟩ = _ from a)
    exact ⟨_, congrArg (·.2.1) k, t⟩
  obtain ⟨_, a, s⟩ := call 0
  obtain ⟨_, b, t⟩ := call 1
  cases s.trans t.symm
  cases a.symm.trans b

theorem underived (e : E f args m r) {b o} (ne : r.2.cell b o ≠ m.cell b o) (h : (∀ p, .ptr p ∈ args → p.blk ≠ b) ∨ m[b]?.any (·.writable) = false ∨
    ∃ v i, r.2.cell b o = .part v i ∧ (v.before (b + 1) = false ∨
      (∀ b o, m.cell b o ≠ .part v i) ∧ v ∉ args ∧ ∀ p k, .ptr p ∈ args → p.lo ≤ k → k ≤ p.hi → v ≠ .ptr { p with off := k })) : ¬Derived E := fun d => by
  obtain ⟨⟨p, a, c⟩, w, k⟩ := (d _ _ _ _ e b o).resolve_left ne
  rcases h with h | h | ⟨v, i, s, h | ⟨x, y, z⟩⟩
  · exact h p a c
  · cases w.symm.trans h
  · cases (k v i s).1.symm.trans h
  · rcases (k v i s).2 with ⟨_, _, k⟩ | k | ⟨_, _, a, b, c, k⟩
    exacts [x _ _ k, y k, z _ _ a b c k]

theorem unnamed (e : E f [] (one .unset) (.unset, one (.byte 0))) : ¬Derived E := underived e (b := 0) (o := 0) nofun (.inl nofun)
theorem unwritable (e : E f [.ptr first] (one .unset false) (.unset, one (.byte 0) false)) : ¬Derived E :=
  underived e (b := 0) (o := 0) nofun (.inr (.inl rfl))
theorem younger (e : E f both (pair .unset .unset) (.unset, pair (.part (.ptr ⟨1, 0, 1, 0⟩) 0) .unset)) : ¬Derived E :=
  underived e (b := 0) (o := 0) nofun (.inr (.inr ⟨_, _, rfl, .inl rfl⟩))
/-- A pointer past its bounds, with wider bounds, or to a function that the call was not given. -/
theorem forged : ∀ v ∈ [Val.ptr ⟨0, 0, 1, 2⟩, .ptr ⟨0, 0, 2, 0⟩, .fn "g"], E f [.ptr first] (one .unset) (.unset, one (.part v 0)) → ¬Derived E :=
  fun v hv e => underived e (b := 0) (o := 0) nofun (.inr (.inr ⟨_, _, rfl, .inr ⟨fun | 0, 0 | 0, _ + 1 | _ + 1, _ => nofun, by clear e; revert v; decide,
    fun p k hp _ hi e => by
      cases List.mem_singleton.1 hp; subst e
      simp only [first] at hv hi; simp at hv; omega⟩⟩))

/-- Two results without a choice of the record, and one result that prescribes a new record. -/
theorem unrecorded : (¬Recording fun _ _ m r => m = one .unset ∧ (r = (.int 0, m) ∨ r = (.int 1, m))) ∧
    ¬Recording fun _ _ m r => m = one .unset ∧ r = (.unset, one .unset true 1) := by
  have same (a b) : (∀ k, form (one .unset true a) k = form (one .unset true b) k) ∧ (one .unset true a).cell = (one .unset true b).cell :=
    ⟨fun | 0 | _ + 1 => rfl, funext fun | 0 | _ + 1 => rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h "f" [] _ _ _ ⟨rfl, .inl rfl⟩ with ⟨k, -⟩ | k
    · cases k _ ⟨rfl, .inr rfl⟩
    · exact absurd (k _ (same 1 0).1 (same 1 0).2).2 (by decide)
  · rcases h "f" [] _ _ _ ⟨rfl, rfl⟩ with ⟨-, k⟩ | k
    · cases k 0
    · exact absurd (k _ (same 0 1).1 (same 0 1).2).2 (by decide)

theorem sides {B : Build} {api} (h : B.Joined api) : ∃ E κ, B.Runs E κ ∧ Compares E κ ∧ Derived E ∧ Recording E :=
  let ⟨_, E, κ, a, b, c, d, _⟩ := h; ⟨E, κ, a, b, c, d⟩

theorem parts {B : Build} {claim} (h : B.Holds claim) : B.Proved claim ∧ B.Joined (claim Spec.Keccak.real) := h

end PQ.Join.Controls
