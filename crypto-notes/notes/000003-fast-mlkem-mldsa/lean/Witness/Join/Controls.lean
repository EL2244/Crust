import Proof.Join.StandRun
import Proof.Join.Framed
import Proof.Edge.Steps
/-! # `Joined` accepts a correct routine and rejects faulty ones -/
namespace PQ.Join.Controls
open Isa Isa.Core Isa.X86
open NistP.Edge (Outside)

/-- Returns the secret word at its argument. -/
def same : Meaning where
  sig := { a64 := false, params := [.input 8 8], status := true }
  pre _ := True
  post i o := o[0]! = i[0]!

def api (f : String) (μ : Meaning) : Prop := f = "same" ∧ μ = same

/-- `uint64_t same(const uint64_t *x) { return routine(*x); }` -/
def text : NistP.Edge.Program := ⟨[("same", ⟨1, 1, .ret (Top.calling "routine" [.load 8 (.get 0)])⟩)], []⟩

def build (code : List Instr) : Build := ⟨false, [⟨code, [], [("routine", 0)]⟩], text⟩

def move : Instr := { mn := .s .mov, ops := [.r 0 64, .r 7 64] }
def ret : Instr := { mn := .s .ret }

def good := [move, ret]
def branching := [move, { mn := .s .test, ops := [.r 7 64, .r 7 64] }, { mn := .s (.jcc .e), ops := [.label (.code 4)] }, { mn := .s .nop }, ret]
def indexing := [move, { mn := .s .and, ops := [.r 7 64, .imm 8] },
  { mn := .s .mov, ops := [.r 1 64, .mem { base := some 4, index := some (7, 1), disp := -16, size := 8 }] }, ret]
def wrong := [move, { mn := .s .inc, ops := [.r 0 64] }, ret]
def clobbering := [move, { mn := .s .mov, ops := [.r 3 64, .r 7 64] }, ret]
def storing := [move, { mn := .s .mov, ops := [.mem { base := some 4, disp := 8, size := 8 }, .r 7 64] }, ret]

theorem same_iff {X Λ p m e m' l} : Ev text X Λ (.call "same" [.ptr p]) #[] m e #[] m' l ↔ m.ok p 8 8 = true ∧ ∃ a r,
    NistP.Edge.decode (m.read p 8) = some a ∧ a ≠ .unset ∧ X "routine" [a] m = some r ∧ e = .ok [r.1.outlive m.size] ∧ m' = r.2.shrink m.size ∧
      l = Λ "routine" [a] m ++ [.call "routine" [a], .touch p.blk p.off 8, .call "same" []] := by
  rw [call_iff rfl]
  refine ⟨fun ⟨_, _, e₁, _, _, _, _, D, v, e, _, k, l⟩ => ?_, fun ⟨ok, a, r, d, u, x, e, k, l⟩ => ⟨rfl, Nat.le_refl _, .error (.ret r.1), r.1, #[.ptr p], r.2, _,
    .op (e := .error _) (l2 := []) rfl (one ((calling_iff rfl rfl).2 ⟨[a], m, _, r.1, ⟨a, [], m, _, [], rfl, .load (.get rfl nofun) ok d, ⟨rfl, rfl, rfl⟩, rfl⟩,
      by simpa using u.symm, x, rfl, rfl, rfl⟩)) rfl, rfl, e, rfl, k, by simp [l]⟩⟩
  cases D with
  | jump c => rcases c with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, _, c⟩ | ⟨_, c⟩ <;> cases c
  | opJump o D =>
    cases o
    generalize h : Except.error _ = y at D
    cases D with
    | consJump D => exact nomatch (calling_iff rfl rfl).1 D
    | cons _ D => cases D; cases h
  | op o D act =>
    cases o
    generalize h : Except.ok _ = y at D
    cases D with
    | consJump => cases h
    | cons D N =>
      obtain ⟨_, _, _, _, ⟨a, _, _, _, _, rfl, c, ⟨rfl, rfl, rfl⟩, rfl⟩, u, x, e', rfl, rfl⟩ := (calling_iff rfl rfl).1 D
      cases c with | load g ok d =>
      cases g with | get g =>
      cases g; cases e'; cases N; cases h; cases act; cases v
      exact ⟨ok, a, _, d, fun k => u (by simp [k]), x, e, k, by simp [l]⟩

/-! ## A call on the word n -/

def place (code : List Instr) : Frame where
  env := ⟨fun a => (code[a.toNat]?).map (·, a + 1), fun | .code i => .ofNat 64 i | .data _ => 0⟩
  block _ := 4096
  fn _ := 0
  sp := 520
  ret := 100

def held (n : Nat) : NistP.Edge.Mem := #[⟨(cells (Top.word n)).toArray, false, 8, none, 0⟩]

def start (n : Nat) : State where
  reg l := if l = 4 then 520 else if l = Loc.mxcsr then 0x1fbf else if l = 7 then .ofNat 64 n else 0
  mem a := if a.toNat < 4096 then if a = 520 then 100 else 0 else (Top.word n).getD (a.toNat - 4096) 0
  rip := 0

theorem spots {code n w a} (e : (place code).spot false ⟨code, [], [("routine", 0)]⟩ (held n) w = some a) :
    w = .stack ∧ a = (8, 512, true) ∨ w = .link ∧ a = (520, 8, false) ∨ w = .block 0 ∧ a = (4096, 8, false) := by
  rcases w with _ | _ | _ | _ | _ <;> simp [Frame.spot, place, held, cells, Top.word] at e <;> simp [← e]

theorem calls {code : List Instr} (h : code.length < 100) (n) :
    (place code).Calls false ⟨code, [], [("routine", 0)]⟩ (held n) 0 [.int n] (start n) := by
  refine ⟨fun i ins hi => ?_, fun w a e => ?_, fun w w' a a' ne e e' wr => ?_, fun b x e => ?_, nofun, fun b o => ?_, rfl, fun i v e => ?_,
    ⟨rfl, show 512 ≤ (520 : W).toNat ∧ (520 : W).toNat % 16 = 8 by decide⟩, ?_, fun _ => rfl⟩
  · have : i < code.length := (List.getElem?_eq_some_iff.1 hi).1
    simp [place, Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega), show code[i]? = _ from hi, BitVec.ofNat_add]
  · rcases spots e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  · rcases spots e with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> try cases wr
    rcases spots e' with ⟨rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact (ne rfl).elim | decide
  · rcases b with _ | b <;> cases e; exact (by decide : 8 ∣ 4096)
  · rcases b with _ | b
    · by_cases lt : o < 8
      · have : (held n).cell 0 o = .byte ⟨(Top.word n).getD o 0⟩ := by simp [held, NistP.Edge.Mem.cell, cells, Top.word, lt]
        rw [this]
        simp [start, place, Nat.mod_eq_of_lt (show 4096 + o < 18446744073709551616 by omega)]
      · rw [show (held n).cell 0 o = .unset by simp [held, NistP.Edge.Mem.cell, cells, Top.word, lt]]; trivial
    · trivial
  · cases i <;> cases e; rfl
  · simp [start, place, Mem.word, Mem.readNat]

theorem fill_word {x y : Bytes} : cells x = cells y ↔ x = y :=
  List.map_inj_right fun _ _ e => congrArg UInt8.toBitVec (NistP.Edge.Cell.byte.inj e)

theorem steps_end {env u s a x b y} (h : Steps env u s a x) (k : Steps env u s b y) (ha : env.code a.rip = none) (hb : env.code b.rip = none) :
    a = b ∧ x = y := by
  induction h generalizing y with
  | done => cases k with
    | done => exact ⟨rfl, rfl⟩
    | step e => simp [step, ha] at e
  | step e _ ih => cases k with
    | done => simp [step, hb] at e
    | step e' k => cases e.symm.trans e'; exact (ih k ha).imp_right (congrArg _)

/-- What a joined build does on the machine: one trace for all arguments, the argument as the result, rbx kept, stores on the stack only. -/
theorem behaves {code : List Instr} (len : code.length < 100) (h : (build code).Joined api) : ∃ tr, ∀ n < 2 ^ 64, ∀ k s' tr',
    run (place code).env k (fun _ _ => 0) (start n) = some (s', tr') → s'.rip = 100 →
      tr' = tr ∧ (s'.reg 0).toNat = n ∧ s'.reg 3 = 0 ∧ ∀ e ∈ tr', e.isStore = true → e.size = 0 ∨ e.addr.toNat + e.size ≤ 0x208 := by
  obtain ⟨-, E, κ, ⟨T, runs⟩, -, -, -, calm⟩ := h
  have valid (X : Outside) picks := calm X picks "same" same ⟨rfl, rfl⟩ same.sig ⟨rfl, rfl, by simp [same, isFree, Param.input]⟩
  have call {X T} (h : ServesWith text X (fun f a m => [.word (κ f a m)]) "same" same T) {n} (lt : n < 2 ^ 64) :
      ∃ r, X "routine" [.int n] (held n) = some r ∧ r.1 = .int n ∧ T 1 [.ptr ⟨0, 0, 8, 0⟩] []
        [.word (κ "routine" [.int n] (held n)), .call "routine" [.int n], .touch 0 0 8, .call "same" []] := by
    have rd : (held n).read ⟨0, 0, 8, 0⟩ 8 = cells (Top.word n) := rfl
    obtain ⟨v, _, _, D, t, res, -⟩ := h (held n) [.ptr ⟨0, 0, 8, 0⟩] [Top.word n] nofun ⟨rfl, [[⟨⟨0, 0, 8, 0⟩, 8, 8, false⟩]], rfl,
      by simp [widen, held, NistP.Edge.Mem.ok, NistP.Edge.Block.aligned, cells, Top.word], by simp⟩
      (fun _ _ _ _ _ _ _ e k lt => by
        simp only [same, Param.input, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq, Param.buffer.injEq,
          NistP.Edge.Val.ptr.injEq] at e
        obtain ⟨⟨rfl, -⟩, rfl⟩ := e
        exact .inr ⟨⟨(Top.word n).getD k 0⟩, by simp [held, NistP.Edge.Mem.cell, cells, Top.word, lt]⟩) rfl trivial
    obtain ⟨-, a, r, d, -, x, e, -, rfl⟩ := same_iff.1 D
    rw [rd, ← Top.encode_word, NistP.Edge.encode_int, Option.getD_some, NistP.Edge.decode_bytes, NistP.Edge.unle_le, Nat.mod_eq_of_lt (b := 256 ^ 8) lt] at d
    cases d
    refine ⟨r, x, ?_, t⟩
    rcases res with ⟨o, post, out, k, lt', rfl⟩ | ⟨-, f, -⟩
    · obtain ⟨y, rfl, hy⟩ := List.map_eq_singleton_iff.1 (show o.map cells = [_] from out.symm)
      obtain rfl : y = Top.word n := post
      have := fill_word.1 ((Top.encode_word k).symm.trans hy.symm)
      rw [← Top.little_word lt, ← this, Top.little_word lt']
      rcases r with ⟨_ | _ | _ | _, _⟩ <;> simp [NistP.Edge.Val.outlive, NistP.Edge.Val.before] at e ⊢
      · exact e.symm
      · split at e <;> cases e
    · cases f
  classical
  let X : Outside := fun f a m => if e : ∃ r, E f a m r then some e.choose else none
  have picks f a m (e : ∃ r, E f a m r) : ∃ r, E f a m r ∧ X f a m = some r := ⟨_, e.choose_spec, dite_eq_left e⟩
  obtain ⟨shown, serves⟩ := valid X picks
  refine ⟨T "routine" (κ "routine" [.int 0] (held 0)) (place code), fun n lt k s' tr' ran rip => ?_⟩
  obtain ⟨_, x, -, t⟩ := call serves lt
  obtain ⟨_, -, -, t₀⟩ := call serves (n := 0) (by decide)
  obtain ⟨-, _, hp, _, he, -, h⟩ := runs "routine" [.int n] (held n) (by decide)
    (Classical.byContradiction fun e => by simp only [X, dite_eq_right e] at x; cases x)
  cases List.mem_singleton.1 hp; cases he
  obtain ⟨r, er, s, st, rip', -, kept, v, -, -, safe⟩ := h _ _ (fun _ _ => 0) (calls len n)
  have out {s : State} (e : s.rip = 100) : (place code).env.code s.rip = none := by simp [e, place, Nat.le_of_lt len]
  obtain ⟨rfl, rfl⟩ := steps_end (steps_iff.2 ⟨_, ran⟩) st (out rip) (out rip')
  obtain ⟨_, serves⟩ := valid (fun f a m => if (f, a, m) = ("routine", [.int n], held n) then some r else X f a m) fun f a m e => by
    split
    · cases ‹(_, _, _) = _›; exact ⟨r, er, rfl⟩
    · exact picks f a m e
  obtain ⟨_, x, y, -⟩ := call serves lt
  cases (ite_eq_left rfl).symm.trans x
  refine ⟨by rw [NistP.Edge.Event.word.inj (List.cons.inj (t.trans t₀.symm)).1], ?_, kept 3 (show 3 ∈ (Frame.abi false).saved ++ (Frame.abi false).fixed by decide), fun e he w => (safe e he).imp_right ?_⟩
  · rcases v with v | v <;> cases y.symm.trans v; rfl
  · rintro ⟨_, a, sp, -, le, wr⟩
    rcases spots sp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact le | cases wr w

/-- The final state and the trace of k steps. -/
def after (code : List Instr) (k n : Nat) := (run (place code).env k (fun _ _ => 0) (start n)).getD (start n, [])

theorem ends {code k n} (h : (after code k n).1.rip = 100) : run (place code).env k (fun _ _ => 0) (start n) = some (after code k n) := by
  unfold after at *
  cases e : run (place code).env k (fun _ _ => 0) (start n) <;> rw [e] at h
  · cases h
  · rfl

theorem behaves_after {code : List Instr} (len : code.length < 100) (h : (build code).Joined api) : ∃ tr, ∀ n < 2 ^ 64, ∀ k, (after code k n).1.rip = 100 →
    (after code k n).2 = tr ∧ ((after code k n).1.reg 0).toNat = n ∧ (after code k n).1.reg 3 = 0 ∧
      ∀ e ∈ (after code k n).2, e.isStore = true → e.size = 0 ∨ e.addr.toNat + e.size ≤ 0x208 :=
  (behaves len h).imp fun _ h n lt k e => h n lt k _ _ (ends e) e

theorem branching_rejected : ¬(build branching).Joined api := fun h =>
  let ⟨_, h⟩ := behaves_after (by decide) h
  absurd ((h 0 (by decide) 4 (by decide +kernel)).1.trans (h 1 (by decide) 5 (by decide +kernel)).1.symm) (by decide +kernel)

theorem indexing_rejected : ¬(build indexing).Joined api := fun h =>
  let ⟨_, h⟩ := behaves_after (by decide) h
  absurd ((h 0 (by decide) 4 (by decide +kernel)).1.trans (h 8 (by decide) 4 (by decide +kernel)).1.symm) (by decide +kernel)

theorem wrong_rejected : ¬(build wrong).Joined api := fun h =>
  let ⟨_, h⟩ := behaves_after (by decide) h; absurd (h 1 (by decide) 3 (by decide +kernel)).2.1 (by decide +kernel)

theorem clobbering_rejected : ¬(build clobbering).Joined api := fun h =>
  let ⟨_, h⟩ := behaves_after (by decide) h; absurd (h 1 (by decide) 3 (by decide +kernel)).2.2.1 (by decide +kernel)

theorem storing_rejected : ¬(build storing).Joined api := fun h =>
  let ⟨_, h⟩ := behaves_after (by decide) h; absurd (h 1 (by decide) 3 (by decide +kernel)).2.2.2 (by decide +kernel)

/-! ## The correct routine -/

def goodCode : Program := ⟨good, [], [("routine", 0)]⟩
steps run goodCode "routine" 2

theorem good_joined : (build good).Joined api := by
  refine ⟨framed (by decide), fun f a m r => f = "routine" ∧ ∃ n < 2 ^ 64, a = [.int n] ∧ r = (.int n, m), fun _ _ _ => 0,
    ⟨fun _ _ ρ => [⟨ρ.env.sym (.code 0), 0, 0, false, []⟩, ⟨ρ.env.sym (.code 1), ρ.sp, 8, false, []⟩], ?_⟩,
    ⟨fun _ => ([], [], []), fun _ _ ⟨_, e, _⟩ => absurd e (by decide)⟩, ?_, ?_, ?_⟩
  · rintro _ _ m - ⟨_, rfl, n, lt, rfl, -⟩
    refine ⟨show 1 ≤ 6 by decide, goodCode, .head _, 0, rfl, fun _ h _ => List.mem_singleton.1 h, fun ρ s u c => ⟨_, ⟨rfl, n, lt, rfl, rfl⟩, ?_⟩⟩
    have arg : s.reg 7 = .ofNat 64 n := c.args 0 _ rfl
    have sp : s.reg 4 = ρ.sp := c.sp.1
    have link : s.mem.word ρ.sp 8 0 = ρ.ret := c.link
    have st : Steps ρ.env u s _ _ := .step (run.step0 c.loaded c.rip) (.step (run.step1 c.loaded rfl) .done)
    simp [run.μ0, run.μ1, Edge.seen, Edge.place, Edge.value, Edge.after, E.eval, Src.eval, Op.eval, setAll, c.rip, sp, link, arg] at st
    refine ⟨_, st, rfl, by simp [build, Frame.abi, Sig.sp, Isa.rsp], fun l hl => ?_, .inr ?_, c.holds, fun _ => rfl, ?_⟩
    · have := (by decide : ∀ l ∈ (Frame.abi false).saved ++ (Frame.abi false).fixed, l ≠ 4 ∧ l ≠ 0) l hl
      simp [this]
    · exact congrArg _ (Nat.mod_eq_of_lt lt).symm
    · simp only [List.forall_mem_cons]
      exact ⟨.inl trivial, .inr ⟨.link, _, rfl, Nat.le_refl _, Nat.le_refl _, nofun⟩, nofun⟩
  · rintro _ _ _ _ ⟨-, _, -, -, rfl⟩ _ _; exact .inl rfl
  · rintro _ _ _ _ _ ⟨-, _, -, rfl, e⟩
    cases e; exact .inl ⟨fun _ ⟨_, _, _, k, e⟩ => by cases k; exact e, fun _ => rfl⟩
  · rintro X picks _ _ ⟨rfl, rfl⟩ ⟨a64, ps, stack, status, mx⟩ ⟨rfl, len, like⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 len
    obtain rfl : x = .input 8 8 := like (_, x) (.head _)
    refine ⟨fun _ a _ => match a with
      | [.ptr p] => [.word 0, .call "routine" [], .touch p.blk p.off 8, .call "same" []]
      | _ => [], fun m a ins _ ⟨len, l, e, ok, ap⟩ _ inc _ => ?_⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 len
    obtain _ | p | _ | _ := x <;> cases e
    obtain ⟨y, rfl, hy⟩ := List.map_eq_singleton_iff.1 (show ins.map cells = [m.read p 8] from inc.symm)
    obtain ⟨lt, w⟩ := word_of_little (b := y) (by simpa [cells, length_read] using congrArg List.length hy)
    obtain ⟨_, ⟨-, _, -, e, rfl⟩, x⟩ := picks "routine" [.int (Spec.Keccak.little y)] m ⟨_, rfl, _, lt, rfl, rfl⟩
    cases e
    refine ⟨_, _, _, same_iff.2 ⟨(ok _ (.head _)).1, .int _, _, ?_, nofun, x, rfl, rfl, rfl⟩, rfl,
      .inl ⟨[y], rfl, congrArg ([·]) ((Top.encode_word _).trans (congrArg cells w)), _, lt, rfl⟩, by simp, by simp, by simp⟩
    rw [← hy, ← w, ← Top.encode_word, NistP.Edge.encode_int, Option.getD_some, NistP.Edge.decode_bytes, NistP.Edge.unle_le, w, Nat.mod_eq_of_lt (b := 256 ^ 8) lt]

end PQ.Join.Controls
