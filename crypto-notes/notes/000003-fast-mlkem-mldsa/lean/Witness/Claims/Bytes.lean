import Proof.Bytes.Sound
import Proof.Bytes.Decide
import Proof.Edge.Modes
/-! # The statements on machine code accept the bytes of a small routine and reject other bytes -/
namespace PQ.Bytes.Controls
open Isa Isa.Core Isa.X86 Isa.Link

def op (m : SMn) (ops : List Operand := []) : Instr := { mn := .s m, ops, sees := observer }
def move : Instr := op .mov [.r 0 64, .r 7 64]
/-- mov rax, rdi; lfence; ret -/
def text : Program := ⟨[move, op .lfence, op .ret], [], [("routine", 0)]⟩
def object (b : List Byte) (holes : List Nat := []) : Object := ⟨false, [(b, holes)], [0, b.length - 4, b.length - 1, b.length], []⟩
def tail : List Byte := [0x0f, 0xae, 0xe8, 0xc3]

def good := object ([0x48, 0x89, 0xf8] ++ tail)
/-- mov rax, rsi -/
def other := object ([0x48, 0x89, 0xf0] ++ tail)
/-- A hole over the first instruction, which a linker could fill with anything. -/
def wide := object ([0x48, 0x89, 0xf8, 0x90] ++ tail) [0]
/-- mov rax, rdi; test rdi, rdi; je over a no-op -/
def branching := object ([0x48, 0x89, 0xf8, 0x48, 0x85, 0xff, 0x74, 0x01, 0x90] ++ tail)
/-- mov rax, rdi; mov rbx, rdi -/
def clobbering := object ([0x48, 0x89, 0xf8, 0x48, 0x89, 0xfb] ++ tail)
/-- mov rax, rdi; mov [rsp + 8], rdi -/
def storing := object ([0x48, 0x89, 0xf8, 0x48, 0x89, 0x7c, 0x24, 0x08] ++ tail)
/-- mov rax, rdi; pext rcx, rsi, rdi, which shows rdi -/
def leaking := object ([0x48, 0x89, 0xf8, 0xc4, 0xe2, 0xca, 0xf5, 0xcf] ++ tail)
/-- The right state, after a load, after an instruction that shows rdi, or after a no-op that the zero flag skips. -/
def loading := object ([0x48, 0x8b, 0x04, 0x34, 0x48, 0x89, 0xf8] ++ tail)
def showing := object ([0xc4, 0xe2, 0xca, 0xf5, 0xc7, 0x48, 0x89, 0xf8] ++ tail)
def skipping := object ([0x74, 0x01, 0x90, 0x48, 0x89, 0xf8] ++ tail)
/-- A no-op in place of the fence. -/
def unfenced := object [0x48, 0x89, 0xf8, 0x0f, 0x1f, 0x00, 0xc3]

noncomputable opaque worst : Worst (Passes text good observer 3 1)
theorem good_checked : Checked (text, good) := .of (c := default) (by simp [Watched, text, move, op]) rfl (by decide +kernel) (by decide) worst (by decide +kernel)

theorem unfenced_rejected : ¬Barriers (text, unfenced) := fun h => by
  obtain ⟨y, n, a, b⟩ := h default 1 _ rfl rfl
  have : (Link.decode false [0x0f, 0x1f, 0x00, 0xc3]).all (·.1.mn != .s .lfence) = true := by decide +kernel
  rw [show Link.decode false [0x0f, 0x1f, 0x00, 0xc3] = _ from a] at this
  simp [b, op] at this

/-! ## A call with the word n, which is also the zero flag, the code at 4096, the return address 256, and no code elsewhere -/

def choice : Choice := (fun _ => 0, fun _ _ => 0x90f08948)
def frame (I : Image) : Frame := ⟨I.symbols 4096, ([4096, 4095, 4096 + I.bytes.length].getD · 0), fun _ => 0, 1032, 256⟩
def start (I : Image) (n : Nat) : State where
  reg l := if l = 4 then 1032 else if l = 7 ∨ l = Loc.zf then .ofNat 64 n else if l = Loc.mxcsr then 0x1fbf else 0
  mem a := if a = 1033 then 1 else if a.toNat / 8 = 129 then 0 else if a.toNat < 4096 then 6 else I.bytes.getD (a.toNat - 4096) 6
  rip := 4096

/-- The instructions at the places of the image. -/
def textEnvOf (l : List Instr) (I : Image) : Env :=
  ⟨fun a => (l.zipIdx.find? fun x => a == (I.symbols 4096).sym (.code x.2)).map fun x => (x.1, (I.symbols 4096).sym (.code (x.2 + 1))), (I.symbols 4096).sym⟩
def none' : Nat → Loc → W := fun _ _ => 0
/-- The address, rax, rbx and the trace after each number of steps below 9. -/
def ends (I : Image) (n : Nat) := (List.range 9).filterMap fun k => (runM I.fetch observer k none' (start I n)).map fun r => (r.1.rip, r.1.reg 0, r.1.reg 3, r.2)

theorem runM_none {f o} : ∀ {k u s} j, runM f o k u s = none → runM f o (k + j) u s = none
  | k + 1, u, s, j, h => by
    rw [Nat.add_right_comm]; unfold runM at h ⊢
    split at h; · rfl
    split at h
    · rw [runM_none j ‹_›]
    · cases h

theorem ends_mem {I n s' tr} (stop : (runM I.fetch observer 9 none' (start I n)).isNone = true) (h : Fetches I none' (start I n) s' tr) :
    (s'.rip, s'.reg 0, s'.reg 3, tr) ∈ ends I n := by
  obtain ⟨k, h⟩ := h
  refine List.mem_filterMap.2 ⟨k, List.mem_range.2 (Nat.lt_of_not_le fun c => ?_), by rw [h]; rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
  rw [runM_none j (Option.isNone_iff_eq_none.1 stop)] at h; cases h

theorem placed (O : Object) (x : O.a64 = false) (len : (O.link choice).bytes.length ≤ 16) : (O.link choice).At (Placed (text, O) (O.link choice)) 4096 :=
  ⟨by have : (4096 : W).toNat = 4096 := rfl; omega, ⟨_, rfl⟩, fun q => (by cases x.symm.trans q), fun k i l hk r => by
    have : ∀ i ∈ text.code, names i (· matches .data _) = false ∧ ∀ d, i.mn ≠ .a (.adr d) := by simp [text, move, op, names]
    rw [row_plain (this i (List.mem_of_getElem? hk)).1 (this i (List.mem_of_getElem? hk)).2 r]; nofun⟩

theorem inside (I : Image) (len : I.bytes.length ≤ 16) (n) : I.In 4096 (start I n).mem := fun k b h => by
  have := (List.getElem?_eq_some_iff.1 h).1
  have e : (4096 + BitVec.ofNat 64 k : W).toNat = 4096 + k := by simp [BitVec.toNat_add]; omega
  have : (4096 + BitVec.ofNat 64 k : W) ≠ 1033 := fun q => by have := congrArg BitVec.toNat q; rw [e] at this; simp at this; omega
  simp only [start, e, ite_eq_right this, ite_eq_right (show ¬(4096 + k) / 8 = 129 by omega), ite_eq_right (show ¬4096 + k < 4096 by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, h,
    Option.getD_some]

def stops (O : Object) : Bool := [0, 1].all fun n => (runM (O.link choice).fetch observer 9 none' (start (O.link choice) n)).isNone

/-- For both words some run on the bytes ends where the first instruction of the text does, with one trace that has no access and shows nothing. -/
def moves (O : Object) : Bool := let I := O.link choice; let r := 4096 + BitVec.ofNat 64 (O.labels.getD 1 0)
  (ends I 0).any fun a => (ends I 1).any fun b => a.1 == r && b.1 == r && a.2.1 == 0 && b.2.1 == 1 && a.2.2.2 == b.2.2.2 && a.2.2.2.all fun e => e.size == 0 && e.leaks == []

theorem moved {env : Env} {u nx} {s : State} (k : env.code s.rip = some (move, nx)) :
    step env u s = some (⟨fun l => if l = 0 then s.reg 7 else s.reg l, s.mem, nx⟩, ⟨s.rip, 0, 0, false, []⟩) := by simp only [step, k]; rfl

theorem refused {O : Object} (x : O.a64 = false) (len : (O.link choice).bytes.length ≤ 16) (zero : O.labels.getD 0 0 = 0) (c : (stops O && !moves O) = true) :
    ¬Executes (text, O) := fun h => by
  obtain ⟨-, env, ld, sy, Φ, z, F⟩ := h.2 _ _ (placed O x len)
  have k := ld 0 move rfl
  rw [show env.sym (.code 0) = 4096 by rw [sy]; simp only [Image.symbols, Object.link, zero]; rfl, sy] at k
  simp only [stops, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at c
  have one (n) (stop) := let ⟨u, F⟩ := F none' _ (inside _ len n)
    ends_mem stop (F _ _ (.step (moved k) .done) fun e he q => by cases List.mem_singleton.1 he; cases q)
  refine c.2 (List.any_eq_true.2 ⟨_, one 0 c.1.1, List.any_eq_true.2 ⟨_, one 1 c.1.2, ?_⟩⟩)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, fun e he => (z _ _ e he).elim (fun q => by cases List.mem_singleton.1 q; exact ⟨rfl, rfl⟩) id⟩

theorem good_moves : (stops good && moves good) = true := by decide +kernel
theorem others_refused : ∀ O ∈ [other, wide, loading, showing, skipping], ¬Executes (text, O) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact refused rfl (by decide) rfl (by decide +kernel)

/-- The data of the object are those of the text. -/
theorem data_refused : ¬Executes (text, { good with data := [⟨1, 1, [0]⟩] }) := fun h => by
  have := (h.2 _ _ (placed { good with data := [⟨1, 1, [0]⟩] } rfl (by decide +kernel))).1
  simp [Image.program, Object.link, text] at this

/-- AArch64 code may begin at any multiple of 4. -/
theorem word_aligned : Placed (⟨[], [], []⟩, ⟨true, [], [], []⟩) ⟨true, [], [], []⟩ 4 := ⟨⟨default, rfl⟩, fun _ => rfl, fun _ _ _ h => by simp at h⟩

/-- Stores next to the code and loads from it spare it; stores to its first or last byte do not. -/
theorem spared : (∀ e ∈ [⟨0, 4088, 8, true, []⟩, ⟨0, 4103, 8, true, []⟩, ⟨0, 4096, 8, false, []⟩], Spares (good.link choice) 4096 e) ∧
    ∀ e ∈ [⟨0, 4089, 8, true, []⟩, ⟨0, 4102, 1, true, []⟩], ¬Spares (good.link choice) 4096 e := by
  unfold Spares; decide +kernel

/-! ## Addresses of data -/

def block : Data := ⟨8, 8, [7]⟩
/-- lea rax, [data + 8]; ret, and the same address by adrp and add -/
def intel : Program × Object := (⟨[op .lea [.r 0 64, .mem { sym := some (.data 0), disp := 8 }], op .ret], [block], []⟩,
  ⟨false, [([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], [3])], [0, 7, 8], [block]⟩)
def arm : Program × Object := (⟨[{ adr 1 (.data 0) 8 with sees := observer }, { mn := .a .ret, sees := observer }], [block], []⟩,
  ⟨true, [([0, 0, 0, 0, 0, 0, 0, 0, 0xc0, 0x03, 0x5f, 0xd6], [0, 0])], [0, 8, 12], [block]⟩)

theorem placed_iff {x : Program × Object} {c base} (h : base.toNat % 4 = 0) : Placed x (x.2.link c) base ↔ resolved x.1 (x.2.link c) observer base = true :=
  ⟨fun k => resolved_iff.2 k.2.2, fun k => ⟨⟨c, rfl⟩, fun _ => h, resolved_iff.1 k⟩⟩

/-- With the code at 0x1ff0 and the data 0x20 bytes further, on the next page, the right address is accepted; another address, page or register is not. -/
theorem addresses : (∀ e ∈ [(intel, [0x21]), (arm, [0xb0000001, 0x91006021])], Placed e.1 (e.1.2.link (fun _ => 0x20, fun _ k => e.2.getD k 0)) 0x1ff0) ∧
    ∀ e ∈ [(intel, [0x19]), (arm, [0xb0000001, 0x91004021]), (arm, [0x90000001, 0x91006021]), (arm, [0xb0000002, 0x91006021])],
      ¬Placed e.1 (e.1.2.link (fun _ => 0x20, fun _ k => e.2.getD k 0)) 0x1ff0 := by
  simp only [placed_iff (show (0x1ff0 : W).toNat % 4 = 0 by decide)]
  decide +kernel

/-- The same address by nop and adr is accepted; another distance, another register or another instruction in place of the nop is not. -/
theorem near_addresses : Placed arm (arm.2.link (fun _ => 0x20, fun _ k => [0xd503201f, 0x10000121].getD k 0)) 0x1ff0 ∧
    ∀ e ∈ [[0xd503201f, 0x10000141], [0xd503201f, 0x10000122], [0xd503233f, 0x10000121], [0xb0000001, 0x10000121]],
      ¬Placed arm (arm.2.link (fun _ => 0x20, fun _ k => e.getD k 0)) 0x1ff0 := by
  simp only [placed_iff (show (0x1ff0 : W).toNat % 4 = 0 by decide)]
  decide +kernel

/-- A run of the text that stores into the code need not be a run on the bytes: after mov [rdi], rsi over its own end, the bytes do not return. -/
theorem overwriting : let I : Image := ⟨false, [0x48, 0x89, 0x37, 0xc3], [0, 3, 4], []⟩
    let s := { start I 0 with reg := fun l => if l = 4 then 1032 else if l = 7 then 4099 else 6 }
    ((run (textEnvOf [op .mov [.mem { base := some 7, size := 8 }, .r 6 64], op .ret] I) 2 none' s).any (·.1.rip == 256) && (runM I.fetch observer 2 none' s).isNone) = true := by
  decide +kernel

/-- An object that cannot lie in a memory with its data fails as well. -/
theorem crowded_rejected : ¬Executes (text, { good with data := [⟨1, 2 ^ 64 + 1, []⟩] }) := fun ⟨⟨_, _, _, ⟨_, ⟨c, e⟩, _⟩, _, h⟩, _⟩ => by
  subst e
  have := (h (c.1 0, ⟨1, 2 ^ 64 + 1, []⟩) (.head _)).2.1
  simp only at this; omega

/-! ## Calls from C -/

theorem returns_iff {ρ : Frame} {a64 p m u s tr r} : ρ.Returns a64 p m u s tr r ↔ ∃ s', PQ.Steps ρ.env u s s' tr ∧ ρ.Ended a64 p m s s' tr r := Iff.rfl

/-- A block that is only read and lies on the code, and two that may be written, next to the code on both sides. -/
def memory : NistP.Edge.Mem := #[⟨#[.unset], false, 1, none, 0⟩, ⟨#[.unset], true, 1, none, 0⟩, ⟨#[.unset], true, 1, none, 0⟩]
def returns : Results := fun f args m r => f = "routine" ∧ ∃ n, args = [.int n] ∧ m = memory ∧ r = (.int n, m)

theorem spots {O : Object} (d : O.data = []) {w a} (e : (frame (O.link choice)).spot false (O.link choice).program memory w = some a) :
    w = .stack ∧ a = (520, 512, true) ∨ w = .link ∧ a = (1032, 8, false) ∨ w = .block 0 ∧ a = (4096, 1, false) ∨ w = .block 1 ∧ a = (4095, 1, true) ∨
      w = .block 2 ∧ a = (4096 + (O.link choice).bytes.length, 1, true) := by
  rcases w with _ | _ | _ | (_ | _ | _ | _) <;> simp [Frame.spot, Image.program, Object.link, d, memory] at e <;> simp [← e, frame, Object.link]

theorem calls {O : Object} (d : O.data = []) (len : (O.link choice).bytes.length ≤ 16) (some : 0 < (O.link choice).bytes.length) (zero : O.labels.getD 0 0 = 0) (n) :
    (frame (O.link choice)).Calls false (O.link choice).program memory 0 [.int n] (start (O.link choice) n) where
  loaded _ _ e := by simp [Image.program] at e
  low w a e := by rcases spots d e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only <;> omega
  apart w w' a a' ne e e' _ := by
    rcases spots d e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases spots d e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact (ne rfl).elim | (simp only; omega)
  placed b x e := by rcases b with _ | _ | _ | b <;> cases e <;> exact Nat.one_dvd _
  data j z e := by simp [Image.program, Object.link, d] at e
  holds b o := by rcases b with _ | _ | _ | b <;> rcases o with _ | o <;> simp [NistP.Edge.Mem.cell, memory]
  rip := by simp only [frame, start, Image.symbols, Object.link, zero]; rfl
  args i v e := by rcases i with _ | i <;> cases e; simp [start, Frame.word, Frame.abi, Sig.arg, argReg]
  sp := ⟨by simp [start, frame, Frame.abi, Sig.sp, rsp], (by decide : 512 ≤ (1032 : W).toNat), (by decide : (1032 : W).toNat % 16 = 8)⟩
  link := by simp [frame, start, Mem.word, Mem.readNat]
  mxcsr _ := by simp [start, Loc.mxcsr, Loc.zf]

/-- The premises of `Fetched` hold for each word, so the runs on the bytes have one trace, return the word, keep rbx and store nothing next above the stack pointer. -/
theorem behaves {O : Object} (h : Build.Fetched ⟨false, [text], ⟨[], []⟩⟩ [(text, O)] returns fun _ _ _ => 0) (x : O.a64 = false) (d : O.data = [])
    (len : (O.link choice).bytes.length ≤ 16) (some : 0 < (O.link choice).bytes.length) (zero : O.labels.getD 0 0 = 0) : ∃ tr, ∀ n < 2, (runM (O.link choice).fetch observer 9 none' (start (O.link choice) n)).isNone = true →
      (256, .ofNat 64 n, 0, tr) ∈ ends (O.link choice) n ∧ ∀ e ∈ tr, e.isStore = true → e.size = 0 ∨ e.addr.toNat + e.size ≤ 1032 ∨ 4095 ≤ e.addr.toNat := by
  obtain ⟨T, h⟩ := h
  refine ⟨T "routine" 0 (O.link choice) 4096 (frame (O.link choice)), fun n hn stop => ?_⟩
  obtain ⟨y, hy, -, entry, look, run⟩ := h "routine" [.int n] memory (by decide) ⟨_, rfl, n, rfl, rfl, rfl⟩
  cases List.mem_singleton.1 hy; cases look
  obtain ⟨r, s', ⟨-, k, e, -, rfl⟩, f, q1, -, q3, q4, -, -, q7⟩ := run (O.link choice) 4096 (frame _) (start _ n) none' (placed O x len) rfl
    (calls d len some zero n)
    (inside _ len n) fun w a e wr => by rcases spots d e with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | exact .inl (by decide) | exact .inr (Nat.le_refl _) | cases wr
  cases e
  have v : s'.reg 0 = .ofNat 64 n := by
    rcases q4 with q | q; · cases q
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact (NistP.Edge.Val.int.inj q).symm)
  refine ⟨by have := ends_mem stop f; rwa [q1, v, q3 3 (by decide)] at this, fun e he st => (q7 e he).imp_right fun ⟨w, a, k, b', b, c⟩ => ?_⟩
  rcases spots d k with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl b
  · cases c st
  · cases c st
  all_goals simp only at b'; omega

def agrees (O : Object) : Bool := let I := O.link choice
  (ends I 0).any fun a => (ends I 1).any fun b => a.1 == 256 && b.1 == 256 && a.2.1 == 0 && b.2.1 == 1 && a.2.2.1 == 0 && b.2.2.1 == 0 && a.2.2.2 == b.2.2.2 &&
    a.2.2.2.all fun e => !e.isStore || e.size == 0 || e.addr.toNat + e.size ≤ 1032 || 4095 ≤ e.addr.toNat

theorem rejected {O : Object} (x : O.a64 = false) (d : O.data = []) (len : (O.link choice).bytes.length ≤ 16) (some : 0 < (O.link choice).bytes.length) (zero : O.labels.getD 0 0 = 0)
    (c : (stops O && !agrees O) = true) : ¬Build.Fetched ⟨false, [text], ⟨[], []⟩⟩ [(text, O)] returns fun _ _ _ => 0 := fun h => by
  obtain ⟨tr, h⟩ := behaves h x d len some zero
  simp only [stops, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at c
  obtain ⟨a, q⟩ := h 0 (by decide) c.1.1
  refine c.2 (List.any_eq_true.2 ⟨_, a, List.any_eq_true.2 ⟨_, (h 1 (by decide) c.1.2).1, ?_⟩⟩)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_true, true_and]
  refine ⟨by decide, fun e he => ?_⟩
  cases k : e.isStore
  · exact .inl (.inl (.inl rfl))
  · rcases q e he k with a | a | a <;> simp [a]

theorem good_agrees : (stops good && agrees good) = true := by decide +kernel
theorem faults_rejected : ∀ O ∈ [other, wide, branching, leaking, clobbering, storing], ¬Build.Fetched ⟨false, [text], ⟨[], []⟩⟩ [(text, O)] returns fun _ _ _ => 0 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact rejected rfl rfl (by decide) (by decide) rfl (by decide +kernel)

/-- The object has to be that of a file of the build. -/
theorem foreign_rejected : ¬Build.Fetched ⟨false, [], ⟨[], []⟩⟩ [(text, good)] returns fun _ _ _ => 0 := fun ⟨_, h⟩ =>
  nomatch h "routine" [.int 0] memory (by decide) ⟨_, rfl, 0, rfl, rfl, rfl⟩

/-! ## Entry code -/

theorem entry_named {x name a64 ins post P f} (h : Edge.LeafFetched x) (l : Edge.Leaf x.1 name a64 ins post P f) {I : Image} (can : I.Possible (Placed x I)) :
    I.Valid (Placed x I) observer (Edge.contract a64 ins post x.1.data.length ((x.1.labels.lookup name).getD 0)) f P := by
  obtain ⟨_, e, v⟩ := h _ _ _ _ _ _ l
  exact e ▸ v I can

/-- A return, at which all labels lie. -/
def idle : Object := ⟨false, [([0xc3], [])], [], []⟩

theorem idle_rejected : ¬Edge.LeafFetched (Code.edge_x86, idle) := fun h => by
  obtain ⟨entry, -, h⟩ := h _ _ _ _ _ _ Edge.enter_x86
  rw [show (Code.edge_x86, idle).1.data.length = 0 from rfl] at h
  have at' : (idle.link choice).At (Placed (Code.edge_x86, idle) (idle.link choice)) 4096 := ⟨by decide, ⟨_, rfl⟩, nofun, fun k i l hk r => by
    have := List.all_eq_true.1 (by decide +kernel : Code.edge_x86.code.all plain = true) i (List.mem_of_getElem? hk)
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [row_plain this.1 (fun d q => by simp [q] at this) r]; nofun⟩
  obtain ⟨-, h⟩ := h _ ⟨4096, _, at', inside _ (by decide) 0, nofun⟩
  obtain ⟨T, pad, -, h⟩ := h 4096 at'
  have all : (Edge.contract false [Loc.mxcsr] [(rax, .out 0), (Loc.mxcsr, .c 0x1fbf)] 0 entry).all (idle.link choice).program =
    [⟨0, 0, 8, true⟩, ⟨0, 8, 16, false⟩] := rfl
  obtain ⟨n, s', es, r, -, post, -⟩ := h (fun _ => 1024) [0x1fbf, 256] (start _ 0) none'
    ⟨nofun, by rw [all]; simp, by simp [Edge.contract], by rw [all]; simp⟩
    ⟨rfl, nofun, fun e he => by
      rcases he with _ | ⟨_, _ | ⟨_, _ | ⟨_, he⟩⟩⟩
      · rfl
      · rfl
      · exact ⟨256, rfl, fun _ _ j hj _ => (by decide +kernel : ∀ j < 8, (start (idle.link choice) 0).mem (addr (fun _ => 1024) 0 (8 * 1 + j)) = byteOf [256] j) j hj⟩
      · cases he⟩ trivial (inside _ (by decide) 0) (by simp [Edge.contract, Apart, addr])
  have v : s'.reg 0 = 0x1fbf := post.places (.reg rax, .out 0) (.head _)
  have := ends_mem (by decide +kernel) ⟨n, r⟩
  rw [v] at this
  exact absurd (List.any_eq_true.2 ⟨_, this, rfl⟩) (by decide +kernel : ¬(ends (idle.link choice) 0).any (·.2.1 == 0x1fbf) = true)

end PQ.Bytes.Controls
