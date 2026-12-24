import Proof.Arm.TermKeccak
import Proof.Frodo.Contracts

/-!
# What the four fused routines of FrodoKEM share

`sa_mla`, `as_mla`, `sa_dot` and `as_dot` each compute a product and permute Keccak states in one
routine. A body is one step of the product. After a setup, each state is loaded, taken through 24
rounds and stored, with `per` bodies in each round. A loop of single bodies follows, and `sa_dot`
alone has one more loop, over the low bytes. `Fused.main` is the segment from the entry to the end
of the loop of single bodies, from the checks of the blocks and from what a routine proves of the
invariant of its vector registers. `Fused.finish` is the last block and the return.
-/

namespace FrodoAsm.Arm.Fused

open Term Keccak

/-- The arguments of a call. `fr` is the address of the frame. -/
structure Args where
  out : BitVec 64
  tab : BitVec 64
  rk : BitVec 64
  st : BitVec 64
  rc : BitVec 64
  fr : BitVec 64
  ra : BitVec 64
  n : Nat
  idx : Nat
  p : Nat

/-- A part of the table from the pointer of a loop: offset, length, and whether it is written. -/
abbrev Win := List (Nat × Nat × Bool)

/-- The code of a routine, its labels, and what its blocks leave. -/
structure Shape where
  prog : List (BitVec 32)
  toPlain : Nat
  round : Nat
  toRound : Nat
  toState : Nat
  group : Nat
  toGroup : Nat
  /-- The bytes of the output. -/
  olen : Nat
  /-- Whether the table is written. -/
  tw : Bool
  /-- The bytes of the table that a body advances by. -/
  step : Nat
  /-- The bodies in a round. -/
  per : Nat
  /-- The parts of the table that `k` bodies use. -/
  win : Nat → Win
  /-- What `k` bodies leave. Region 1 is the frame from byte 56, and region `3 + i` is part `i`. -/
  body : Nat → Want
  /-- What the setup leaves. The regions are the frame, the keys and 256 bytes of the table. -/
  setup : Want

/-- The regions of a call. -/
def tops (K : Shape) (a : Args) : List Top :=
  [⟨a.fr, 464, true⟩, ⟨a.out, K.olen, true⟩, ⟨a.tab, 32 * a.n + 256, K.tw⟩, ⟨a.rk, 176, false⟩,
    ⟨a.st, 200 * a.p, true⟩, ⟨a.rc, 192, false⟩]

/-- The registers at the entry. -/
structure Entry (a : Args) (s : St) : Prop where
  x0 : s.regs 0#5 = a.out
  x1 : s.regs 1#5 = a.tab
  x2 : s.regs 2#5 = a.rk
  x3 : s.regs 3#5 = BitVec.ofNat 64 a.n
  x4 : s.regs 4#5 = BitVec.ofNat 64 a.idx
  x5 : s.regs 5#5 = a.st
  x6 : s.regs 6#5 = BitVec.ofNat 64 a.p
  x7 : s.regs 7#5 = a.rc
  x30 : s.regs 30#5 = a.ra
  sp : s.regs 31#5 = a.fr + 464#64

/-- A word of the frame. -/
abbrev slot (a : Args) (o : Nat) (m : Memory) : BitVec 64 :=
  load64 (a.fr + BitVec.ofNat 64 o) m

/-- State `v` in a memory. -/
abbrev state (a : Args) (v : Nat) (m : Memory) : List (BitVec 64) :=
  memory_words (a.st + BitVec.ofNat 64 (200 * v)) 25 m

/-- The round constants are in memory. -/
abbrev consts (a : Args) (m : Memory) : Prop := memory_words a.rc 24 m = round_constants

/-- What holds from the setup to the return, after `v` states. -/
structure Base (a : Args) (v : Nat) (s0 s : St) : Prop where
  entry : Entry a s0
  sp : s.regs 31#5 = a.fr
  x18 : s.regs 18#5 = s0.regs 18#5
  rc : slot a 56 s.mem = a.rc
  out : slot a 64 s.mem = a.out
  tab : slot a 72 s.mem = a.tab
  d : ∀ i, i < 8 → slot a (304 + 8 * i) s.mem = bits_at (s0.simd (BitVec.ofNat 5 (8 + i))) 0 64
  x : ∀ i, i < 12 → slot a (368 + 8 * i) s.mem = s0.regs (BitVec.ofNat 5 (19 + i))
  done : consts a s0.mem → ∀ w, w < v → state a w s.mem = keccak_f (state a w s0.mem)
  left : ∀ w, v ≤ w → w < a.p → state a w s.mem = state a w s0.mem

/-- The words of the frame that the loops over states and rounds keep, at byte `o` of the table. -/
structure Slots (a : Args) (v o : Nat) (m : Memory) : Prop where
  st : slot a 0 m = a.st + BitVec.ofNat 64 (200 * v)
  rcEnd : slot a 16 m = a.rc + 192#64
  ptr : slot a 32 m = a.tab + BitVec.ofNat 64 o
  tabEnd : slot a 40 m = a.tab + BitVec.ofNat 64 (32 * a.n)
  count : slot a 48 m = BitVec.ofNat 64 (a.p - v)

/-- The bytes of a region from offset `lo` to offset `hi` are the same in two memories. -/
def Same (b : BitVec 64) (lo hi : Nat) (m m' : Memory) : Prop :=
  ∀ off len, lo ≤ off → off + len ≤ hi →
    load_nat (b + BitVec.ofNat 64 off) len m' = load_nat (b + BitVec.ofNat 64 off) len m

/-- `Same` of a word of 64 bits. -/
theorem Same.x {b : BitVec 64} {lo hi : Nat} {m m' : Memory} (h : Same b lo hi m m') {off : Nat}
    (h1 : lo ≤ off) (h2 : off + 8 ≤ hi) :
    load64 (b + BitVec.ofNat 64 off) m' = load64 (b + BitVec.ofNat 64 off) m :=
  congrArg (BitVec.ofNat 64) (h off 8 h1 h2)

/-- `Same` of a word of 128 bits. -/
theorem Same.q {b : BitVec 64} {lo hi : Nat} {m m' : Memory} (h : Same b lo hi m m') {off : Nat}
    (h1 : lo ≤ off) (h2 : off + 16 ≤ hi) :
    load128 (b + BitVec.ofNat 64 off) m' = load128 (b + BitVec.ofNat 64 off) m :=
  congrArg (BitVec.ofNat 128) (h off 16 h1 h2)

private theorem state_same {a : Args} {lo hi w : Nat} {m m' : Memory} (h : Same a.st lo hi m m')
    (h1 : lo ≤ 200 * w) (h2 : 200 * w + 200 ≤ hi) : state a w m' = state a w m := by
  rw [state, state, memory_words_def, memory_words_def]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.x (by omega) (by omega)

/-- `Base` after a block that keeps the two registers, the frame from byte 56 and the states. -/
theorem Base.keep {a : Args} {v : Nat} {s0 s s' : St} (h : Base a v s0 s) (hv : v ≤ a.p)
    (h31 : s'.regs 31#5 = s.regs 31#5) (h18 : s'.regs 18#5 = s.regs 18#5)
    (hf : Same a.fr 56 464 s.mem s'.mem) (hs : Same a.st 0 (200 * a.p) s.mem s'.mem) :
    Base a v s0 s' :=
  ⟨h.entry, h31.trans h.sp, h18.trans h.x18, (hf.x (by omega) (by omega)).trans h.rc,
    (hf.x (by omega) (by omega)).trans h.out, (hf.x (by omega) (by omega)).trans h.tab,
    fun i hi => (hf.x (by omega) (by omega)).trans (h.d i hi),
    fun i hi => (hf.x (by omega) (by omega)).trans (h.x i hi),
    fun hc w hw => (state_same hs (by omega) (by omega)).trans (h.done hc w hw),
    fun w h1 h2 => (state_same hs (by omega) (by omega)).trans (h.left w h1 h2)⟩

/-! ## The regions and the checks of the blocks -/

/-- The two parts of the frame and a third region. -/
def frameL (r : Region) : List Region := [⟨.x 31, 0, 56, true⟩, ⟨.x 31, 56, 408, false⟩, r]

/-- The parts of the table from the pointer `b`. -/
def winL (b : T) (w : Win) : List Region := w.map fun p => ⟨b, p.1, p.2.1, p.2.2⟩

/-- The places of the parts of the table, from byte `o`. -/
def winP (o : Nat) (w : Win) : List (Nat × Nat) := w.map fun p => (2, o + p.1)

/-- The parts end by byte `top`, are written only where the table is, and are in order. -/
def winOk (tw : Bool) (top : Nat) : Win → Bool
  | [] => true
  | p :: ps => Nat.ble (p.1 + p.2.1) top && (!p.2.2 || tw) &&
    ps.all (fun q => Nat.ble (p.1 + p.2.1) q.1) && winOk tw top ps

/-- The regions of the setup. -/
def setupL : List Region :=
  [⟨.x 31, W - 464, 464, true⟩, ⟨.x 2, 0, 176, false⟩, ⟨.x 1, 0, 256, false⟩]

/-- The regions of the blocks that load and store a state. -/
def stateL (w : Bool) : List Region := frameL ⟨.ld false 0 0, 0, 200, w⟩

/-- The regions of a round. -/
def roundL (K : Shape) : List Region :=
  frameL ⟨.ld false 0 8, 0, 8, false⟩ ++ winL (.ld false 0 32) (K.win K.per)

/-- The regions of a single body. -/
def groupL (K : Shape) : List Region := frameL ⟨.ld false 1 0, 0, 8, false⟩ ++ winL (.x 5) (K.win 1)

/-- The frame that the setup writes. -/
def setupW : Want where
  xs := [(31, .addc (.x 31) (W - 464)), (18, .x 18), (6, .x 6)]
  cx := [(0, 0, .x 5), (0, 16, .addc (.x 7) 192), (0, 32, .x 1),
      (0, 40, .opx .add 5 (.x 1) (.x 3)), (0, 48, .x 6), (0, 56, .x 7), (0, 64, .x 0),
      (0, 72, .x 1)] ++
    ((List.range 8).map (fun i => (0, 304 + 8 * i, .opx .half 0 (.q (8 + i)) (.c 0))) ++
      (List.range 12).map fun i => (0, 368 + 8 * i, .x (19 + i)))

/-- The registers and the words of the frame after a block. -/
def ctlW (t0 t8 t32 t48 : T) (xs : List (Nat × T)) (zf : List (T × T)) : Want where
  xs := (31, .x 31) :: (18, .x 18) :: xs
  cx := [(0, 0, t0), (0, 8, t8), (0, 16, .ld false 0 16), (0, 32, t32), (0, 40, .ld false 0 40),
    (0, 48, t48)]
  zf := zf

/-- The vector registers are as they were. -/
def vecW : Want where
  qs := (List.range 32).map fun i => (i, .q i)

/-- A word of the first part of the frame. -/
abbrev sl (o : Nat) : T := .ld false 0 o

/-- The checks of the blocks and of the branches. -/
structure Checked (K : Shape) : Prop where
  setup : passes (block dec setupL K.prog 0 K.toPlain)
    (fun σ => setupW.ok setupL σ && K.setup.ok setupL σ) = true
  load : passes (block dec (stateL false) K.prog (K.toPlain + 1) K.round)
    (fun σ => (ctlW (sl 0) (.ld false 1 0) (sl 32) (sl 48) [] []).ok (stateL false) σ &&
      vecW.ok [] σ && (loadW 2).ok (stateL false) σ) = true
  round : passes (block dec (roundL K) K.prog K.round K.toRound)
    (fun σ => (ctlW (sl 0) (.addc (sl 8) 8) (.addc (sl 32) (K.step * K.per)) (sl 48) []
        [(.addc (sl 8) 8, sl 16)]).ok (roundL K) σ &&
      (K.body K.per).ok (roundL K) σ && roundOk (.ld false 2 0) σ) = true
  store : passes (block dec (stateL true) K.prog (K.toRound + 1) K.toState)
    (fun σ => (ctlW (.addc (sl 0) 200) (sl 8) (sl 32) (.addc (sl 48) (W - 1)) []
        [(sl 48, .c 1)]).ok (stateL true) σ && vecW.ok [] σ &&
      (storeW 2).ok (stateL true) σ) = true
  plain : passes (block dec (frameL ⟨.ld false 1 0, 0, 8, false⟩) K.prog (K.toState + 1) K.group)
    (fun σ => (ctlW (sl 0) (sl 8) (sl 32) (sl 48) [(5, sl 32), (6, sl 40)] []).ok
      (frameL ⟨.ld false 1 0, 0, 8, false⟩) σ && vecW.ok [] σ) = true
  group : passes (block dec (groupL K) K.prog K.group K.toGroup)
    (fun σ => (ctlW (sl 0) (sl 8) (sl 32) (sl 48) [(5, .addc (.x 5) K.step), (6, .x 6)]
        [(.addc (.x 5) K.step, .x 6)]).ok (groupL K) σ && (K.body 1).ok (groupL K) σ) = true
  branches : (branch_at K.prog K.toPlain (0xB4000000#32 ||| (6#5).setWidth 32) (K.toState + 1) &&
    branch_at K.prog K.toRound 0x54000001#32 K.round &&
    branch_at K.prog K.toState 0x54000001#32 (K.toPlain + 1) &&
    branch_at K.prog K.toGroup 0x54000001#32 K.group &&
    winOk K.tw (K.step + 256) (K.win 1) && winOk K.tw (K.step * K.per + 256) (K.win K.per)) = true

/-- The environment of `k` bodies from body `u`, and what the memory keeps. -/
structure Body (K : Shape) (a : Args) (u k : Nat) (s : St) (e : Env) (s' : St) : Prop where
  simd : e.simd = s.simd
  mem : e.mem = s.mem
  frame : ∀ o, place e.addrs 1 o = a.fr + BitVec.ofNat 64 (56 + o)
  part : ∀ i p o, (K.win k)[i]? = some p →
    place e.addrs (3 + i) o = a.tab + BitVec.ofNat 64 (K.step * u + p.1 + o)
  got : (K.body k).got e s'
  fr : Same a.fr 56 464 s.mem s'.mem
  tab : ∀ lo hi, hi ≤ 32 * a.n + 256 → (∀ p, p ∈ K.win k → p.2.2 = true →
    hi ≤ K.step * u + p.1 ∨ K.step * u + p.1 + p.2.1 ≤ lo) → Same a.tab lo hi s.mem s'.mem

/-- What a routine proves of the invariant `VI` of its product after `u` of `N` bodies. -/
structure Product {γ : Type} (K : Shape) (a : Args) (N : Nat) (VI : Nat → γ → St → St → Prop) :
    Prop where
  count : K.step * N = 32 * a.n
  room : K.per * (24 * a.p) < N
  small : a.n < 2 ^ 32
  pos : 0 < K.step ∧ 0 < K.per
  keep : ∀ u g s0 s s', VI u g s0 s → s'.simd = s.simd → Same a.fr 56 464 s.mem s'.mem →
    Same a.tab 0 (32 * a.n + 256) s.mem s'.mem → VI u g s0 s'
  setup : ∀ g s0 s', Entry a s0 → K.setup.got ⟨s0.regs, s0.simd, s0.mem,
      [a.fr + 0#64, a.rk + 0#64, a.tab + 0#64]⟩ s' →
    Same a.tab 0 (32 * a.n + 256) s0.mem s'.mem → VI 0 g s0 s'
  step : ∀ u k g s0 s e s', k = 1 ∨ k = K.per → u + k ≤ N → Entry a s0 → VI u g s0 s →
    Body K a u k s e s' → VI (u + k) g s0 s'

/-! ## A block between the setup and the end -/

variable {γ : Type} {K : Shape} {a : Args} {pc : BitVec 64} {N : Nat}
  {VI : Nat → γ → St → St → Prop}

/-- The places of the regions of such a block. -/
def midP (t o off : Nat) (w : Win) : List (Nat × Nat) := [(0, 0), (0, 56), (t, o)] ++ winP off w

private theorem zip_mid (r : Region) (b : T) (t o off : Nat) (w : Win) :
    (midP t o off w).zip (frameL r ++ winL b w) =
      ((0, 0), ⟨.x 31, 0, 56, true⟩) :: ((0, 56), ⟨.x 31, 56, 408, false⟩) :: ((t, o), r) ::
        w.map fun p => ((2, off + p.1), ⟨b, p.1, p.2.1, p.2.2⟩) := by
  simp [midP, frameL, winL, winP, List.zip_map']

private theorem of_winOk {tw : Bool} {hi : Nat} {w : Win} (h : winOk tw hi w = true) :
    (∀ p, p ∈ w → p.1 + p.2.1 ≤ hi ∧ (p.2.2 = true → tw = true)) ∧
      w.Pairwise fun p q => p.1 + p.2.1 ≤ q.1 := by
  induction w with
  | nil => simp
  | cons p ps ih =>
    simp only [winOk, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨List.forall_mem_cons.2 ⟨⟨h1, fun hw => by simpa [hw] using h2⟩, (ih h4).1⟩,
      List.pairwise_cons.2 ⟨h3, (ih h4).2⟩⟩

/-- What such a block leaves as it was, and the addresses of its regions. -/
structure Mid (a : Args) (r : Region) (c : BitVec 64) (o off : Nat) (w : Win) (s : St) (e : Env)
    (s' : St) : Prop where
  regs : e.regs = s.regs
  simd : e.simd = s.simd
  mem : e.mem = s.mem
  p0 : ∀ x, place e.addrs 0 x = a.fr + BitVec.ofNat 64 x
  p1 : ∀ x, place e.addrs 1 x = a.fr + BitVec.ofNat 64 (56 + x)
  p2 : place e.addrs 2 0 = c + BitVec.ofNat 64 o
  part : ∀ i p x, w[i]? = some p → place e.addrs (3 + i) x = a.tab + BitVec.ofNat 64 (off + p.1 + x)
  fr : Same a.fr 56 464 s.mem s'.mem
  tab : ∀ lo hi, hi ≤ 32 * a.n + 256 → (∀ p, p ∈ w → p.2.2 = true →
    hi ≤ off + p.1 ∨ off + p.1 + p.2.1 ≤ lo) → Same a.tab lo hi s.mem s'.mem
  st : ∀ lo hi, hi ≤ 200 * a.p → (r.w = true → hi ≤ o ∨ o + r.len ≤ lo) →
    Same a.st lo hi s.mem s'.mem

/-- A block whose third region is in the states (`t = 4`) or in the round constants (`t = 5`). -/
theorem mid (ha : Apart (tops K a) pc (4 * K.prog.length)) (hal : aligned 16 a.fr) {r : Region}
    {b : T} {w : Win} {lo hi : Nat} {chk : Sym → Bool}
    (hok : passes (block dec (frameL r ++ winL b w) K.prog lo hi) chk = true) (t o off : Nat)
    {c : BitVec 64} {ext : Nat} (hw : winOk K.tw ext w = true) (hext : off + ext ≤ 32 * a.n + 256)
    (ht : t = 4 ∧ c = a.st ∧ o + r.len ≤ 200 * a.p ∨
      t = 5 ∧ c = a.rc ∧ r.w = false ∧ o + r.len ≤ 192)
    (hr : r.lo = 0) {P R : γ → St → St → Prop}
    (hpre : ∀ g s0 s (e : Env), P g s0 s → e.regs = s.regs → e.mem = s.mem →
      (∀ x, place e.addrs 0 x = a.fr + BitVec.ofNat 64 x) →
      place e.addrs 1 0 = a.fr + BitVec.ofNat 64 56 →
      s.regs 31#5 = a.fr ∧ (r.base.eval e).x = c + BitVec.ofNat 64 o ∧
        (w ≠ [] → (b.eval e).x = a.tab + BitVec.ofNat 64 off))
    (hpost : ∀ g s0 s σ e s', agrees_outside (writable (tops K a)) s0.mem s.mem → P g s0 s →
      chk σ = true → After e (frameL r ++ winL b w) σ s' → Mid a r c o off w s e s' → R g s0 s') :
    Seg (tops K a) pc K.prog (ins pc lo) P (ins pc hi) R := by
  obtain ⟨w1, w2⟩ := of_winOk hw
  have hc : (top (tops K a) t).addr = c := by rcases ht with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  have hps : Parts (tops K a) (midP t o off w) (frameL r ++ winL b w) := by
    refine ⟨by simp [midP, frameL, winL, winP], ?_, ?_⟩
    · rw [zip_mid]
      simp only [List.forall_mem_cons, List.forall_mem_map]
      refine ⟨by simp [top, tops], by simp [top, tops], ?_, fun p hp => ?_⟩
      · rcases ht with ⟨rfl, -, h⟩ | ⟨rfl, -, h', h⟩ <;> simp [top, tops, *]
      · have := w1 p hp
        exact ⟨by simp [tops], show off + p.1 + p.2.1 ≤ 32 * a.n + 256 by omega, this.2⟩
    · rw [zip_mid]
      simp only [List.pairwise_cons, List.forall_mem_cons, List.forall_mem_map, List.pairwise_map]
      refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
      exact w2.imp fun h _ _ => by omega
  have p0 : ∀ (s : St) x, place (s.env (tops K a) (midP t o off w)).addrs 0 x =
      a.fr + BitVec.ofNat 64 x := fun s x => by simp [place, St.env, addrs_of, midP, top, tops]
  have p1 : ∀ (s : St) x, place (s.env (tops K a) (midP t o off w)).addrs 1 x =
      a.fr + BitVec.ofNat 64 (56 + x) := fun s x => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  refine Seg.block ha hok (midP t o off w) hps (fun g s0 s _ hP => ?_)
    fun g s0 s σ s' hm hP hchk haf => hpost g s0 s σ _ s' hm hP hchk haf ?_
  · obtain ⟨h1, h2, h3⟩ := hpre g s0 s _ hP rfl rfl (p0 s) (p1 s 0)
    refine ⟨h1 ▸ hal, ?_⟩
    rw [zip_mid]
    simp only [List.forall_mem_cons, List.forall_mem_map]
    refine ⟨congrArg (· + _) h1.symm, congrArg (· + _) h1.symm, ?_, fun p hp => ?_⟩
    · rw [h2, hr, hc, BitVec.add_zero]
    · rw [h3 (List.ne_nil_of_mem hp), BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
  · have kept := fun i off' len => haf.kept ha hps (i := i) (off := off') (len := len)
    simp only [zip_mid, List.forall_mem_cons, List.forall_mem_map] at kept
    refine ⟨rfl, rfl, rfl, p0 s, p1 s, ?_, fun i p x hp => ?_, fun x l h1 h2 => ?_,
      fun lo hi h0 h x l h1 h2 => ?_, fun lo hi h0 h x l h1 h2 => ?_⟩
    · rw [← hc]
      exact BitVec.add_zero _
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, Nat.add_comm 3 i]
      simp [place, St.env, addrs_of, midP, winP, hp, top, tops]
    · exact kept 0 x l (by simp [tops]) h2 ⟨by omega, nofun, by omega, by omega⟩
    · refine kept 2 x l (by simp [tops]) (Nat.le_trans h2 h0) ⟨by omega, nofun, by omega, ?_⟩
      intro p hp hw _
      have := h p hp hw
      omega
    · refine kept 4 x l (by simp [tops]) (Nat.le_trans h2 h0) ⟨by omega, nofun, ?_, by omega⟩
      intro hw _
      have := h hw
      omega

/-- The values that `ctlW` gives. -/
private theorem of_ctl {r : Region} {c : BitVec 64} {o off : Nat} {w : Win} {s s' : St} {e : Env}
    (m : Mid a r c o off w s e s') {t0 t8 t32 t48 : T} {xs : List (Nat × T)} {zf : List (T × T)}
    (h : (ctlW t0 t8 t32 t48 xs zf).got e s') :
    (s'.regs 31#5 = s.regs 31#5 ∧ s'.regs 18#5 = s.regs 18#5) ∧
      (slot a 16 s'.mem = slot a 16 s.mem ∧ slot a 40 s'.mem = slot a 40 s.mem) ∧
      slot a 0 s'.mem = (t0.eval e).x ∧ slot a 8 s'.mem = (t8.eval e).x ∧
      slot a 32 s'.mem = (t32.eval e).x ∧ slot a 48 s'.mem = (t48.eval e).x ∧
      ∀ x, ((sl x).eval e).x = slot a x s.mem := by
  have hx := h.x
  have hc := h.cx
  simp only [ctlW, List.forall_mem_cons, T.eval, loaded, m.p0, m.regs, m.mem] at hx hc
  exact ⟨⟨hx.1, hx.2.1⟩, ⟨hc.2.2.1, hc.2.2.2.2.1⟩, hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.2.1,
    fun x => by simp only [T.eval, loaded, m.p0, m.mem]⟩

private theorem of_vec {e : Env} {L : List Region} {σ : Sym} {s' : St} (h : After e L σ s')
    (hv : vecW.ok [] σ = true) : s'.simd = e.simd := by
  funext i
  have := (h.got (w := vecW) hv).q (i.toNat, .q i.toNat)
    (List.mem_map.2 ⟨_, List.mem_range.2 i.isLt, rfl⟩)
  simpa [T.eval] using this

private theorem add_ne {x : BitVec 64} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    x + BitVec.ofNat 64 i ≠ x + BitVec.ofNat 64 j ↔ i ≠ j := by
  rw [ne_eq, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

private theorem add_add (x : BitVec 64) (i j : Nat) :
    x + BitVec.ofNat 64 i + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-! ## The loops -/

/-- At the head of the loop over the states, after `v` of them. -/
def AtState (K : Shape) (a : Args) (VI : Nat → γ → St → St → Prop) (v : Nat) (g : γ) (s0 s : St) :
    Prop :=
  Base a v s0 s ∧ Slots a v (K.step * (K.per * (24 * v))) s.mem ∧ VI (K.per * (24 * v)) g s0 s

/-- At the head of the loop over the rounds of state `v`, after `r` of them. -/
def AtRound (K : Shape) (a : Args) (VI : Nat → γ → St → St → Prop) (v r : Nat) (g : γ)
    (s0 s : St) : Prop :=
  Base a v s0 s ∧ Slots a v (K.step * (K.per * (24 * v + r))) s.mem ∧
    VI (K.per * (24 * v + r)) g s0 s ∧ slot a 8 s.mem = a.rc + BitVec.ofNat 64 (8 * r) ∧
    (consts a s0.mem → lazy (keccak r (state a v s0.mem)) s.regs)

/-- At the head of the loop of single bodies, after `u` bodies. -/
def AtGroup (K : Shape) (a : Args) (VI : Nat → γ → St → St → Prop) (u : Nat) (g : γ) (s0 s : St) :
    Prop :=
  Base a a.p s0 s ∧ s.regs 5#5 = a.tab + BitVec.ofNat 64 (K.step * u) ∧
    s.regs 6#5 = a.tab + BitVec.ofNat 64 (32 * a.n) ∧ VI u g s0 s

section
variable (ha : Apart (tops K a) pc (4 * K.prog.length)) (hal : aligned 16 a.fr) (hK : Checked K)
  (hP : Product K a N VI)
include ha hal hK hP

private theorem seg_setup :
    Seg (tops K a) pc K.prog (ins pc 0) (fun _ s0 s => s = s0 ∧ Entry a s0) (ins pc K.toPlain)
      fun g s0 s => (s.regs 6#5 = 0#64 ↔ a.p = 0) ∧ AtState K a VI 0 g s0 s := by
  have hps : Parts (tops K a) [(0, 0), (3, 0), (2, 0)] setupL := by
    refine ⟨rfl, ?_, ?_⟩ <;> simp [setupL, top, tops]
  refine Seg.block ha hK.setup _ hps (fun g s0 s _ h => ?_) fun g s0 s σ s' _ h hchk haf => ?_
  · obtain ⟨rfl, h⟩ := h
    refine ⟨h.sp ▸ aligned_16_add hal 464 (by decide), ?_⟩
    simp only [setupL, List.zip_cons_cons, List.forall_mem_cons, T.eval, St.env, h.sp, h.x1, h.x2]
    refine ⟨?_, rfl, rfl, by simp⟩
    rw [BitVec.add_assoc]
    rfl
  · obtain ⟨rfl, h⟩ := h
    rw [Bool.and_eq_true] at hchk
    have g1 := haf.got hchk.1
    have kept := fun i off len => haf.kept ha hps (i := i) (off := off) (len := len)
    have p0 : ∀ x, place (s.env (tops K a) [(0, 0), (3, 0), (2, 0)]).addrs 0 x =
        a.fr + BitVec.ofNat 64 x := fun x => by simp [place, St.env, addrs_of, top, tops]
    have hx := g1.x
    have hc := g1.cx
    simp only [setupW, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range, p0] at hx hc
    simp only [T.eval, FX.eval, St.env, h.x0, h.x1, h.x3, h.x5, h.x6, h.x7, h.sp] at hx hc
    obtain ⟨⟨c0, c16, c32, c40, c48, c56, c64, c72, -⟩, cd, cx⟩ := hc
    have hs := hP.small
    have hp : a.p < 2 ^ 64 := by
      have h1 := hP.count
      have h2 := hP.room
      have h3 := Nat.le_mul_of_pos_left N hP.pos.1
      have h4 := Nat.le_mul_of_pos_left (24 * a.p) hP.pos.2
      omega
    refine ⟨?_, ⟨h, ?_, hx.2.1, c56, c64, c72, cd, cx, fun _ _ hw => (Nat.not_lt_zero _ hw).elim,
      fun w _ hw => ?_⟩,
      ⟨?_, c16, ?_, ?_, c48⟩, hP.setup g s s' h (haf.got hchk.2) fun x l _ h2 => ?_⟩
    · rw [hx.2.2.1, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
      rfl
    · rw [hx.1, BitVec.add_assoc]
      exact BitVec.add_zero _
    · exact state_same (lo := 0) (hi := 200 * a.p)
        (fun x l _ h2 => kept 4 x l (by simp [tops]) h2 (by simp [setupL])) (by omega) (by omega)
    · exact c0.trans (BitVec.add_zero _).symm
    · exact c32.trans (BitVec.add_zero _).symm
    · refine c40.trans (congrArg (a.tab + ·) (BitVec.eq_of_toNat_eq ?_))
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · exact kept 2 x l (by simp [tops]) h2 (by simp [setupL])

private theorem seg_load {v : Nat} (hv : v < a.p) :
    Seg (tops K a) pc K.prog (ins pc (K.toPlain + 1)) (AtState K a VI v) (ins pc K.round)
      (AtRound K a VI v 0) := by
  refine mid ha hal (w := []) (b := .c 0) hK.load 4 (200 * v) 0 (ext := 0) rfl (by omega)
    (.inl ⟨rfl, rfl, by simp only; omega⟩) rfl (fun g s0 s e h _ hm p0 _ => ?_)
    fun g s0 s σ e s' _ h hchk haf m => ?_
  · exact ⟨h.1.sp, by simp only [T.eval, loaded, p0, hm]; exact h.2.1.st, fun h => absurd rfl h⟩
  · simp only [Bool.and_eq_true] at hchk
    obtain ⟨hb, hs, hvi⟩ := h
    obtain ⟨k, k', c0, c8, c32, c48, ev⟩ := of_ctl m (haf.got hchk.1.1)
    rw [ev] at c0 c32 c48
    refine ⟨hb.keep (by omega) k.1 k.2 m.fr (m.st _ _ (Nat.le_refl _) nofun),
      ⟨c0.trans hs.st, k'.1.trans hs.rcEnd, c32.trans hs.ptr, k'.2.trans hs.tabEnd,
        c48.trans hs.count⟩,
      hP.keep _ g s0 s s' hvi ((of_vec haf hchk.1.2).trans m.simd) m.fr
        (m.tab _ _ (Nat.le_refl _) nofun), ?_, fun _ => ?_⟩
    · simp only [c8, T.eval, loaded, m.p1, m.mem]
      exact hb.rc.trans (BitVec.add_zero _).symm
    · have := lazy_load (haf.got hchk.2)
      rw [m.p2, m.mem] at this
      rw [keccak, ← hb.left v (Nat.le_refl _) hv]
      exact this

private theorem seg_round {v r : Nat} (hv : v < a.p) (hr : r < 24) :
    Seg (tops K a) pc K.prog (ins pc K.round) (AtRound K a VI v r) (ins pc K.toRound)
      fun g s0 s => (s.fl = false ↔ r + 1 < 24) ∧ AtRound K a VI v (r + 1) g s0 s := by
  have hb := hK.branches
  simp only [Bool.and_eq_true] at hb
  have hu : K.per * (24 * v + r) + K.per ≤ N := by
    have := hP.room
    have : K.per * (24 * v + r + 1) ≤ K.per * (24 * a.p) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    omega
  have hoff : K.step * (K.per * (24 * v + r)) + (K.step * K.per + 256) ≤ 32 * a.n + 256 := by
    have := Nat.mul_le_mul_left K.step hu
    rw [Nat.mul_add, hP.count] at this
    omega
  refine mid ha hal hK.round 5 (8 * r) _ hb.2 hoff
    (.inr ⟨rfl, rfl, rfl, by simp only; omega⟩) rfl (fun g s0 s e h _ hm p0 _ => ?_)
    fun g s0 s σ e s' hm h hchk haf m => ?_
  · simp only [T.eval, loaded, p0, hm]
    exact ⟨h.1.sp, h.2.2.2.1, fun _ => h.2.1.ptr⟩
  · simp only [Bool.and_eq_true] at hchk
    obtain ⟨hb, hs, hvi, h8, hl⟩ := h
    have g1 := haf.got hchk.1.1
    obtain ⟨k, k', c0, c8, c32, c48, ev⟩ := of_ctl m g1
    have hz := g1.zf _ List.mem_cons_self
    have e8 : ((T.addc (sl 8) 8).eval e).x = a.rc + BitVec.ofNat 64 (8 * (r + 1)) := by
      rw [T.eval, ev, h8, add_add, Nat.mul_succ]
    rw [ev] at c0 c48
    rw [T.eval, ev, hs.ptr, add_add, ← Nat.mul_add, ← Nat.mul_succ] at c32
    simp only [e8, ev, hs.rcEnd] at hz
    refine ⟨hz.trans ((add_ne (j := 192) (by omega) (by omega)).trans (by omega)),
      hb.keep (by omega) k.1 k.2 m.fr (m.st _ _ (Nat.le_refl _) nofun),
      ⟨c0.trans hs.st, k'.1.trans hs.rcEnd, c32, k'.2.trans hs.tabEnd, c48.trans hs.count⟩,
      hP.step _ _ g s0 s e s' (.inr rfl) hu hb.entry hvi
        ⟨m.simd, m.mem, m.p1, m.part, haf.got hchk.1.2, m.fr, m.tab⟩,
      c8.trans e8, fun hc => lazy_round haf hchk.2 (m.regs ▸ hl hc) ?_⟩
    simp only [T.eval, loaded, m.p2, m.mem]
    rw [round_constant_eq r hr, ← hc, Frodo.nth_memory_words _ _ hr]
    exact congrArg (BitVec.ofNat 64)
      (ha.unwritten hm (i := 5) (by simp [tops]) rfl (show 8 * r + 8 ≤ 192 by omega))

private theorem seg_store {v : Nat} (hv : v < a.p) :
    Seg (tops K a) pc K.prog (ins pc (K.toRound + 1)) (AtRound K a VI v 24) (ins pc K.toState)
      fun g s0 s => (s.fl = false ↔ v + 1 < a.p) ∧ AtState K a VI (v + 1) g s0 s := by
  have hp : 200 * a.p ≤ 2 ^ 64 := ha.fit ⟨a.st, 200 * a.p, true⟩ (by simp [tops])
  refine mid ha hal (w := []) (b := .c 0) hK.store 4 (200 * v) 0 (ext := 0) rfl (by omega)
    (.inl ⟨rfl, rfl, by simp only; omega⟩) rfl (fun g s0 s e h _ hm p0 _ => ?_)
    fun g s0 s σ e s' _ h hchk haf m => ?_
  · exact ⟨h.1.sp, by simp only [T.eval, loaded, p0, hm]; exact h.2.1.st, fun h => absurd rfl h⟩
  · simp only [Bool.and_eq_true] at hchk
    obtain ⟨hb, hs, hvi, -, hl⟩ := h
    have g1 := haf.got hchk.1.1
    obtain ⟨k, k', c0, -, c32, c48, ev⟩ := of_ctl m g1
    have hz := g1.zf _ List.mem_cons_self
    rw [ev] at c32
    rw [T.eval, ev, hs.st, add_add, ← Nat.mul_succ] at c0
    rw [T.eval, ev, hs.count] at c48
    simp only [ev, hs.count] at hz
    have f := m.fr
    refine ⟨hz.trans ?_, ⟨hb.entry, k.1.trans hb.sp, k.2.trans hb.x18,
      (f.x (by omega) (by omega)).trans hb.rc, (f.x (by omega) (by omega)).trans hb.out,
      (f.x (by omega) (by omega)).trans hb.tab,
      fun i hi => (f.x (by omega) (by omega)).trans (hb.d i hi),
      fun i hi => (f.x (by omega) (by omega)).trans (hb.x i hi), fun hc w hw => ?_,
      fun w h1 h2 => ?_⟩,
      ⟨c0, k'.1.trans hs.rcEnd, c32.trans hs.ptr, k'.2.trans hs.tabEnd, c48.trans ?_⟩,
      hP.keep _ g s0 s s' hvi ((of_vec haf hchk.1.2).trans m.simd) m.fr
        (m.tab _ _ (Nat.le_refl _) nofun)⟩
    · rw [T.eval, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · by_cases hwv : w = v
      · have := lazy_store (haf.got hchk.2) (m.regs ▸ hl hc)
        rw [m.p2] at this
        rw [hwv, keccak_f_eq]
        exact this
      · exact (state_same (m.st 0 (200 * v) (by omega) fun _ => .inl (Nat.le_refl _)) (by omega)
          (by omega)).trans (hb.done hc w (by omega))
    · exact (state_same (m.st (200 * v + 200) _ (Nat.le_refl _) fun _ => .inr (Nat.le_refl _))
        (by omega) (by omega)).trans (hb.left w (by omega) h2)
    · rw [show a.p - v = a.p - (v + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      exact BitVec.add_zero _

private theorem seg_plain :
    Seg (tops K a) pc K.prog (ins pc (K.toState + 1)) (AtState K a VI a.p) (ins pc K.group)
      (AtGroup K a VI (K.per * (24 * a.p))) := by
  refine mid ha hal (w := []) (b := .c 0) hK.plain 5 0 0 (ext := 0) rfl (by omega)
    (.inr ⟨rfl, rfl, rfl, by decide⟩) rfl (fun g s0 s e h _ hm _ p1 => ?_)
    fun g s0 s σ e s' _ h hchk haf m => ?_
  · refine ⟨h.1.sp, ?_, fun h => absurd rfl h⟩
    simp only [T.eval, loaded, p1, hm]
    exact h.1.rc.trans (BitVec.add_zero _).symm
  · simp only [Bool.and_eq_true] at hchk
    obtain ⟨hb, hs, hvi⟩ := h
    have g1 := haf.got hchk.1
    obtain ⟨k, -, -, -, -, -, ev⟩ := of_ctl m g1
    exact ⟨hb.keep (Nat.le_refl _) k.1 k.2 m.fr (m.st _ _ (Nat.le_refl _) nofun),
      ((g1.x (5, sl 32) (by simp [ctlW])).trans (ev 32)).trans hs.ptr,
      ((g1.x (6, sl 40) (by simp [ctlW])).trans (ev 40)).trans hs.tabEnd,
      hP.keep _ g s0 s s' hvi ((of_vec haf hchk.2).trans m.simd) m.fr
        (m.tab _ _ (Nat.le_refl _) nofun)⟩

private theorem seg_group {u : Nat} (hu : u < N) :
    Seg (tops K a) pc K.prog (ins pc K.group) (AtGroup K a VI u) (ins pc K.toGroup)
      fun g s0 s => (s.fl = false ↔ u + 1 < N) ∧ AtGroup K a VI (u + 1) g s0 s := by
  have hb := hK.branches
  simp only [Bool.and_eq_true] at hb
  have hle := Nat.mul_le_mul_left K.step (show u + 1 ≤ N from hu)
  have hlt : u + 1 < N ↔ K.step * (u + 1) < K.step * N := (Nat.mul_lt_mul_left hP.pos.1).symm
  have hs := hP.small
  rw [hP.count] at hle hlt
  refine mid ha hal hK.group 5 0 (K.step * u) hb.1.2 (by rw [Nat.mul_succ] at hle; omega)
    (.inr ⟨rfl, rfl, rfl, by decide⟩) rfl (fun g s0 s e h hr hm _ p1 => ?_)
    fun g s0 s σ e s' _ h hchk haf m => ?_
  · simp only [T.eval, loaded, p1, hm, hr]
    exact ⟨h.1.sp, h.1.rc.trans (BitVec.add_zero _).symm, fun _ => h.2.1⟩
  · simp only [Bool.and_eq_true] at hchk
    obtain ⟨hb, h5, h6, hvi⟩ := h
    have g1 := haf.got hchk.1
    obtain ⟨k, -⟩ := of_ctl m g1
    have hz := g1.zf _ List.mem_cons_self
    have x5 := g1.x (5, .addc (.x 5) K.step) (by simp [ctlW])
    have x6 := g1.x (6, .x 6) (by simp [ctlW])
    simp only [T.eval, m.regs, h5, h6, add_add, ← Nat.mul_add_one] at hz x5 x6
    exact ⟨hz.trans ((add_ne (by omega) (by omega)).trans (by omega)),
      hb.keep (Nat.le_refl _) k.1 k.2 m.fr (m.st _ _ (Nat.le_refl _) nofun), x5, x6,
      hP.step _ _ g s0 s e s' (.inl rfl) hu hb.entry hvi
        ⟨m.simd, m.mem, m.p1, m.part, haf.got hchk.2, m.fr, m.tab⟩⟩

/-- From the entry to the end of the loop of single bodies. -/
theorem main :
    Seg (tops K a) pc K.prog (ins pc 0) (fun _ s0 s => s = s0 ∧ Entry a s0)
      (ins pc (K.toGroup + 1)) (AtGroup K a VI N) := by
  have hb := hK.branches
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, -⟩, -⟩ := hb
  have h1 := (seg_setup ha hal hK hP).trans (Seg.cbz ha 6#5 (by decide) b1 (a.p = 0))
  have h2 : Seg (tops K a) pc K.prog
      (if a.p = 0 then ins pc (K.toState + 1) else ins pc (K.toPlain + 1)) (AtState K a VI 0)
      (ins pc (K.toState + 1)) (AtState K a VI a.p) := by
    by_cases hp : a.p = 0
    · rw [ite_eq_left hp, hp]
      exact Seg.imp fun _ _ _ _ h => h
    · rw [ite_eq_right hp]
      refine Seg.loop (by omega) fun v hv => ?_
      have hr := Seg.loop (I := AtRound K a VI v) (k := 24) (by decide) fun r hr =>
        (seg_round ha hal hK hP hv hr).trans (Seg.bne ha b2 _)
      exact (((seg_load ha hal hK hP hv).trans hr).trans (seg_store ha hal hK hP hv)).trans
        (Seg.bne ha b3 _)
  have hroom := hP.room
  have h3 := Seg.loop (I := fun j => AtGroup K a VI (K.per * (24 * a.p) + j))
    (k := N - K.per * (24 * a.p)) (b := ins pc (K.toGroup + 1)) (by omega) fun j hj => by
      have h := (seg_group ha hal hK hP (u := K.per * (24 * a.p) + j) (by omega)).trans
        (Seg.bne ha b4 _)
      have e : K.per * (24 * a.p) + j + 1 < N ↔ j + 1 < N - K.per * (24 * a.p) := by omega
      simp only [e] at h
      exact h
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hroom)] at h3
  exact ((h1.trans h2).trans (seg_plain ha hal hK hP)).trans h3

end

/-! ## The last block -/

/-- The regions of the last block: the frame, the output at `b` and the end of the table. -/
def finL (K : Shape) (b : T) : List Region :=
  [⟨.x 31, 0, 464, false⟩, ⟨b, 0, K.olen, true⟩, ⟨.x 6, 0, 256, false⟩]

/-- The registers that the last block restores. -/
def restoreW : Want where
  xs := (31, .addc (.x 31) 464) :: (18, .x 18) ::
    (List.range 12).map fun i => (19 + i, .ld false 0 (368 + 8 * i))
  qs := (List.range 8).map fun i => (8 + i, .opq .zx 0 (.ld false 0 (304 + 8 * i)) (.c 0) (.c 0))

private theorem low_zx (x : BitVec 64) :
    (bits_at (zero_ext x : BitVec 128) 0 64 : BitVec 64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show i < 128 by omega]

/-- The last block, from `lo`, and the return. The address of the output is the word at byte 64 of
the frame, or is in `X0`. -/
theorem finish (ha : Apart (tops K a) pc (4 * K.prog.length)) (hal : aligned 16 a.fr) {b : T}
    {lo hi : Nat} {w : Want}
    (hok : passes (block dec (finL K b) K.prog lo hi)
      (fun σ => restoreW.ok (finL K b) σ && w.ok (finL K b) σ) = true)
    (hret : K.prog[hi]? = some 0xd65f03c0#32) {P R : γ → St → St → Prop}
    (hpre : ∀ g s0 s, P g s0 s → Base a a.p s0 s ∧
      s.regs 6#5 = a.tab + BitVec.ofNat 64 (32 * a.n) ∧ (b = sl 64 ∨ b = .x 0 ∧ s.regs 0#5 = a.out))
    (hpost : ∀ g s0 s s', P g s0 s → w.got ⟨s.regs, s.simd, s.mem,
        [a.fr + 0#64, a.out + 0#64, a.tab + BitVec.ofNat 64 (32 * a.n)]⟩ s' →
      Same a.tab 0 (32 * a.n + 256) s.mem s'.mem → R g s0 s') :
    Seg (fin := true) (tops K a) pc K.prog (ins pc lo) P a.ra fun g s0 s => Kept s0 s ∧ R g s0 s ∧
      (consts a s0.mem → Frodo.permuted (memory_words a.st (25 * a.p) s0.mem)
        (memory_words a.st (25 * a.p) s.mem)) := by
  have hps : Parts (tops K a) [(0, 0), (1, 0), (2, 32 * a.n)] (finL K b) := by
    refine ⟨rfl, ?_, ?_⟩ <;> simp [finL, top, tops]
  have p0 : ∀ (s : St) x, place (s.env (tops K a) [(0, 0), (1, 0), (2, 32 * a.n)]).addrs 0 x =
      a.fr + BitVec.ofNat 64 x := fun s x => by simp [place, St.env, addrs_of, top, tops]
  refine Seg.trans (Seg.block ha hok _ hps (fun g s0 s _ h => ?_)
    fun g s0 s σ s' _ h hchk haf => ?_) (Seg.ret ha hret a.ra)
  · obtain ⟨hb, h6, h0⟩ := hpre g s0 s h
    refine ⟨hb.sp ▸ hal, ?_⟩
    simp only [finL, List.zip_cons_cons, List.forall_mem_cons]
    refine ⟨congrArg (· + _) hb.sp.symm, ?_, (h6.symm.trans (BitVec.add_zero _).symm :), by simp⟩
    rcases h0 with rfl | ⟨rfl, h0⟩
    · simp only [T.eval, loaded, p0]
      exact congrArg (· + _) hb.out.symm
    · exact congrArg (· + _) h0.symm
  · obtain ⟨hb, -, -⟩ := hpre g s0 s h
    rw [Bool.and_eq_true] at hchk
    have g1 := haf.got hchk.1
    have kept := fun i off len => haf.kept ha hps (i := i) (off := off) (len := len)
    have hx := g1.x
    have hq := g1.q
    simp only [restoreW, List.forall_mem_cons, List.forall_mem_map, List.mem_range, T.eval, loaded,
      p0, FQ.eval] at hx hq
    have x : ∀ i, i < 12 → s'.regs (BitVec.ofNat 5 (19 + i)) = s0.regs (BitVec.ofNat 5 (19 + i)) :=
      fun i hi => (hx.2.2 i hi).trans (hb.x i hi)
    have d : ∀ i, i < 8 → (bits_at (s'.simd (BitVec.ofNat 5 (8 + i))) 0 64 : BitVec 64) =
        bits_at (s0.simd (BitVec.ofNat 5 (8 + i))) 0 64 :=
      fun i hi => by rw [hq i hi, low_zx]; exact hb.d i hi
    refine ⟨(x 11 (by decide)).trans hb.entry.x30, ⟨forall_bv5_of_18_le (hx.2.1.trans hb.x18)
      (x 0 (by decide)) (x 1 (by decide)) (x 2 (by decide)) (x 3 (by decide)) (x 4 (by decide))
      (x 5 (by decide)) (x 6 (by decide)) (x 7 (by decide)) (x 8 (by decide)) (x 9 (by decide))
      (x 10 (by decide)) (x 11 (by decide)) ?_,
      forall_bv5_of_8_le_of_le_15 (d 0 (by decide)) (d 1 (by decide)) (d 2 (by decide))
        (d 3 (by decide)) (d 4 (by decide)) (d 5 (by decide)) (d 6 (by decide)) (d 7 (by decide))⟩,
      hpost g s0 s s' h (haf.got hchk.2)
        fun x l _ h2 => kept 2 x l (by simp [tops]) h2 (by simp [finL]),
      fun hc => Frodo.permuted_of_memory fun u hu => ?_⟩
    · rw [hx.1, hb.entry.sp]
      exact congrArg (· + _) hb.sp
    · exact (state_same (lo := 0) (hi := 200 * a.p)
        (fun x l _ h2 => kept 4 x l (by simp [tops]) h2 (by simp [finL])) (by omega)
        (by omega)).trans (hb.done hc u hu)

end FrodoAsm.Arm.Fused
