import Proof.Arm.FrodoLeaf
import Proof.Arm.TermKeccak

/-!
# What the three squeezes of FrodoKEM share

The routines keep their pointers and the registers of the caller in a frame, two states in the
halves of the vector registers, and write 168 bytes of a row at a time. `Base` is what holds of
the frame and of the rows from the entry to the exit, `inner` is a block between them, and `call`
is the call from a segment that ends at the exit.
-/

namespace FrodoAsm.Arm.Frodo.Squeeze

open Keccak Term FrodoAsm.Frodo

/-- The arguments of a call on `n` states with a frame of `F` bytes at `S`. -/
structure Cfg (n F : Nat) where
  S : BitVec 64
  out : BitVec 64
  states : BitVec 64
  rc : BitVec 64
  stride : Nat
  blocks : Nat
  pc : BitVec 64
  ra : BitVec 64

variable {n F : Nat} {c : Cfg n F} {prog : List (BitVec 32)} {s0 s s' : St} {e : Env}

/-- The regions: the frame, the rows, the states and the round constants. -/
def Cfg.tops (c : Cfg n F) : List Top :=
  [⟨c.S, F, true⟩, ⟨c.out, n * c.stride, true⟩, ⟨c.states, 200 * n, false⟩, ⟨c.rc, 192, false⟩]

/-- What a call assumes of its arguments. -/
structure Cfg.ok (c : Cfg n F) (prog : List (BitVec 32)) : Prop where
  apart : Apart c.tops c.pc (4 * prog.length)
  sp : aligned 16 c.S
  pos : 1 ≤ c.blocks
  row : 168 * c.blocks ≤ c.stride
  stride : c.stride ≤ 4096

/-- The word at offset `o` of the frame. -/
def Cfg.cell (c : Cfg n F) (s : St) (o : Nat) : BitVec 64 :=
  load64 (c.S + BitVec.ofNat 64 o) s.mem

/-- State `r` after `k` permutations and `m` rounds. -/
def Cfg.state (c : Cfg n F) (s0 : St) (r k m : Nat) : List (BitVec 64) :=
  keccak m (Nat.repeat (keccak 24) k (memory_words (c.states + BitVec.ofNat 64 (200 * r)) 25 s0.mem))

/-- The table has the round constants. -/
def Cfg.consts (c : Cfg n F) (s0 : St) : Prop := memory_words c.rc 24 s0.mem = round_constants

/-- Block `k` of row `r` is written. -/
def Cfg.wrote (c : Cfg n F) (s0 s : St) (r k : Nat) : Prop :=
  c.consts s0 → ∀ l, l < 21 →
    load64 (c.out + BitVec.ofNat 64 (r * c.stride + 168 * k + 8 * l)) s.mem =
      nth l (c.state s0 r k 24)

/-- The registers at the entry. -/
def Cfg.args (c : Cfg n F) (_ : Unit) (s0 : St) : Prop :=
  s0.regs 31#5 = c.S + BitVec.ofNat 64 F ∧ s0.regs 0#5 = c.out ∧
    s0.regs 1#5 = BitVec.ofNat 64 c.stride ∧ s0.regs 2#5 = c.states ∧
    s0.regs 3#5 = BitVec.ofNat 64 c.blocks ∧ s0.regs 4#5 = c.rc

/-- The state at the entry. -/
def Cfg.start (c : Cfg n F) (g : Unit) (s0 s : St) : Prop :=
  s = s0 ∧ aligned 16 (s0.regs 31#5) ∧ s0.regs 30#5 = c.ra ∧ c.args g s0

/-- The contract. -/
def Cfg.post (c : Cfg n F) (_ : Unit) (s0 s : St) : Prop :=
  c.consts s0 → ∀ r, r < n →
    subrange (load_list c.out (n * c.stride) s.mem) (r * c.stride)
        (r * c.stride + 168 * c.blocks) =
      squeezed (group (memory_words c.states (25 * n) s0.mem) r) 168 (168 * c.blocks)

/-- The term of saved word `i`. -/
def savedT (i : Nat) : T := if i < 8 then .opx .half 0 (.q (8 + i)) .o else .x (11 + i)

/-- The frame, and the first `f r` blocks of each row `r`. -/
structure Base (c : Cfg n F) (f : Nat → Nat) (s0 s : St) : Prop where
  top : s0.regs 31#5 = c.S + BitVec.ofNat 64 F
  ret : s0.regs 30#5 = c.ra
  sp : s.regs 31#5 = c.S
  x18 : s.regs 18#5 = s0.regs 18#5
  saved : ∀ i, i < 20 → c.cell s (64 + 8 * i) = ((savedT i).eval (s0.env [] [])).x
  last : c.cell s 16 = c.rc + BitVec.ofNat 64 192
  stride : c.cell s 40 = BitVec.ofNat 64 c.stride
  first : c.cell s 56 = c.rc
  done : ∀ r k, r < n → k < f r → k < c.blocks ∧ c.wrote s0 s r k

/-- The pointer and the counter at block `k`. -/
structure Ptr (c : Cfg n F) (k : Nat) (s : St) : Prop where
  out : c.cell s 32 = c.out + BitVec.ofNat 64 (168 * k)
  left : c.cell s 48 = BitVec.ofNat 64 (c.blocks - k)

/-- More blocks are written. -/
theorem Base.grow {f f' : Nat → Nat} (h : Base c f s0 s)
    (hf : ∀ r, r < n → f' r = f r ∨ f' r = f r + 1 ∧ f r < c.blocks ∧ c.wrote s0 s r (f r)) :
    Base c f' s0 s := by
  refine { h with done := fun r k hr hk => ?_ }
  rcases hf r hr with h1 | ⟨h1, h2⟩
  · exact h.done r k hr (h1 ▸ hk)
  · by_cases he : k = f r
    · exact he ▸ h2
    · exact h.done r k hr (by omega)

/-! ## Addresses -/

/-- An address in a part. -/
theorem place_at {ts : List Top} {ps : List (Nat × Nat)} {i : Nat} {p : Nat × Nat}
    (h : ps[i]? = some p) (o : Nat) :
    Term.place (s.env ts ps).addrs i o = (top ts p.1).addr + BitVec.ofNat 64 (p.2 + o) := by
  simp only [Term.place, St.env, addrs_of, List.getD_eq_getElem?_getD, List.getElem?_map, h,
    Option.map_some, Option.getD_some, add_ofNat_add_ofNat]

/-- An address in the frame. -/
theorem place_frame (ps : List (Nat × Nat)) (o : Nat) :
    Term.place (s.env c.tops ((0, 0) :: ps)).addrs 0 o = c.S + BitVec.ofNat 64 o := by
  rw [place_at (p := (0, 0)) rfl, Nat.zero_add]
  rfl

/-- The term of a word of the frame. -/
abbrev fr (o : Nat) : T := .ld false 0 o

theorem eval_fr (ps : List (Nat × Nat)) (o : Nat) :
    (fr o).eval (s.env c.tops ((0, 0) :: ps)) = ⟨c.cell s o, 0#128⟩ := by
  rw [T.eval, place_frame]
  rfl

/-- A word of the frame that a check expects. -/
theorem got_cell {w : Want} {ps : List (Nat × Nat)} (h : w.got (s.env c.tops ((0, 0) :: ps)) s')
    {o : Nat} {t : T} (hp : (0, o, t) ∈ w.cx) :
    c.cell s' o = (t.eval (s.env c.tops ((0, 0) :: ps))).x := by
  rw [← h.cx _ hp, place_frame]
  rfl

/-- The load of a round constant. -/
theorem eval_rc (hc : c.ok prog) (hm : agrees_outside (writable c.tops) s0.mem s.mem)
    (hD : c.consts s0) {ps : List (Nat × Nat)} {i off o ir : Nat} (h : ps[i]? = some (3, off))
    (ho : off + o = 8 * ir) (hi : ir < 24) :
    ((T.ld false i o).eval (s.env c.tops ps)).x = round_constant ir := by
  rw [T.eval, place_at h, ho, round_constant_eq ir hi, ← hD, nth_memory_words _ _ hi]
  exact congrArg (BitVec.ofNat 64)
    (hc.apart.unwritten hm (i := 3) (by simp [Cfg.tops]) rfl (len := 8) (by show _ ≤ 192; omega))

/-! ## The states in the vector registers -/

/-- Lane `i` in register `i`. -/
def home : List Nat := List.range 25

/-- The registers of the lanes after zero, one, two and three rounds. -/
def locs : List (List Nat) :=
  [home,
    [0, 6, 12, 18, 24, 10, 16, 22, 3, 9, 20, 1, 7, 13, 19, 5, 11, 17, 23, 4, 15, 21, 2, 8, 14],
    [0, 16, 7, 23, 14, 20, 11, 2, 18, 9, 15, 6, 22, 13, 4, 10, 1, 17, 8, 24, 5, 21, 12, 3, 19],
    [0, 11, 22, 8, 19, 15, 1, 12, 23, 9, 5, 16, 2, 13, 24, 20, 6, 17, 3, 14, 10, 21, 7, 18, 4]]

/-- The registers of the lanes after `r` rounds. -/
def loc (r : Nat) : List Nat := locs.getD r home

private theorem home_getD : ∀ i, i < 25 → home.getD i 0 = i := by decide

private theorem laneD_load (m : Memory) (a : BitVec 64) (off : Nat) {j : Nat} (hj : j < 2) :
    laneD (load128 (a + BitVec.ofNat 64 off) m) j =
      load64 (a + BitVec.ofNat 64 (off + 8 * j)) m := by
  have h := extract_load (N := 128) (K := 16) (n := 64) (k := 8) (a + BitVec.ofNat 64 off) m
    (8 * j) rfl rfl (by omega)
  rw [add_ofNat_add_ofNat, show 8 * (8 * j) = 64 * j by omega] at h
  exact (BitVec.setWidth_eq _).trans h

/-- The halves `h` of two vectors. -/
def halvesT (h : Nat) (a b : T) : T := .opq (if h = 0 then .trn1d else .trn2d) 0 a b .o

private theorem laneD_halvesT {h j : Nat} (hh : h < 2) (hj : j < 2) (a b : T) :
    laneD ((halvesT h a b).eval e).q j = laneD ((if j = 0 then a else b).eval e).q h := by
  have h1 : h = 0 ∨ h = 1 := by omega
  have h2 : j = 0 ∨ j = 1 := by omega
  unfold halvesT
  rcases h1 with rfl | rfl
  · rw [ite_eq_left rfl, T.eval, FQ.laneD_trn1d _ _ _ _ _ hj]
    rcases h2 with rfl | rfl <;> rfl
  · rw [ite_eq_right (by decide), T.eval, FQ.laneD_trn2d _ _ _ _ _ hj]
    rcases h2 with rfl | rfl <;> rfl

/-- Lane `j` of the first two states of region 1. -/
def pairT (j : Nat) : T :=
  if j < 24 then halvesT (j % 2) (.ld true 1 (16 * (j / 2))) (.ld true 1 (200 + 16 * (j / 2)))
  else .opq .insd 64 (.opq .dupxd 0 (.ld false 1 192) .o .o) (.ld false 1 392) .o

/-- The block loads the first two states of region 1. -/
def pairLoad (σ : Sym) : Bool := pairIs (kq [] (tab 25 fun j => (pairT j, .atom j))) home .atom σ

/-- The vector registers after the load. -/
theorem paired_load {L : List Region} {σ : Sym} {h : Nat} (hh : h < 2) (ha : After e L σ s')
    (hok : pairLoad σ = true) :
    paired home h (memory_words (Term.place e.addrs 1 (200 * h)) 25 e.mem) s'.simd := by
  rw [memory_words_eq_lanes]
  generalize hrho : (fun l =>
    load64 (Term.place e.addrs 1 (200 * h) + BitVec.ofNat 64 (8 * l)) e.mem) = rho
  refine paired_of_pairIs (rho := rho)
    (fun _ _ => kq_sound hh (fun _ hp => absurd hp List.not_mem_nil)
      (forall_mem_tab.2 fun j hj => ?_)) ha hok
  show laneD ((pairT j).eval e).q h = rho j
  subst hrho
  dsimp only
  have h1 : h = 0 ∨ h = 1 := by omega
  rw [pairT, Term.place, add_ofNat_add_ofNat]
  split
  · rw [laneD_halvesT (by omega) hh]
    rcases h1 with rfl | rfl
    · refine (laneD_load _ _ _ (by omega)).trans ?_
      congr 3
      omega
    · refine (laneD_load _ _ _ (by omega)).trans ?_
      congr 3
      omega
  · obtain rfl : j = 24 := by omega
    rw [T.eval, FQ.laneD_insd 1 (by decide) _ _ _ _ hh]
    rcases h1 with rfl | rfl
    · rw [ite_eq_right (by decide), T.eval, FQ.laneD_dupxd _ _ _ _ _ hh]
      rfl
    · rfl

/-- The store of 21 lanes of half `h` at region `i`. -/
def pairStore (i h : Nat) : Want where
  cq := tab 10 fun t => (i, 16 * t, halvesT h (.q (2 * t)) (.q (2 * t + 1)))
  cx := [(i, 160, .opx .half h (.q 20) .o)]

/-- The memory after the store. -/
theorem paired_store {i h l : Nat} {A : List (BitVec 64)} (hh : h < 2)
    (hg : (pairStore i h).got e s') (hA : paired home h A e.simd) (hl : l < 21) :
    load64 (Term.place e.addrs i (8 * l)) s'.mem = nth l A := by
  rw [← hA.state, nth_lanes _ (by omega), home_getD l (by omega)]
  by_cases h20 : l = 20
  · subst h20
    rw [show 8 * 20 = 160 from rfl, hg.cx (i, 160, _) (.head _), T.eval, T.eval, FX.eval]
  · have h1 := congrArg (laneD · (l % 2)) (hg.cq _ (mem_tab _ (show l / 2 < 10 by omega)))
    simp only [Term.place] at h1
    rw [laneD_load _ _ _ (by omega), laneD_halvesT hh (by omega),
      show 16 * (l / 2) + 8 * (l % 2) = 8 * l by omega] at h1
    rw [Term.place, h1]
    split
    · rw [show 2 * (l / 2) = l by omega, T.eval]
    · rw [show 2 * (l / 2) + 1 = l by omega, T.eval]

/-- The block keeps the registers of the two states. -/
def pairKeep : Want := { qs := tab 30 fun i => (i, .q i) }

/-- The vector registers after such a block. -/
theorem paired_kept {h : Nat} {A : List (BitVec 64)} (hg : pairKeep.got e s')
    (hA : paired home h A e.simd) : paired home h A s'.simd := by
  have hq : ∀ i, i < 30 → s'.simd (BitVec.ofNat 5 i) = e.simd (BitVec.ofNat 5 i) :=
    fun i hi => hg.q _ (mem_tab (fun i => (i, T.q i)) hi)
  refine ⟨(lanes_congr fun i hi => ?_).trans hA.state, fun x hx => ?_⟩
  · rw [hq _ (by rw [home_getD i hi]; omega)]
  · rw [hq _ ((by decide : ∀ x, x < 5 → sumAt home x < 30) x hx), hA.sums x hx]

/-- The block keeps the registers of the state in general registers. -/
def laneKeep : Want := laneW fun j => .x (LANE.getD j 0)

/-! ## Blocks -/

private theorem rows_apart {r r' k k' b st : Nat} (hk : k < b) (hk' : k' < b) (hb : 168 * b ≤ st)
    (h : r = r' → k < k') : r * st + 168 * k + 168 ≤ r' * st + 168 * k' ∨
      r' * st + 168 * k' + 168 ≤ r * st + 168 * k := by
  rcases Nat.lt_trichotomy r r' with h1 | h1 | h1
  · have := Nat.mul_le_mul_right st (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega
  · have := h h1
    subst h1
    omega
  · have := Nat.mul_le_mul_right st (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega

/-- A block of a row is inside the rows. -/
theorem row_inside (hc : c.ok prog) {r k : Nat} (hr : r < n) (hk : k < c.blocks) :
    r * c.stride + 168 * k + 168 ≤ n * c.stride := by
  have := Nat.mul_le_mul_right c.stride (Nat.succ_le_of_lt hr)
  have := hc.row
  rw [Nat.succ_mul] at *
  omega

private theorem done_kept (hc : c.ok prog) {f : Nat → Nat} {ps : List (Nat × Nat)}
    {L : List Region} {σ : Sym} (hps : Parts c.tops ps L) (ha : After (s.env c.tops ps) L σ s')
    (hw : ∀ p, p ∈ ps.zip L → p.2.w = true → p.1.1 = 1 →
      ∃ r, f r < c.blocks ∧ p.1.2 = r * c.stride + 168 * f r ∧ p.2.len = 168)
    (h : Base c f s0 s) (r k : Nat) (hr : r < n) (hk : k < f r) :
    k < c.blocks ∧ c.wrote s0 s' r k := by
  obtain ⟨hb, h1⟩ := h.done r k hr hk
  refine ⟨hb, fun hD l hl => Eq.trans ?_ (h1 hD l hl)⟩
  have := row_inside hc hr hb
  refine congrArg (BitVec.ofNat 64) (ha.kept hc.apart hps (i := 1) (len := 8) (by simp [Cfg.tops])
    (by show _ ≤ n * c.stride; omega) fun p hp h2 h3 => ?_)
  obtain ⟨r', h4, h5, h6⟩ := hw p hp h2 h3
  have := rows_apart (r := r) (r' := r') hb h4 hc.row fun he => he ▸ hk
  omega

/-- The frame as a region. -/
abbrev frameR (F : Nat) : Region := ⟨.x 31, 0, F, true⟩

/-- The block keeps `sp`, `x18`, the fixed words of the frame and the words at `more`. -/
def keepW (more : List Nat) : Want where
  xs := [(18, .x 18), (31, .x 31)]
  cx := (16 :: 40 :: 56 :: tab 20 (fun i => 64 + 8 * i) ++ more).map fun o => (0, o, fr o)

/-- The check of a block between the entry and the exit. -/
def innerOk (F : Nat) (L : List Region) (more : List Nat) (ws : List Want) (chk : Sym → Bool)
    (σ : Sym) : Bool :=
  (keepW more).ok (frameR F :: L) σ && ws.all (fun w => w.ok (frameR F :: L) σ) && chk σ

/-- A block between the entry and the exit. -/
theorem inner (hc : c.ok prog) {L : List Region} {more : List Nat} {ws : List Want}
    {chk : Sym → Bool} {lo hi : Nat}
    (hok : passes (block dec (frameR F :: L) prog lo hi) (innerOk F L more ws chk) = true)
    (ps : List (Nat × Nat)) (hps : Parts c.tops ((0, 0) :: ps) (frameR F :: L)) {f : Nat → Nat}
    (hw : ∀ p, p ∈ ps.zip L → p.2.w = true →
      ∃ r, f r < c.blocks ∧ p.1.2 = r * c.stride + 168 * f r ∧ p.2.len = 168)
    {P : St → St → Prop} {R : Unit → St → St → Prop}
    (hpre : ∀ s0 s, Base c f s0 s → P s0 s → ∀ p, p ∈ ps.zip L →
      (top c.tops p.1.1).addr + BitVec.ofNat 64 p.1.2 =
        (p.2.base.eval (s.env c.tops ((0, 0) :: ps))).x + BitVec.ofNat 64 p.2.lo)
    (hpost : ∀ s0 s σ s', agrees_outside (writable c.tops) s0.mem s.mem → Base c f s0 s → P s0 s →
      chk σ = true → After (s.env c.tops ((0, 0) :: ps)) (frameR F :: L) σ s' →
      (∀ w, w ∈ ws → w.got (s.env c.tops ((0, 0) :: ps)) s') →
      (∀ o, o ∈ more → c.cell s' o = c.cell s o) → Base c f s0 s' → R () s0 s') :
    Seg c.tops c.pc prog (ins c.pc lo) (fun _ s0 s => Base c f s0 s ∧ P s0 s) (ins c.pc hi) R := by
  refine Seg.block hc.apart hok _ hps (fun _ s0 s _ h => ⟨h.1.sp ▸ hc.sp, fun p hp => ?_⟩)
    fun _ s0 s σ s' hm h hchk ha => ?_
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact congrArg (· + _) h.1.sp.symm
    · exact hpre s0 s h.1 h.2 p hp
  · simp only [innerOk, Bool.and_eq_true, List.all_eq_true] at hchk
    have hk := ha.got hchk.1.1
    have keep (o : Nat) (ho : o ∈ 16 :: 40 :: 56 :: tab 20 (fun i => 64 + 8 * i) ++ more) :
        c.cell s' o = c.cell s o := by
      rw [got_cell hk (List.mem_map.2 ⟨o, ho, rfl⟩), eval_fr]
    refine hpost s0 s σ s' hm h.1 h.2 hchk.2 ha (fun w hw => ha.got (hchk.1.2 w hw))
      (fun o ho => keep o (List.mem_append_right _ ho)) ⟨h.1.top, h.1.ret, ?_, ?_, fun i hi => ?_,
        (keep _ (by simp)).trans h.1.last, (keep _ (by simp)).trans h.1.stride,
        (keep _ (by simp)).trans h.1.first, done_kept hc hps ha (fun p hp h2 h3 => ?_) h.1⟩
    · exact (hk.x (31, _) (.tail _ (.head _))).trans h.1.sp
    · exact (hk.x (18, _) (.head _)).trans h.1.x18
    · refine (keep _ ?_).trans (h.1.saved i hi)
      exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (mem_tab (fun i => 64 + 8 * i) hi))))
    · rcases List.mem_cons.1 hp with rfl | hp
      · cases h3
      · exact hw p hp h2

/-- A block that keeps the pointer and the counter. -/
theorem Ptr.kept {k : Nat} {more : List Nat} (h : Ptr c k s)
    (hk : ∀ o, o ∈ 32 :: 48 :: more → c.cell s' o = c.cell s o) : Ptr c k s' :=
  ⟨(hk _ (.head _)).trans h.out, (hk _ (.tail _ (.head _))).trans h.left⟩

/-- The step of the pointer and of the counter. -/
def nextW : Want where
  cx := [(0, 32, .addc (fr 32) 168), (0, 48, .addc (fr 48) (W - 1))]
  zf := [(fr 48, .c 1)]

/-- The pointer, the counter and the flag after the step. -/
theorem Ptr.next (hc : c.ok prog) {k : Nat} {ps : List (Nat × Nat)} (hk : k < c.blocks)
    (h : Ptr c k s) (hg : nextW.got (s.env c.tops ((0, 0) :: ps)) s') :
    (s'.fl = false ↔ k + 1 < c.blocks) ∧ Ptr c (k + 1) s' := by
  have := hc.row
  have := hc.stride
  refine ⟨(hg.zf _ (.head _)).trans ?_, ?_, ?_⟩
  · rw [eval_fr, h.left]
    exact (count_ne (by omega) (by decide)).trans (by omega)
  · rw [got_cell hg (.head _), T.eval, eval_fr, h.out, add_ofNat_add_ofNat, Nat.mul_succ]
  · rw [got_cell hg (.tail _ (.head _)), T.eval, eval_fr, h.left,
      count_down (by omega) (by decide), Nat.sub_sub]

/-- The comparison of a pointer into the constants with their end. -/
theorem rc_ne {a : Nat} (ha : a ≤ 192) :
    c.rc + BitVec.ofNat 64 a ≠ c.rc + BitVec.ofNat 64 192 ↔ a < 192 := by
  rw [ne_eq, BitVec.add_right_inj]
  exact (count_ne (by omega) (by decide)).trans (by omega)

/-- The regions of the entry. -/
def entryL (n F : Nat) : List Region := [⟨.x 31, W - F, F, true⟩, ⟨.x 2, 0, 200 * n, false⟩]

/-- What the entry leaves in the frame. -/
def entryW (F : Nat) : Want where
  xs := [(18, .x 18), (31, .addc (.x 31) (W - F))]
  cx := (0, 16, .addc (.x 4) 192) :: (0, 40, .x 1) :: (0, 56, .x 4) :: (0, 32, .x 0) ::
    (0, 48, .x 3) :: tab 20 fun i => (0, 64 + 8 * i, savedT i)

/-- The check of the entry. -/
def entryOk (n F : Nat) (ws : List Want) (σ : Sym) : Bool :=
  (entryW F).ok (entryL n F) σ && ws.all (fun w => w.ok (entryL n F) σ) && pairLoad σ

/-- State `r` in the region of the entry. -/
theorem state_entry (r : Nat) :
    memory_words (Term.place (s0.env c.tops [(0, 0), (2, 0)]).addrs 1 (200 * r)) 25 s0.mem =
      c.state s0 r 0 0 := by
  rw [place_at (p := (2, 0)) rfl, Nat.zero_add]
  rfl

theorem entry (hc : c.ok prog) (hF : F ≤ W) {ws : List Want} {hi : Nat}
    (hok : passes (block dec (entryL n F) prog 0 hi) (entryOk n F ws) = true)
    {R : Unit → St → St → Prop}
    (hpost : ∀ s0 s', (∀ w, w ∈ ws → w.got (s0.env c.tops [(0, 0), (2, 0)]) s') →
      Base c (fun _ => 0) s0 s' → Ptr c 0 s' →
      (∀ h, h < 2 → paired home h (c.state s0 h 0 0) s'.simd) → R () s0 s') :
    Seg c.tops c.pc prog (ins c.pc 0) c.start (ins c.pc hi) R := by
  have hS : c.S + BitVec.ofNat 64 F + BitVec.ofNat 64 (W - F) = c.S := by
    rw [add_ofNat_add_ofNat, show F + (W - F) = W by omega]
    exact BitVec.add_zero _
  refine Seg.block hc.apart hok [(0, 0), (2, 0)]
    ⟨rfl, by simp [entryL, top, Cfg.tops], by simp [entryL]⟩ ?_ ?_
  · rintro _ s0 _ - ⟨rfl, hal, -, h31, -, -, h2, -⟩
    exact ⟨hal, by simp [entryL, top, Cfg.tops, T.eval, St.env, h31, h2, hS]⟩
  · rintro _ s0 _ σ s' - ⟨rfl, -, h30, h31, h0, h1, -, h3, h4⟩ hchk ha
    simp only [entryOk, Bool.and_eq_true, List.all_eq_true] at hchk
    have hk := ha.got hchk.1.1
    refine hpost _ s' (fun w hw => ha.got (hchk.1.2 w hw)) ⟨h31, h30, ?_, hk.x (18, _) (.head _),
      fun i hi => ?_, ?_, ?_, ?_, nofun⟩ ⟨?_, ?_⟩ fun h hh => ?_
    · exact (hk.x (31, _) (.tail _ (.head _))).trans ((congrArg (· + _) h31).trans hS)
    · rw [got_cell hk (t := savedT i)
        (by simp [entryW, mem_tab (fun i => (0, 64 + 8 * i, savedT i)) hi])]
      unfold savedT
      split <;> rfl
    · exact (got_cell hk (.head _)).trans (congrArg (· + _) h4)
    · exact (got_cell hk (.tail _ (.head _))).trans h1
    · exact (got_cell hk (.tail _ (.tail _ (.head _)))).trans h4
    · exact (got_cell hk (.tail _ (.tail _ (.tail _ (.head _))))).trans
        (h0.trans (BitVec.add_zero _).symm)
    · exact (got_cell hk (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans h3
    · rw [← state_entry]
      exact paired_load hh ha hchk.2

/-- What the exit leaves in the registers. -/
def exitW (F : Nat) : Want where
  xs := (18, .x 18) :: (31, .addc (.x 31) F) :: tab 12 fun i => (19 + i, fr (64 + 8 * (8 + i)))
  qs := tab 8 fun i => (8 + i, .opq .zx 0 (fr (64 + 8 * i)) .o .o)

private theorem post_of_done (hc : c.ok prog)
    (h : ∀ r k, r < n → k < c.blocks → c.wrote s0 s r k) : c.post () s0 s := by
  intro hD r hr
  have := row_inside hc hr (show c.blocks - 1 < c.blocks by have := hc.pos; omega)
  have := hc.pos
  rw [subrange_load_list _ _ (by omega), group_memory_words _ _ (by omega)]
  refine squeezed_of_memory (rw := 21) fun k l hk hl => ?_
  rw [add_ofNat_add_ofNat, show r * c.stride + 8 * (21 * k + l) = r * c.stride + 168 * k + 8 * l
    by omega]
  have it (A k) : iter_p A k = Nat.repeat (keccak 24) k A := by
    induction k <;> simp_all [iter_p, Nat.repeat, keccak_f_eq]
  rw [it]
  exact h r k hr hk hD l hl

/-- The call, from a segment that ends at the exit with every block written. -/
theorem call (hc : c.ok prog) {lo hi : Nat}
    (hok : passes (block dec [⟨.x 31, 0, F, false⟩] prog lo hi)
      ((exitW F).ok [⟨.x 31, 0, F, false⟩]) = true)
    (hret : prog[hi]? = some 0xd65f03c0#32)
    (h : Seg c.tops c.pc prog (ins c.pc 0) c.start (ins c.pc lo)
      fun _ s0 s => Base c (fun _ => c.blocks) s0 s) :
    ∃ E, Call c.tops c.pc prog c.ra c.args c.post E := by
  have hps : Parts c.tops [(0, 0)] [⟨.x 31, 0, F, false⟩] :=
    ⟨rfl, by simp [top, Cfg.tops], by simp⟩
  suffices hexit : Seg (fin := true) c.tops c.pc prog (ins c.pc lo)
      (fun _ s0 s => Base c (fun _ => c.blocks) s0 s) c.ra
      fun g s0 s => Kept s0 s ∧ c.post g s0 s from
    (Seg.call (R := c.post) hc.apart (h.trans hexit)).imp
      fun E hE g s hc hp h1 h2 h3 => hE g s hc hp ⟨h1, h2, h3⟩
  refine Seg.trans (Seg.block hc.apart hok _ hps (fun _ s0 s _ h => ?_)
    fun _ s0 s σ s' _ h hchk ha => ?_) (Seg.ret hc.apart hret c.ra)
  · exact ⟨h.sp ▸ hc.sp, by simp [top, Cfg.tops, T.eval, St.env, h.sp]⟩
  have hk := ha.got hchk
  have hx : ∀ i : BitVec 5, 18 ≤ i.toNat → s'.regs i = s0.regs i := by
    intro i hi
    have := i.isLt
    rw [← BitVec.setWidth_eq i, ← BitVec.ofNat_toNat]
    generalize i.toNat = j at *
    by_cases h18 : j = 18
    · exact h18 ▸ (hk.x (18, _) (.head _)).trans h.x18
    by_cases h31 : j = 31
    · exact h31 ▸ (hk.x (31, _) (.tail _ (.head _))).trans
        ((congrArg (· + _) h.sp).trans h.top.symm)
    obtain ⟨t, rfl⟩ : ∃ t, j = 19 + t := ⟨j - 19, by omega⟩
    rw [hk.x _ (.tail _ (.tail _ (mem_tab _ (show t < 12 by omega)))), eval_fr,
      h.saved _ (by omega), savedT, ite_eq_right (by omega), show 11 + (8 + t) = 19 + t by omega]
    rfl
  refine ⟨(hx 30#5 (by decide)).trans h.ret, ⟨hx, fun i h8 h15 => ?_⟩, post_of_done hc
    fun r k hr hk => (done_kept hc hps ha (by simp) h r k hr hk).2⟩
  rw [← BitVec.setWidth_eq i, ← BitVec.ofNat_toNat]
  generalize i.toNat = j at *
  obtain ⟨t, rfl⟩ : ∃ t, j = 8 + t := ⟨j - 8, by omega⟩
  rw [hk.q _ (mem_tab _ (show t < 8 by omega)), T.eval, eval_fr, h.saved _ (by omega), savedT,
    ite_eq_left (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simp [FQ.eval, T.eval, FX.eval, St.env, bits_at, zero_ext, hz, show z < 128 by omega]

end FrodoAsm.Arm.Frodo.Squeeze
