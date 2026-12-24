import Proof.Arm.TermLanes
import Proof.Arm.TermSeg
import Proof.Frodo.Contracts

/-!
# Segments of a routine with no frame, and words of two bytes in a memory

A routine that writes no register that a callee keeps has `Leaf` of each of its properties.
`Seg.leaf` is a block of such a routine, `Seg.leaf_bne` a block with the branch after it, and
`Seg.leaf_call` the whole call. `h16` is a word of two bytes at an offset of an address, in which
the proofs of FrodoKEM's routines state what a lane and an array have.
-/

namespace FrodoAsm.Arm.Term

open trace_event FrodoAsm.Frodo

/-! ## Words of two bytes in a memory -/

/-- The word of two bytes at offset `off` of `a`. -/
def h16 (m : Memory) (a : BitVec 64) (off : Nat) : BitVec 16 :=
  load16 (a + BitVec.ofNat 64 off) m

/-- An offset of an offset. -/
theorem h16_add (m : Memory) (a : BitVec 64) (b off : Nat) :
    h16 m (a + BitVec.ofNat 64 b) off = h16 m a (b + off) := by
  rw [h16, h16, add_ofNat_add_ofNat]

/-- An entry of an array. -/
theorem w16_eq_h16 (a : BitVec 64) (m : Memory) {len i : Nat} (hi : 2 * i + 2 ≤ len) :
    w16 (load_list a len m) i = h16 m a (2 * i) :=
  w16_load_list a m hi

/-- An entry of stored rows. -/
theorem stored16_eq_h16 (a : BitVec 64) (m : Memory) {len stride r j : Nat}
    (h : r * stride + 2 * j + 2 ≤ len) :
    stored16 (load_list a len m) stride r j = h16 m a (r * stride + 2 * j) :=
  stored16_read a m h

/-- A lane of a load of sixteen bytes. -/
theorem lane8_load (m : Memory) (a : BitVec 64) (off : Nat) {j : Nat} (hj : j < 8) :
    lane8 (load128 (a + BitVec.ofNat 64 off) m) j = h16 m a (off + 2 * j) := by
  have h := extract_load (N := 128) (K := 16) (n := 16) (k := 2) (a + BitVec.ofNat 64 off) m
    (2 * j) rfl rfl (by omega)
  rw [add_ofNat_add_ofNat, show 8 * (2 * j) = 16 * j by omega] at h
  exact (BitVec.setWidth_eq _).trans h

/-- A lane of a load of eight bytes in both halves of a vector. -/
theorem lane8_dup_load (m : Memory) (a : BitVec 64) (off : Nat) {j : Nat} (hj : j < 4) :
    lane8 (replicate_to (load64 (a + BitVec.ofNat 64 off) m)) j =
      h16 m a (off + 2 * j) := by
  have h := extract_load (N := 64) (K := 8) (n := 16) (k := 2) (a + BitVec.ofNat 64 off) m
    (2 * j) rfl rfl (by omega)
  rw [add_ofNat_add_ofNat, show 8 * (2 * j) = 16 * j by omega] at h
  rw [lane8, bits_at_duplicate _ (16 * j) 16 (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  exact (BitVec.setWidth_eq _).trans h

/-- A lane of the term of a load. -/
theorem lane8_ld (e : Env) (i off : Nat) {j : Nat} (hj : j < 8) :
    lane8 ((T.ld true i off).eval e).q j = h16 e.mem (e.addrs.getD i 0#64) (off + 2 * j) :=
  lane8_load _ _ _ hj

/-- Two bytes of a cell of sixteen bytes that a check expects. -/
theorem Want.got.cell16 {w : Want} {e : Env} {s' : St} (h : w.got e s') {i off : Nat} {t : T}
    (hp : (i, off, t) ∈ w.cq) {j : Nat} (hj : j < 8) :
    h16 s'.mem (e.addrs.getD i 0#64) (off + 2 * j) = lane8 (t.eval e).q j := by
  rw [← h.cq _ hp]
  exact (lane8_load _ _ _ hj).symm

/-- Two bytes of a region that a call does not write are as they were at the entry. -/
theorem Apart.unwritten16 {ts : List Top} {pc : BitVec 64} {n : Nat} (ha : Apart ts pc n)
    {m0 m : Memory} (hm : agrees_outside (writable ts) m0 m) {i : Nat} (hi : i < ts.length)
    (hw : (top ts i).w = false) {off : Nat} (hle : off + 2 ≤ (top ts i).len) :
    h16 m (top ts i).addr off = h16 m0 (top ts i).addr off :=
  congrArg (BitVec.ofNat 16) (ha.unwritten hm hi hw hle)

/-! ## Counters and tables -/

/-- The operand that an operation does not read. -/
abbrev T.o : T := .c 0

/-- The vector of zeros. -/
def T.zeros : T := .opq .movi 0 .o .o .o

/-- A lane of the vector of zeros. -/
theorem lane8_zeros (e : Env) (j : Nat) : lane8 (T.zeros.eval e).q j = 0#16 := by
  have h : (T.zeros.eval e).q = 0#128 := by
    simp only [T.zeros, T.eval, FQ.eval]
    decide
  rw [h]
  simp [lane8, bits_at]

/-- A subtraction from a counter. -/
theorem count_down {a k : Nat} (h : k ≤ a) (hk : k ≤ W) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (W - k) = BitVec.ofNat 64 (a - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, W] at hk ⊢
  omega

/-- A comparison of a counter. -/
theorem count_ne {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 k ↔ a ≠ k := by
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hk]

/-- The list of `f 0` to `f (n - 1)`. -/
def tab {α : Type} (n : Nat) (f : Nat → α) : List α := (List.range n).map f

/-- An entry of a table. -/
theorem mem_tab {α : Type} {n : Nat} (f : Nat → α) {i : Nat} (hi : i < n) : f i ∈ tab n f :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- A property of the entries of a table. -/
theorem forall_mem_tab {α : Type} {n : Nat} {f : Nat → α} {p : α → Prop} :
    (∀ a, a ∈ tab n f → p a) ↔ ∀ i, i < n → p (f i) :=
  ⟨fun h _ hi => h _ (mem_tab f hi), fun h a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact h i (List.mem_range.1 hi)⟩

/-! ## A routine with no frame -/

/-- The block leaves the registers that a callee keeps as they were. -/
def Sym.keeps (σ : Sym) : Bool :=
  (List.range' 18 14).all (fun i => (σ.x i).beq (.x i)) &&
    (List.range' 8 8).all fun i => (σ.q i).beq (.q i)

/-- The check of a block of a routine with no frame. -/
def Want.leaf (w : Want) (L : List Region) (σ : Sym) : Bool := σ.keeps && w.ok L σ

/-- A property of the states of a routine with no frame. -/
def Leaf {γ : Type} (P : γ → St → St → Prop) (g : γ) (s0 s : St) : Prop :=
  aligned 16 (s0.regs 31#5) ∧ Kept s0 s ∧ P g s0 s

/-- What a block gives: the values of its check, and the words of two bytes that it does not
write. -/
structure Did (ts : List Top) (ps : List (Nat × Nat)) (L : List Region) (w : Want) (s s' : St) :
    Prop where
  got : w.got (s.env ts ps) s'
  kept : ∀ i off, i < ts.length → off + 2 ≤ (top ts i).len →
    (∀ p, p ∈ ps.zip L → p.2.w = true → p.1.1 = i → off + 2 ≤ p.1.2 ∨ p.1.2 + p.2.len ≤ off) →
    h16 s'.mem (top ts i).addr off = h16 s.mem (top ts i).addr off

variable {γ : Type} {ts : List Top} {pc : BitVec 64} {prog : List (BitVec 32)}
  {P R : γ → St → St → Prop}

private theorem keeps {L : List Region} {ps : List (Nat × Nat)} {s0 s s' : St} {σ : Sym}
    (h : After (s.env ts ps) L σ s') (hk : σ.keeps = true) (h0 : Kept s0 s) : Kept s0 s' := by
  simp only [Sym.keeps, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at hk
  refine ⟨fun i hi => ?_, fun i h8 h15 => ?_⟩
  · have hx := h.x i.toNat i.isLt
    rw [T.eq_of_beq (hk.1 _ ⟨hi, i.isLt⟩)] at hx
    simp only [T.eval, St.env, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hx
    rw [hx, h0.1 i hi]
  · have hq := h.q i.toNat i.isLt
    rw [T.eq_of_beq (hk.2 _ ⟨h8, by omega⟩)] at hq
    simp only [T.eval, St.env, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hq
    rw [hq, h0.2 i h8 h15]

/-- A block of a routine with no frame. -/
theorem Seg.leaf (ha : Apart ts pc (4 * prog.length)) {L : List Region} {lo hi : Nat} {w : Want}
    (hok : passes (Term.block dec L prog lo hi) (w.leaf L) = true) (ps : List (Nat × Nat))
    (hps : Parts ts ps L)
    (hpre : ∀ g s0 s, P g s0 s → ∀ p, p ∈ ps.zip L → (top ts p.1.1).addr + BitVec.ofNat 64 p.1.2 =
      (p.2.base.eval (s.env ts ps)).x + BitVec.ofNat 64 p.2.lo)
    (hpost : ∀ g s0 s s', agrees_outside (writable ts) s0.mem s.mem → P g s0 s →
      Did ts ps L w s s' → R g s0 s') :
    Seg ts pc prog (ins pc lo) (Leaf P) (ins pc hi) (Leaf R) := by
  refine Seg.block ha hok ps hps (fun g s0 s _ h => ⟨?_, hpre g s0 s h.2.2⟩)
    fun g s0 s σ s' hm h hc haf => ?_
  · rw [h.2.1.1 31#5 (by decide)]
    exact h.1
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    exact ⟨h.1, keeps haf h1 h.2.1, hpost g s0 s s' hm h.2.2 ⟨haf.got h2, fun i off hi hle hno =>
      congrArg (BitVec.ofNat 16) (haf.kept ha hps hi hle hno)⟩⟩

/-- A block and `B.NE` after it, taken where `x` holds. -/
theorem Seg.leaf_bne (ha : Apart ts pc (4 * prog.length)) {L : List Region} {lo hi t : Nat}
    {w : Want} (hok : passes (Term.block dec L prog lo hi) (w.leaf L) = true)
    (hb : branch_at prog hi 0x54000001#32 t = true) (x : Prop) [Decidable x]
    (ps : List (Nat × Nat)) (hps : Parts ts ps L)
    (hpre : ∀ g s0 s, P g s0 s → ∀ p, p ∈ ps.zip L → (top ts p.1.1).addr + BitVec.ofNat 64 p.1.2 =
      (p.2.base.eval (s.env ts ps)).x + BitVec.ofNat 64 p.2.lo)
    (hpost : ∀ g s0 s s', agrees_outside (writable ts) s0.mem s.mem → P g s0 s →
      Did ts ps L w s s' → (s'.fl = false ↔ x) ∧ R g s0 s') :
    Seg ts pc prog (ins pc lo) (Leaf P) (if x then ins pc t else ins pc (hi + 1)) (Leaf R) :=
  ((Seg.leaf ha hok ps hps hpre hpost).trans
    (Seg.imp fun _ _ _ _ h => ⟨h.2.2.1, h.1, h.2.1, h.2.2.2⟩)).trans (Seg.bne ha hb x)

/-- A property of the state at the entry holds along a segment. -/
theorem Seg.entry {a b : BitVec 64} (h : Seg ts pc prog a P b R) (F : γ → St → Prop) :
    Seg ts pc prog a (fun g s0 s => F g s0 ∧ P g s0 s) b fun g s0 s => F g s0 ∧ R g s0 s := by
  obtain ⟨E, h⟩ := h
  exact ⟨E, fun g s0 s ev Q hc hm hP hQ =>
    h g s0 s ev Q hc hm hP.2 fun s' hm' hR => hQ s' hm' ⟨hP.1, hR⟩⟩

/-- A call from a state of `P` has the events `E`, in bounds, and ends in a state of `R` inside the
frame of the procedure call standard. -/
def Call (ts : List Top) (pc : BitVec 64) (prog : List (BitVec 32)) (ra : BitVec 64)
    (P : γ → St → Prop) (R : γ → St → St → Prop) (E : List trace_event) : Prop :=
  ∀ (g : γ) (s : ArmState),
    aligned_holds_code s pc (bytes_of_words prog) → s.PC = pc →
    aligned 16 (s.registers 31#5) → s.registers 30#5 = ra →
    P g ⟨s.registers, s.vregs, s.z, s.memory⟩ →
    returns_with arm Model.Arm.at_ret (fun s' => s'.PC = ra ∧ s'.events = E ++ s.events ∧
      trace_within E (readable ts) (writable ts) ∧
      (frame (writable ts)) s s' ∧
      R g ⟨s.registers, s.vregs, s.z, s.memory⟩
        ⟨s'.registers, s'.vregs, s'.z, s'.memory⟩) s

/-- A list under a hypothesis, as a list that is chosen before it. -/
theorem events_of_imp {p : Prop} {Q : List trace_event → Prop} (h : p → ∃ E, Q E) :
    ∃ E, p → Q E :=
  (Classical.em p).elim (fun hp => (h hp).imp fun _ hE _ => hE) fun hp => ⟨[], (absurd · hp)⟩

/-- A call of a routine with no frame, whose `RET` is at `i`. -/
theorem Seg.leaf_call (ha : Apart ts pc (4 * prog.length)) {P : γ → St → Prop} {i : Nat}
    (hret : prog[i]? = some 0xd65f03c0#32)
    (h : Seg ts pc prog (ins pc 0) (Leaf fun g s0 s => s = s0 ∧ P g s0) (ins pc i) (Leaf R))
    (ra : BitVec 64) : ∃ E, Call ts pc prog ra P R E := by
  obtain ⟨E, hE⟩ := Seg.call (R := R) ha
    (P := fun g s0 => aligned 16 (s0.regs 31#5) ∧ s0.regs 30#5 = ra ∧ P g s0)
    (((Seg.imp fun g s0 s _ hP => ⟨hP.2.2.1, hP.2.1, hP.1 ▸ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩,
        hP.1, hP.2.2.2⟩).trans (h.entry fun _ s0 => s0.regs 30#5 = ra)).trans
      ((Seg.imp fun g s0 s _ hR => ⟨(hR.2.2.1.1 30#5 (by decide)).trans hR.1, hR.2.2⟩).trans
        (Seg.ret ha hret ra)))
  exact ⟨E, fun g s hc hp h1 h2 h3 => hE g s hc hp ⟨h1, h2, h3⟩⟩

end FrodoAsm.Arm.Term
