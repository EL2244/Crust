import Proof.Arm.TermLanes
import Proof.Arm.TermSeg
import Proof.Frodo.Mem

/-!
# The byte of memory that a shuffle of loads has in a lane

`T.byteOf t j` follows byte `j` of a term through transposes and unzips to a load, and
`T.byteOf_sound` is that the term has that byte of the memory there. `kept_of_got` is that a block
which leaves the registers of `keptX` and `keptQ` keeps what a callee keeps.
-/

namespace FrodoAsm.Arm.Term

/-- The operand, the second where the flag is set, and the byte of it that a shuffle moves to
byte `j`. -/
def FQ.pick : FQ → Nat → Option (Bool × Nat)
  | .trn1b, j => some (if j % 2 = 0 then (false, j) else (true, j - 1))
  | .trn2b, j => some (if j % 2 = 0 then (false, j + 1) else (true, j))
  | .trn1h, j => some (if j / 2 % 2 = 0 then (false, j) else (true, j - 2))
  | .trn2h, j => some (if j / 2 % 2 = 0 then (false, j + 2) else (true, j))
  | .trn1s, j => some (if j / 4 % 2 = 0 then (false, j) else (true, j - 4))
  | .trn2s, j => some (if j / 4 % 2 = 0 then (false, j + 4) else (true, j))
  | .trn1d, j => some (if j / 8 % 2 = 0 then (false, j) else (true, j - 8))
  | .trn2d, j => some (if j / 8 % 2 = 0 then (false, j + 8) else (true, j))
  | .uzp1b, j => some (if j < 8 then (false, 2 * j) else (true, 2 * (j - 8)))
  | .uzp2b, j => some (if j < 8 then (false, 2 * j + 1) else (true, 2 * (j - 8) + 1))
  | .uzp1s, j =>
    some (if j < 8 then (false, j / 4 * 8 + j % 4) else (true, (j - 8) / 4 * 8 + (j - 8) % 4))
  | .uzp2s, j =>
    some (if j < 8 then (false, j / 4 * 8 + 4 + j % 4)
      else (true, (j - 8) / 4 * 8 + 4 + (j - 8) % 4))
  | _, _ => none

/-- A shuffle moves that byte. -/
theorem FQ.pick_sound {f : FQ} {j j' : Nat} {s : Bool} (hj : j < 16)
    (h : f.pick j = some (s, j')) (k : Nat) (a b c : V) :
    j' < 16 ∧ laneB (f.eval k a b c) j = laneB (if s then b else a).q j' := by
  cases f <;> simp only [FQ.pick, Option.some.injEq, reduceCtorEq] at h <;>
    simp only [FQ.laneB_trn1b, FQ.laneB_trn2b, FQ.laneB_trn1h, FQ.laneB_trn2h, FQ.laneB_trn1s,
      FQ.laneB_trn2s, FQ.laneB_trn1d, FQ.laneB_trn2d, FQ.laneB_uzp1b, FQ.laneB_uzp2b,
      FQ.laneB_uzp1s, FQ.laneB_uzp2s, hj] <;>
    split at h <;> cases h <;> exact ⟨by omega, by simp only [*, ite_true, ite_false, reduceCtorEq]⟩

/-- The region and the offset of the byte that a term has at byte `j`. -/
def T.byteOf : T → Nat → Option (Nat × Nat)
  | .ld true i off, j => some (i, off + j)
  | .opq f _ a b _, j =>
    match f.pick j with
    | some (false, j') => a.byteOf j'
    | some (true, j') => b.byteOf j'
    | none => none
  | _, _ => none

/-- A byte of a load of sixteen bytes. -/
theorem laneB_read (a : BitVec 64) (m : Memory) {j : Nat} (hj : j < 16) :
    laneB (load128 a m) j = m (a + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have h := Frodo.getLsbD_load (n := 128) (k := 16) a m (z := 8 * j + z) (by omega) (by omega)
  rw [show (8 * j + z) / 8 = j by omega, show (8 * j + z) % 8 = z by omega] at h
  rw [laneB, bits_at, BitVec.setWidth_eq, BitVec.getLsbD_extractLsb', decide_eq_true hz,
    Bool.true_and]
  exact h

/-- The term has that byte of the memory at the start. -/
theorem T.byteOf_sound (e : Env) (t : T) : ∀ {j i o : Nat}, j < 16 → t.byteOf j = some (i, o) →
    laneB (t.eval e).q j = e.mem (place e.addrs i o) := by
  induction t with
  | ld w r off =>
    intro j i o hj h
    cases w
    · cases h
    · cases h
      exact (laneB_read _ _ hj).trans (by rw [place, place, add_ofNat_add_ofNat])
  | opq f k a b c ha hb _ =>
    intro j i o hj h
    rw [T.byteOf] at h
    split at h
    next j' hp =>
      obtain ⟨h1, h2⟩ := FQ.pick_sound hj hp k (a.eval e) (b.eval e) (c.eval e)
      exact h2.trans (ha h1 h)
    next j' hp =>
      obtain ⟨h1, h2⟩ := FQ.pick_sound hj hp k (a.eval e) (b.eval e) (c.eval e)
      exact h2.trans (hb h1 h)
    next => cases h
  | _ => intro j i o _ h; cases h

/-- Byte `d` of region `r` is, after the block, the byte at offset `o` of region `i` before it. -/
def Sym.copies (σ : Sym) (L : List Region) (r d i o : Nat) : Bool :=
  match σ.cell L true r (16 * (d / 16)) with
  | some t => t.byteOf (d % 16) == some (i, o)
  | none => false

/-- The memory after the block has the copy. -/
theorem After.copied {e : Env} {L : List Region} {σ : Sym} {s' : St} (h : After e L σ s')
    {r d i o : Nat} (hc : σ.copies L r d i o = true) :
    s'.mem (place e.addrs r d) = e.mem (place e.addrs i o) := by
  unfold Sym.copies at hc
  split at hc
  next t ht =>
    have hd : d % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [← T.byteOf_sound e t hd (eq_of_beq hc), ← h.cellq _ _ _ ht, laneB_read _ _ hd, place, place,
      add_ofNat_add_ofNat, Nat.div_add_mod]
  next => cases hc

/-- A byte is the same in two memories where its read is. -/
theorem byte_of_read {a : BitVec 64} {m m' : Memory}
    (h : load_nat a 1 m' = load_nat a 1 m) : m' a = m a := by
  simp only [load_nat_succ, load_nat_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
    Nat.zero_add, BitVec.add_zero] at h
  exact BitVec.eq_of_toNat_eq h

/-- The general registers that a callee keeps, as terms. -/
def keptX : List (Nat × T) := (List.range 14).map fun i => (18 + i, .x (18 + i))

/-- The vector registers that a callee keeps, as terms. -/
def keptQ : List (Nat × T) := (List.range 8).map fun i => (8 + i, .q (8 + i))

/-- A block that leaves those registers keeps what a callee keeps. -/
theorem kept_of_got {s0 s s' : St} {ts : List Top} {ps : List (Nat × Nat)} (h : Kept s0 s)
    (hx : ∀ p, p ∈ keptX → s'.regs (BitVec.ofNat 5 p.1) = (p.2.eval (s.env ts ps)).x)
    (hq : ∀ p, p ∈ keptQ → s'.simd (BitVec.ofNat 5 p.1) = (p.2.eval (s.env ts ps)).q) :
    Kept s0 s' := by
  simp only [keptX, keptQ, List.forall_mem_map, List.mem_range] at hx hq
  refine ⟨fun i hi => ?_, fun i hi hi' => ?_⟩
  · have h1 := hx (i.toNat - 18) (by omega)
    rw [show 18 + (i.toNat - 18) = i.toNat by omega] at h1
    simp only [T.eval, St.env, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
    rw [h1, h.1 i hi]
  · have h1 := hq (i.toNat - 8) (by omega)
    rw [show 8 + (i.toNat - 8) = i.toNat by omega] at h1
    simp only [T.eval, St.env, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1
    rw [h1, h.2 i hi hi']

end FrodoAsm.Arm.Term
