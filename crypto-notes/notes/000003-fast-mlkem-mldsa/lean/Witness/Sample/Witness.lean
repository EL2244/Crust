import Proof.Sample.Shapes
/-! # The preconditions of `Samples` are satisfiable, for any bytes, number of blocks and count -/
namespace PQ.Sample
open Isa Isa.Core X86

def roomy (p : Program) : Bool :=
  decide (p.code.length < 2 ^ 32) && decide (p.data.length < 2 ^ 20) && p.data.all fun d => decide (2 ^ 32 % d.align = 0) && decide (d.size ≤ 2 ^ 32)

def someEnv (p : Program) : Env where
  code w := p.code[w.toNat]?.map (·, w + 1)
  sym | .code i => BitVec.ofNat 64 i | .data j => BitVec.ofNat 64 ((j + 2) * 2 ^ 32)

def someState (g : Shape) (p : Program) (entry b c : Nat) (z : List Byte) : State where
  rip := BitVec.ofNat 64 entry
  mem a := if a.toNat < 2 ^ 33 then z.getD (a.toNat - (2 ^ 32 + 2 ^ 16)) 0
    else byteOf (p.data.getD (a.toNat / 2 ^ 32 - 2) default).words (a.toNat % 2 ^ 32)
  reg l := if l = g.sig.arg 0 then BitVec.ofNat 64 (2 ^ 32) else if l = g.sig.arg 1 then BitVec.ofNat 64 (2 ^ 32 + 2 ^ 16)
    else if l = g.sig.arg (if g.blocks = 0 then 2 else 3) then BitVec.ofNat 64 c else if l = g.sig.arg 2 then BitVec.ofNat 64 b
    else if l = g.sig.sp then BitVec.ofNat 64 (2 ^ 32 + 2 ^ 17) else 0x1fbf

theorem met {g : Shape} {p : Program} (hp : roomy p = true) (entry : Nat) {b c : Nat} {z : List Byte}
    (room : g.room ≤ 2 ^ 14) (hb : 1 ≤ b ∧ b ≤ max 1 g.blocks) (small : g.blocks < 2 ^ 14) (hc : c < 256)
    (hz : z.length = g.block * b) (len : g.block * b + g.over ≤ 2 ^ 14) :
    ∃ env s, Loaded env p ∧ g.Pre env p entry s ∧ g.many s = b ∧ g.count s = c ∧ g.bytes s = z := by
  simp only [roomy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have regs : g.out (someState g p entry b c z) = BitVec.ofNat 64 (2 ^ 32) ∧
      g.inp (someState g p entry b c z) = BitVec.ofNat 64 (2 ^ 32 + 2 ^ 16) ∧
      g.many (someState g p entry b c z) = b ∧ g.count (someState g p entry b c z) = c ∧
      (someState g p entry b c z).reg g.sig.sp = BitVec.ofNat 64 (2 ^ 32 + 2 ^ 17) ∧
      (g.a64 = false → (someState g p entry b c z).reg Loc.mxcsr = 0x1fbf) := by
    have e1 : b % 2 ^ 64 = b := by omega
    have e2 : c % 2 ^ 64 = c := by omega
    by_cases k : g.blocks = 0 <;> cases a : g.a64 <;>
      simp [Shape.out, Shape.inp, Shape.many, Shape.count, Shape.sig, Sig.arg, Sig.sp, someState, k, a, argReg, A64.argReg, A64.xLoc,
        A64.spLoc, Loc.v, Isa.rsp, Loc.mxcsr] <;> omega
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := regs
  refine ⟨someEnv p, someState g p entry b c z, fun i ins h => ?_, ⟨rfl, by rw [r3]; exact hb, by rw [r4]; exact hc, r6, ?_, ?_, fun j d h => ?_⟩, r3, r4, ?_⟩
  · have := (List.getElem?_eq_some_iff.1 h).1
    simp only [someEnv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), h, Option.map_some, BitVec.ofNat_add]; rfl
  · rw [r1, r2, r5]; decide
  · rw [r1, r2, r3, r5]; simp only [Apart, BitVec.toNat_ofNat]; omega
  · have j1 := (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨al, sz⟩ := h3 d (List.mem_of_getElem? h)
    have v : ((someEnv p).sym (.data j)).toNat = (j + 2) * 2 ^ 32 := by simp only [someEnv, BitVec.toNat_ofNat]; omega
    refine ⟨?_, by omega, fun o ho => ?_, by rw [r1]; simp only [Apart, v, BitVec.toNat_ofNat]; omega⟩
    · rw [v]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero al) (Nat.dvd_mul_left _ _))
    · have a : ((someEnv p).sym (.data j) + BitVec.ofNat 64 o).toNat = (j + 2) * 2 ^ 32 + o := by
        rw [BitVec.toNat_add, v, BitVec.toNat_ofNat]; omega
      simp only [someState, a]
      rw [ite_eq_right (by omega), show ((j + 2) * 2 ^ 32 + o) / 2 ^ 32 - 2 = j by omega, show ((j + 2) * 2 ^ 32 + o) % 2 ^ 32 = o by omega,
        List.getD_eq_getElem?_getD, h, Option.getD_some]
  · rw [Shape.bytes, r2, r3, ← hz]
    apply List.ext_getElem
    · simp [Mem.bytes]
    · intro i h1 h2
      have a : (BitVec.ofNat 64 (2 ^ 32 + 2 ^ 16) + BitVec.ofNat 64 i).toNat = 2 ^ 32 + 2 ^ 16 + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [Mem.bytes, List.getElem_map, List.getElem_range, someState, a]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- The four shapes, on both architectures. -/
theorem met_shapes {p : Program} (hp : roomy p = true) (entry : Nat) (a : Bool) {g : Shape}
    (hg : g ∈ [kemSample a, dsaSample a, dsaEta2 a, dsaEta4 a]) {b c : Nat} {z : List Byte}
    (hb : 1 ≤ b ∧ b ≤ max 1 g.blocks) (hc : c < 256) (hz : z.length = g.block * b) :
    ∃ env s, Loaded env p ∧ g.Pre env p entry s ∧ g.many s = b ∧ g.count s = c ∧ g.bytes s = z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    refine met hp entry ?_ hb ?_ hc hz ?_ <;> simp only [Shape.room, kemSample, dsaSample, dsaEta2, dsaEta4] at * <;> omega

end PQ.Sample
