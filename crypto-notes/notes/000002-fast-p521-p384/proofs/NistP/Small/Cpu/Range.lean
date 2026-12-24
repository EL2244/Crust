import NistP.Small.Cpu.Needed
/-! # The values that detection returns on AArch64; the answers of any processor; no computed jumps -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words

def Other.Meets (c : Other) (x : List W) : Prop := (∀ e ∈ c.fixed, (x.getD e.1 0).toNat >>> e.2.2.2 % 2 ^ e.2.1 = e.2.2.1) ∧ ∀ a ∈ c.apart, (x.getD a.1 0 &&& a.2.1) >>> a.2.2.2 ≠ a.2.2.1

theorem slice_of {a m v : W} (h : a &&& m = v) (lo n : ℕ) (k : m.toNat >>> lo % 2 ^ n = 2 ^ n - 1) : a.toNat >>> lo % 2 ^ n = v.toNat >>> lo % 2 ^ n := by
  rw [← h, BitVec.toNat_and, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, k, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem cores_cover (x : List W) : ∃ c ∈ cores, c.Meets x := by
  have part {p : ℕ} {v : W} (on : (x.getD 0 0).toNat >>> 11 % 2 ^ 1 = 1) (h : x.getD 2 0 &&& midr = v) (a : v.toNat >>> 24 % 2 ^ 8 = 0x41) (b : v.toNat >>> 4 % 2 ^ 12 = p) :
      ∀ e ∈ core p, (x.getD e.1 0).toNat >>> e.2.2.2 % 2 ^ e.2.1 = e.2.2.1 := by
    simp only [core, List.forall_mem_cons]
    exact ⟨on, (slice_of h 24 8 (by decide)).trans a, (slice_of h 4 12 (by decide)).trans b, nofun⟩
  simp only [cores, List.exists_mem_cons_iff, Other.Meets]
  rcases Nat.mod_two_eq_zero_or_one ((x.getD 0 0).toNat >>> 11) with off | on
  · exact .inl ⟨by simpa using off, nofun⟩
  by_cases v1 : x.getD 2 0 &&& midr = 0x4100d400
  · exact .inr (.inl ⟨part on v1 (by decide) (by decide), nofun⟩)
  by_cases v2 : x.getD 2 0 &&& midr = 0x4100d4f0
  · by_cases l : x.getD 3 0 &&& 65535 = 16
    · exact .inr (.inr (.inl ⟨List.forall_mem_cons.2 ⟨slice_of l 0 16 (by decide), part on v2 (by decide) (by decide)⟩, nofun⟩))
    · exact .inr (.inr (.inr (.inl ⟨part on v2 (by decide) (by decide), by simpa using l⟩)))
  by_cases n3 : x.getD 2 0 &&& midr = 0x4100d8e0
  · exact .inr (.inr (.inr (.inr (.inl ⟨part on n3 (by decide) (by decide), nofun⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by simpa using on, by simpa using ⟨v1, v2, n3⟩⟩)))))

/-- STATUS: all answers of the system on AArch64 meet one of the cases of `exact`. -/
theorem exact_covers (x : List W) : ∃ k ∈ exact, k.Meets x := by
  obtain ⟨c, hc, a, b⟩ := cores_cover x
  let t (i j : ℕ) := (x.getD i 0).toNat >>> j % 2
  have lt (i j) : t i j < 2 := Nat.mod_lt _ (by decide)
  have := lt 0 24; have := lt 0 29; have := lt 0 22; have := lt 1 1
  refine ⟨_, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨t 0 24 + 2 * t 0 29 + 4 * t 0 22 + 8 * t 1 1, List.mem_range.2 (by omega), rfl⟩⟩, ?_, b⟩
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨show t 0 24 = _ by omega, show t 0 29 = _ by omega, show t 0 22 = _ by omega, show t 1 1 = _ by omega, a⟩

/-- STATUS: the cases of `exact` give one of eight values, alone, with TUNED, or with TUNED and LANES. -/
theorem value_range : ∀ k ∈ exact, k.mask = -1 ∧ k.want.toNat ∈ [4, 20, 268, 284, 2052, 2068, 2316, 2332].flatMap fun v => [v, v + 65536, v + 65536 + 262144] := by decide +kernel

/-- STATUS: witness: each processor has 13 words that are its answers. -/
theorem answers_onto (c : Isa.Cpu) : ∃ x : List W, x.length = 13 ∧ Answers c x :=
  ⟨[0, 1, 7].flatMap (fun l => (List.range 4).map fun r => .ofNat 64 (c.id l 0 r).toNat) ++ [.ofNat 64 c.xcr0.toNat], rfl, by
    refine ⟨?_, by simp [List.range_succ]⟩
    simp only [List.zipIdx, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, nofun⟩ <;> intro r hr <;> interval_cases r <;> simp [List.range_succ]⟩

set_option maxRecDepth 100000
def plainJump (x : Isa.Core.Instr) : Bool := !(x.mn == .s .jmp || x.mn == .s .call || x.mn matches .s (.jcc _)) || x.ops matches [.label (.code _)]
/-- STATUS: each jump and call of the x86-64 text names a place of code, so that `Reached` follows all of them. -/
theorem direct : X86.machine.code.all plainJump = true := by kernel_decide
end NistP.Small.Cpu
