import NistP.Small.Cpu.Lists
import NistP.Small.Cpu.Crated
/-! # All values that detection returns on x86-64 -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000
set_option Elab.async false

def amd : W := 0x68747541
def models : List ℕ := [0x606a, 0x5065, 0x806f, 0xc06f, 0xa06d]
/-- Vendor and model (eax of leaf 1 without the stepping); then the bits that are left open and the others, without IFMA and with it.  AMD with the number of an Intel model is of no core. -/
def kinds : List (Other × List ((ℕ × ℕ) × ℕ × ℕ)) :=
  let intel := (1, (0xffffffff : W), amd, 0)
  let others := models.map fun m => (4, (0xffffffff : W), BitVec.ofNat 64 m, 4)
  let c (fixed : List (ℕ × ℕ × ℕ × ℕ)) (apart : List (ℕ × W × W × ℕ)) : Other := { fixed, apart, mask := 0, want := 0, safe := false }
  let values := [((0, 2), 0, 65539), ((0, 65538), 0, 66051), ((0, 66), 0, 66115), ((0, 8194), 0, 74243), ((0, 1026), 0, 67075)]
  let rest := ((0, 2), 0, 66051)
  (models.zip values).map (fun m => (c [(4, 28, m.1, 4)] [intel], [m.2])) ++ [(c [] (intel :: others), [rest])] ++
  [(c [(1, 32, amd.toNat, 0)] others, [((65920, 34), 384, 65571), rest])] ++
  (models.zip values).map fun m => (c [(1, 32, amd.toNat, 0), (4, 28, m.1, 4)] [], [((0, m.2.1.2 + 32), 0, m.2.1.2 % 65536 + 65569), m.2])
def mulxBits : List (ℕ × ℕ) := [(12, 1), (12, 2), (9, 3), (9, 5), (9, 8), (9, 19)]
def ifmaBits : List (ℕ × ℕ) := [(12, 5), (12, 6), (12, 7), (9, 16), (9, 17), (9, 21), (9, 30), (9, 31), (10, 6)]
def on (l : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := l.map fun b => (b.1, 1, v, b.2)
/-- Cases of the answers, each with pairs of open bits and a value: 0 is always possible; without a feature of mulx neither IFMA nor MULX is set; without FMA, TUNED goes; AVX512, a bit of the crate, is left open. -/
def ranges : List (Other × List (ℕ × ℕ)) := mulxBits.map (fun b => ({ fixed := on [b] 0, mask := 0, want := 0, safe := false }, [(2 ^ 64 - 4, 0)])) ++
  kinds.flatMap fun k => [0, 1].flatMap fun fma => ((on ifmaBits 1, true) :: ifmaBits.map fun b => (on [b] 0, false)).map fun i =>
    ({ k.1 with fixed := (6, 1, fma, 12) :: (on mulxBits 1 ++ i.1 ++ k.1.fixed) },
      (0, 0) :: k.2.map fun v => let v := if i.2 then v.2 else v.1; if fma = 0 then (v.1 % 65536 + 4096, v.2 % 65536) else (v.1 + 4096, v.2))

def among (c : Other × List (ℕ × ℕ)) (π : List Bool) (h : Fn) : Bool := c.2.any fun v => Other.ok { c.1 with mask := ~~~.ofNat 64 v.1, want := .ofNat 64 v.2 } π h
/-- But for open bits, the value is among those of the case that the answers meet. -/
def Ranges (P : Program) : Prop := Acts P ask fun x y => ∀ c ∈ ranges, c.1.Meets x → ∃ v ∈ c.2, y.getD 1 0 &&& ~~~.ofNat 64 v.1 = .ofNat 64 v.2
theorem ranged {P} (c : Walks P Text.rules [] ask (fans 0 0 (fun _ => true) fun w => ranges.all (among · w.π w.fn))) : Ranges P := acts_ways c fun _ k _ on q hq m =>
  let ⟨v, hv, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 k q hq)
  ⟨v, hv, (Other.sound e on m.1 m.2).2⟩

theorem kinds_cover (x : List W) : ∃ k ∈ kinds, k.1.Meets x := by
  have low (i s : ℕ) {v : W} (hs : s ≤ 32) (e : (x.getD i 0 &&& 0xffffffff) >>> s = v) : (x.getD i 0).toNat >>> s % 2 ^ (32 - s) = v.toNat := by
    rw [← e, BitVec.toNat_ushiftRight, BitVec.toNat_and, show (0xffffffff : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]
  have v := @low 1 0 amd (by decide)
  have m (k : W) := @low 4 4 k (by decide)
  simp only [kinds, models, List.zip_cons_cons, List.zip_nil_right, List.map, List.cons_append, List.nil_append, List.exists_mem_cons_iff, Other.Meets, List.forall_mem_cons]
  by_cases a : (x.getD 1 0 &&& 0xffffffff) >>> 0 = amd <;> by_cases m0 : (x.getD 4 0 &&& 0xffffffff) >>> 4 = 0x606a#64 <;> by_cases m1 : (x.getD 4 0 &&& 0xffffffff) >>> 4 = 0x5065#64 <;>
    by_cases m2 : (x.getD 4 0 &&& 0xffffffff) >>> 4 = 0x806f#64 <;> by_cases m3 : (x.getD 4 0 &&& 0xffffffff) >>> 4 = 0xc06f#64 <;> by_cases m4 : (x.getD 4 0 &&& 0xffffffff) >>> 4 = 0xa06d#64 <;> first
      | exact .inl ⟨⟨m _ m0, nofun⟩, a, nofun⟩ | exact .inr (.inl ⟨⟨m _ m1, nofun⟩, a, nofun⟩) | exact .inr (.inr (.inl ⟨⟨m _ m2, nofun⟩, a, nofun⟩))
      | exact .inr (.inr (.inr (.inl ⟨⟨m _ m3, nofun⟩, a, nofun⟩))) | exact .inr (.inr (.inr (.inr (.inl ⟨⟨m _ m4, nofun⟩, a, nofun⟩))))
      | (iterate 5 right); first
        | exact .inl ⟨nofun, a, m0, m1, m2, m3, m4, nofun⟩ | exact .inr (.inl ⟨⟨v a, nofun⟩, m0, m1, m2, m3, m4, nofun⟩)
        | (iterate 2 right); first
          | exact .inl ⟨⟨v a, m _ m0, nofun⟩, nofun⟩ | exact .inr (.inl ⟨⟨v a, m _ m1, nofun⟩, nofun⟩) | exact .inr (.inr (.inl ⟨⟨v a, m _ m2, nofun⟩, nofun⟩))
          | exact .inr (.inr (.inr (.inl ⟨⟨v a, m _ m3, nofun⟩, nofun⟩))) | exact .inr (.inr (.inr (.inr (.inl ⟨⟨v a, m _ m4, nofun⟩, nofun⟩))))

/-- STATUS: all answers of an x86-64 processor meet one of the cases of `ranges`. -/
theorem ranges_cover (x : List W) : ∃ c ∈ ranges, c.1.Meets x := by
  let Has (l : List (ℕ × ℕ × ℕ × ℕ)) := ∀ e ∈ l, (x.getD e.1 0).toNat >>> e.2.2.2 % 2 ^ e.2.1 = e.2.2.1
  have split (l) : Has (on l 1) ∨ ∃ b ∈ l, Has (on [b] 0) := by
    by_contra n
    obtain ⟨p, q⟩ := not_or.1 n
    refine p fun e he => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact (Nat.mod_two_eq_zero_or_one _).resolve_left fun z => q ⟨b, hb, List.forall_mem_cons.2 ⟨z, nofun⟩⟩
  obtain m | ⟨b, hb, m⟩ := split mulxBits
  swap; · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨b, hb, rfl⟩), m, nofun⟩
  obtain ⟨k, hk, a, b⟩ := kinds_cover x
  have : ∃ i ∈ (on ifmaBits 1, true) :: ifmaBits.map fun b => (on [b] 0, false), Has i.1 :=
    (split ifmaBits).elim (⟨_, .head _, ·⟩) fun ⟨b, hb, h⟩ => ⟨_, .tail _ (List.mem_map.2 ⟨b, hb, rfl⟩), h⟩
  obtain ⟨i, hi, h⟩ := this
  refine ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk, List.mem_flatMap.2 ⟨(x.getD 6 0).toNat >>> 12 % 2, by simpa using Nat.mod_two_eq_zero_or_one _, List.mem_map.2 ⟨i, hi, rfl⟩⟩⟩), ?_, b⟩
  exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨m, h⟩, a⟩⟩

def opened : List W := [0, 128, 256, 384, 65536, 65664, 65792, 65920]
/-- STATUS: but for AVX512, the values of these cases that have MULX and TUNED are those of `tunedX86` and six of no core (AMD with PAIRS and IFMA or WIDE, or with the number of an Intel model). -/
theorem tuned_x86 : ∀ c ∈ ranges, ∀ v ∈ c.2, ∀ y : W, y &&& ~~~.ofNat 64 v.1 = .ofNat 64 v.2 → y.getLsbD 1 → y.getLsbD 16 → (y &&& ~~~4096).toNat ∈ tunedX86 ++ [65827, 65954, 65955, 65635, 73763, 66595] := by
  have key : ∀ v ∈ ranges.flatMap (·.2), v = (2 ^ 64 - 4, 0) ∨ (BitVec.ofNat 64 v.1 &&& ~~~4096) &&& 65920 = BitVec.ofNat 64 v.1 &&& ~~~4096 ∧ ∀ s ∈ opened,
      ((BitVec.ofNat 64 v.2 ||| s &&& BitVec.ofNat 64 v.1) &&& ~~~4096).getLsbD 16 → ((BitVec.ofNat 64 v.2 ||| s &&& BitVec.ofNat 64 v.1) &&& ~~~4096).toNat ∈ tunedX86 ++ [65827, 65954, 65955, 65635, 73763, 66595] := fun v hv => by
    have := List.all_eq_true.1 (show (ranges.flatMap (·.2)).all (fun v => v == (2 ^ 64 - 4, 0) || (BitVec.ofNat 64 v.1 &&& ~~~4096) &&& 65920 == BitVec.ofNat 64 v.1 &&& ~~~4096 && opened.all fun s =>
      !((BitVec.ofNat 64 v.2 ||| s &&& BitVec.ofNat 64 v.1) &&& ~~~4096).getLsbD 16 || (tunedX86 ++ [65827, 65954, 65955, 65635, 73763, 66595]).contains ((BitVec.ofNat 64 v.2 ||| s &&& BitVec.ofNat 64 v.1) &&& ~~~4096).toNat) = true by kernel_decide) v hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at this
    exact this.imp_right fun h => ⟨h.1, fun s hs t => (h.2 s hs).resolve_left (by rw [t]; nofun)⟩
  intro c hc v hv y e one tuned
  obtain rfl | ⟨p, q⟩ := key v (List.mem_flatMap.2 ⟨c, hc, hv⟩)
  · have := congrArg (·.getLsbD 1) e; rw [BitVec.getLsbD_and, one] at this; cases this
  have part : y &&& 65920 ∈ opened := by
    have : y &&& 65920 = (if y.getLsbD 7 then 128 else 0) ||| (if y.getLsbD 8 then 256 else 0) ||| if y.getLsbD 16 then 65536 else 0 := by
      refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
      have z := List.all_eq_true.1 (show (List.range 64).all (fun i => [7, 8, 16].contains i || ([128, 256, 65536, 65920] : List W).all (!·.getLsbD i)) = true by kernel_decide) i (List.mem_range.2 hi)
      by_cases a : i = 7; · subst a; rw [BitVec.getLsbD_and]; cases y.getLsbD 7 <;> cases y.getLsbD 8 <;> cases y.getLsbD 16 <;> rfl
      by_cases b : i = 8; · subst b; rw [BitVec.getLsbD_and]; cases y.getLsbD 7 <;> cases y.getLsbD 8 <;> cases y.getLsbD 16 <;> rfl
      by_cases c : i = 16; · subst c; rw [BitVec.getLsbD_and]; cases y.getLsbD 7 <;> cases y.getLsbD 8 <;> cases y.getLsbD 16 <;> rfl
      rw [show [7, 8, 16].contains i = false by simp [a, b, c], Bool.false_or] at z
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at z
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, apply_ite (BitVec.getLsbD · i), z.1, z.2.1, z.2.2.1, z.2.2.2.1, show (0 : W).getLsbD i = false from BitVec.getLsbD_zero, ite_self, Bool.and_false, Bool.or_false]
    rw [this]; cases y.getLsbD 7 <;> cases y.getLsbD 8 <;> cases y.getLsbD 16 <;> decide
  have same : (BitVec.ofNat 64 v.2 ||| (y &&& 65920) &&& BitVec.ofNat 64 v.1) &&& ~~~4096 = y &&& ~~~4096 := by
    rw [← e]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have := congrArg (·.getLsbD i) p
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at this ⊢
    revert this
    cases y.getLsbD i <;> cases (BitVec.ofNat 64 v.1).getLsbD i <;> cases (4096 : W).getLsbD i <;> cases (65920 : W).getLsbD i <;> decide
  exact same ▸ q _ part (by rw [same, BitVec.getLsbD_and, tuned]; rfl)
end NistP.Small.Cpu
