import NistP.Kernel.For.Chain
import NistP.Small.Cpu.Sound
import NistP.Small.Cpu.Texts
import NistP.Kernel.Written
/-! # Detection -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000

written asks.cX86 : Program := asking cX86 "@fastp_cpu"
written asks.cA64 : Program := asking cA64 "@fastp_cpu"
def mulx : List Feature := [.bmi1, .bmi2, .adx, .avx, .avx2]
def ifma : List Feature := .ifma :: .vbmi2 :: mulx ++ avx512
/-- What the bits IFMA, MULX and (in Rust) AVX512 promise. -/
def promised : List (ℕ × List Feature) := [(0, ifma), (1, mulx), (12, [.avx512f])]

/-- The low halves of the words x are the answers of the processor. -/
def Answers (c : Isa.Cpu) (x : List W) : Prop :=
  (∀ l ∈ [0, 1, 7].zipIdx, ∀ r < 4, (x.getD (4 * l.2 + r) 0).toNat % 2 ^ 32 = (c.id l.1 0 r).toNat) ∧ (x.getD 12 0).toNat = c.xcr0.toNat
/-- XGETBV did not fault, a bit is set only if the processor reports what it promises, and no bit outside known is set. -/
def Detects (P : Program) (known : W) : Prop := Acts P ask fun x y => ∀ c, Answers c x →
  y.getD 0 0 = 0 ∧ y.getD 1 0 &&& ~~~known = 0 ∧ ∀ b ∈ promised, (y.getD 1 0).getLsbD b.1 → ∀ f ∈ b.2, c.has f

def input (f : Feature) : ℕ := (if f.place.1 = 1 then 4 else 8) + f.place.2.1
def x86 (known : W) : List Case := [⟨6, 1, 0, 27, 0, -1⟩, ⟨6, 1, 1, 27, 0, -1⟩, ⟨0, 0, 0, 0, 1, ~~~known⟩, ⟨6, 1, 0, 27, 1, -1⟩] ++ (List.range 7).map (⟨0, 32, ·, 0, 1, -1⟩) ++
  promised.flatMap fun b => b.2.flatMap fun f => ⟨input f, 1, 0, f.place.2.2.1, 1, .twoPow 64 b.1⟩ :: f.place.2.2.2.map (⟨12, 1, 0, ·, 1, .twoPow 64 b.1⟩)

theorem bit_set {a i : ℕ} (h : ¬ a >>> i % 2 ^ 1 = 0) : a.testBit i := by rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]; exact decide_eq_true (by omega)

theorem detects {P known} (h : Walks P Text.rules [] ask (fans 0 0 (fun _ => true) fun w => (x86 known).all (·.ok w.π w.fn))) : Detects P known := fun X m args x ld I pw q =>
  (cases_ways h X m args x ld I pw q).mono fun _ _ ⟨a, b, y, k, r⟩ => ⟨a, b, y, fun c ⟨A, A'⟩ => by
    generalize (y ++ _ : List W) = y at k ⊢
    simp only [x86, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, Case.Holds, List.mem_range] at k
    obtain ⟨⟨⟨k0, k1, k2, k3, -⟩, k4⟩, k5⟩ := k
    have ones (w : W) : w &&& -1 = w := BitVec.and_allOnes
    simp only [ones] at k0 k1 k3 k4
    refine ⟨by by_cases e : (x.getD 6 0).toNat >>> 27 % 2 ^ 1 = 0; exacts [k0 e, k1 (by omega)], k2 (by simp [Nat.mod_one]), fun b hb set f hf => ?_⟩
    have nz : y.getD 1 0 ≠ 0 := fun e => by rw [e] at set; simp at set
    have no : ¬ y.getD 1 0 &&& BitVec.twoPow 64 b.1 = 0 := fun e => by
      have := congrArg (·.getLsbD b.1) e; simp only [BitVec.getLsbD_and, set, BitVec.getLsbD_twoPow, BitVec.lt_of_getLsbD set] at this; simp at this
    have low {i j : ℕ} {v : UInt32} (e : (x.getD i 0).toNat % 2 ^ 32 = v.toNat) (hj : j < 32) (t : (x.getD i 0).toNat.testBit j) : v.toNat.testBit j := by rw [← e, Nat.testBit_mod_two_pow]; rw [t, decide_eq_true hj]; rfl
    have top : 7 ≤ (c.id 0 0 0).toNat := by
      have := A (0, 0) (by decide) 0 (by decide)
      by_contra l; exact nz (k4 _ (Nat.lt_of_not_le l) (by simpa using this))
    have os : c.osxsave := ⟨by show 1 ≤ (c.id 0 0 0).toNat; omega, Nat.zero_le _, low (A (1, 1) (by decide) 2 (by decide)) (by decide) (bit_set (mt k3 nz))⟩
    have z := k5 b hb f hf
    refine ⟨?_, fun i hi => ⟨os, A' ▸ bit_set (mt (z.2 i hi) no)⟩⟩
    have t := bit_set (mt z.1 no)
    have all : f ∈ ifma := by revert b f; simp only [promised, List.forall_mem_cons]; simp [ifma, avx512, mulx]
    clear z hf
    simp only [ifma, mulx, avx512, List.mem_cons, List.cons_append, List.nil_append, List.not_mem_nil, or_false] at all
    casesm* _ ∨ _ <;> subst_vars <;> first
      | exact ⟨top, Nat.zero_le _, low (A (7, 2) (by decide) 1 (by decide)) (by decide) t⟩
      | exact ⟨top, Nat.zero_le _, low (A (7, 2) (by decide) 2 (by decide)) (by decide) t⟩
      | exact ⟨os.1, Nat.zero_le _, low (A (1, 1) (by decide) 2 (by decide)) (by decide) t⟩, r⟩

/-- If the highest leaf lies between 7 and 255 and the processor reports these features, the bit is set. -/
def Finds (P : Program) (l : List (ℕ × List Feature)) : Prop := Acts P ask fun x y => ∀ c, Answers c x → (c.id 0 0 0).toNat < 256 → ∀ b ∈ l, (∀ f ∈ b.2, c.has f) → (y.getD 1 0).getLsbD b.1
def reported (b : ℕ × List Feature) (top : ℕ) : Sets :=
  ⟨(6, 1, 1, 27) :: b.2.flatMap (fun f => (input f, 1, 1, f.place.2.2.1) :: f.place.2.2.2.map (12, 1, 1, ·)) ++ [(0, 32, top, 0)], .twoPow 64 b.1, .twoPow 64 b.1⟩
def all' (l : List (ℕ × List Feature)) : List Sets := l.flatMap fun b => (List.range' 7 249).map (reported b)

theorem set_bit {a i : ℕ} (h : a.testBit i) : a >>> i % 2 ^ 1 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow] at h; exact of_decide_eq_true h

theorem finds {P l} (h : Walks P Text.rules [] ask (fans 0 0 (fun _ => true) fun w => (all' l).all (·.ok w.π w.fn))) (hl : ∀ b ∈ l, b.1 < 64 ∧ .avx ∈ b.2 ∧ (∃ f ∈ b.2, f.place.1 = 7) ∧ ∀ f ∈ b.2, f ∈ ifma) : Finds P l := fun X m args x ld I pw q =>
  (sets_ways h X m args x ld I pw q).mono fun _ _ ⟨a, b, y, k, r⟩ => ⟨a, b, y, fun c ⟨A, A'⟩ top b hb has => by
    generalize (y ++ _ : List W) = y at k ⊢
    obtain ⟨lt, avx, ⟨g, hg, g7⟩, sub⟩ := hl b hb
    have low {i j : ℕ} {v : UInt32} (e : (x.getD i 0).toNat % 2 ^ 32 = v.toNat) (t : v.toNat.testBit j) : (x.getD i 0).toNat.testBit j := by
      rw [← e, Nat.testBit_mod_two_pow, Bool.and_eq_true] at t; exact t.2
    have seven : 7 ≤ (c.id 0 0 0).toNat := by have := (has g hg).1.1; rw [g7] at this; exact this
    have z := k (reported b (c.id 0 0 0).toNat) (List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨_, List.mem_range'_1.2 ⟨seven, by omega⟩, rfl⟩⟩) (by
      simp only [reported, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
      refine ⟨set_bit (low (A (1, 1) (by decide) 2 (by decide)) ((has _ avx).2 1 (by decide)).1.2.2), fun f hf => ⟨set_bit ?_, fun i hi => set_bit (A' ▸ ((has f hf).2 i hi).2)⟩,
        by simpa using A (0, 0) (by decide) 0 (by decide), nofun⟩
      have t := (has f hf).1.2.2
      have all := sub f hf
      simp only [ifma, mulx, avx512, List.mem_cons, List.cons_append, List.nil_append, List.not_mem_nil, or_false] at all
      casesm* _ ∨ _ <;> subst_vars <;> first
        | exact low (A (7, 2) (by decide) 1 (by decide)) t
        | exact low (A (7, 2) (by decide) 2 (by decide)) t
        | exact low (A (1, 1) (by decide) 2 (by decide)) t)
    have := congrArg (·.getLsbD b.1) z
    simpa [reported, BitVec.getLsbD_twoPow, lt] using this, r⟩

/-- TUNED comes only with FMA, and AVX2 only from AMD. -/
def fused : List Other := [{ fixed := [(6, 1, 0, 12)], mask := 65536, want := 0, safe := false },
  { fixed := [], apart := [(1, 0xffffffff, 0x68747541, 0)], mask := 32, want := 0, safe := false }]

def midr : W := 0xff00fff0
/-- HWCAP_CPUID, and the implementer and part in MIDR_EL1 -/
def core (part : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 11), (2, 8, 0x41, 24), (2, 12, part, 4)]
/-- TUNED and LANES: not without HWCAP_CPUID; both on Neoverse V1, and on V2 if vectors have 16 bytes; TUNED on N3; else none. -/
def cores : List Other := [{ fixed := [(0, 1, 0, 11)], mask := -1, want := 0 }, { fixed := core 0xd40, mask := -1, want := 65536 + 262144 },
  { fixed := (3, 16, 16, 0) :: core 0xd4f, mask := -1, want := 65536 + 262144 }, { fixed := core 0xd4f, apart := [(3, 65535, 16, 0)], mask := -1, want := 0 },
  { fixed := core 0xd8e, mask := -1, want := 65536 }, { fixed := [(0, 1, 1, 11)], apart := [0x4100d400, 0x4100d4f0, 0x4100d8e0].map (2, midr, ·, 0), mask := -1, want := 0 }]
/-- With these: A64, DIT and PAIRS by bit 24 of AT_HWCAP, SB by bit 29, SVE2 by bit 22 with bit 1 of AT_HWCAP2. -/
def exact : List Other := cores.flatMap fun c => (List.range 16).map fun i => let b (j : ℕ) := i / 2 ^ j % 2
  { c with fixed := [(0, 1, b 0, 24), (0, 1, b 1, 29), (0, 1, b 2, 22), (1, 1, b 3, 1)] ++ c.fixed, want := c.want + .ofNat 64 (4 + 264 * b 0 + 16 * b 1 + 2048 * (b 2 * b 3)) }

/-- The fields, each with the bits of cpu that choose it -/
def fieldsX86 (b : ℕ) : List (List (ℕ × ℕ) × String) :=
  [([(0, 1), (14, 1)], s!"ifma128{b}"), ([(0, 1), (14, 0)], s!"ifma{b}"), ([(0, 0), (1, 1), (5, 1)], s!"avx2{b}"), ([(0, 0), (1, 1), (5, 0)], s!"mulx{b}"), ([(0, 0), (1, 0)], s!"portable{b}")]
def fieldsA64 (b : ℕ) : List (List (ℕ × ℕ) × String) :=
  [([(2, 1), (11, 1)], s!"sve{b}"), ([(2, 1), (11, 0), (8, 1)], if b = 384 then "words384" else "neon521"), ([(2, 1), (11, 0), (8, 0)], s!"neon{b}"), ([(2, 0)], s!"portable{b}")]
/-- The sets of routines, in the order of curve.c -/
def set (s : String) : ℕ := ["plain", "N3", "V2", "Apple", "Emerald", "Zen 4", "Zen 5", "V1", "Skylake", "Zen 3", "Ice Lake", "Zen 2", "Granite", "Sapphire", "Apple M2"].idxOf s
/-- With TUNED, the set for field f by the bits AVX2 5, PACED 6, WIDE 7, PAIRS 8, SPACED 9, SHORT 10, MIXED 13 and LANES 18 -/
def tuned (f : String) : List (List (ℕ × ℕ) × String) :=
  if f ∈ ["sve384", "sve521"] then [([(18, 1)], "V2"), ([(18, 0)], "N3")]
  else if f ∈ ["neon384", "neon521"] then [([(8, 0)], "plain"), ([(8, 1), (18, 1)], "V1"), ([(8, 1), (18, 0), (7, 1)], "Apple"), ([(8, 1), (18, 0), (7, 0)], "Apple M2")]
  else if f = "words384" then [([(8, 1), (18, 1)], "V1"), ([(8, 1), (18, 0), (7, 1)], "Apple"), ([(8, 1), (18, 0), (7, 0)], "Apple M2")]
  else if f ∈ ["ifma384", "ifma521"] then [([(5, 1), (7, 1)], "Zen 5"), ([(5, 1), (7, 0)], "Zen 4"), ([(5, 0), (10, 1)], "Granite"),
    ([(5, 0), (10, 0), (6, 1)], "Sapphire"), ([(5, 0), (10, 0), (6, 0), (13, 1)], "Emerald"), ([(5, 0), (10, 0), (6, 0), (13, 0)], "Ice Lake")]
  else if f ∈ ["mulx384", "mulx521"] then [([(9, 1)], "plain"), ([(9, 0)], "Skylake")]
  else if f ∈ ["avx2384", "avx2521"] then [([(9, 1)], "plain"), ([(9, 0), (8, 1)], "Zen 2"), ([(9, 0), (8, 0)], "Zen 3")]
  else [([], "plain")]
/-- The cases for field f that agree with the bits given: without TUNED (16) no routines. -/
def setsOf (f : String) (given : List (ℕ × ℕ) := []) : List Sets :=
  ((([(16, 0)], "plain") :: (tuned f).map fun c => ((16, 1) :: c.1, c.2)).filter fun c => c.1.all fun b => !given.contains (b.1, 1 - b.2)).map fun c =>
    ⟨(given ++ c.1).eraseDups.map fun x => (0, 1, x.2, x.1), -1, .ofNat 64 (set c.2)⟩

/-- For these answers, these values -/
def Tells (P : Program) (l : List (List W × W)) : Prop := Acts P ask fun x y => ∀ c ∈ l, x = c.1 → y.getLast? = some c.2
def telling (l : List (List W × W)) (w : Way) : Bool :=
  l.all fun c => let y := w.fn.eval none' c.1; !(y.zip w.π).all (fun z => (z.1 != 0) == z.2) || (y.drop w.π.length).getLast? == some c.2
theorem tells {P l} (h : Walks P Text.rules [] ask (fans 0 0 (fun _ => true) (telling l))) : Tells P l := acts_ways h fun w k x along c hc e => by
  subst e
  refine beq_iff_eq.1 ((Bool.or_eq_true_iff.1 (List.all_eq_true.1 k c hc)).resolve_left fun n => ?_)
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true] at n
  exact n fun z hz => by have := along z hz; cases t : z.2 <;> simp_all
def answers : List (List W) := [(0x756e6547, 0x906a3, 0xe7, -1), (0x756e6547, 0x806f8, 0xe7, -1), (0x756e6547, 0xc06f2, 0xe7, -1), (0x756e6547, 0xa06d1, 0xe7, -1), (0x68747541, 0xb40f40, 0xe7, -1), (0x68747541, 0xa20f10, 7, 0x219c97a9),
    (0x756e6547, 0x606a6, 0xe7, -1), (0x756e6547, 0x50657, 0xe7, 0xd19f4fbb), (0x68747541, 0x830f10, 7, 0x219c91a9), (0x68747541, 0x800f12, 7, 0x209c01a9), (0x68747541, 0xa10f11, 0xe7, -1)].map fun c : W × W × W × W =>
  [13, c.1, 0, 0, c.2.1, 0, -1, 0, 0, c.2.2.2, -1, 0, c.2.2.1]
def arm : List (List W × W) := [([-1, 0, 0x413fd0c1], 284), ([-1, -1, 0x410fd4f1, 16], 330012), ([-1, -1, 0x410fd4f1, 32], 2332), ([-1, 0, 0x411fd401, 32], 327964), ([-1, -1, 0x410fd8e0, 16], 67868)].map fun c =>
  (c.1 ++ .replicate (13 - c.1.length) 0, c.2)

end NistP.Small.Cpu
