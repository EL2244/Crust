import NistP.Small.Aeneas.Fields
import NistP.Small.Aeneas.P384
import NistP.Small.Aeneas.P521
import NistP.Small.Aeneas.Layout.Join
/-! # table and pick of all fields -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Layout Seam

namespace Layout
theorem of_lit {D : Dump} {s} (h : Sane D ∧ shape D.form = s) (w cpu) : Sane (forCpu (D.chosen w) cpu) ∧ shape (forCpu (D.chosen w) cpu).form = s := h
theorem sane_portable384 : Sane Lit.portable384 ∧ shape Lit.portable384.form = (6, 1, 6, 12, 4) := by decide +kernel
theorem sane_mulx384 : Sane Lit.mulx384 ∧ shape Lit.mulx384.form = (6, 1, 6, 12, 4) := by decide +kernel
theorem sane_words384 : Sane Lit.words384 ∧ shape Lit.words384.form = (6, 1, 6, 12, 8) := by decide +kernel
theorem sane_neon384 : Sane Lit.neon384 ∧ shape Lit.neon384.form = (8, 1, 8, 16, 8) := by decide +kernel
theorem sane_sve384 : Sane Lit.sve384 ∧ shape Lit.sve384.form = (8, 1, 8, 16, 8) := by decide +kernel
theorem sane_ifma384 : Sane Lit.ifma384 ∧ shape Lit.ifma384.form = (8, 600, 1, 16, 8) := by decide +kernel
theorem sane_ifma128384 : Sane Lit.ifma128384 ∧ shape Lit.ifma128384.form = (8, 600, 1, 16, 8) := by decide +kernel
theorem sane_avx2384 : Sane Lit.avx2384 ∧ shape Lit.avx2384.form = (8, 600, 1, 16, 4) := by decide +kernel
theorem sane_portable521 : Sane Lit.portable521 ∧ shape Lit.portable521.form = (9, 1, 9, 18, 4) := by decide +kernel
theorem sane_mulx521 : Sane Lit.mulx521 ∧ shape Lit.mulx521.form = (9, 1, 12, 18, 4) := by decide +kernel
theorem sane_neon521 : Sane Lit.neon521 ∧ shape Lit.neon521.form = (9, 1, 9, 18, 8) := by decide +kernel
theorem sane_sve521 : Sane Lit.sve521 ∧ shape Lit.sve521.form = (9, 1, 9, 18, 8) := by decide +kernel
theorem sane_ifma521 : Sane Lit.ifma521 ∧ shape Lit.ifma521.form = (11, 600, 1, 22, 8) := by decide +kernel
theorem sane_ifma128521 : Sane Lit.ifma128521 ∧ shape Lit.ifma128521.form = (11, 600, 1, 22, 8) := by decide +kernel
theorem sane_avx2521 : Sane Lit.avx2521 ∧ shape Lit.avx2521.form = (9, 600, 1, 18, 4) := by decide +kernel

variable {D : Dump} (c : Sane D)
include c

theorem halves' {p cls place L a b e k} (hf : shape D.form = (L, a, b, e, k)) (l : (cls 0).most.length = L) (pl : ∀ z e j, place z e j = (e / k * L + j) * k + e % k) :
    Seam.Halves (limbFormat p cls place) D false := by
  simp only [shape, Prod.mk.injEq] at hf
  exact halves_limbs (inside_of c) (l.trans hf.1.symm) (by rw [hf.1, hf.2.2.2.2]; exact pl)

theorem split {p L a b e g} {X : Format p} (hf : shape D.form = (L, a, b, e, g))
    (is : ∀ k w (t : List ℕ), t.length ≤ k → (∀ e < t.length, X.rep 0 (splitEntry g L w e) (t.getD e 0 : ℕ)) → X.is k w t) : Seam.Halves X D true :=
  halves_split (inside_of c) (congrArg (·.1) hf) (congrArg (·.2.2.2.2) hf) is

omit c in
theorem classes {Q : ℕ → Prop} (a : Q 7) (b : Q 0) : Q D.form.entryClass := by unfold Form.entryClass; split <;> assumption

theorem words384 {f} (k : f.kind = .P384) (hf : shape D.form = (6, 1, 6, 12, 4)) : Lays P384 D format384 f false :=
  lays_words c p384.P384.Insts.FastpWordsEntry6 (by funext; simp only [field.Field.table, k]) (by funext; simp only [field.Field.pick, k]) hf
    (fun a u r => arith384.canonical a u (arith384.rises _ _ _ _ (classes (Q := (· ≤ 7)) le_rfl (Nat.zero_le 7)) r)) (fun _ _ r => r) (Arith.negates arith384 total384) (halves' c hf rfl fun _ _ _ => rfl)

theorem mulx384' {f} (o : Has system.Cpu.MULX) (k : f.kind = .Mulx384) (hf : shape D.form = (6, 1, 6, 12, 4)) : Lays P384 D formatMulx384 f true :=
  lays_split c (fun e size s m x n t a b d l x1 hx hn => by simp only [field.Field.table, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]; exact mulx_table384 c.1 a b d l x1 hx hn hf)
    (fun x n size first m t q l => by
      simp only [field.Field.pick, k]
      exact words_pick q l (fun _ _ r => r) _ (congrArg (·.1) hf).symm (congrArg (·.2.2.1) hf) (congrArg (·.2.1) hf) (Arith.negates arith384 total384))
    (fun _ _ r => r) (split c hf fun _ _ _ a b => ⟨a, b⟩)

theorem eights384 {f} (o : Has system.Cpu.A64) (k : f.kind = .Words384) (hf : shape D.form = (6, 1, 6, 12, 8)) : Lays P384 D Small.words384 f true :=
  lays_neon c p384.P384.Insts.FastpWordsEntry6 (.inl rfl) (by funext; simp only [field.Field.table, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (by funext; simp only [field.Field.pick, k]) hf
    (fun l v => classes (Q := fun k => Format.rep _ k l v → Format.rep _ 0 l v) id id) (fun _ _ r => r) (Arith.negates arith384 total384) (split c hf fun _ _ _ a b => ⟨a, b⟩)

theorem words521 {f} (k : f.kind = .P521) (hf : shape D.form = (9, 1, 9, 18, 4)) : Lays P521 D format521 f false :=
  lays_words c p521.P521.Insts.FastpWordsEntry9 (by funext; simp only [field.Field.table, k]) (by funext; simp only [field.Field.pick, k]) hf
    (fun a u r => arith521.canonical a u (arith521.rises _ _ _ _ (classes (Q := (· ≤ 7)) le_rfl (Nat.zero_le 7)) r)) (fun _ _ => arith521.rises _ _ _ _ (Nat.zero_le 1)) (Arith.negates arith521 total521) (halves' c hf rfl fun _ _ _ => rfl)

theorem pairs521 {f} (o : Has system.Cpu.A64) (k : f.kind = .Neon521) (hf : shape D.form = (9, 1, 9, 18, 8)) : Lays P521 D neon521 f true :=
  lays_neon c (neon.Pairs.Insts.FastpWordsEntry 9#usize) (.inr (.inr rfl)) (by funext; simp only [field.Field.table, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (by funext; simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) hf
    (fun l v => classes (Q := fun k => Format.rep _ k l v → Format.rep _ 0 l v) id id) (fun _ _ r => r) (pairs_negates _ (fun _ _ r => r) fun _ _ => neon_negated) (split c hf fun _ _ _ a b => ⟨a, b⟩)

theorem mulx {f} (o : Has system.Cpu.MULX) (k : f.kind = .Mulx521) (hf : shape D.form = (9, 1, 12, 18, 4)) : Lays P521 D X86.formatMulx521 f false := by
  have up : Up X86.formatMulx521 := fun _ _ => X86.formatMulx521.rep_mono (by decide)
  refine lays_mulx c o k hf (fun a u r => arith521.canonical a u (classes (Q := fun k => X86.formatMulx521.rep k (wl a.val) u → format521.rep 7 (wl a.val) u) (fun r => ⟨r.1.mono (by decide +kernel), r.2⟩) (fun r => ⟨r.1.mono (by decide +kernel), r.2⟩) r)) up (fun a s odd _ h => ?_)
    (halves' (cls := X86.classMulx521) (place := inFours 9) c hf rfl fun _ _ _ => rfl)
  refine spec_mono (spec_imp (h := ∃ v, format521.rep 0 (wl a.val) v) (P := fun z : Nine => ∀ v, format521.rep 0 (wl a.val) v → format521.rep 0 (wl z.val) (if odd then -v else v)) (total521 a s) ?_)
    fun z h v r => up _ _ (h ⟨v, r⟩ v r)
  rintro ⟨v, r⟩
  exact spec_mono (arith521.negate a s v (mask_val h).1 r) fun z q w r' => by simpa [(mask_val h).2, ← r'.2.symm.trans r.2] using q

theorem ifma384' {f} (o : Has system.Cpu.IFMA) (k : f.kind = .Ifma384 ∨ f.kind = .Narrow384) (hf : shape D.form = (8, 600, 1, 16, 8)) : Lays P384 D X86.formatIfma384 f false :=
  lays_ifma c 8#usize _ (by rcases k with k | k <;> simp only [field.Field.table, k, implies_true, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (fun _ _ _ _ _ _ => by rcases k with k | k <;> simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true] <;> simp only [ifma.pick] <;> exact bind_tc_ok ..) hf (by decide) (by simp)
    (by simp [ifma.pick.M]) (fun _ _ => (limbFormat P384.p X86.classIfma384 (X86.inEights 8)).rep_mono (c := 0) (c' := 1) (by decide +kernel)) (fun _ _ => Bias.negates (cls := X86.classIfma384) (place := X86.inEights 8) (by simp only [Array.val_to_slice, Array.make_val, ifma.pick.M]; decide +kernel))
    (halves' (cls := X86.classIfma384) (place := X86.inEights 8) c hf rfl fun _ _ _ => rfl)

theorem ifma521' {f} (o : Has system.Cpu.IFMA) (k : f.kind = .Ifma521 ∨ f.kind = .Narrow521) (hf : shape D.form = (11, 600, 1, 22, 8)) : Lays P521 D X86.formatIfma521 f false :=
  lays_ifma c 11#usize _ (by rcases k with k | k <;> simp only [field.Field.table, k, implies_true, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (fun _ _ _ _ _ _ => by rcases k with k | k <;> simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true] <;> simp only [ifma.pick] <;> exact bind_tc_ok ..) hf (by decide) (by simp)
    (by simp [ifma.pick.M47, ifma.pick.M48]) (fun _ _ => (limbFormat P521.p X86.classIfma521 (X86.inEights 11)).rep_mono (c := 0) (c' := 1) (by decide +kernel))
    (fun _ _ => Bias.negates (cls := X86.classIfma521) (place := X86.inEights 11) (by simp only [Array.val_to_slice, Array.make_val, ifma.pick.M47, ifma.pick.M48]; decide +kernel)) (halves' (cls := X86.classIfma521) (place := X86.inEights 11) c hf rfl fun _ _ _ => rfl)

theorem avx2521' {f dg} (o : Has system.Cpu.AVX2) (k : f.kind = .Avx2521) (hf : shape D.form = (9, 600, 1, 18, 4)) : Lays P521 D (Avx2.format521 dg) f true :=
  lays_avx2 c 9#usize (.inr rfl) (by simp only [field.Field.table, k, implies_true, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (by funext; simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) hf
    (fun _ _ => (Avx2.format521 dg).rep_mono rfl) (fun _ _ => Avx2.plain_negated) (split c hf fun _ _ _ a b => ⟨a, b⟩)

theorem avx2384' {f} (o : Has system.Cpu.AVX2) (k : f.kind = .Avx2384) (hf : shape D.form = (8, 600, 1, 16, 4)) : Lays P384 D Avx2.format384 f true :=
  lays_avx2 c 8#usize (.inl rfl) (by simp only [field.Field.table, k, implies_true, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (by funext; simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) hf
    (fun _ _ => Avx2.format384.rep_mono rfl) (fun _ _ => Avx2.plain_negated) (split c hf fun _ _ _ a b => ⟨a, b⟩)

theorem singles384 {f} (k : f.kind = .Sve384 ∧ Has system.Cpu.SVE2 ∨ f.kind = .Neon384 ∧ Has system.Cpu.A64) (hf : shape D.form = (8, 1, 8, 16, 8)) (z : D.form.entryClass = 0) : Lays P384 D sve384 f true :=
  lays_neon c (neon.Singles.Insts.FastpWordsEntry 8#usize) (.inr (.inl rfl)) (by rcases k with ⟨k, o⟩ | ⟨k, o⟩ <;> funext <;> simp only [field.Field.table, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true])
    (by rcases k with ⟨k, o⟩ | ⟨k, o⟩ <;> funext <;> simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) hf
    (z ▸ fun _ _ r => r) (fun _ _ => sve384.rep_mono (by decide)) (singles_negates _ (fun _ _ => sve384.rep_mono (by decide)) fun _ _ r => signed_negated r (by decide)) (split c hf fun _ _ _ a b => ⟨a, b⟩)

theorem singles521 {f} (o : Has system.Cpu.SVE2) (k : f.kind = .Sve521) (hf : shape D.form = (9, 1, 9, 18, 8)) : Lays P521 D sve521 f true :=
  lays_neon c (neon.Singles.Insts.FastpWordsEntry 9#usize) (.inr (.inr rfl)) (by funext; simp only [field.Field.table, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (by funext; simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) hf
    (fun l v => classes (Q := fun k => Format.rep _ k l v → Format.rep _ 0 l v) id id) (fun _ _ r => r) (singles_negates _ (fun _ _ r => r) fun _ _ r => signed_negated r (by decide)) (split c hf fun _ _ _ a b => ⟨a, b⟩)

end Layout

def Offers : field.Kind → Prop
  | .Ifma384 | .Ifma521 | .Narrow384 | .Narrow521 => Has system.Cpu.IFMA
  | .Mulx384 | .Mulx521 => Has system.Cpu.MULX
  | .Avx2384 | .Avx2521 => Has system.Cpu.AVX2
  | .Neon384 | .Neon521 | .Words384 => Has system.Cpu.A64
  | .Sve384 | .Sve521 => Has system.Cpu.SVE2
  | _ => True

theorem offers (wide cpu prefers) : Offers (chosen wide (cpu &&& arch.offered.val) prefers) := by
  have has (b : U32) (i) (e : b.val = 2 ^ i) (h : (cpu &&& arch.offered.val).testBit i) : Has b := by
    refine bne_iff_ne.2 fun z => ?_
    have : (arch.offered.val &&& b.val).testBit i = (0 : ℕ).testBit i := congrArg (·.val.testBit i) z
    simp [Nat.testBit_and, e, (by simpa [Nat.testBit_and] using h : _ ∧ _).2] at this
  have := has system.Cpu.IFMA 0 (by unfold system.Cpu.IFMA; rfl); have := has system.Cpu.MULX 1 (by unfold system.Cpu.MULX; rfl); have := has system.Cpu.A64 2 (by unfold system.Cpu.A64; rfl)
  have := has system.Cpu.AVX2 5 (by unfold system.Cpu.AVX2; rfl); have := has system.Cpu.SVE2 11 (by unfold system.Cpu.SVE2; rfl)
  unfold chosen; repeat' split
  all_goals first | trivial | solve_by_elim

theorem lays384 (cpu k) (o : Offers k) : let K := kit384 cpu k; Lays P384 K.D K.X K.f K.split := by
  cases k
  case Ifma384 => exact ifma384' (of_lit sane_ifma384 ..).1 o (.inl rfl) sane_ifma384.2
  case Narrow384 => exact ifma384' (of_lit sane_ifma128384 ..).1 o (.inr rfl) sane_ifma128384.2
  case Avx2384 => exact avx2384' (of_lit sane_avx2384 ..).1 o rfl sane_avx2384.2
  case Sve384 => exact singles384 (of_lit sane_sve384 ..).1 (.inl ⟨rfl, o⟩) sane_sve384.2 (show Lit.sve384.form.entryClass = 0 by decide +kernel)
  case Neon384 => exact singles384 (of_lit sane_neon384 ..).1 (.inr ⟨rfl, o⟩) sane_neon384.2 (show Lit.neon384.form.entryClass = 0 by decide +kernel)
  case Mulx384 => exact mulx384' (of_lit sane_mulx384 ..).1 o rfl sane_mulx384.2
  case Words384 => exact eights384 (of_lit sane_words384 ..).1 o rfl sane_words384.2
  all_goals exact Layout.words384 (of_lit sane_portable384 ..).1 rfl sane_portable384.2

theorem lays521 (cpu k) (o : Offers k) : let K := kit521 cpu k; Lays P521 K.D K.X K.f K.split := by
  cases k
  case Ifma521 => exact ifma521' (of_lit sane_ifma521 ..).1 o (.inl rfl) sane_ifma521.2
  case Narrow521 => exact ifma521' (of_lit sane_ifma128521 ..).1 o (.inr rfl) sane_ifma128521.2
  case Avx2521 => exact avx2521' (of_lit sane_avx2521 ..).1 o rfl sane_avx2521.2
  case Sve521 => exact singles521 (of_lit sane_sve521 ..).1 o rfl sane_sve521.2
  case Mulx521 => exact Layout.mulx (of_lit sane_mulx521 ..).1 o rfl sane_mulx521.2
  case Neon521 => exact pairs521 (of_lit sane_neon521 ..).1 o rfl sane_neon521.2
  all_goals exact words521 (of_lit sane_portable521 ..).1 rfl sane_portable521.2

end NistP.Small.Aeneas
