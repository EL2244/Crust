import NistP.Small.Aeneas.Extra.RoomTable
import NistP.Small.Aeneas.Extra.BatchApi
import NistP.Small.Aeneas.Layouts
/-! # table and pick on the room, for all fields -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Layout Seam NistP.SmallBase

namespace Layout
variable {C : Curve} {D : Dump} {X : Format C.p} {f : field.Field}

/-- What the loops give -/
structure Wide (D : Dump) (X : Format C.p) (f : field.Field) : Prop where
  form : shape D.form ∈ forms
  up : Up X
  table : ∀ m (x n : machine.Run) (t : Slice U64) (e : Usize) uv, D.form.entry * (e.val + x.n.val) ≤ t.length → x.at.val + x.n.val ≤ 600 → n.at.val + x.n.val ≤ 600 →
    (∀ i < 2 * x.n.val, X.rep D.form.entryClass (words (wl m.val) (D.form.element (src x n i))) (uv i)) → field.Field.table f m x n t e 0#usize false ⦃ t' => Laid X D.form e uv t.val (2 * x.n.val) t'.val ⦄
  pick : ∀ x n size first m t, Call D x.at.val n.at.val x.n.val size.val first.val → D.form.entry * size.val ≤ t.length → field.Field.pick f m x n t size first ⦃ Goal X D x n size first m t ⦄

theorem sizes {F : Form} (f : shape F ∈ forms) : F.entry = 2 * F.limbs ∧ F.entry ≤ 22 ∧ 600 ≤ room F := by unfold room; by_forms f

theorem Wide.rooms [Routines] {K : Kit C} (w : Wide K.D K.X K.f) : Rooms K where
  table x n first m t l hl _ hx hn ht r := by
    obtain ⟨e, -, -⟩ := sizes w.form
    rw [← hl] at hx hn ht
    refine spec_mono (w.table m x n t first (fun i => if i % 2 = 0 then (l.getD (i / 2) 0).1 else (l.getD (i / 2) 0).2) ht hx hn fun i hi => ?_) fun t' h => ⟨h.1, fun j hj => ?_, ?_⟩
    · have := r (i / 2) (by omega)
      rw [src, List.getD_eq_getElem _ _ (show i / 2 < l.length by omega)]
      split; exacts [this.1, this.2]
    · have a := h.2.1 (2 * j) (by omega)
      have b := h.2.1 (2 * j + 1) (by omega)
      simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ two_pos, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega, one_ne_zero, if_false, List.getD_eq_getElem _ _ hj] at a b
      simp only [Roomed, List.range'_eq_map_range, words_g]
      exact ⟨by convert a using 4; rw [e]; ring, by convert b using 4; rw [e]; ring⟩
    · refine List.ext_getElem? fun q => ?_
      simp only [List.getElem?_take]
      split
      · exact h.2.2 q fun _ _ _ _ => by beta_reduce; omega
      · rfl
  pick x n size m t l hs hl _ few apart hn ht r := by
    obtain ⟨e, -, rm⟩ := sizes w.form
    have lm : (wl m.val).length = 7704 := by simp [wl]
    refine spec_mono (w.pick x n size 0#usize m t ⟨w.form, apart, by omega, by simp; omega, by rcases hs with h | h; exacts [⟨0, by decide, h⟩, ⟨6, by decide, h⟩]⟩ ht) fun m' ⟨a, b⟩ => ?_
    have mem {q : ℕ × ℕ} : q ∈ Seam.written [x.at.val, n.at.val, x.n.val, size.val, (0#usize).val] ↔ q.1 < x.n.val ∧ q.2 < 2 := by
      simp only [Seam.written, List.mem_flatMap, List.mem_range, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨by rintro ⟨j, hj, rfl | rfl⟩ <;> simp [hj], fun ⟨a, b⟩ => ⟨q.1, a, by obtain ⟨_, k⟩ := q; interval_cases k <;> simp⟩⟩
    have same (c) (hc : c < 7704) (o : ∀ j < x.n.val, ∀ k < K.D.form.limbs, c ≠ cell K.D.form (x.at.val + j) k ∧ c ≠ cell K.D.form (n.at.val + j) k) : m'.val[c]? = m.val[c]? := by
      have := b c hc fun ⟨j, h⟩ hq z => by
        obtain ⟨hj, hh⟩ := mem.1 hq
        obtain ⟨k, hk, z⟩ := List.mem_map.1 z
        have := o j hj k (List.mem_range.1 hk)
        simp only at hh
        interval_cases h; exacts [this.1 z.symm, this.2 z.symm]
      rw [List.getD_append _ _ _ _ (by rw [lm]; exact hc)] at this
      have l1 : c < m'.val.length := by simpa using hc
      have l2 : c < m.val.length := by simpa using hc
      rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2]
      exact congrArg some (U64.bv_eq_imp_eq _ _ ((g_get l1).symm.trans (this.trans (g_get l2))))
    refine ⟨fun j hj => ?_, fun c hc => same c (by omega) fun j hj k hk => ?_, fun u hu o c hc => ?_⟩
    · intro d hd
      have dg : digit (wl m.val ++ wl t.val) j % 2 ^ 15 = d := by
        have lt : 250 + j / 4 < m.val.length := by simp; omega
        rw [digit, List.getD_append _ _ _ _ (by rw [lm, digitsAt]; omega), Nat.mod_mod_of_dvd _ (by decide), show (wl m.val).getD (digitsAt + j / 4) 0 = _ from g_get lt]
        simp only [d, getElem!_pos m.val (250 + j / 4) lt]; rfl
      have at' (a L) : words (wl m.val ++ wl t.val) (List.range' (memoryWords + a) L) = words (wl t.val) (List.range' a L) := by
        simp only [words, List.range'_eq_map_range, List.map_map]
        exact List.map_congr_left fun r _ => by
          simp only [Function.comp]; rw [List.getD_append_right _ _ _ _ (by rw [lm]; unfold memoryWords; omega), lm, show memoryWords + a + r - 7704 = a + r by unfold memoryWords; omega]
      have a0 := a (j, 0) (mem.2 ⟨hj, two_pos⟩)
      have a1 := a (j, 1) (mem.2 ⟨hj, one_lt_two⟩)
      simp only [List.getD_cons_succ, List.getD_cons_zero, show (0#usize).val = 0 from rfl, Nat.zero_add, Nat.add_assoc memoryWords, at', Nat.zero_mul, Nat.add_zero, Nat.one_mul, zero_ne_one, false_and, if_false, true_and] at a0 a1
      generalize digit _ j = d' at dg a0 a1
      have i : d' / 2 % size.val = d / 2 ∧ d' % 2 = d % 2 := by rcases hs with h | h <;> rw [h] at hd ⊢ <;> omega
      rw [i.1] at a0 a1
      rw [i.2] at a1
      obtain ⟨r0, r1⟩ := r (d / 2) (hl ▸ hd)
      have u := a0 _ r0
      have v := a1 _ r1
      simp only [Ops.entry, List.getD_eq_getElem _ _ (hl ▸ hd : d / 2 < l.length)]
      split <;> rename_i s
      · rw [if_pos s] at v; exact ⟨u, by simpa [Ops.neg, ops, ringOps] using v⟩
      · rw [if_neg s] at v; exact ⟨u, v⟩
    · exact ⟨by have := (cell_in w.form (e := x.at.val + j) (by omega) hk).1; omega, by have := (cell_in w.form (e := n.at.val + j) (by omega) hk).1; omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      have hi := List.mem_range.1 hi
      exact same _ (cell_in w.form (by omega) hi).2 fun j hj k hk =>
        ⟨fun z => by have := (cell_inj w.form (by omega) (by omega) hi hk z).1; omega, fun z => by have := (cell_inj w.form (by omega) (by omega) hi hk z).1; omega⟩

theorem shaped {a b c d e} (hf : shape D.form = (a, b, c, d, e)) : D.form.limbs = a ∧ D.form.step = b ∧ D.form.unit = c ∧ D.form.entry = d := ⟨congrArg (·.1) hf, congrArg (·.2.1) hf, congrArg (·.2.2.1) hf, congrArg (·.2.2.2.1) hf⟩

theorem wide_words {E L} (inst : words.Entry E L) (k : L.val = 6 ∨ L.val = 9) (tb : field.Field.table f = words.table inst) (pk : field.Field.pick f = words.pick inst) (hf : shape D.form = (L.val, 1, L.val, 2 * L.val, 4))
    (canon : ∀ a u, X.rep D.form.entryClass (wl a.val) u → inst.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄) (up : Up X) (neg : Negates X inst.negate) : Wide D X f :=
  ⟨by rw [hf]; rcases k with k | k <;> rw [k] <;> decide, up, fun _ _ _ _ _ _ l a b r => tb ▸ words_rows l a b r inst k (shaped hf) canon,
    fun _ _ _ _ _ _ c l => pk ▸ words_pick c l up inst (shaped hf).1.symm (shaped hf).2.2.1 (shaped hf).2.1 neg⟩

theorem wide_neon {E L} (inst : words.Entry E L) (k : L.val = 6 ∨ L.val = 8 ∨ L.val = 9) (tb : field.Field.table f = neon.table L) (pk : field.Field.pick f = words.pick inst) (hf : shape D.form = (L.val, 1, L.val, 2 * L.val, 8))
    (down : ∀ l v, X.rep D.form.entryClass l v → X.rep 0 l v) (up : Up X) (neg : Negates X inst.negate) : Wide D X f :=
  ⟨by rw [hf]; rcases k with k | k | k <;> rw [k] <;> decide, up, fun _ _ _ _ _ _ l a b r => tb ▸ spec_mono (neon_rows l a b L k (shaped hf)) fun _ h => h.laid down r,
    fun _ _ _ _ _ _ c l => pk ▸ words_pick c l up inst (shaped hf).1.symm (shaped hf).2.2.1 (shaped hf).2.1 neg⟩

theorem nought {L b e k} (hf : shape D.form = (L, 600, b, e, k)) : D.form.entryClass = 0 := if_neg fun q => absurd ((show D.form.step = 600 from congrArg (·.2.1) hf).symm.trans q.1) (by decide)

theorem wide_ifma (L : Usize) (k : L.val = 8 ∨ L.val = 11) (bias : Slice U64) (tb : ∀ m x n t e z s, field.Field.table f m x n t e z s = ifma.table L m x n t e s)
    (pk : ∀ m x n t z d, field.Field.pick f m x n t z d = ifma.pick_loop0 L { start := 0#usize, «end» := x.n } m x.at n t z d bias) (hf : shape D.form = (L.val, 600, 1, 2 * L.val, 8))
    (hb : bias.length = L.val) (small : ∀ w ∈ bias.val, w.val < 2 ^ 63) (up : Up X) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (List.zipWith (· - ·) (wl bias.val) l) (-v)) : Wide D X f :=
  let ⟨a1, a2, a3, _⟩ := shaped hf
  ⟨by rw [hf]; rcases k with k | k <;> rw [k] <;> decide, up, fun _ _ _ _ _ _ l a b r => tb .. ▸ spec_mono (ifma_rows l a b L k (shaped hf)) fun _ h => h.laid (fun _ _ => id) (nought hf ▸ r),
    fun _ _ _ _ _ _ c l => pk .. ▸ ifma_loop c l up L bias a1.symm ⟨by omega, a3, a2⟩ hb small neg⟩

theorem wide_avx2 (L : Usize) (k : L.val = 8 ∨ L.val = 9) (tb : ∀ m x n t e z s, field.Field.table f m x n t e z s = avx2.table L m x n t e s) (pk : field.Field.pick f = avx2.pick L)
    (hf : shape D.form = (L.val, 600, 1, 2 * L.val, 4)) (up : Up X) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (l.map Avx2.negated) (-v)) : Wide D X f :=
  let ⟨a1, a2, a3, _⟩ := shaped hf
  ⟨by rw [hf]; rcases k with k | k <;> rw [k] <;> decide, up, fun _ _ _ _ _ _ l a b r => tb .. ▸ spec_mono (avx2_rows l a b L k (shaped hf)) fun _ h => h.laid (fun _ _ => id) (nought hf ▸ r),
    fun _ _ _ _ _ _ c l => pk ▸ avx2_pick c l up L a1.symm ⟨by omega, a3, a2⟩ neg⟩
end Layout

macro "dispatch " o:ident : tactic => `(tactic| (intros; first | funext | skip) <;> simp only [kit384, kit521, field.Field.table, field.Field.pick, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, show _ = true from $o, if_true])

theorem wide384 (cpu k) (o : Offers k) : let K := kit384 cpu k; Wide K.D K.X K.f := by
  have ifma {D f} (o : Has system.Cpu.IFMA) (k : f.kind = .Ifma384 ∨ f.kind = .Narrow384) (hf : shape D.form = (8, 600, 1, 16, 8)) : Wide (C := P384) D X86.formatIfma384 f :=
    wide_ifma 8#usize (.inl rfl) _ (by rcases k with k | k <;> simp only [field.Field.table, k, implies_true, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (fun _ _ _ _ _ _ => by rcases k with k | k <;> simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true] <;> simp only [ifma.pick] <;> exact bind_tc_ok ..) hf (by simp)
      (by simp [ifma.pick.M]) (fun _ _ => (limbFormat P384.p X86.classIfma384 (X86.inEights 8)).rep_mono (c := 0) (c' := 1) (by decide +kernel)) (fun _ _ => Bias.negates (cls := X86.classIfma384) (place := X86.inEights 8) (by simp only [Array.val_to_slice, Array.make_val, ifma.pick.M]; decide +kernel))
  have singles {D f} (k : f.kind = .Sve384 ∧ Has system.Cpu.SVE2 ∨ f.kind = .Neon384 ∧ Has system.Cpu.A64) (hf : shape D.form = (8, 1, 8, 16, 8)) (z : D.form.entryClass = 0) : Wide (C := P384) D sve384 f :=
    wide_neon (neon.Singles.Insts.FastpWordsEntry 8#usize) (.inr (.inl rfl)) (by rcases k with ⟨k, o⟩ | ⟨k, o⟩ <;> funext <;> simp only [field.Field.table, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true])
      (by rcases k with ⟨k, o⟩ | ⟨k, o⟩ <;> funext <;> simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) hf (z ▸ fun _ _ r => r) (fun _ _ => sve384.rep_mono (by decide)) (singles_negates _ (fun _ _ => sve384.rep_mono (by decide)) fun _ _ r => signed_negated r (by decide))
  cases k
  case Ifma384 => exact ifma o (.inl rfl) sane_ifma384.2
  case Narrow384 => exact ifma o (.inr rfl) sane_ifma128384.2
  case Avx2384 => exact wide_avx2 8#usize (.inl rfl) (by dispatch o) (by dispatch o) sane_avx2384.2 (fun _ _ => Avx2.format384.rep_mono rfl) fun _ _ => Avx2.plain_negated
  case Sve384 => exact singles (.inl ⟨rfl, o⟩) sane_sve384.2 (show Lit.sve384.form.entryClass = 0 by decide +kernel)
  case Neon384 => exact singles (.inr ⟨rfl, o⟩) sane_neon384.2 (show Lit.neon384.form.entryClass = 0 by decide +kernel)
  case Mulx384 =>
    have hf := shaped sane_mulx384.2
    exact ⟨sane_mulx384.1.1, fun _ _ r => r, fun _ _ _ _ _ _ l a b r => by
        simp only [kit384, field.Field.table, arch.assembly.ASSEMBLY, lift, bind_tc_ok, show _ = true from o, if_true]
        exact spec_mono (mulx_rows384 l a b hf) fun _ h => h.laid (c := 7) (fun _ _ r => r) r,
      fun _ _ _ _ _ _ q l => Layout.words_pick q l (fun _ _ r => r) p384.P384.Insts.FastpWordsEntry6 hf.1.symm hf.2.2.1 hf.2.1 (Arith.negates arith384 total384)⟩
  case Words384 => exact wide_neon p384.P384.Insts.FastpWordsEntry6 (.inl rfl) (by dispatch o) rfl sane_words384.2 (fun l v => classes (Q := fun k => Format.rep _ k l v → Format.rep _ 0 l v) id id) (fun _ _ r => r) (Arith.negates arith384 total384)
  all_goals exact wide_words p384.P384.Insts.FastpWordsEntry6 (.inl rfl) rfl rfl sane_portable384.2 (fun a u r => arith384.canonical a u (arith384.rises _ _ _ _ (classes (Q := (· ≤ 7)) le_rfl (Nat.zero_le 7)) r)) (fun _ _ r => r) (Arith.negates arith384 total384)

theorem wide521 (cpu k) (o : Offers k) : let K := kit521 cpu k; Wide K.D K.X K.f := by
  have ifma {D f} (o : Has system.Cpu.IFMA) (k : f.kind = .Ifma521 ∨ f.kind = .Narrow521) (hf : shape D.form = (11, 600, 1, 22, 8)) : Wide (C := P521) D X86.formatIfma521 f :=
    wide_ifma 11#usize (.inr rfl) _ (by rcases k with k | k <;> simp only [field.Field.table, k, implies_true, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]) (fun _ _ _ _ _ _ => by rcases k with k | k <;> simp only [field.Field.pick, k, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true] <;> simp only [ifma.pick] <;> exact bind_tc_ok ..) hf (by simp)
      (by simp [ifma.pick.M47, ifma.pick.M48]) (fun _ _ => (limbFormat P521.p X86.classIfma521 (X86.inEights 11)).rep_mono (c := 0) (c' := 1) (by decide +kernel))
      (fun _ _ => Bias.negates (cls := X86.classIfma521) (place := X86.inEights 11) (by simp only [Array.val_to_slice, Array.make_val, ifma.pick.M47, ifma.pick.M48]; decide +kernel))
  cases k
  case Ifma521 => simp only [kit521]; exact ifma o (.inl rfl) sane_ifma521.2
  case Narrow521 => exact ifma o (.inr rfl) sane_ifma128521.2
  case Avx2521 => exact wide_avx2 9#usize (.inr rfl) (by dispatch o) (by dispatch o) sane_avx2521.2 (fun _ _ => (Avx2.format521 id).rep_mono rfl) fun _ _ => Avx2.plain_negated
  case Sve521 => exact wide_neon (neon.Singles.Insts.FastpWordsEntry 9#usize) (.inr (.inr rfl)) (by dispatch o) (by dispatch o) sane_sve521.2 (fun l v => classes (Q := fun k => Format.rep _ k l v → Format.rep _ 0 l v) id id) (fun _ _ r => r) (singles_negates _ (fun _ _ r => r) fun _ _ r => signed_negated r (by decide))
  case Neon521 => exact wide_neon (neon.Pairs.Insts.FastpWordsEntry 9#usize) (.inr (.inr rfl)) (by dispatch o) (by dispatch o) sane_neon521.2 (fun l v => classes (Q := fun k => Format.rep _ k l v → Format.rep _ 0 l v) id id) (fun _ _ r => r) (pairs_negates _ (fun _ _ r => r) fun _ _ => neon_negated)
  case Mulx521 =>
    have hf := shaped sane_mulx521.2
    have up : Up X86.formatMulx521 := fun _ _ => X86.formatMulx521.rep_mono (by decide)
    refine ⟨sane_mulx521.1.1, up, fun _ _ _ _ _ _ l a b r => ?_, fun _ _ _ _ _ _ q l => ?_⟩ <;> simp only [kit521, field.Field.table, field.Field.pick, arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, show _ = true from o, if_true]
    · exact mulx_rows (cin := 7) l a b r hf fun a u r => arith521.canonical a u ⟨r.1.mono (by decide +kernel), r.2⟩
    refine mulx_pick q l up ⟨hf.1, hf.2.2.1, hf.2.1⟩ fun a s odd _ h => ?_
    refine spec_mono (spec_imp (h := ∃ v, format521.rep 0 (wl a.val) v) (P := fun z : Nine => ∀ v, format521.rep 0 (wl a.val) v → format521.rep 0 (wl z.val) (if odd then -v else v)) (total521 a s) ?_)
      fun z h v r => up _ _ (h ⟨v, r⟩ v r)
    rintro ⟨v, r⟩
    exact spec_mono (arith521.negate a s v (mask_val h).1 r) fun z q w r' => by simpa [(mask_val h).2, ← r'.2.symm.trans r.2] using q
  all_goals exact wide_words p521.P521.Insts.FastpWordsEntry9 (.inr rfl) rfl rfl sane_portable521.2 (fun a u r => arith521.canonical a u (arith521.rises _ _ _ _ (classes (Q := (· ≤ 7)) le_rfl (Nat.zero_le 7)) r)) (fun _ _ => arith521.rises _ _ _ _ (Nat.zero_le 1)) (Arith.negates arith521 total521)

/-- What Kitted asks of the layout -/
structure Roomy [Routines] {C : Curve} (K : Kit C) : Prop where
  rooms : Rooms K
  entry : K.D.form.entry ≤ 22
  twice : K.D.form.entry = 2 * K.D.form.limbs
  apart : ∀ a < 600, ∀ c ∈ K.D.form.element a, 504 ≤ c ∧ c < 7704

theorem Layout.Wide.roomy [Routines] {C : Curve} {K : Kit C} (w : Wide K.D K.X K.f) : Roomy K :=
  let ⟨a, b, c⟩ := sizes w.form
  ⟨w.rooms, b, a, fun _ h _ m => let ⟨_, j, e⟩ := List.mem_map.1 m; e ▸ cell_in w.form (h.trans_le c) (List.mem_range.1 j)⟩

set_option linter.unusedTactic false in
theorem le384 (cpu k) : let K := kit384 cpu k; Rising K := by
  cases k <;> (unfold Rising tight; dsimp only; generalize e : (kit384 cpu _).D.form = F; simp only [kit384, forCpu, Dump.chosen] at e ⊢; subst e; decide +kernel)
theorem le521 (cpu k) : let K := kit521 cpu k; Rising K := by
  cases k <;> (unfold Rising tight; dsimp only; generalize e : (kit521 cpu _).D.form = F; simp only [kit521, forCpu, Dump.chosen] at e ⊢; subst e; decide +kernel)

theorem roomy384 [Routines] (cpu k) (o : Offers k) : Roomy (kit384 cpu k) := (wide384 cpu k o).roomy
theorem roomy521 [Routines] (cpu k) (o : Offers k) : Roomy (kit521 cpu k) := (wide521 cpu k o).roomy

end NistP.Small.Aeneas
