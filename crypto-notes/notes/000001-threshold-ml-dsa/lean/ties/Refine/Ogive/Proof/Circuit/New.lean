import Refine.Ogive.Proof.Circuit.Verdicts
import Refine.Ogive.Proof.Sets.Params
/-! # The whole program -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program
variable {x : circuit.Program} {c : Program}

section
attribute [local irreducible] Make.wire Make.number Make.masked Make.add Make.mono Make.tables Make.each
theorem kit_eq {g nb a h w wr : ℕ} {c c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c' : Program}
    {e f d fh fl th tl fb tb fe te fw tw : List ℕ} {t} (ec : h = nb - nb / 2) (e0 : Make.wire .one 0 c = (w, c0))
    (e1 : Make.number g nb a c0 = (e, c1)) (e2 : Make.masked nb c1 = (f, c2)) (e3 : Make.add f e true c2 = ((d, wr), c3))
    (e4 : Make.mono (f.drop h) c3 = (fh, c4)) (e5 : Make.mono (f.take h) c4 = (fl, c5)) (e6 : Make.mono (d.drop h) c5 = (th, c6))
    (e7 : Make.mono (d.take h) c6 = (tl, c7)) (e8 : Make.tables fh (fun u x => x < u) c7 = (fb, c8))
    (e9 : Make.tables th (fun u x => x < u) c8 = (tb, c9)) (e10 : Make.tables fh (fun u x => x = u) c9 = (fe, c10))
    (e11 : Make.tables th (fun u x => x = u) c10 = (te, c11)) (e12 : Make.tables fl (fun w x => x ≤ w) c11 = (fw, c12))
    (e13 : Make.tables tl (fun w x => x < w) c12 = (tw, c13))
    (e' : Make.each 0 (2 ^ nb) (verdictOf h wr fb tb fe te fw tw) c13 = (t, c')) : (Make.kit g nb a c).2 = c' := by
  subst ec
  have : Make.kit g nb a c = (⟨⟩, c') := (Make.bind_eq e0).trans <| (Make.bind_eq e1).trans <| (Make.bind_eq e2).trans <|
    (Make.bind_eq e3).trans <| (Make.bind_eq e4).trans <| (Make.bind_eq e5).trans <| (Make.bind_eq e6).trans <| (Make.bind_eq e7).trans <|
    (Make.bind_eq e8).trans <| (Make.bind_eq e9).trans <| (Make.bind_eq e10).trans <| (Make.bind_eq e11).trans <|
    (Make.bind_eq e12).trans <| (Make.bind_eq e13).trans <| (Make.bind_eq e').trans rfl
  rw [this]
end
attribute [local irreducible] Make.kit Make.number Make.masked Make.add Make.mono Make.tables Make.each
theorem new_core (r : params.Row) (hp : (r.g.val = 3 ∨ r.g.val = 4) ∧ r.bits.val = r.g.val + 3 ∧ r.a.val = 2) :
    circuit.Program.new r ⦃ y => ∃ c, (Make.kit r.g.val r.bits.val r.a.val ⟨[], [], 0, [], [], []⟩).2 = c ∧ IsBuilt y c ∧
      c.ops.length ≤ 2048 ∧ c.masks.length ≤ 7 ∧ c.verdicts.length ≤ 128 ∧ 1 ≤ c.layers ⦄ := by
  have cast (u : U32) : (UScalar.cast .Usize u).val = u.val := by simp
  unfold circuit.Program.new
  simp only [lift, bind_tc_ok]
  rw [← cast r.g, ← cast r.bits, ← cast r.a] at hp ⊢
  generalize UScalar.cast .Usize r.g = g at hp ⊢
  generalize UScalar.cast .Usize r.bits = nb at hp ⊢
  generalize UScalar.cast .Usize r.a = a at hp ⊢
  have empty : IsBuilt ⟨.new _, .new _, 0#usize, 0#usize, .new _, .new _, .new _, .new _⟩ ⟨[], [], 0, [], [], []⟩ :=
    ⟨⟨rfl, rfl, rfl⟩, rfl, by simp, by simp, by simp, by simp, by simp⟩
  refine ran_bind (plain_spec empty (by simp) 0#usize .One 0#usize (by simp) (by simp) rfl) fun _ y0 _ c0 e0 h0 g0 ⟨⟨_, p0⟩, _⟩ => ?_
  have s0 := g0.size
  simp only [List.length_nil] at s0
  refine ran_bind (number_spec h0 (by omega) (by omega) g nb a hp) fun num y1 e c1 e1 h1 g1 ⟨n1, n2, n3⟩ => ?_
  have s1 := g1.size
  refine spec_bind (masked_spec h1 (by omega) nb (by omega)) ?_
  rintro ⟨src, y2⟩ ⟨f, c2, e2, h2, s2, s2', ⟨f1, f2, f3⟩, m2, v2⟩
  refine ran_bind (adder_spec h2 (by omega) _ _ (by rw [deref_val]; exact f1) (by rw [deref_val]; exact n1) f3 (has_up n3 s2) (by omega) true)
    fun w y3 w' c3 e3 h3 g3 ⟨⟨t1, t2, t3⟩, hw, top⟩ => ?_
  have s3 := g3.size
  obtain ⟨dst, wrap⟩ := w
  obtain ⟨d, wr⟩ := w'
  dsimp only at t1 t2 t3 hw
  refine spec_bind (udiv _ _ (by simp)) fun k ek => spec_bind (usub _ _ (by simp at ek; omega)) fun cut ec => ?_
  replace ek : k.val = nb.val / 2 := ek
  have l1 : (f.drop cut.val).length = k.val := by simp; omega
  have l2 : (f.take cut.val).length = cut.val := by simp; omega
  have l3 : (d.drop cut.val).length = k.val := by simp; omega
  have l4 : (d.take cut.val).length = cut.val := by simp; omega
  have f4 := f3.grow g3
  refine spec_bind (words_from src f1 cut (by omega)) fun s hs => ran_bind (monomials_spec h3 (by omega) (by omega) s hs
    (has_sub f4 (List.drop_subset ..)) (by omega)) fun fh y4 fh' c4 e4 h4 g4 a4 => ?_
  have s4 := g4.size
  refine spec_bind (words_to src f1 cut (by omega)) fun s hs => ran_bind (monomials_spec h4 (by omega) (by omega) s hs
    (has_sub (f4.grow g4) (List.take_subset ..)) (by omega)) fun fl y5 fl' c5 e5 h5 g5 a5 => ?_
  have s5 := g5.size
  refine spec_bind (words_from dst t1 cut (by omega)) fun s hs => ran_bind (monomials_spec h5 (by omega) (by omega) s hs
    (has_sub (has_up t3 (by omega)) (List.drop_subset ..)) (by omega)) fun th y6 th' c6 e6 h6 g6 a6 => ?_
  have s6 := g6.size
  refine spec_bind (words_to dst t1 cut (by omega)) fun s hs => ran_bind (monomials_spec h6 (by omega) (by omega) s hs
    (has_sub (has_up t3 (by omega)) (List.take_subset ..)) (by omega)) fun tl y7 tl' c7 e7 h7 g7 a7 => ?_
  have s7 := g7.size
  rw [l1] at a4; rw [l2] at a5; rw [l3] at a6; rw [l4] at a7
  refine ran_bind (tables_spec h7 (by omega) _ (by rw [deref_val]; exact a4.1) (has_up a4.2.2 (by omega)) (by omega) a4.2.1 0#usize (by simp)
    false (fun u x => x < u) (by simp)) fun u0 y8 fb c8 e8 h8 g8 a8 => ?_
  have s8 := g8.size
  refine ran_bind (tables_spec h8 (by omega) _ (by rw [deref_val]; exact a6.1) (has_up a6.2.2 (by omega)) (by omega) a6.2.1 0#usize (by simp)
    false (fun u x => x < u) (by simp)) fun u1 y9 tb c9 e9 h9 g9 a9 => ?_
  have s9 := g9.size
  have pt (t i : ℕ) : decide (i = t) = decide ((if true then t else 0) ≤ i ∧ i < t + (1#usize).val) := by
    rw [decide_eq_decide, if_pos rfl, show (1#usize).val = 1 from rfl]; omega
  refine ran_bind (tables_spec h9 (by omega) _ (by rw [deref_val]; exact a4.1) (has_up a4.2.2 (by omega)) (by omega) a4.2.1 1#usize (by simp)
    true (fun u x => x = u) pt) fun a0 y10 fe c10 e10 h10 g10 a10 => ?_
  have s10 := g10.size
  refine ran_bind (tables_spec h10 (by omega) _ (by rw [deref_val]; exact a6.1) (has_up a6.2.2 (by omega)) (by omega) a6.2.1 1#usize (by simp)
    true (fun u x => x = u) pt) fun a1 y11 te c11 e11 h11 g11 a11 => ?_
  have s11 := g11.size
  refine ran_bind (tables_spec h11 (by omega) _ (by rw [deref_val]; exact a5.1) (has_up a5.2.2 (by omega)) (by omega) a5.2.1 1#usize (by simp)
    false (fun w x => x ≤ w) (by simp)) fun p0 y12 fw c12 e12 h12 g12 a12 => ?_
  have s12 := g12.size
  refine ran_bind (tables_spec h12 (by omega) _ (by rw [deref_val]; exact a7.1) (has_up a7.2.2 (by omega)) (by omega) a7.2.1 0#usize (by simp)
    false (fun w x => x < w) (by simp)) fun p1 y13 tw c13 e13 h13 g13 a13 => ?_
  have s13 := g13.size
  have g := g4.trans (g5.trans (g6.trans (g7.trans (g8.trans (g9.trans (g10.trans (g11.trans (g12.trans g13))))))))
  have up {m v l c'} (q : AreWires m v l c') {m'} (em : m = m') (k : c'.ops.length ≤ c13.ops.length) : AreWires m' v l c13 :=
    ⟨q.1, em ▸ q.2.1, has_up q.2.2 k⟩
  refine spec_bind (upow nb (by omega)) fun n en => spec_mono (verdicts_spec h13 (by omega)
    (by rw [g.verdicts, g3.verdicts, v2, g1.verdicts, g0.verdicts]) n cut wrap (k := k.val) (by omega) (by rw [en]; congr 1; omega)
    ⟨hw.1, by have := hw.2; omega⟩ (up a8 a4.2.1 (by omega)) (up a9 a6.2.1 (by omega)) (up a10 a4.2.1 (by omega)) (up a11 a6.2.1 (by omega))
    (up a12 a5.2.1 (by omega)) (up a13 a7.2.1 le_rfl)) ?_
  rintro y ⟨t, c', e', h', s', m', v', l'⟩
  refine ⟨c', ?_, h', by omega, by rw [m', g.masks, g3.masks, m2]; omega, v', top.trans (g.layers.trans l')⟩
  rw [en] at e'
  rw [ek] at ec
  exact kit_eq ec e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e'
theorem row_shape {ρ : Row} (h : ρ ∈ rows) (h3 : ρ.n ≠ 0) : (ρ.g = 3 ∨ ρ.g = 4) ∧ ρ.bits = ρ.g + 3 ∧ ρ.a = 2 := by
  have := (tame h).three h3; omega
theorem new_full [ogive.Ext] {r : params.Row} {ρ : Row} (h : IsRow r ρ) (h3 : ρ.n ≠ 0) : circuit.Program.new r ⦃ x => IsProgram x ρ.program ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, e1, e2, e3, -⟩ := h.fields
  refine spec_mono (new_core r (by rw [e1, e2, e3]; exact row_shape h.1 h3)) ?_
  rintro y ⟨c, e, k, -⟩
  rw [e1, e2, e3] at e
  rw [Row.program, e]; exact k.1
theorem sound_of (h : c.Formed) (h1 : c.ops.length ≤ 2048) (h2 : c.masks.length ≤ 7) (h3 : c.verdicts.length ≤ 128) (h4 : 1 ≤ c.layers) :
    c.Sound := by
  have := h.counts
  refine ⟨⟨h.layer, h1, by omega, by omega, ?_, h2, h3, h4, (foldl_max_le ..).2 ⟨Nat.zero_le _, fun y hy => (h.low y hy).trans (by omega)⟩⟩,
    h.reads, h.gates, h.ends, fun i hi => h.le_layers hi⟩
  refine (List.sum_le_card_nsmul _ 18 fun y hy => ?_).trans (by simp [upTo]; omega)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_range] at ht
  have := h.reads _ (h.gates.2 c.gates[t]! (by rw [getElem!_pos c.gates t ht]; exact List.getElem_mem _)).1
  unfold Program.products
  revert this
  cases c.ops[c.gates[t]!]! <;> intro k
  case dot => have := k.1; dsimp only; omega
  all_goals simp
theorem sound_full {ρ : Row} (h : ρ ∈ rows) (h3 : ρ.n ≠ 0) : ρ.program.Sound := by
  have run (g b a : U32) (eg : g.val = ρ.g) (eb : b.val = ρ.bits) (ea : a.val = ρ.a) : ρ.program.Sound := by
    obtain ⟨y, -, c, ec, k, k1, k2, k3, k4⟩ := spec_imp_exists (new_core ⟨0#u8, 0#u16, .Stock, Array.repeat 2#usize 0#u64, 0#u64, 0#u64, 0#u32,
      g, b, a, 0#u64, 0#u64, 0#u64, 0#u64, 0#i64, 0#i64, 0#u32⟩ (by dsimp only; rw [eg, eb, ea]; exact row_shape h h3))
    dsimp only at ec
    rw [eg, eb, ea] at ec
    rw [Row.program, ec]; exact sound_of k.2 k1 k2 k3 k4
  obtain ⟨e | e, e1, e2⟩ := row_shape h h3
  · exact run 3#u32 6#u32 2#u32 e.symm (by rw [e1, e]; rfl) e2.symm
  · exact run 4#u32 7#u32 2#u32 e.symm (by rw [e1, e]; rfl) e2.symm
end Refine.Ogive.Circ
