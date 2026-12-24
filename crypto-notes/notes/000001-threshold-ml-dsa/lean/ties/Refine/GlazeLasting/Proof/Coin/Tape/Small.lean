import Refine.GlazeLasting.Proof.Coin.Base
/-! # Single products, sums along factors, and loops that push -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting ControlFlow
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

/-- A loop on a..b whose turn i pushes items that stand for g i. -/
theorem push_loop {α β : Type} (R : α → β → Prop) (g : ℕ → List β)
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) (a b : Usize) (out : alloc.vec.Vec α)
    (w : List β) (hab : a.val ≤ b.val) (h0 : List.Forall₂ R out.val w) (hg : ∀ i, (g i).length ≤ 1) (hw : w.length + b.val ≤ 2 ^ 20)
    (hs : ∀ (i : Usize) it it' v u, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → List.Forall₂ R v.val u → v.val.length ≤ 2 ^ 20 →
      body (it, v) ⦃ r => ∃ v', r = cont (it', v') ∧ List.Forall₂ R v'.val (u ++ g i.val) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨a, b⟩, out) ⦃ r => List.Forall₂ R r.val (w ++ (List.range' a.val (b.val - a.val)).flatMap g) ⦄ := by
  refine index_loop body (fun k v => a.val ≤ k ∧ List.Forall₂ R v.val (w ++ (List.range' a.val (k - a.val)).flatMap g) ∧ v.val.length ≤ w.length + k)
    _ a b out hab ⟨le_rfl, by simpa using h0, by rw [h0.length_eq]; omega⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2, h3⟩
    refine spec_mono (hs i it it' v _ h1 hi e h2 (by omega)) ?_
    rintro _ ⟨v', rfl, h⟩
    refine ⟨v', rfl, by omega, ?_, ?_⟩
    · rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.range'_concat, List.flatMap_append, ← List.append_assoc]
      simpa [show a.val + (i.val - a.val) = i.val by omega] using h
    · have := hg i.val; have := h2.length_eq
      rw [h.length_eq, List.length_append]; omega
  · rintro it it' v e ⟨-, h2, -⟩
    exact spec_mono (hd it it' v e) fun r hr => ⟨v, hr, h2⟩
theorem flatMap_one {β : Type} (f : ℕ → β) (l : List ℕ) : l.flatMap (fun i => [f i]) = l.map f := by
  induction l <;> simp [*]
theorem push_one {α β : Type} {R : α → β → Prop} {v : alloc.vec.Vec α} {u : List β} (h : List.Forall₂ R v.val u) (hl : v.val.length ≤ 2 ^ 20) {x y} (hx : R x y) :
    alloc.vec.Vec.push v x ⦃ r => List.Forall₂ R r.val (u ++ [y]) ⦄ :=
  spec_mono (alloc.vec.Vec.push_spec v x (by scalar_tac)) fun r hr => by rw [hr]; exact List.rel_append h (.cons hx .nil)

theorem signed {ty : UScalarTy} {x : UScalar ty} (h : x.val < 2 ^ 63) :
    moulin_core.field.Fp.from_i64 (UScalar.hcast .I64 x) ⦃ r => Word r (x.val : F) ⦄ := by
  have := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 x (by scalar_tac))
  exact spec_mono (MoulinUnaided.fp_from_i64 _) fun _ h => by rwa [this, Int.cast_natCast] at h
theorem units_spec : glaze.params.UNITS_PER_LN2 ⦃ i => i.val = 3 * 2 ^ 37 ⦄ := by
  unfold glaze.params.UNITS_PER_LN2
  step as ⟨i, hi⟩
  rw [hi, U64.size, U64.numBits]; decide
theorem unit_word {i : U64} (h : i.val = 3 * 2 ^ 37) : moulin_core.field.Fp.from_i64 (UScalar.hcast .I64 i) ⦃ u => Word u ln2 ⦄ :=
  spec_mono (signed (by omega)) fun _ e => by rwa [h, Nat.cast_mul, Nat.cast_pow] at e

theorem and_spec (x y t : Usize) : program.and x y t ⦃ r => TimesIs r (and x.val y.val t.val) ⦄ := by
  unfold program.and
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 ⟨.cons ⟨rfl, word_one⟩ (.cons ⟨rfl, word_one⟩ .nil), .cons ⟨rfl, word_one⟩ (.cons ⟨rfl, word_one⟩ .nil), rfl⟩
theorem zeros_val (x : Usize) (k : ℕ) (h : (List.range 32).findIdx x.val.testBit = k ∧ (List.range 64).findIdx x.val.testBit = k) (hk : k < 32) :
    core.num.Usize.trailing_zeros x ⦃ r => r.val = k ⦄ := by
  unfold core.num.Usize.trailing_zeros
  refine (spec_ok _).2 ?_
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> [rw [h.1]; rw [h.2]] <;> exact Nat.mod_eq_of_lt (by omega)
theorem pair_spec (first set : Usize) (hf : first.val ≤ 64) {x k : ℕ} (hs : 1 ≤ set.val ∧ set.val ≤ 16) (hx : set.val &&& (set.val - 1) = x)
    (h : (List.range 32).findIdx set.val.testBit = k ∧ (List.range 64).findIdx set.val.testBit = k) (hk : k < 4) :
    program.pair first set ⦃ r => TimesIs r (and (first.val + x) (first.val + 2 ^ k) (first.val + set.val)) ⦄ := by
  unfold program.pair
  have : set.val &&& (set.val - 1) ≤ set.val := Nat.and_le_left
  have p : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩
  have e1 : i1.val = x := by simp [*]
  step as ⟨i2, h2⟩; step with zeros_val set k h (by omega) as ⟨i3, h3⟩
  have : i3.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨i4, h4⟩
  have e4 : i4.val = 2 ^ k := by
    rw [h4, h3]; simp only [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by scalar_tac)
  clear h4
  step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
  exact spec_mono (and_spec ..) fun r hr => by simpa [*] using hr
theorem with_spec (x first : Usize) (c : Slice U64) {y : List F} (h : Holding c.val y) (hl : first.val + y.length ≤ 2 ^ 16) :
    program.with x first c ⦃ r => TermsAre r.val (along x.val first.val y) ⦄ := by
  have hh := Has.of h
  have e := hh.1
  unfold program.with program.with_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (push_loop (fun (a : Usize × U64) (b : ℕ × F) => a.1.val = b.1 ∧ Word a.2 b.2) (fun i => [(first.val + i, y[i]!)]) _ _ _ _ [(x.val, 1)] (by simp) (.cons ⟨rfl, word_one⟩ .nil) (by simp)
    (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro i it it' v u _ hi n hv hl
    simp only [program.with_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    have : i.val < c.val.length := by simpa using hi
    step as ⟨i1, h1⟩; step as ⟨f, hf⟩
    refine spec_bind (push_one hv hl (y := (first.val + i.val, y[i.val]!)) ⟨h1, hf ▸ hh.get _⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.with_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [flatMap_one] at hr
    unfold TermsAre along
    convert hr using 1
    simp only [List.singleton_append, List.cons.injEq, true_and]
    refine List.ext_getElem (by simp [e]) fun i h1 h2 => ?_
    simp at h1
    simp [h1]

end Refine.GlazeLasting.Coin
