import Refine.SeedEngineFirm.Proof.Mirror.Runs
/-! # Runs that cover a sorted list of lanes -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass} {P : Plan}

/-- The order of pairs. -/
def Lex (a b : Usize × Usize) : Prop := a.1.val < b.1.val ∨ a.1 = b.1 ∧ a.2.val ≤ b.2.val
theorem Lex.trans {a b c} (h : Lex a b) (h' : Lex b c) : Lex a c := by
  simp only [Lex, UScalar.eq_equiv] at *; omega
theorem sort_spec (s : Slice (Usize × Usize)) : core.slice.Slice.sort_unstable
    (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) s ⦃ r => r.val.Pairwise Lex ∧ r.val.Perm s.val ⦄ := by
  have put (x) (l : List (Usize × Usize)) (h : l.Pairwise Lex) : core.slice.putSorted
      (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) x l ⦃ m => m.val.Pairwise Lex ∧ m.val.Perm (x :: l) ⦄ := by
    induction l with
    | nil => simp [core.slice.putSorted]
    | cons y l ih =>
      rw [List.pairwise_cons] at h
      obtain ⟨r, e, hr⟩ := spec_imp_exists (Pair.Insts.CoreCmpOrd.cmp_spec core.cmp.OrdUsize core.cmp.OrdUsize y x _ _ rfl rfl)
      rw [core.slice.putSorted, show core.cmp.Ord.cmp _ y x = _ from e, bind_tc_ok]
      have lt : r = .lt ↔ y.1.val < x.1.val ∨ y.1.val = x.1.val ∧ y.2.val < x.2.val := by
        rw [hr]
        split <;> simp only [Nat.compare_eq_lt, Nat.compare_eq_eq] at * <;> omega
      split
      · have c : Lex y x := by have := lt.1 ‹_›; simp only [Lex, UScalar.eq_equiv]; omega
        refine spec_bind (ih h.2) fun m hm => (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, hm.1⟩, (hm.2.cons y).trans (.swap ..)⟩
        rcases List.mem_cons.1 (hm.2.subset hz) with rfl | hz
        exacts [c, h.1 z hz]
      · have c : Lex x y := by have := mt lt.2 ‹_›; simp only [Lex, UScalar.eq_equiv]; omega
        refine (spec_ok _).2 ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩, .refl _⟩
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [c, c.trans (h.1 z hz)]
  have all (l : List (Usize × Usize)) : core.slice.sorted (seed_engine.Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) l
      ⦃ m => m.val.Pairwise Lex ∧ m.val.Perm l ⦄ := by
    induction l with
    | nil => simp [core.slice.sorted]
    | cons x l ih =>
      rw [core.slice.sorted]
      exact spec_bind ih fun m hm => spec_bind (put x m.val hm.1) fun r hr => (spec_ok _).2 ⟨hr.1, hr.2.trans (hm.2.cons x)⟩
  exact spec_bind (all s.val) fun _ hm => (spec_ok _).2 (by rw [Slice.from_val]; exact hm)

/-- A run with the wire that takes it. -/
abbrev Piece := (Wire × Usize × Usize) × Usize
def Piece.Has (z : Piece) (i : ℕ) : Prop := z.1.2.1.val ≤ i ∧ i < z.1.2.1.val + z.1.2.2.val
/-- Lane i of w lies in one of the runs, or between two wanted lanes that are near. -/
def Cov (Z : List Piece) (w i : ℕ) : Prop := ∃ z ∈ Z, z.2.val = w ∧ z.Has i
def Close (L : List (ℕ × ℕ)) (w i : ℕ) : Prop := ∃ a b, (w, a) ∈ L ∧ (w, b) ∈ L ∧ a ≤ i ∧ i ≤ b ∧ b ≤ a + 16
structure Covers (P : Plan) (L : List (ℕ × ℕ)) (Z : List Piece) : Prop where
  fits : ∀ z ∈ Z, z.1.1.val = maskOr P z.2.val ∧ 0 < z.1.2.2.val ∧ z.1.2.1.val + z.1.2.2.val ≤ (node P z.2.val).count.val
  lanes : ∀ w i, Cov Z w i ↔ Close L w i
  last : ∀ a ∈ L.getLast?, ∃ Y z, Z = Y ++ [z] ∧ z.2.val = a.1 ∧ z.1.2.1.val + z.1.2.2.val = a.2 + 1
theorem close_snoc {L w l} (h : ∀ a, (w, a) ∈ L → a ≤ l) (v i) :
    Close (L ++ [(w, l)]) v i ↔ Close L v i ∨ v = w ∧ (i = l ∨ ∃ a, (w, a) ∈ L ∧ a ≤ i ∧ i ≤ l ∧ l ≤ a + 16) := by
  simp only [Close, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, ha | ⟨rfl, rfl⟩, hb | ⟨e, rfl⟩, k⟩
    · exact .inl ⟨a, b, ha, hb, k⟩
    · exact .inr ⟨e, .inr ⟨a, e ▸ ha, k⟩⟩
    · exact .inr ⟨rfl, .inl (by have := h b hb; omega)⟩
    · exact .inr ⟨rfl, .inl (by omega)⟩
  · rintro (⟨a, b, ha, hb, k⟩ | ⟨rfl, rfl | ⟨a, ha, k⟩⟩)
    · exact ⟨a, b, .inl ha, .inl hb, k⟩
    · exact ⟨i, i, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, by omega⟩
    · exact ⟨a, l, .inl ha, .inr ⟨rfl, rfl⟩, k⟩
theorem cov_snoc (Z z v i) : Cov (Z ++ [z]) v i ↔ Cov Z v i ∨ z.2.val = v ∧ z.Has i := by simp [Cov, or_and_right, exists_or]
theorem Covers.push {L Z l} {z : Piece} (h : Covers P L Z) (far : ∀ a, (z.2.val, a) ∈ L → a + 16 < l) (e : z.1.2.1.val = l) (e' : z.1.2.2.val = 1)
    (hm : z.1.1.val = maskOr P z.2.val) (hl : l < (node P z.2.val).count.val) : Covers P (L ++ [(z.2.val, l)]) (Z ++ [z]) := by
  refine ⟨List.forall_mem_append.2 ⟨h.fits, by simp [hm]; omega⟩, fun v i => ?_, by simp; omega⟩
  rw [cov_snoc, close_snoc fun a m => by have := far a m; omega, h.lanes, Piece.Has, eq_comm]
  exact or_congr_right (and_congr_right' ⟨fun c => .inl (by omega), fun c => c.elim (by omega) fun ⟨a, m, k⟩ => by have := far a m; omega⟩)
theorem Covers.join {L Y l l'} {z z' : Piece} (h : Covers P L (Y ++ [z])) (m : (z.2.val, l') ∈ L) (le : ∀ a, (z.2.val, a) ∈ L → a ≤ l')
    (e : z.1.2.1.val + z.1.2.2.val = l' + 1) (near : l' ≤ l ∧ l ≤ l' + 16) (e1 : z'.2 = z.2) (e2 : z'.1.1 = z.1.1) (e3 : z'.1.2.1 = z.1.2.1)
    (e4 : z'.1.2.1.val + z'.1.2.2.val = l + 1) (hl : l < (node P z.2.val).count.val) : Covers P (L ++ [(z.2.val, l)]) (Y ++ [z']) := by
  obtain ⟨f, f'⟩ := List.forall_mem_append.1 h.fits
  have f' := f' z (by simp)
  refine ⟨List.forall_mem_append.2 ⟨f, by simp [e1, e2, f'.1]; rw [e3] at *; omega⟩, fun v i => ?_, by simp [e1, e4]⟩
  rw [cov_snoc, close_snoc fun a m => (le a m).trans near.1, ← h.lanes, cov_snoc, or_assoc, e1]
  have old (i) (c : Close L z.2.val i) := (cov_snoc ..).1 ((h.lanes _ i).2 c)
  have e3 := congrArg UScalar.val e3
  simp only [Piece.Has] at old ⊢
  constructor
  · rintro (c | ⟨rfl, c⟩)
    · exact .inl c
    · by_cases k : i ≤ l'
      · exact .inr (.inl ⟨rfl, by omega⟩)
      · exact .inr (.inr ⟨rfl, .inr ⟨l', m, by omega⟩⟩)
  · rintro (c | ⟨rfl, c⟩ | ⟨rfl, rfl | ⟨a, ha, k⟩⟩)
    · exact .inl c
    · exact .inr ⟨rfl, by omega⟩
    · exact .inr ⟨rfl, by omega⟩
    · by_cases c : i ≤ l'
      · exact (old i ⟨a, l', ha, m, by omega⟩).imp_right fun c => ⟨rfl, by omega⟩
      · exact .inr ⟨rfl, by omega⟩

/-- The mask of w holds drawn residues. -/
def Draws (P : Plan) (w : ℕ) : Prop := let u := maskOr P w; ((node P u).ring = .Residue ∨ (node P u).ring = .Short) ∧ IsDrawn P u
theorem draws_spec (h : IsMirror M g) (w : Usize) (hw : w.val < g.plan.nodes.val.length) : firm.mirror.Mirror.draws M w ⦃ b =>
    (b = true ↔ ((node g.plan w.val).ring = .Residue ∨ (node g.plan w.val).ring = .Short) ∧ IsDrawn g.plan w.val) ⦄ := by
  simp only [firm.mirror.Mirror.draws, node_read h hw, bind_tc_ok, bent_ring, IsDrawn, ← bent_drawn (P := g.plan) (b := g.shadow)]
  cases (node g.plan w.val).ring <;> cases (node (bent g.plan g.shadow) w.val).op <;> simp
def pairs (l : List (Usize × Usize)) : List (ℕ × ℕ) := l.map fun a => (a.1.val, a.2.val)
theorem joins_spec (W : Words64) (s : Slice (Usize × Usize)) (i : Usize) (runs : Slice (Wire × Usize × Usize)) (hi : i.val < s.val.length)
    (h : 0 < i.val → ∃ R t, runs.val = R ++ [t] ∧ t.2.1.val + t.2.2.val = s.val[i.val - 1].2.val + 1 ∧ s.val[i.val - 1].2.val < cap) :
    firm.mirror.joins s i runs ⦃ b => (b = true ↔ 0 < i.val ∧ s.val[i.val - 1].1 = s.val[i.val].1 ∧ s.val[i.val].2.val ≤ s.val[i.val - 1].2.val + 16) ⦄ := by
  have := umax W
  unfold firm.mirror.joins
  step as ⟨w, a, e⟩
  step as ⟨w', a', e'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e.trans e'.symm)
  simp only [lift, bind_tc_ok, ← e]
  split
  · obtain ⟨R, t, e1, e2, e3⟩ := h (by scalar_tac)
    rw [cap_eq] at e3
    step as ⟨j, hj⟩
    step as ⟨u, b, eu⟩
    simp only [hj] at eu
    rw [← eu] at e2 e3 ⊢
    split
    · have len : runs.val.length = R.length + 1 := by simp [e1]
      have last : (core.num.Usize.wrapping_sub runs.len 1#usize).val = R.length := by
        have := runs.property
        rw [core.num.Usize.wrapping_sub_val_eq, Slice.len_val, Slice.length, len, UScalar.size_UScalarTyUsize, Usize.size, Usize.numBits,
          UScalarTy.numBits, W]
        show (R.length + 1 + (2 ^ 64 - 1)) % 2 ^ 64 = _
        omega
      step as ⟨_, x, _, ex⟩
      step as ⟨_, _, y, ey⟩
      simp only [last, e1, List.getElem_concat_length] at ex ey
      rw [← ex] at e2 ey
      obtain ⟨-, -, rfl⟩ : _ ∧ _ ∧ _ := by simpa using ey
      dsimp only at e2 e3
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      simp [*]; scalar_tac
    · simp [*]
  · simp; scalar_tac
theorem cover_spec (W : Words64) (hP : Mirrored g.plan) (h : IsMirror M g) (s : Slice (Usize × Usize)) (hs : s.val.Pairwise Lex)
    (hw : ∀ a ∈ s.val, a.1.val < g.plan.nodes.val.length ∧ a.2.val < (node g.plan a.1.val).count.val) :
    firm.mirror.Mirror.cover M s ⦃ runs to' good => (∃ Z : List Piece, runs.val = Z.map (·.1) ∧ to'.val = Z.map (·.2) ∧ Z.length ≤ s.val.length ∧
      Covers g.plan (pairs s.val) Z) ∧ (good = true ↔ g.shadow = false ∧ ∀ a ∈ s.val, Draws g.plan a.1.val) ⦄ := by
  have := umax W
  unfold firm.mirror.Mirror.cover firm.mirror.Mirror.cover_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec _ × alloc.vec.Vec Usize × Bool) => (∃ Z : List Piece, x.1.val = Z.map (·.1) ∧ x.2.1.val = Z.map (·.2) ∧
    Z.length ≤ k ∧ Covers g.plan (pairs (s.val.take k)) Z) ∧ (x.2.2 = true ↔ g.shadow = false ∧ ∀ a ∈ s.val.take k, Draws g.plan a.1.val))
    _ _ _ _ (by simp) ⟨⟨[], rfl, rfl, le_rfl, by simp, by simp [Cov, Close, pairs], by simp [pairs]⟩, by simp [h.plan.2]⟩ ?_ ?_
  · rintro i it it' ⟨runs, to', good⟩ hi e ⟨⟨Z, z1, z2, z3, z4⟩, hg⟩
    have hi : i.val < s.val.length := by simpa using hi
    dsimp only at z1 z2 hg
    simp only [firm.mirror.Mirror.cover_loop.body, e, bind_tc_ok]
    step as ⟨w, l, ew⟩
    obtain ⟨w1, w2⟩ := hw (w, l) (ew ▸ List.getElem_mem hi)
    have c2 := (hP.framed.nodes _ w1).2.2.1
    dsimp only at w1 w2 c2
    step with mask_spec h w w1 as ⟨u, hu⟩
    step with draws_spec h u (hu ▸ (mask_wire hP.framed w1).1) as ⟨b, hb⟩
    have next : (good && b) = true ↔ g.shadow = false ∧ ∀ a ∈ s.val.take (i.val + 1), Draws g.plan a.1.val := by
      rw [List.take_succ_eq_append_getElem hi, List.forall_mem_append, Bool.and_eq_true, hg, hb, and_assoc, ← ew, hu]; simp [Draws]
    have grown : pairs (s.val.take (i.val + 1)) = pairs (s.val.take i.val) ++ [(w.val, l.val)] := by
      rw [List.take_succ_eq_append_getElem hi, ← ew]; simp [pairs]
    have order := List.pairwise_iff_getElem.1 hs
    have prev (h0 : 0 < i.val) : (pairs (s.val.take i.val)).getLast? = some (s.val[i.val - 1].1.val, s.val[i.val - 1].2.val) := by
      rw [pairs, List.getLast?_map, List.getLast?_take, if_neg (by omega), List.getElem?_eq_getElem (by omega)]; rfl
    have below (v a) (m : (v, a) ∈ pairs (s.val.take i.val)) : ∃ h0 : 0 < i.val, (v < s.val[i.val - 1].1.val ∨
        v = s.val[i.val - 1].1.val ∧ a ≤ s.val[i.val - 1].2.val) ∧ Lex s.val[i.val - 1] (w, l) := by
      obtain ⟨x, m, ex⟩ := List.mem_map.1 m
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 m
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ex
      refine ⟨by omega, ?_, ew ▸ order (i.val - 1) i.val (by omega) hi (by omega)⟩
      by_cases c : j = i.val - 1
      · simp [c]
      · simpa only [Lex, UScalar.eq_equiv] using order j (i.val - 1) (by omega) (by omega) (by omega)
    step with joins_spec W s i runs.deref hi (fun h0 => by
      obtain ⟨Y, z, rfl, -, e⟩ := z4.last _ (prev h0)
      have := hw _ (List.getElem_mem (show i.val - 1 < s.val.length by omega))
      exact ⟨Y.map (·.1), z.1, by simpa using z1, e, this.2.trans (hP.framed.nodes _ this.1).2.2.1⟩) as ⟨j, hj⟩
    rw [← ew] at hj
    have := congrArg List.length z1
    have := congrArg List.length z2
    simp only [List.length_map] at *
    split
    · obtain ⟨h0, j1, j2⟩ := hj.1 ‹_›
      obtain ⟨Y, z, rfl, y1, y2⟩ := z4.last _ (prev h0)
      have m := List.mem_of_getLast? (prev h0)
      have lex := (below _ _ m).2.2
      have f := z4.fits z (by simp)
      have j3 := congrArg UScalar.val j1
      simp only [Lex, j1, lt_self_iff_false, true_and, false_or] at lex y1
      simp only [List.length_append, List.length_singleton] at *
      rw [cap_eq] at c2
      step as ⟨n, hn⟩
      have hn : n.val = Y.length := by rw [hn, vec_len_val]; omega
      step as ⟨t, back, et, hb⟩
      obtain ⟨a, b, c⟩ := t
      have ez : z.1 = (a, b, c) := by simp [et, z1, hn]
      obtain ⟨z', zw⟩ := z
      obtain rfl : z' = (a, b, c) := ez
      simp only [firm.mirror.lengthen] at *
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      refine ⟨_, rfl, ⟨Y ++ [((a, b, q), zw)], ?_, by simpa using z2, by simp; omega, ?_⟩, next⟩
      · simp [hb, z1, hn]
      · rw [grown, ← y1]
        exact z4.join (by rw [y1, ← j1]; exact m) (fun a m => by have := (below _ _ m).2.1; dsimp only at this; omega) y2 ⟨lex, j2⟩ rfl rfl rfl
          (by dsimp only; omega) (y1 ▸ w2)
    · step as ⟨r1, hr⟩
      step as ⟨t1, ht⟩
      refine ⟨_, rfl, ⟨Z ++ [((u, l, 1#usize), w)], by simp [hr, z1], by simp [ht, z2], by simp; omega, ?_⟩, next⟩
      rw [grown]
      refine z4.push (z := ((u, l, 1#usize), w)) (fun a m => ?_) rfl rfl hu w2
      obtain ⟨h0, k1, k2⟩ := below _ _ m
      have := mt hj.2 ‹_›
      simp only [Lex, UScalar.eq_equiv] at *
      omega
  · rintro it it' ⟨runs, to', good⟩ e h
    simp only [firm.mirror.Mirror.cover_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Mirror

end Refine.SeedEngineFirm.Proof
