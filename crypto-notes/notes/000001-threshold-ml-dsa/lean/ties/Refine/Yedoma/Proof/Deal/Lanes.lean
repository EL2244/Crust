import Refine.Yedoma.Statement.Deal
import Refine.Yedoma.Proof.Basics
/-! # Lanes, weights and the calls on a dealing that need no engine -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire)
open Refine.SeedEngine (Words64)

theorem max64 (w : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have : System.Platform.numBits = 64 := w
  simp [Usize.max, Usize.numBits, this]
@[simp] theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
/-- Runs of lanes as numbers. -/
def triples (l : List (Usize × Usize × Usize)) : List Lanes := l.map fun x => (x.1.val, x.2.1.val, x.2.2.val)

theorem count_spec (l : deal.Lines) (h : (Lines.of l).count ≤ Usize.max) : deal.Lines.count l ⦃ r => r.val = (Lines.of l).count ⦄ := by
  unfold deal.Lines.count
  have h : l.groups.val * l.each.val ≤ Usize.max := h
  step as ⟨r, hr⟩
  exact hr

theorem lane_spec (l : deal.Lines) (p i : Usize) (hp : p.val < (Lines.of l).pools.length) (h0 : 0 < (Lines.of l).pools[p.val]!.2)
    (h : (Lines.of l).lane p.val i.val ≤ Usize.max) : deal.Lines.lane l p i ⦃ r => r.val = (Lines.of l).lane p.val i.val ⦄ := by
  have hp' : p.val < l.pools.val.length := by simpa [Lines.of, pairs] using hp
  have e : (Lines.of l).pools[p.val]! = ((l.pools.val[p.val]).1.val, (l.pools.val[p.val]).2.val) := by
    simp [Lines.of, pairs, hp']
  simp only [Lines.lane, e] at h h0 ⊢
  have g : (Lines.of l).groups = l.groups.val := rfl
  rw [g] at h ⊢
  unfold deal.Lines.lane
  step as ⟨a, b, hx⟩
  rw [← hx] at h h0 ⊢
  dsimp only at h h0 ⊢
  step as ⟨i1, h1⟩
  rw [← h1] at h ⊢
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  rw [← h4] at h ⊢
  step as ⟨i5, h5⟩
  omega

theorem cover_spec (w : Words64) (word : Slice (Usize × Usize × Usize)) (a n : Usize) (out : alloc.vec.Vec (Usize × Usize × Usize))
    (ha : a.val < lanes) (hn : n.val < lanes) (hw : word.val.length < lanes) (hx : ∀ x ∈ triples word.val, x.2.1 < lanes ∧ x.2.2 < lanes)
    (ho : out.val.length + word.val.length < 2 ^ 60) :
    deal.cover word a n out ⦃ r => triples r.val = triples out.val ++ cover (a.val, n.val) (triples word.val) 0 ∧
      r.val.length ≤ out.val.length + word.val.length ⦄ := by
  have m := max64 w
  unfold deal.cover deal.cover_loop
  simp only [lanes] at *
  refine index_loop _ (fun k x => triples x.1.val ++ cover (a.val, n.val) (triples (word.val.drop k)) x.2.val =
    triples out.val ++ cover (a.val, n.val) (triples word.val) 0 ∧ x.1.val.length ≤ out.val.length + k ∧ x.2.val ≤ k * 2 ^ 24) _ _ _ _
    (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, at'⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < word.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [deal.cover_loop.body, e, bind_tc_ok]
    step as ⟨x, f, c, hx'⟩
    have hb := hx (x.val, f.val, c.val) (by rw [triples, List.mem_map]; exact ⟨_, List.getElem_mem hi, by rw [← hx']⟩)
    dsimp only at hb
    rw [List.drop_eq_getElem_cons hi, ← hx'] at h1
    simp only [triples, List.map_cons, cover] at h1
    have s1 : (if a > at' then ok a else ok at' : Result Usize) ⦃ r => r.val = max a.val at'.val ⦄ := by
      split <;> simp <;> scalar_tac
    step with s1 as ⟨start, hs⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have s2 : (if i1 < i2 then a + n else at' + c : Result Usize) ⦃ r => r.val = min (a.val + n.val) (at'.val + c.val) ⦄ := by
      split
      · step as ⟨r, hr⟩; scalar_tac
      · step as ⟨r, hr⟩; scalar_tac
    step with s2 as ⟨stop, ht⟩
    rw [← hs, ← ht] at h1
    have s3 : (if start < stop then do
        let i3 ← f + start
        let i4 ← i3 - at'
        let i5 ← stop - start
        alloc.vec.Vec.push o (x, i4, i5) else ok o) ⦃ r => triples r.val = triples o.val ++
          (if start.val < stop.val then [(x.val, f.val + start.val - at'.val, stop.val - start.val)] else []) ∧
          r.val.length ≤ o.val.length + 1 ⦄ := by
      split
      · next lt =>
        have lt : start.val < stop.val := lt
        have le : at'.val ≤ start.val := hs ▸ le_max_right _ _
        step as ⟨i3, h3⟩
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        refine spec_mono (alloc.vec.Vec.push_spec _ _ (by omega)) fun r hr => ?_
        simp [triples, hr, lt, h3, h4, h5]
      · next lt =>
        have lt : ¬ start.val < stop.val := lt
        simp [lt]
    step with s3 as ⟨o1, ho1, ho2⟩
    step as ⟨at1, hat⟩
    refine ⟨_, rfl, ?_, by dsimp only; omega, by dsimp only; omega⟩
    dsimp only
    rw [ho1, hat, List.append_assoc]
    exact h1
  · rintro it it' ⟨o, at'⟩ e ⟨h1, h2, -⟩
    simp only [deal.cover_loop.body, e, bind_tc_ok]
    refine spec_of_eq rfl ⟨_, rfl, ?_, by simpa using h2⟩
    simpa [triples, cover] using h1

theorem reordered_spec (w : Words64) (word : Slice (Usize × Usize × Usize)) (runs : Slice (Usize × Usize)) (hr : runs.val.length < lanes)
    (hp : ∀ x ∈ pairs runs.val, x.1 < lanes ∧ x.2 < lanes) (hw : word.val.length < lanes)
    (hx : ∀ x ∈ triples word.val, x.2.1 < lanes ∧ x.2.2 < lanes) :
    deal.reordered word runs ⦃ r => triples r.val = (pairs runs.val).flatMap (cover · (triples word.val) 0) ⦄ := by
  unfold deal.reordered deal.reordered_loop
  refine index_loop _ (fun k x => triples x.val = (pairs (runs.val.take k)).flatMap (cover · (triples word.val) 0) ∧
    x.val.length ≤ k * 2 ^ 24) _ _ _ _ (by simp) ⟨by simp [triples, pairs], by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < runs.val.length := by simpa using hi
    simp only [deal.reordered_loop.body, e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    step as ⟨a', b', hab'⟩
    obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by rw [← hab] at hab'; exact Prod.mk.inj hab'
    have hb := hp (a'.val, b'.val) (by rw [pairs, List.mem_map]; exact ⟨_, List.getElem_mem hi, by rw [← hab]⟩)
    step with cover_spec w word a' b' o hb.1 hb.2 hw hx (by simp only [lanes] at *; omega) as ⟨r, h3, h4⟩
    refine ⟨_, rfl, ?_, by simp only [lanes] at *; omega⟩
    rw [h3, h1, List.take_succ_eq_append_getElem hi, ← hab]
    simp [pairs]
  · rintro it it' o e ⟨h1, -⟩
    simp only [deal.reordered_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa using h1⟩

theorem reorder_spec (w : Words64) (l : deal.Lines) (runs : Slice (Usize × Usize)) (hr : runs.val.length < lanes)
    (hp : ∀ x ∈ pairs runs.val, x.1 < lanes ∧ x.2 < lanes)
    (hw : ∀ y ∈ (Lines.of l).words, y.length < lanes ∧ ∀ x ∈ y, x.2.1 < lanes ∧ x.2.2 < lanes) :
    deal.Lines.reorder l runs ⦃ r => Lines.of r = (Lines.of l).reorder (pairs runs.val) ⦄ := by
  have loop : deal.Lines.reorder_loop ⟨0#usize, l.words.len⟩ l.words runs ⦃ v =>
      v.val.map (triples ·.val) = l.words.val.map fun y => (pairs runs.val).flatMap (cover · (triples y.val) 0) ⦄ := by
    unfold deal.Lines.reorder_loop
    refine index_loop _ (fun k x => x.val.length = l.words.val.length ∧ x.val.drop k = l.words.val.drop k ∧ (x.val.take k).map (triples ·.val) =
      (l.words.val.take k).map fun y => (pairs runs.val).flatMap (cover · (triples y.val) 0)) _ _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' v hi e ⟨h0, h1, h2⟩
      have hi : i.val < l.words.val.length := by simpa using hi
      have hi' : i.val < v.val.length := by omega
      have same : v.val[i.val] = l.words.val[i.val] := by
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hi'] at h1
        exact (List.cons.inj h1).1
      have hb := hw (triples l.words.val[i.val].val) (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
      simp only [deal.Lines.reorder_loop.body, e, bind_tc_ok]
      step as ⟨y, hy⟩
      rw [same] at hy
      subst hy
      step with reordered_spec w (alloc.vec.Vec.deref l.words.val[i.val]) runs hr hp (by simpa [triples] using hb.1) (by simpa using hb.2) as ⟨r, hr'⟩
      step as ⟨_, back, _, hback⟩
      subst hback
      refine ⟨_, rfl, by simp [h0], ?_, ?_⟩
      · simp only [alloc.vec.Vec.set_val_eq, List.drop_set_of_lt (Nat.lt_succ_self _)]
        rw [Nat.succ_eq_add_one, ← List.drop_drop, h1, List.drop_drop]
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [List.take_succ_eq_append_getElem (by simpa using hi'), List.take_succ_eq_append_getElem hi, List.take_set_of_le le_rfl,
          List.map_append, List.map_append, h2]
        simpa using hr'
    · rintro it it' v e ⟨h0, -, h2⟩
      simp only [deal.Lines.reorder_loop.body, e, bind_tc_ok]
      refine spec_of_eq rfl ⟨_, rfl, ?_⟩
      simpa [← h0, List.take_of_length_le h0.ge] using h2
  unfold deal.Lines.reorder
  step with loop as ⟨v, hv⟩
  simp only [Lines.of, Lines.reorder, List.map_map, Function.comp_def]
  congr 1

theorem weighed_spec (l : Slice Wire) (h : l.val.length ≤ 32) :
    deal.weighed l ⦃ r => r.val = l.val.zipIdx.map fun x => (x.1, word32 (2 ^ x.2)) ⦄ := by
  unfold deal.weighed deal.weighed_loop
  refine index_loop _ (fun k x => x.val = (l.val.take k).zipIdx.map fun x => (x.1, word32 (2 ^ x.2))) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' o hi e h1
    have hi : i.val < l.val.length := by simpa using hi
    have hl : o.val.length = i.val := by simp [h1]; omega
    have := usize_big
    have p : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [deal.weighed_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb, _⟩
    step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    have : b = word32 (2 ^ i.val) := by
      apply UScalar.eq_of_val_eq
      rw [hb, word32_val p]
      simpa [Nat.shiftLeft_eq, U32.size, U32.numBits] using p
    rw [hr, h1, List.take_succ_eq_append_getElem hi, List.zipIdx_append, ha, this]
    simp [Nat.min_eq_left hi.le]
  · rintro it it' o e h1
    simp only [deal.weighed_loop.body, e, bind_tc_ok]
    exact spec_of_eq rfl ⟨_, rfl, by simpa using h1⟩

theorem new_spec (c : profile.Code) (k : Code) (U : U32) (h : IsCode c k) (known : k.Known) :
    deal.Dealing.new c U ⦃ d => IsDealing d (.new k U) ⦄ := by
  refine spec_of_eq rfl ⟨h, known, ?_, rfl⟩
  simp [Dealing.Small, Dealing.new, lanes]

theorem blank_spec {d D} (h : IsDealing d D) : deal.Dealing.blank d ⦃ r => secrets r.val = D.blank ⦄ := by
  obtain ⟨-, -, s, e⟩ := h
  have len : D.entries.length = d.entries.val.length := by rw [e]; simp
  have := lanes_le
  unfold deal.Dealing.blank deal.Dealing.blank_loop
  refine index_loop _ (fun k x => secrets x.val = .replicate k []) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' o hi e h1
    have hi : i.val < d.entries.val.length := by simpa using hi
    have hl : o.val.length = i.val := by simpa [secrets] using congrArg List.length h1
    have := s.2.1
    simp only [deal.Dealing.blank_loop.body, e, bind_tc_ok, zeroize.Zeroizing.new]
    step as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    simp only [secrets] at h1 ⊢
    rw [hr, List.map_append, h1, List.replicate_succ']
    rfl
  · rintro it it' o e h1
    simp only [deal.Dealing.blank_loop.body, e, bind_tc_ok]
    refine spec_of_eq rfl ⟨_, rfl, ?_⟩
    simpa [Dealing.blank, len] using h1

theorem knows_spec {d D} (h : IsDealing d D) (i me : Usize) (hi : i.val < D.entries.length) (hm : me.val < 32) :
    deal.Dealing.knows d i me ⦃ b => (b = true ↔ D.entries[i.val]!.Knows me.val) ⦄ := by
  obtain ⟨-, -, -, e⟩ := h
  have e : D.entries = d.entries.val.map .of := by rw [e]
  have hi' : i.val < d.entries.val.length := by simpa [e] using hi
  unfold deal.Dealing.knows
  step as ⟨x, hx⟩
  rw [show D.entries[i.val]! = Entry.of x by simp [e, hi', hx]]
  simp only [Entry.Knows, Entry.of]
  cases x.owner with
  | Dealer j b a => simp [Owner.of, UScalar.eq_equiv]
  | Outside U =>
    simp only [Owner.of, lift, bind_tc_ok]
    step as ⟨y, hy, _⟩
    simp [UScalar.eq_equiv, hy, Nat.testBit, Nat.and_comm]

end Refine.Yedoma.Deal
