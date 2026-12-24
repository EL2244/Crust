import Refine.SeedEngine.Proof.Check.ResiduesWhole
/-! # The fold of groups of residues -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

abbrev Table := Array (Array U32 8#usize) 11#usize
def Table.at (t : Table) (a m : ℕ) : U32 := (t.val[a]!).val[m]!

theorem repeat_at {α : Type} [Inhabited α] (n : Usize) (z : α) {i : ℕ} (h : i < n.val) : (Array.repeat n z).val[i]! = z := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]

theorem column_spec (left right : Table) (m : Usize) (u v : fq.F) (hm : m.val < 8) :
    fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0 ⟨0#usize, fq.DEGREE⟩ left right m u v ⦃ l r => ∀ a < 11, ∀ k,
      Table.at l a k = (if k = m.val then u.val[a]! else left.at a k) ∧ Table.at r a k = if k = m.val then v.val[a]! else right.at a k ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0
  have d := degree_val
  refine index_loop _ (fun n (t : Table × Table × fq.F × fq.F) => t.2.2 = (u, v) ∧ ∀ a k,
    t.1.at a k = (if a < n ∧ k = m.val then u.val[a]! else left.at a k) ∧ t.2.1.at a k = if a < n ∧ k = m.val then v.val[a]! else right.at a k)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨l, r, _⟩ hi e ⟨rfl, h⟩
    have hi : i.val < (11#usize).val := by rw [d] at hi; exact hi
    have put : ∀ (t t0 : Table) (c : fq.F), (∀ a k, t.at a k = if a < i.val ∧ k = m.val then c.val[a]! else t0.at a k) →
        ∀ a k, Table.at (t.set i ((t.val[i.val]'(by simpa using hi)).set m c.val[i.val]!)) a k =
          if a < i.val + 1 ∧ k = m.val then c.val[a]! else t0.at a k := fun t t0 c h a k => by
      have := h a k
      unfold Table.at at this ⊢
      by_cases c1 : i.val = a
      · subst c1
        rw [set_same _ _ _ hi]
        by_cases c2 : m.val = k
        · subst c2; rw [set_same _ _ _ hm, if_pos ⟨by omega, rfl⟩]
        · rw [set_other _ _ _ c2, ← getElem!_pos t.val, this, if_neg (by omega), if_neg (by omega)]
      · rw [set_other _ _ _ c1, this]; exact if_congr (by omega) rfl rfl
    simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec u i hi) fun _ e1 => spec_bind (at_spec v i hi) fun _ e2 => ?_
    refine spec_bind (Array.index_mut_usize_spec l i (by simpa using hi)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (Array.update_spec _ m _ (by simpa using hm)) fun _ e3 => ?_
    refine spec_bind (Array.index_mut_usize_spec r i (by simpa using hi)) ?_
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    refine spec_bind (Array.update_spec _ m _ (by simpa using hm)) fun _ e4 => ?_
    subst e1 e2 e3 e4
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun a k => ⟨put l left u (fun a k => (h a k).1) a k, put r right v (fun a k => (h a k).2) a k⟩⟩
  · rintro it it' ⟨l, r, _⟩ e ⟨rfl, h⟩
    simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun a ha k => by simpa [d, ha] using h a k⟩

/-- The first k columns hold the terms X and the lanes Y, and the others zeros. -/
def Columns (X Y : ℕ → ℕ → F) (k : ℕ) (t : Array fq.Wrapped 8#usize × Table × Table) : Prop :=
  ∃ b : ℕ → fq.F, (∀ m < 8, IsWrapped t.1.val[m]! (b m)) ∧ ∀ a < 11, ∀ m < 8, (t.2.1.at a m).val < q ∧ (t.2.2.at a m).val < q ∧
    inF (res (t.2.1.at a m)) * genF ^ a * elF (b m) = (if m < k then X m a else 0) ∧ inF (res (t.2.2.at a m)) = if m < k then Y m a else 0
theorem red_row {t : Table} {a : ℕ} (h : ∀ m < 8, (t.at a m).val < q) : Red (t.val[a]!).val :=
  red_of fun m hm => h m (by simpa using hm)

theorem take_spec {X Y : ℕ → ℕ → F} {w left right} (h : Columns X Y 8 (w, left, right)) (plain : Array fq.Wrapped 8#usize) (c : ℕ → fq.F)
    (hc : ∀ m < 8, IsWrapped plain.val[m]! (c m)) (x y : alloc.vec.Vec fq.F) {xs ys} (hx : Are (fun a : fq.F => Red a.val) elF x.val xs)
    (hy : Are (fun a : fq.F => Red a.val) elF y.val ys) (lx : x.val.length + 11 ≤ Usize.max) (ly : y.val.length + 11 ≤ Usize.max) :
    fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1 ⟨0#usize, fq.DEGREE⟩ x y plain w left right ⦃ x' y' =>
      Are (fun a : fq.F => Red a.val) elF x'.val (xs ++ (List.range 11).map fun a => ∑ m ∈ range 8, X m a) ∧
      Are (fun a : fq.F => Red a.val) elF y'.val (ys ++ (List.range 11).map fun a => ∑ m ∈ range 8, elF (c m) * Y m a) ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1
  have d := degree_val
  obtain ⟨b, hb, h⟩ := h
  refine index_loop _ (fun k (t : alloc.vec.Vec fq.F × alloc.vec.Vec fq.F) =>
    Are (fun a : fq.F => Red a.val) elF t.1.val (xs ++ (List.range k).map fun a => ∑ m ∈ range 8, X m a) ∧
    Are (fun a : fq.F => Red a.val) elF t.2.val (ys ++ (List.range k).map fun a => ∑ m ∈ range 8, elF (c m) * Y m a))
    _ _ _ _ (by simp) ⟨by simpa using hx, by simpa using hy⟩ ?_ ?_
  · rintro a it it' ⟨u, v⟩ ha e ⟨h1, h2⟩
    have ha : a.val < 11 := d ▸ ha
    have l1 : u.val.length = x.val.length + a.val := by rw [hx.length]; simpa using h1.length
    have l2 : v.val.length = y.val.length + a.val := by rw [hy.length]; simpa using h2.length
    simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1.body, e, bind_tc_ok]
    refine spec_bind defaultSum_spec fun p hp => spec_bind defaultSum_spec fun r hr => spec_bind (at_spec left a ha) fun a1 e1 => ?_
    refine spec_bind (add_column_spec p a1 a w b hp (e1 ▸ red_row fun m hm => (h _ ha m hm).1) ha hb (by omega)) fun p1 hp1 => ?_
    refine spec_bind (at_spec right a ha) fun a2 e2 => ?_
    refine spec_bind (add_column_spec r a2 0#usize plain c hr (e2 ▸ red_row fun m hm => (h _ ha m hm).2.1) (by simp) hc (by omega)) fun r1 hr1 => ?_
    refine spec_bind (reduceF_spec p1 hp1) fun f hf => spec_bind (alloc.vec.Vec.push_spec u f (by omega)) fun u1 eu => ?_
    refine spec_bind (reduceF_spec r1 hr1) fun f' hf' => spec_bind (alloc.vec.Vec.push_spec v f' (by omega)) fun v1 ev => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [eu, List.range_succ, List.map_append, ← List.append_assoc]
      refine h1.push ⟨hf.1, ?_⟩
      rw [hf.2, zero_add, e1]
      exact sum_congr rfl fun m hm => by have := (h _ ha m (mem_range.1 hm)).2.2.1; rwa [if_pos (mem_range.1 hm)] at this
    · rw [ev, List.range_succ, List.map_append, ← List.append_assoc]
      refine h2.push ⟨hf'.1, ?_⟩
      rw [hf'.2, zero_add, e2]
      refine sum_congr rfl fun m hm => ?_
      have := (h _ ha m (mem_range.1 hm)).2.2.2
      rw [if_pos (mem_range.1 hm)] at this
      rw [← this, mul_comm]
      simp [Table.at]
  · rintro it it' ⟨u, v⟩ e h
    simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop1.body, e, bind_tc_ok]
    rw [d] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

section
variable (W : Words64) {P : Plan} {s : store.Store} {x : Mem} (hP : Check.All.Base P) (hs : Stands P s x) {g : check.Groups fq.F}
  (h : Ready checkF (fun a => Red a.val) P x g) (first : Slice fq.F) (h8 : first.val.length = 8) (hf : RedF first.val)
include W hP hs h h8 hf
theorem gather_spec (i here : Usize) (hh : here.val ≤ 8) (hi : ∀ m < here.val, m * g.size.val + i.val < g.entries.val.length) (w left right)
    (h0 : Columns (fun _ _ => 0) (fun _ _ => 0) 0 (w, left, right)) :
    fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0 ⟨0#usize, here⟩ s g.entries g.weights g.size first w left right i ⦃
      Columns (fun m a => (first.val.map elF).getD m 0 * (leftLanes checkF elF g x.points).getD (11 * (m * g.size.val + i.val) + a) 0)
        (fun m a => (rightLanes checkF g x.points).getD (11 * (m * g.size.val + i.val) + a) 0) here.val ⦄ := by
  unfold fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0
  refine index_loop _ (Columns (fun m a => (first.val.map elF).getD m 0 * (leftLanes checkF elF g x.points).getD (11 * (m * g.size.val + i.val) + a) 0)
    (fun m a => (rightLanes checkF g x.points).getD (11 * (m * g.size.val + i.val) + a) 0)) _ _ _ _ (by simp) (by simpa [Columns] using h0) ?_ ?_
  · rintro m it it' ⟨w, l, r⟩ hm e ⟨b, hb, hc⟩
    have hn := hi _ hm
    have := g.entries.property
    simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [e2] at e3
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ i3 (by show _ < g.entries.val.length; omega)) fun y ey => ?_
    have ey : y = g.entries.val[m.val * g.size.val + i.val] := by simp only [ey, e3]
    have my : y ∈ g.entries.val := ey ▸ List.getElem_mem hn
    obtain ⟨g1, g2, g3⟩ := h.grouped.entries y my
    refine spec_bind (lanes_spec W hP hs _ _ g1 (h.there y my).1) fun u hu => spec_bind (lanes_spec W hP hs _ _ g2 (h.there y my).2) fun v hv => ?_
    refine spec_bind (slice_is (are_self (good := fun a : fq.F => Red a.val) (el := elF) hf) m (by omega)) fun f1 h1 => ?_
    refine spec_bind (vec_is (are_self (good := fun a : fq.F => Red a.val) (el := elF) h.grouped.weights) y.weight g3) fun f2 h2 => ?_
    refine spec_bind (timesF_spec f1 f2 h1.1 h2.1) fun f3 h3 => spec_bind (wrapped_spec f3 h3.1) fun w1 hw1 => ?_
    refine spec_bind (Array.update_spec w m w1 (by simp; omega)) fun w2 ew => spec_bind (column_spec l r m u v (by omega)) ?_
    rintro ⟨l', r'⟩ hlr
    refine (spec_ok _).2 ⟨_, rfl, Function.update b m.val f3, fun k hk => ?_, fun a ha k hk => ?_⟩
    · by_cases c : m.val = k
      · subst c; rw [ew, set_same _ _ _ hk, Function.update_self]; exact hw1
      · rw [ew, set_other _ _ _ c, Function.update_of_ne (Ne.symm c)]; exact hb k hk
    · obtain ⟨c1, c2⟩ := hlr a ha k
      dsimp only at c1 c2 ⊢
      rw [c1, c2]
      by_cases c : k = m.val
      · subst c
        rw [if_pos rfl, if_pos rfl, if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _), Function.update_self, leftLanes_getD _ _ ha,
          rightLanes_getD _ _ ha, dif_pos hn, dif_pos hn, ← ey, hu.2 a ha, hv.2 a ha, h3.2, h1.2, h2.2]
        exact ⟨red_get hu.1 _, red_get hv.1 _, by ring, rfl⟩
      · rw [if_neg c, if_neg c, Function.update_of_ne c, if_congr (show k < m.val + 1 ↔ k < m.val by omega) rfl rfl,
          if_congr (show k < m.val + 1 ↔ k < m.val by omega) rfl rfl]
        exact hc a ha k hk
  · rintro it it' ⟨w, l, r⟩ e h
    simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem foldF (next : Slice fq.F) (u v : alloc.vec.Vec fq.F) (hu : u.val = []) (hv : v.val = []) :
    fq.F.Insts.Seed_engineCheckBig.fold P s g first next u v ⦃ u' v' =>
      Are (fun a : fq.F => Red a.val) elF u'.val (blend (first.val.map elF) (11 * g.size.val) (leftLanes checkF elF g x.points)) ∧
      Are (fun a : fq.F => Red a.val) elF v'.val (blend (first.val.map elF) (11 * g.size.val) (rightLanes checkF g x.points)) ⦄ := by
  have := umax W
  obtain ⟨hsz, hn⟩ := h.grouped.size
  rw [cap_eq] at hn
  have k1 := upto_le g.entries.val.length (b := 8) (by omega)
  have k2 := le_mul_upto g.entries.val.length (b := 8) (by omega)
  rw [← hsz] at k1 k2
  unfold fq.F.Insts.Seed_engineCheckBig.fold fq.F.Insts.Seed_engineCheckBig.fold_loop0
  refine spec_bind defaultWrapped_spec fun z _ => spec_bind defaultWrapped_spec fun z' hz' => ?_
  refine spec_bind (wraps _ first 8#usize _ hf (by simp) (by simp [h8]) fun _ _ => rfl) fun plain hp => ?_
  refine spec_bind (Pₘ := fun r => Are (fun a : fq.F => Red a.val) elF r.1.val (blend (first.val.map elF) (11 * g.size.val) (leftLanes checkF elF g x.points)) ∧
    Are (fun a : fq.F => Red a.val) elF r.2.1.val (blend (first.val.map elF) (11 * g.size.val) (rightLanes checkF g x.points))) ?_ ?_
  · unfold fq.F.Insts.Seed_engineCheckBig.fold_loop1
    refine index_loop _ (fun k (t : alloc.vec.Vec fq.F × alloc.vec.Vec fq.F × Array fq.Wrapped 8#usize × Table × Table) =>
      Are (fun a : fq.F => Red a.val) elF t.1.val ((List.range (11 * k)).map fun j => ∑ m ∈ range 8,
        (first.val.map elF).getD m 0 * (leftLanes checkF elF g x.points).getD (m * (11 * g.size.val) + j) 0) ∧
      Are (fun a : fq.F => Red a.val) elF t.2.1.val ((List.range (11 * k)).map fun j => ∑ m ∈ range 8,
        (first.val.map elF).getD m 0 * (rightLanes checkF g x.points).getD (m * (11 * g.size.val) + j) 0) ∧
      ∃ b : ℕ → fq.F, ∀ m < 8, IsWrapped t.2.2.1.val[m]! (b m)) _ _ _ _ (by simp)
      ⟨by simpa [hu] using are_nil, by simpa [hv] using are_nil, fun _ => fq.F.ZERO, fun m hm => by rw [repeat_at _ _ hm]; exact hz'⟩ ?_ ?_
    · rintro i it it' ⟨a, b, w, l, r⟩ hi e ⟨ha, hb, c, hc⟩
      dsimp only at ha hb hc
      simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1.body, e, bind_tc_ok]
      have le : g.entries.len.val = g.entries.val.length := by simp
      step as ⟨i3, e3⟩
      refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by omega)) fun here eh => ?_
      have eh : here.val = upto (g.entries.val.length - i.val) g.size.val := by rw [eh, e3, le]; rfl
      have m1 := le_mul_upto (g.entries.val.length - i.val) (b := g.size.val) (by omega)
      have m2 := mul_upto_lt (g.entries.val.length - i.val) (b := g.size.val) (by omega)
      rw [← eh] at m1 m2
      have zero : ∀ a < 11, ∀ m < 8, Table.at (Array.repeat 11#usize (Array.repeat 8#usize 0#u32)) a m = 0#u32 := fun a ha m hm => by
        rw [Table.at, repeat_at _ _ ha, repeat_at _ _ hm]
      refine spec_bind (gather_spec W hP hs h first h8 hf i here (eh ▸ upto_le_of (by omega) (by omega)) (fun m hm => ?_) w _ _
        ⟨c, hc, fun a ha m hm => by simp [zero a ha m hm, res, inF_zero]⟩) ?_
      · have : g.size.val * (m + 1) ≤ g.size.val * here.val := Nat.mul_le_mul_left _ hm
        rw [Nat.mul_succ, Nat.mul_comm] at this; omega
      rintro ⟨w', l', r'⟩ ⟨c', hc', hcol⟩
      have la : a.val.length = 11 * i.val := by simpa using ha.length
      have lb : b.val.length = 11 * i.val := by simpa using hb.length
      refine spec_bind (take_spec (X := fun m a => (first.val.map elF).getD m 0 * (leftLanes checkF elF g x.points).getD (11 * (m * g.size.val + i.val) + a) 0)
        (Y := fun m a => (rightLanes checkF g x.points).getD (11 * (m * g.size.val + i.val) + a) 0) ⟨c', hc', fun j hj m hm => ?_⟩
        plain _ hp a b ha hb (by omega) (by omega)) ?_
      · have := hcol j hj m hm
        rw [if_pos hm, if_pos hm]
        by_cases c : m < here.val
        · rwa [if_pos c, if_pos c] at this
        · have : g.size.val * here.val ≤ g.size.val * m := Nat.mul_le_mul_left _ (by omega)
          have past : ¬ m * g.size.val + i.val < g.entries.val.length := by rw [Nat.mul_comm]; omega
          dsimp only
          rw [leftLanes_getD _ _ hj, rightLanes_getD _ _ hj, dif_neg past, dif_neg past, mul_zero]
          simpa only [if_neg c] using hcol j hj m hm
      rintro ⟨a', b'⟩ ⟨ha', hb'⟩
      have idx : ∀ m j, m * (11 * g.size.val) + (11 * i.val + j) = 11 * (m * g.size.val + i.val) + j := fun m j => by ring
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, c', hc'⟩ <;> rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      · simpa only [Function.comp_def, idx] using ha'
      · convert hb' using 2
        refine List.map_congr_left fun j _ => sum_congr rfl fun m hm => ?_
        rw [idx, elsF_getD _ (h8 ▸ mem_range.1 hm)]
    · rintro it it' ⟨a, b, w, l, r⟩ e ⟨ha, hb, -⟩
      simp only [fq.F.Insts.Seed_engineCheckBig.fold_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [blend, List.length_map, h8]
      exact ⟨ha, hb⟩
  · rintro ⟨a, b, l, r⟩ h
    obtain ⟨_, e1⟩ := wipe_ok (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) wipe_words l
    obtain ⟨_, e2⟩ := wipe_ok (Array.Insts.ZeroizeZeroize 8#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) wipe_words r
    exact spec_bind (Pₘ := fun _ => True) (e1 ▸ (spec_ok _).2 trivial) fun _ _ =>
      spec_bind (Pₘ := fun _ => True) (e2 ▸ (spec_ok _).2 trivial) fun _ _ => (spec_ok _).2 h
end

end Refine.SeedEngine.Batch.Check.Proof
