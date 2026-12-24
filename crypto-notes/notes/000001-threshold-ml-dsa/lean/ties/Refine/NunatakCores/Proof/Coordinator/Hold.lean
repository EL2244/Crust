import Refine.NunatakCores.Proof.Coordinator.Lists
/-! # One item at the pass of a batch -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

/-- g of the first entry with this index. -/
def gAt (l : List (Usize × alloc.vec.Vec U8)) (i : ℕ) : Bytes := ((l.find? (·.1.val = i)).map (bytes ·.2.val)).getD []
/-- An entry after its g was taken. -/
def emptied (i : Usize) (x : Usize × alloc.vec.Vec U8) : Usize × alloc.vec.Vec U8 := if x.1 = i then (x.1, alloc.vec.Vec.new U8) else x
theorem emptied_fst (i : Usize) (x) : (emptied i x).1 = x.1 := by unfold emptied; split <;> rfl
theorem gAt_emptied (l) (j : Usize) {i : ℕ} (h : i ≠ j.val) : gAt (l.map (emptied j)) i = gAt l i := by
  unfold gAt
  rw [List.find?_map]
  have : (fun x : Usize × alloc.vec.Vec U8 => decide (x.1.val = i)) ∘ emptied j = fun x => decide (x.1.val = i) := by
    funext x; simp [emptied_fst]
  rw [this]
  cases e : l.find? fun x => decide (x.1.val = i) with
  | none => rfl
  | some x =>
    have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    have c : x.1 ≠ j := fun c => h (by rw [← this, c])
    simp [emptied, c]

theorem rounding_spec (seen : Slice (Usize × alloc.vec.Vec U8)) (index : Usize) (nd : (seen.val.map (·.1)).Nodup) :
    coordinator.rounding seen index ⦃ g seen' => bytes g.val = gAt seen.val index.val ∧ seen'.val = seen.val.map (emptied index) ⦄ := by
  unfold coordinator.rounding coordinator.rounding_loop
  refine index_loop _ (fun k (x : Slice (Usize × alloc.vec.Vec U8) × alloc.vec.Vec U8) =>
    bytes x.2.val = gAt (seen.val.take k) index.val ∧ x.1.val = (seen.val.take k).map (emptied index) ++ seen.val.drop k)
    _ _ _ _ (by simp) (by simp [gAt]) ?_ ?_
  · rintro i it it' ⟨x, g⟩ hi e ⟨h1, h2⟩
    have hi : i.val < seen.val.length := by simpa using hi
    dsimp only at h1 h2
    have hl : x.val.length = seen.val.length := by rw [h2]; simp; omega
    have hx : x.val[i.val]'(by omega) = seen.val[i.val] := by
      simp only [h2]; rw [List.getElem_append_right (by simp)]; simp [Nat.min_eq_left hi.le]
    have ht : seen.val.take (i.val + 1) = seen.val.take i.val ++ [seen.val[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have hd : seen.val.drop i.val = seen.val[i.val] :: seen.val.drop (i.val + 1) := List.drop_eq_getElem_cons hi
    simp only [coordinator.rounding_loop.body, e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    rw [hx] at hab
    split
    · rename_i c
      step as ⟨a', b', back, h3, h4⟩
      rw [hx] at h3
      simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      have ha : seen.val[i.val].1 = index := by rw [← hab, c]
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · have none : (seen.val.take i.val).find? (fun x => decide (x.1.val = index.val)) = none := by
          rw [List.find?_eq_none]
          intro y hy
          simp only [decide_eq_true_eq]
          intro c'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          simp only [List.length_take] at hj
          have := (List.nodup_iff_injective_getElem.1 nd) (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨i.val, by simpa using hi⟩)
            (by simp only [List.getElem_map]; rw [ha]; simp only [List.getElem_take] at c'; exact UScalar.eq_of_val_eq c')
          simp at this; omega
        rw [ht, gAt, List.find?_append, none]
        have ha' : a' = index := by rw [← ha, ← h3]
        simp [ha', ← h3]
      · have ha' : a' = index := by rw [← ha, ← h3]
        rw [h4, ht]
        simp only [Slice.set_val_eq, h2, hd, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        rw [List.set_append_right _ _ (by simp)]
        simp [Nat.min_eq_left hi.le, emptied, ha', ← h3]
    · rename_i c
      have ha : seen.val[i.val].1 ≠ index := by rw [← hab]; exact c
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [ht, gAt, List.find?_append]
        have : ¬ seen.val[i.val].1.val = index.val := fun c => ha (UScalar.eq_of_val_eq c)
        simpa [this, gAt] using h1
      · rw [ht, h2, hd, List.map_append, List.append_assoc]
        simp only [List.map_cons, List.map_nil, emptied, if_neg ha, List.cons_append, List.nil_append]
  · rintro it it' ⟨x, g⟩ e ⟨h1, h2⟩
    simp only [coordinator.rounding_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa using And.intro h1 h2

/-- Board.hold on the items and the spent names alone. -/
def holdP (rid digest : Bytes) (G : ℕ → Bytes) (k : ℕ) (void : Bool) (P : List Known × List Ident) (x : (Option Ident × Ident) × ℕ) :
    List Known × List Ident :=
  let l := if x.1.1 = none then P.1 ++ [⟨x.1.2, rid, x.2, G x.1.2.2, .free⟩] else P.1
  if void ∧ 0 < x.2 then taken l P.2 x.1.2
  else ((placeOf l x.1.2).elim l fun i => l.modify i fun h => { h with state := if void then .free else .bound (digest, k) }, P.2)

theorem hold_eq (rid : Bytes) (s : items.Seen) (k : ℕ) (void : Bool) (b : Board) (x) : Board.hold rid s k void b x =
    { b with items := (holdP rid (bytes s.digest.val) (gAt s.g.val) k void (b.items, b.spent) x).1,
             spent := (holdP rid (bytes s.digest.val) (gAt s.g.val) k void (b.items, b.spent) x).2 } := by
  unfold Board.hold holdP gAt
  dsimp only
  by_cases c : void ∧ 0 < x.2
  · rw [if_pos c, if_pos c, spend_eq]
    split <;> rfl
  · rw [if_neg c, if_neg c]
    split
    · dsimp only; cases placeOf _ _ <;> rfl
    · cases placeOf _ _ <;> rfl
theorem foldl_hold (rid : Bytes) (s : items.Seen) (k : ℕ) (void : Bool) (L) (b : Board) : List.foldl (Board.hold rid s k void) b L =
    { b with items := (L.foldl (holdP rid (bytes s.digest.val) (gAt s.g.val) k void) (b.items, b.spent)).1,
             spent := (L.foldl (holdP rid (bytes s.digest.val) (gAt s.g.val) k void) (b.items, b.spent)).2 } := by
  induction L generalizing b with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih, hold_eq]; rfl

/-- P' has at most n entries more than P, no fewer spent names, and parts up to m if P has. -/
def Grows (m n : ℕ) (P P' : List Known × List Ident) : Prop :=
  P'.1.length + P'.2.length ≤ P.1.length + P.2.length + n ∧ P.2.length ≤ P'.2.length ∧ ((∀ h ∈ P.1, h.part ≤ m) → ∀ h ∈ P'.1, h.part ≤ m)
theorem Grows.refl (m P) : Grows m 0 P P := ⟨le_rfl, le_rfl, id⟩
theorem Grows.trans {m a b P Q R} (h : Grows m a P Q) (h' : Grows m b Q R) : Grows m (a + b) P R :=
  ⟨by have := h.1; have := h'.1; omega, h.2.1.trans h'.2.1, fun x => h'.2.2 (h.2.2 x)⟩
theorem holdP_grows (rid digest G k void P x) {m : ℕ} (hx : x.2 ≤ m) : Grows m 1 P (holdP rid digest G k void P x) := by
  unfold holdP
  generalize hl : (if x.1.1 = none then P.1 ++ [(⟨x.1.2, rid, x.2, G x.1.2.2, .free⟩ : Known)] else P.1) = l
  have h1 : l.length ≤ P.1.length + 1 := by rw [← hl]; split <;> simp
  have h2 : (∀ h ∈ P.1, h.part ≤ m) → ∀ h ∈ l, h.part ≤ m := by
    intro a h mem
    rw [← hl] at mem
    split at mem
    · rcases List.mem_append.1 mem with c | c
      · exact a h c
      · rw [List.mem_singleton.1 c]; exact hx
    · exact a h mem
  dsimp only
  split
  · have := taken_length l P.2 x.1.2
    exact ⟨by omega, this.2, fun a h mem => h2 a h (taken_mem mem)⟩
  · cases placeOf l x.1.2 with
    | none => exact ⟨by simp; omega, le_rfl, h2⟩
    | some i =>
      refine ⟨by simp; omega, le_rfl, fun a h mem => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      simp only [Option.elim, List.length_modify] at hj
      simp only [Option.elim, List.getElem_modify]
      have := h2 a _ (List.getElem_mem hj)
      split <;> exact this

theorem known_set (l : Items) (i : Usize) (hi : i.val < l.val.length) (st : pool.State) :
    (l.val.set i.val { l.val[i.val] with state := st }).map known = (l.val.map known).modify i.val fun h => { h with state := stand st } := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map, List.getElem_set, List.getElem_modify]
  split
  · subst_vars; rfl
  · rfl

theorem hold_spec (l : Items) (spent : Names) (w : coordinator.Work) (s : items.Seen) (k part : Usize) (G : ℕ → Bytes)
    (hk : k.val < w.order.attempts.val.length) (hk' : k.val < s.attempts.val.length) (hk64 : k.val < 64)
    (hp : part.val < w.order.attempts.val[k.val].val.length) (hp7 : w.order.attempts.val[k.val].val.length ≤ 7)
    (nd : (s.g.val.map (·.1)).Nodup) (hl : l.val.length + spent.val.length + 1 < Usize.max)
    (hG : gAt s.g.val (k.val * w.order.attempts.val[k.val].val.length + part.val) = G (k.val * w.order.attempts.val[k.val].val.length + part.val)) :
    coordinator.hold l spent w s k part ⦃ x l' spent' s' =>
      let old := w.order.attempts.val[k.val].val[part.val].map nameId
      nameId x = old.getD (bytes s.digest.val, k.val * w.order.attempts.val[k.val].val.length + part.val) ∧
      (l'.val.map known, spent'.val.map nameId) = holdP (bytes w.rid.val) (bytes s.digest.val) G k.val s.attempts.val[k.val].1
        (l.val.map known, spent.val.map nameId) ((old, nameId x), part.val) ∧
      s'.digest = s.digest ∧ s'.attempts = s.attempts ∧ s'.g.val.map (·.1) = s.g.val.map (·.1) ∧
      ∀ i, i ≠ k.val * w.order.attempts.val[k.val].val.length + part.val → gAt s'.g.val i = gAt s.g.val i ⦄ := by
  have := @usize_big
  unfold coordinator.hold
  step as ⟨v, hv⟩
  step as ⟨void, d, hvoid⟩
  step as ⟨v1, hv1⟩
  subst hv1
  step as ⟨old, hold⟩
  have hlen : (alloc.vec.Vec.len v).val = w.order.attempts.val[k.val].val.length := by simp [hv]
  have hmul : k.val * w.order.attempts.val[k.val].val.length ≤ 64 * 7 := Nat.mul_le_mul hk64.le hp7
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = k.val * w.order.attempts.val[k.val].val.length + part.val := by rw [hi1, hi, hlen]
  have hvoid' : s.attempts.val[k.val].1 = void := by rw [← hvoid]
  simp only [lift, bind_tc_ok]
  rw [← hold, hvoid', ← hi1]
  rw [← hi1] at hG
  refine spec_bind (Pₘ := fun r => nameId r.2.2 = (old.map nameId).getD (bytes s.digest.val, i1.val) ∧ r.1.val.length ≤ l.val.length + 1 ∧
    r.1.val.map known = (if old.map nameId = none then l.val.map known ++ [⟨nameId r.2.2, bytes w.rid.val, part.val, G (nameId r.2.2).2, .free⟩]
      else l.val.map known) ∧ r.2.1.val.map (·.1) = s.g.val.map (·.1) ∧ ∀ i, i ≠ i1.val → gAt r.2.1.val i = gAt s.g.val i) ?_ ?_
  · cases old with
    | some y => exact (spec_ok _).2 ⟨rfl, by simp, by simp, rfl, fun _ _ => rfl⟩
    | none =>
      simp only [Option.isNone_none, if_true, alloc.vec.Vec.deref_mut, core.option.Option.unwrap_or]
      step with rounding_spec _ _ nd as ⟨g, s1, h1, h2⟩
      step as ⟨l3, h3⟩
      refine ⟨rfl, by simp [h3], ?_, ?_, fun i hi => ?_⟩
      · simp only [h3, List.map_append, List.map_cons, List.map_nil, Option.map_none, if_true, known, nameId, stand, h1, ← hG]
        rfl
      · show s1.val.map _ = _
        rw [h2, List.map_map]
        exact List.map_congr_left fun x _ => emptied_fst _ x
      · show gAt s1.val i = _
        rw [h2]; exact gAt_emptied _ _ hi
  · rintro ⟨l2, g2, x⟩ ⟨h0, h1, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4 ⊢
    have fin : ∀ (l' : Items) (st : pool.State), ¬ (void = true ∧ 0 < part.val) →
        stand st = (if void then .free else .bound (bytes s.digest.val, k.val)) →
        l'.val.map known = ((placeOf (l2.val.map known) (nameId x)).elim (l2.val.map known) fun i =>
          (l2.val.map known).modify i fun h => { h with state := stand st }) →
        (l'.val.map known, spent.val.map nameId) = holdP (bytes w.rid.val) (bytes s.digest.val) G k.val void
          (l.val.map known, spent.val.map nameId) ((old.map nameId, nameId x), part.val) := by
      intro l' st c e e'
      unfold holdP
      dsimp only
      rw [if_neg c, ← h2, e', e]
    split
    · rename_i cv
      split
      · rename_i cp
        step as ⟨l3, sp, h5⟩
        refine ⟨h0, ?_, h3, h4⟩
        unfold holdP
        dsimp only
        rw [if_pos ⟨cv, by simpa using cp⟩, ← h2, h5]
      · rename_i cp
        step as ⟨o, h5, h6⟩
        simp only [deref_val] at h5 h6
        cases o with
        | none => exact (spec_ok _).2 ⟨h0, fin l2 .Free (by simp at cp; simp [cp]) (by simp [cv, stand]) (by rw [← h5]; rfl), rfl, rfl, h3, h4⟩
        | some i =>
          have hi := h6 i rfl
          step as ⟨h, back, h7, h8⟩
          refine ⟨h0, fin _ .Free (by simp at cp; simp [cp]) (by simp [cv, stand]) ?_, h3, h4⟩
          rw [← h5, h8, h7, alloc.vec.Vec.set_val_eq]
          exact known_set l2 i hi _
    · rename_i cv
      step as ⟨o, h5, h6⟩
      simp only [deref_val] at h5 h6
      cases o with
      | none => exact (spec_ok _).2 ⟨h0, fin l2 (.Bound s.digest k) (by simp [cv]) (by simp [cv, stand]) (by rw [← h5]; rfl), rfl, rfl, h3, h4⟩
      | some i =>
        have hi := h6 i rfl
        step as ⟨h, back, h7, h8⟩
        refine ⟨h0, fin _ (.Bound s.digest k) (by simp [cv]) (by simp [cv, stand]) ?_, h3, h4⟩
        rw [← h5, h8, h7, alloc.vec.Vec.set_val_eq]
        exact known_set l2 i hi _

end Refine.NunatakCores.Proof.Coord
