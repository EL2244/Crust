import Refine.NunatakCores.Proof.Batch.Deal.Base
/-! # The points of new items -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
open Refine.Mldsa (add_spec sub_spec)

namespace Summed
theorem flat_const {α : Type} [Inhabited α] {P : ℕ} (g : ℕ → List α) (hg : ∀ x, (g x).length = P) (n : ℕ) :
    ((List.range n).flatMap g).length = n * P ∧ ∀ x < n, ∀ j < P, ((List.range n).flatMap g)[x * P + j]! = (g x)[j]! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, hg]; ring, fun x hx j hj => ?_⟩
    simp only [List.getElem!_eq_getElem?_getD] at ih ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
    · have : (x + 1) * P ≤ n * P := Nat.mul_le_mul_right _ h
      rw [List.getElem?_append_left (by rw [ih.1]; rw [Nat.succ_mul] at this; omega), ih.2 x h j hj]
    · rw [List.getElem?_append_right (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left]
/-- The places of the runs before run r. -/
def before (R : List (ℕ × ℕ)) (r : ℕ) : ℕ := ((R.take r).map (·.2)).sum
theorem before_succ {R : List (ℕ × ℕ)} {r : ℕ} (h : r < R.length) : before R (r + 1) = before R r + R[r].2 := by
  simp only [before, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
theorem before_le (R : List (ℕ × ℕ)) (r : ℕ) : before R r ≤ before R R.length := by
  rw [before, before, List.take_length]
  conv_rhs => rw [← List.take_append_drop r R]
  simp only [List.map_append, List.sum_append]; omega
theorem flat_runs {α : Type} [Inhabited α] (f : ℕ → ℕ → α) (R : List (ℕ × ℕ)) (k : ℕ) :
    ((R.zipIdx k).flatMap fun r => (List.range r.1.2).map (f r.2)).length = before R R.length ∧ ∀ r (h : r < R.length), ∀ o < R[r].2,
      ((R.zipIdx k).flatMap fun r => (List.range r.1.2).map (f r.2))[before R r + o]! = f (k + r) o := by
  induction R generalizing k with
  | nil => simp [before]
  | cons a R ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1)
    rw [List.zipIdx_cons, List.flatMap_cons]
    refine ⟨by rw [List.length_append, h1]; simp [before], fun r h o ho => ?_⟩
    simp only [List.getElem!_eq_getElem?_getD] at h2 ⊢
    cases r with
    | zero =>
      have ho' : o < a.2 := by simpa using ho
      rw [List.getElem?_append_left (by simpa [before] using ho')]
      simp [before, ho']
    | succ r =>
      have e : before (a :: R) (r + 1) = a.2 + before R r := by simp [before]
      rw [e, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, Nat.add_assoc, Nat.add_sub_cancel_left]
      rw [h2 r (by simpa using h) o (by simpa using ho)]
      congr 1; omega
/-- Line r at lane l, and all lines by place. -/
def lineAt (row : ℕ → List ℤ) (ξ : List (List Fq)) (i r l : ℕ) : Fq := ∑ d ∈ Finset.range i, ((row r)[d]! : Fq) * (ξ[d]!)[l]!
def linesOf (row : ℕ → List ℤ) (R : List (ℕ × ℕ)) (n G : ℕ) (ξ : List (List Fq)) : List Fq :=
  (List.range n).flatMap fun x => R.zipIdx.flatMap fun r => (List.range r.1.2).map fun o => lineAt row ξ ξ.length r.2 (x * G + o)
theorem linesOf_at (row : ℕ → List ℤ) (R : List (ℕ × ℕ)) (n G : ℕ) (ξ : List (List Fq)) :
    (linesOf row R n G ξ).length = n * before R R.length ∧ ∀ x < n, ∀ r (h : r < R.length), ∀ o < R[r].2,
      (linesOf row R n G ξ)[x * before R R.length + (before R r + o)]! = lineAt row ξ ξ.length r (x * G + o) := by
  have a := flat_const (fun x => R.zipIdx.flatMap fun r => (List.range r.1.2).map fun o => lineAt row ξ ξ.length r.2 (x * G + o))
    (fun x => (flat_runs (fun r o => lineAt row ξ ξ.length r (x * G + o)) R 0).1) n
  refine ⟨a.1, fun x hx r h o ho => ?_⟩
  have := before_succ h
  have := before_le R (r + 1)
  rw [linesOf, a.2 x hx _ (by omega), (flat_runs (fun r o => lineAt row ξ ξ.length r (x * G + o)) R 0).2 r h o ho, Nat.zero_add]

theorem red_in {l : List U32} (h : Red l) (i : ℕ) : (l[i]!).val < q := getD_prop (P := fun a : U32 => a.val < q) (by decide) h i
theorem set_at {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (v : α) (h : i < l.length) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases c : j = i
  · subst c; simp [h]
  · rw [if_neg (Ne.symm c), if_neg c]
theorem red_of {l : List U32} (h : ∀ i < l.length, (l[i]!).val < q) : Red l := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  rw [← getElem!_pos l i hi]; exact h i hi
theorem res_at (l : List U32) (i : ℕ) : (l.map res)[i]! = res l[i]! := by
  by_cases h : i < l.length
  · rw [getElem!_pos l i h, getElem!_pos _ i (by simpa using h), List.getElem_map]
  · rw [getElem!_neg l i h, getElem!_neg _ i (by simpa using h)]; rfl

/-- Adds or subtracts one summand on the first k lanes. -/
theorem sign_loop (line : zeroize.Zeroizing (alloc.vec.Vec U32)) (xi : Slice U32) (sign : I32) (k : Usize) (hk : k.val ≤ line.val.val.length)
    (hx : k.val ≤ xi.val.length) (r1 : Red line.val.val) (r2 : Red xi.val) :
    batch.summed_loop0_loop0_loop0 ⟨0#usize, k⟩ line xi sign ⦃ z => z.val.val.length = line.val.val.length ∧ Red z.val.val ∧
      ∀ l, res z.val.val[l]! = res line.val.val[l]! + if l < k.val then (if 0 < sign.val then 1 else -1) * res xi.val[l]! else 0 ⦄ := by
  unfold batch.summed_loop0_loop0_loop0
  refine index_loop _ (fun i (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => z.val.val.length = line.val.val.length ∧ Red z.val.val ∧
    ∀ l, res z.val.val[l]! = res line.val.val[l]! + if l < i then (if 0 < sign.val then 1 else -1) * res xi.val[l]! else 0) _ _ _ _ (by simp)
    ⟨rfl, r1, by simp⟩ ?_ ?_
  · rintro i it it' z hi e ⟨h1, h2, h3⟩
    simp only [batch.summed_loop0_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    have hz : i.val < z.val.val.length := by omega
    have hx' : i.val < xi.val.length := by omega
    have a1 := h2 _ (List.getElem_mem hz)
    have a2 := r2 _ (List.getElem_mem hx')
    have key : (if sign > 0#i32 then (do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) z.val i
          let i2 ← Slice.index_usize xi i
          mldsa.ring.add i1 i2) else (do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) z.val i
          let i2 ← Slice.index_usize xi i
          mldsa.ring.sub i1 i2)) ⦃ v => v.val < q ∧ res v = res z.val.val[i.val]! + (if 0 < sign.val then 1 else -1) * res xi.val[i.val]! ⦄ := by
      rw [getElem!_pos z.val.val _ hz, getElem!_pos xi.val _ hx']
      split
      · rename_i s
        have s' : 0 < sign.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨c, hc⟩
        subst ha hc
        exact spec_mono (add_spec _ _ a1 a2) fun v hv => ⟨hv.1, by rw [if_pos s', one_mul]; exact hv.2⟩
      · rename_i s
        have s' : ¬ 0 < sign.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨c, hc⟩
        subst ha hc
        exact spec_mono (sub_spec _ _ a1 a2) fun v hv => ⟨hv.1, by rw [if_neg s', neg_one_mul, ← sub_eq_add_neg]; exact hv.2⟩
    refine spec_bind key fun v ⟨v1, v2⟩ => ?_
    step as ⟨u, back, hu, hb⟩
    have eb : (back v).val = z.val.val.set i.val v := by rw [hb]; simp
    refine ⟨_, rfl, by simp [eb, h1], ?_, fun l => ?_⟩
    · rw [eb]; intro a ha
      rcases List.mem_or_eq_of_mem_set ha with h | h
      · exact h2 a h
      · exact h ▸ v1
    · dsimp only
      rw [eb]
      by_cases c : l = i.val
      · subst c
        rw [set_at _ _ _ _ hz, if_pos rfl, v2, h3, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero]
      · rw [set_at _ _ _ _ hz, if_neg c, h3]
        congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' z e h
    simp only [batch.summed_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- One line on all lanes. -/
theorem line_loop (L : Live r x) {ξ : List (List Fq)} (row : ℕ → List ℤ) (v : alloc.vec.Vec Usize) (m : alloc.vec.Vec (alloc.vec.Vec I32))
    (lanes k : Usize) (line : zeroize.Zeroizing (alloc.vec.Vec U32)) (h : (nats v.val).mapM (points x · lanes.val) = .ok ξ)
    (hk : k.val < m.val.length) (hm : ints m.val[k.val].val = row k.val) (hl : v.val.length ≤ (row k.val).length)
    (h1 : ∀ a ∈ row k.val, |a| ≤ 1) (h0 : line.val.val = List.replicate lanes.val 0#u32) :
    batch.summed_loop0_loop0 ⟨0#usize, v.len⟩ r v m lanes k line ⦃ z => z.val.val.length = lanes.val ∧ Red z.val.val ∧
      ∀ l < lanes.val, res z.val.val[l]! = lineAt row ξ ξ.length k.val l ⦄ := by
  obtain ⟨e1, e2⟩ := mapM_ok h
  have lv : (nats v.val).length = v.val.length := by simp [nats]
  have lm : m.val[k.val].val.length = (row k.val).length := by rw [← hm]; simp [ints]
  unfold batch.summed_loop0_loop0
  refine index_loop _ (fun i (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => z.val.val.length = lanes.val ∧ Red z.val.val ∧
    ∀ l < lanes.val, res z.val.val[l]! = lineAt row ξ i k.val l) _ _ _ _ (by simp) ⟨by simp [h0], ?_, fun l hl => ?_⟩ ?_ ?_
  · rw [h0]; intro a ha; rw [List.eq_of_mem_replicate ha]; decide
  · rw [h0, getElem!_pos _ l (by simpa using hl)]; simp [lineAt, res]
  · rintro i it it' z hi e ⟨a1, a2, a3⟩
    have hi' : i.val < v.val.length := by simpa using hi
    simp only [batch.summed_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    have ew := e2 i.val (by omega)
    rw [nats_at _ _ hi', ← hw] at ew
    refine spec_bind (points_spec L w ew) fun xi ⟨⟨x1, x2⟩, x3⟩ => ?_
    step as ⟨c, hc⟩
    subst hc
    step as ⟨sign, hs⟩
    have es : sign.val = (row k.val)[i.val]! := by
      rw [← hm, getElem!_pos _ _ (by simp [ints]; omega), hs]; simp [ints]
    have b1 := h1 _ (show (row k.val)[i.val]! ∈ row k.val by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    have key : (if sign = 0#i32 then ok 0#usize else ok lanes : Result Usize) ⦃ n => n.val = if sign.val = 0 then 0 else lanes.val ⦄ := by
      split
      · rename_i s; subst s; simp
      · rename_i s
        have : sign.val ≠ 0 := fun t => s (by scalar_tac)
        simp [this]
    refine spec_bind key fun n hn => ?_
    have n1 : n.val ≤ lanes.val := by rw [hn]; split <;> omega
    refine spec_bind (sign_loop z xi sign n (by omega) (by omega) a2 x1) fun z' ⟨z1, z2, z3⟩ => ?_
    refine ⟨_, rfl, by omega, z2, fun l hl => ?_⟩
    rw [z3, a3 l hl, lineAt, lineAt, Finset.sum_range_succ, ← x2, res_at, ← es, hn]
    rw [← es, abs_le] at b1
    congr 1
    rcases show sign.val = -1 ∨ sign.val = 0 ∨ sign.val = 1 by omega with s | s | s <;> simp [s, hl]
  · rintro it it' z e ⟨a1, a2, a3⟩
    simp only [batch.summed_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, a2, by rw [e1, lv]; simpa using a3⟩

/-- Copies a line to its run in each item. -/
theorem copy_loop (P G t k n : Usize) (runs : alloc.vec.Vec (Usize × Usize)) (out line : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hk : k.val < runs.val.length) (h1 : t.val + runs.val[k.val].2.val ≤ P.val) (h2 : runs.val[k.val].2.val ≤ G.val)
    (ho : out.val.val.length = n.val * P.val) (hl : line.val.val.length = n.val * G.val) :
    batch.summed_loop0_loop1 ⟨0#usize, n⟩ P G runs t out k line ⦃ z => z.val.val.length = out.val.val.length ∧ ∀ j < out.val.val.length,
      z.val.val[j]! = if t.val ≤ j % P.val ∧ j % P.val < t.val + runs.val[k.val].2.val then line.val.val[j / P.val * G.val + (j % P.val - t.val)]!
        else out.val.val[j]! ⦄ := by
  have la := out.val.property
  have lp := line.val.property
  unfold batch.summed_loop0_loop1
  refine index_loop _ (fun i (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => z.val.val.length = out.val.val.length ∧ ∀ j < out.val.val.length,
    z.val.val[j]! = if j / P.val < i ∧ t.val ≤ j % P.val ∧ j % P.val < t.val + runs.val[k.val].2.val then
      line.val.val[j / P.val * G.val + (j % P.val - t.val)]! else out.val.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨ly, h⟩
    have b1 : (i.val + 1) * P.val ≤ n.val * P.val := Nat.mul_le_mul_right _ hi
    have b2 : (i.val + 1) * G.val ≤ n.val * G.val := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at b1 b2
    simp only [batch.summed_loop0_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, back, s1, s2, s3⟩
    step as ⟨z1, z2, hz⟩
    obtain rfl : z2 = runs.val[k.val].2 := congrArg Prod.snd hz
    have ls : runs.val[k.val].2.val ≤ s.length := by rw [s2, alloc.vec.Vec.length]; omega
    step as ⟨u, back1, u1, u2, u3⟩
    step as ⟨i5, hi5⟩
    step as ⟨w, w1, w2⟩
    step as ⟨a1, a2, ha⟩
    obtain rfl : a2 = runs.val[k.val].2 := congrArg Prod.snd ha
    have lw : runs.val[k.val].2.val ≤ w.length := by rw [w2, alloc.vec.Vec.length]; omega
    step as ⟨v, v1, v2⟩
    have lv : v.val.length = runs.val[k.val].2.val := by have : v.val.length = _ := v2; omega
    have ls' : s.val.length = y.val.val.length - i2.val := s2
    have lw' : w.val.length = line.val.val.length - i5.val := w2
    have : u.length = v.length := by rw [u2, v2]
    step as ⟨c, hc'⟩
    refine ⟨_, rfl, by simp [s3, ly], fun j hj => ?_⟩
    dsimp only
    have dm := Nat.div_add_mod j P.val
    have hP : 0 < P.val := Nat.pos_of_ne_zero fun z => by rw [z] at ho; omega
    have ml := Nat.mod_lt j hP
    rw [s3, u3, hc']
    by_cases c1 : i2.val ≤ j ∧ j < i2.val + runs.val[k.val].2.val
    · have d1 : j / P.val = i.val := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
      have d2 : j % P.val = t.val + (j - i2.val) := by rw [d1, Nat.mul_comm] at dm; omega
      rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), List.getElem!_setSlice!_middle _ _ _ _ (by omega), v1,
        List.getElem!_slice _ _ _ _ (by omega), if_pos ⟨by omega, by omega, by omega⟩, d1, d2, w1]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
      congr 2; omega
    · have e7 : ((y.val.val.setSlice! i2.val (s.val.setSlice! 0 v.val)))[j]! = y.val.val[j]! := by
        by_cases c2 : j < i2.val
        · rw [List.getElem!_setSlice!_same _ _ _ _ (.inl c2)]
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), List.getElem!_setSlice!_same _ _ _ _ (by omega), s1]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
          congr 2; omega
      rw [e7, h j hj]
      refine if_congr ⟨fun z => ⟨by omega, z.2⟩, fun z => ⟨?_, z.2⟩⟩ rfl rfl
      by_contra d
      have d1 : j / P.val = i.val := by omega
      rw [d1, Nat.mul_comm] at dm
      omega
  · rintro it it' y e ⟨ly, h⟩
    simp only [batch.summed_loop0_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, ly, fun j hj => ?_⟩
    rw [h j hj]
    exact if_congr (and_iff_right (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega))) rfl rfl

end Summed
open Summed

/-- summed under any chain whose matrix has one row for each run, with entries -1, 0 and 1. -/
theorem summed_of (L : Live r x) (p : Profile) (F : Fresh) (v : alloc.vec.Vec (Usize × Usize)) (row : ℕ → List ℤ) {n : ℕ} {ξ : List (List Fq)}
    (hm : Profile.chain p ⦃ c => profile.Chain.matrix c ⦃ m _ => m.val.length = v.val.length ∧
      ∀ k (h : k < m.val.length), ints m.val[k].val = row k ⦄ ⦄)
    (hr : ∀ k < v.val.length, F.xi.val.length ≤ (row k).length ∧ ∀ a ∈ row k, |a| ≤ 1) (hx : 0 < F.xi.val.length)
    (hP : F.places.val = before (pairs v) (pairs v).length) (hG : 0 < F.groups.val ∧ ∀ a ∈ pairs v, a.2 ≤ F.groups.val)
    (hn : n * F.places.val < 2 ^ 32) (h : (nats F.xi.val).mapM (points x · (n * F.groups.val)) = .ok ξ) :
    batch.summed r p F v ⦃ z => HoldsQ z.val.val (linesOf row (pairs v) n F.groups.val ξ) ∧ z.val.val.length = n * F.places.val ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max L.W
  obtain ⟨t1, t2⟩ := linesOf_at row (pairs v) n F.groups.val ξ
  rw [← hP] at t1 t2
  unfold batch.summed
  refine spec_bind hm fun c hc => spec_bind hc ?_
  rintro ⟨m, _⟩ ⟨m1, m2⟩
  dsimp only at m1 m2 ⊢
  step as ⟨w, hw⟩
  have ew := (mapM_ok h).2 0 (by simpa [nats] using hx)
  rw [nats_at _ _ hx, ← hw] at ew
  refine spec_bind (points_spec L w ew) fun s ⟨_, ls⟩ => ?_
  have hG1 := hG.1
  have el : s.len.val = n * F.groups.val := by simpa using ls
  step as ⟨i, hi⟩
  have ei : i.val = n := by rw [hi, el, Nat.mul_div_cancel _ hG1]
  step as ⟨i1, hi1⟩
  step as ⟨z, hz⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  have lz : z.val.length = n * F.places.val := by rw [hz]; simp [hi1, ei]
  unfold batch.summed_loop0
  refine index_loop _ (fun k (a : Usize × zeroize.Zeroizing (alloc.vec.Vec U32)) => a.1.val = before (pairs v) k ∧
    a.2.val.val.length = n * F.places.val ∧ Red a.2.val.val ∧ ∀ j < n * F.places.val, j % F.places.val < before (pairs v) k →
      res a.2.val.val[j]! = (linesOf row (pairs v) n F.groups.val ξ)[j]!) _ _ _ _ (by simp) ⟨by simp [before], lz, ?_, by simp [before]⟩ ?_ ?_
  · rw [hz]; intro a ha; rw [List.eq_of_mem_replicate ha]; decide
  · rintro k it it' ⟨t, out⟩ hk e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have hk1 : k.val < m.val.length := by simpa using hk
    have hk2 : k.val < v.val.length := by omega
    have hk3 : k.val < (pairs v).length := by rwa [pairs_length]
    have bs := before_succ hk3
    have bl := before_le (pairs v) (k.val + 1)
    have bg := hG.2 _ (List.getElem_mem hk3)
    have t3 := fun a ha => t2 a ha k.val hk3
    rw [pairs_at _ _ hk2] at bs bg t3
    dsimp only at bs bg t3
    simp only [batch.summed_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new]
    step as ⟨u, hu⟩
    refine spec_bind (line_loop L (ξ := ξ) row F.xi m s.len k ⟨u⟩ (by rwa [el]) hk1 (m2 _ hk1) (hr _ hk2).1 (hr _ hk2).2 hu) fun line ⟨l1, l2, l3⟩ => ?_
    step as ⟨c, hc⟩
    have ec : c.val = n := by rw [hc, el, Nat.mul_div_cancel _ hG1]
    refine spec_bind (copy_loop F.places F.groups t k c v out line hk2 (by omega) bg (by rw [ec, a2]) (by rw [ec, l1, el]))
      fun o ⟨o1, o2⟩ => ?_
    step as ⟨z1, z2, hz'⟩
    obtain rfl : z2 = v.val[k.val].2 := congrArg Prod.snd hz'
    have := F.places.hBounds
    step as ⟨t', ht'⟩
    refine ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, red_of fun j hj => ?_, fun j hj hj' => ?_⟩
    · dsimp only at hj ⊢
      rw [o2 j (by omega)]; split
      · exact red_in l2 _
      · exact red_in a3 _
    · dsimp only
      rw [o2 j (by omega)]
      split
      · rename_i c1
        have dm := Nat.div_add_mod' j F.places.val
        have d1 : j / F.places.val < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have d2 : (j / F.places.val + 1) * F.groups.val ≤ n * F.groups.val := Nat.mul_le_mul_right _ d1
        rw [Nat.succ_mul] at d2
        rw [l3 _ (by omega), ← t3 _ d1 _ (by omega)]
        congr 1; omega
      · exact a4 j hj (by omega)
  · rintro it it' ⟨t, out⟩ e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    simp only [batch.summed_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, ⟨a3, List.ext_getElem (by simp [a2, t1]) fun j h1 h2 => ?_⟩, a2⟩
    have hj : j < n * F.places.val := by omega
    have hP0 : 0 < F.places.val := Nat.pos_of_ne_zero fun z => by rw [z] at hj; omega
    have := a4 j hj (by rw [vec_len_val, m1, ← pairs_length, ← hP]; exact Nat.mod_lt _ hP0)
    rwa [← res_at, getElem!_pos _ j h1, getElem!_pos _ j h2] at this

theorem groups_all : ∀ x ∈ shapes, ∀ n ∈ [1280, 1536, 768, 512, 256], ∀ s < x.2, ∀ y ∈ runs' x.1 x.2 n s, y.2 ≤ (runs' x.1 x.2 n s)[0]!.2 := by
  decide +kernel
theorem groupsIn_fit {p : Profile} (hp : Cores p) {side s : ℕ} (hs : s < p.slots.val) :
    0 < groupsIn p side s ∧ ∀ y ∈ runs p (size p side) s, y.2 ≤ groupsIn p side s := by
  have l := hp.lines_le
  refine ⟨hp.run_pos (sized_size p side) hs _ ?_, groups_all _ hp.shape _ ((sized_size p side).mem hp) s hs⟩
  rw [getElem!_pos _ 0 (by rw [Proof.runs_length]; omega)]; exact List.getElem_mem _
theorem summed_spec (L : Live r x) (p : Profile) (F : Fresh) (v : alloc.vec.Vec (Usize × Usize)) {n side s : ℕ} {ξ : List (List Fq)} (hp : Cores p)
    (hs : side < 2 ∧ s < p.slots.val) (hn : 0 < n ∧ n ≤ 64 * 6) (hv : pairs v = runs p (size p side) s)
    (hF : F.places.val = placesIn p side s ∧ F.groups.val = groupsIn p side s ∧ F.xi.val.length = (chain p).D)
    (h : (nats F.xi.val).mapM (points x · (n * groupsIn p side s)) = .ok ξ) :
    batch.summed r p F v ⦃ z => HoldsQ z.val.val (lineSums p (runs p (size p side) s) n (groupsIn p side s) ξ) ∧
      z.val.val.length = n * placesIn p side s ⦄ := by
  have lv : v.val.length = lines p := by rw [← pairs_length, hv, Proof.runs_length]
  have eP : placesIn p side s = before (pairs v) (pairs v).length := by
    rw [placesIn, ← hp.spread_runs (sized_size p side) hs.2, spread_length, before, List.take_length, hv]
  have b1 := inSlot_length p (size p side) s
  have b2 : size p side ≤ 1536 := by have := hp.block_eq; unfold size; split <;> omega
  have b3 : n * placesIn p side s ≤ 64 * 6 * 1536 := Nat.mul_le_mul hn.2 (by unfold placesIn; omega)
  have hD : 0 < (chain p).D := hp.onChain (P := fun _ _ c => 0 < c.D) (by decide) (by decide)
  have := summed_of L p F v (chain p).row (n := n) (ξ := ξ) (spec_mono (chain_spec' hp) fun c hc => spec_mono (matrix_spec' c hp hc) ?_)
    (fun k hk => ⟨by simp [Adds.row, hF.2.2], (hp.sums_le (lv ▸ hk)).2.2.2.2.2⟩) (by omega) (hF.1.trans eP)
    (by rw [hF.2.1, hv]; exact groupsIn_fit hp hs.2) (by rw [hF.1]; omega) (by rwa [hF.2.1])
  · rwa [hF.1, hF.2.1, hv] at this
  · rintro ⟨m, _⟩ ⟨m1, -⟩
    have lm : m.val.length = lines p := by simpa using congrArg List.length m1
    refine ⟨lm.trans lv.symm, fun k hk => ?_⟩
    have := congrArg (·[k]?) m1
    simpa [List.getElem?_eq_getElem hk, lm ▸ hk] using this

end Refine.NunatakCores.Prep
