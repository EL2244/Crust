import Refine.SeedEngine.Proof.Terms.Base
/-! # Loops on lists of residues, K and F -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms
variable {T R : Type} [Inhabited T] [Inhabited R] {G : T → Prop} {φ : T → R}

theorem all_of {r : List T} {x : List R} (hl : r.length = x.length) (h : ∀ j < r.length, G r[j]! ∧ φ r[j]! = x[j]!) :
    (∀ a ∈ r, G a) ∧ r.map φ = x := by
  refine ⟨fun a ha => ?_, List.ext_getElem (by simpa) fun j h1 h2 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact getElem!_pos r j hj ▸ (h j hj).1
  · have := (h j (by omega)).2
    rwa [getElem!_pos r j (by omega), getElem!_pos x j h2, ← List.getElem_map φ] at this
theorem get_all {l : List T} (h : ∀ a ∈ l, G a) {j} (hj : j < l.length) : G l[j]! := getElem!_pos l j hj ▸ h _ (List.getElem_mem hj)
theorem get_map {l : List T} {j} (hj : j < l.length) : (l.map φ)[j]! = φ l[j]! := by
  rw [getElem!_pos l j hj, getElem!_pos _ j (by simpa), List.getElem_map]
omit [Inhabited T] in
theorem get_zip (f : R → R → R) {a b : List R} {j} (ha : j < a.length) (hb : j < b.length) : (List.zipWith f a b)[j]! = f a[j]! b[j]! := by
  rw [getElem!_pos a j ha, getElem!_pos b j hb, getElem!_pos _ j (by simp; omega), List.getElem_zipWith]
/-- op computes f on values that meet G. -/
def Does (G : T → Prop) (φ : T → R) (op : T → T → Result T) (f : R → R → R) : Prop :=
  ∀ a b, G a → G b → op a b ⦃ r => G r ∧ φ r = f (φ a) (φ b) ⦄
theorem addQ : Does (·.val < q) res mldsa.ring.add (· + ·) := fun a b ha hb => addQ_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩
theorem subQ : Does (·.val < q) res mldsa.ring.sub (· - ·) := fun a b ha hb => subQ_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩
theorem mulQ : Does (·.val < q) res mldsa.ring.mul (· * ·) := fun a b ha hb => mulQ_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩
theorem addK : Does (fun _ => True) elK k.K.plus (· + ·) := fun a b _ _ => spec_mono (plusK_spec a b) fun _ h => ⟨trivial, h⟩
theorem mulK : Does (fun _ => True) elK k.K.times (· * ·) := fun a b _ _ => spec_mono (timesK_spec a b) fun _ h => ⟨trivial, h⟩
theorem addF : Does (fun a => Red a.val) elF fq.F.plus (· + ·) := plusF_spec
theorem mulF : Does (fun a => Red a.val) elF fq.F.times (· * ·) := timesF_spec

/-- x[i] becomes op x[i] y[i]. -/
theorem zip_slice {op f} (hop : Does G φ op f) (x y : Slice T) (hx : ∀ a ∈ x.val, G a) (hy : ∀ a ∈ y.val, G a)
    (h : y.val.length = x.val.length) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done s)
      | some i =>
        let a ← Slice.index_usize s i
        let b ← Slice.index_usize y i
        let c ← op a b
        let s' ← Slice.update s i c
        ok (.cont (it', s'))) (⟨0#usize, x.len⟩, x) ⦃ r => r.val.length = x.val.length ∧ (∀ a ∈ r.val, G a) ∧
      r.val.map φ = List.zipWith f (x.val.map φ) (y.val.map φ) ⦄ := by
  refine spec_mono (write_loop (·.val) _ (fun j v => G v ∧ φ v = f (φ x.val[j]!) (φ y.val[j]!)) _ x (by simp) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    have : i.val < x.val.length := by simpa using hi
    simp only [e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec s i (by omega)) fun a ha => ?_
    refine spec_bind (Residue.slice_at_spec y i (by omega)) fun b hb => ?_
    refine spec_bind (hop a b (by rw [ha, p]; exact get_all hx this) (hb ▸ get_all hy (by omega))) fun c hc => ?_
    step as ⟨s', hs⟩
    exact ⟨_, c, rfl, by simp [hs], by rwa [← p, ← ha, ← hb]⟩
  · rintro it it' s e
    simp [e]
  · rintro r ⟨l, p, -⟩
    refine ⟨l, all_of (by simp [l, h]) fun j hj => ?_⟩
    rw [get_zip f (by simpa [← l]) (by simp; omega), get_map (by omega), get_map (by omega)]
    exact p j (by simpa [← l])

/-- out[i] becomes out[i] + a[i] b[i]. -/
theorem mul_add [Add R] [Mul R] {plus times} (h1 : Does G φ plus (· + ·)) (h2 : Does G φ times (· * ·)) (out : alloc.vec.Vec T) (a b : Slice T)
    (n : Usize) (ho : ∀ x ∈ out.val, G x) (ha : ∀ x ∈ a.val, G x) (hb : ∀ x ∈ b.val, G x) (lo : out.val.length = n.val)
    (la : a.val.length = n.val) (lb : b.val.length = n.val) : loop (fun (it, s) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done s)
      | some i =>
        let x ← cell s i
        let y ← Slice.index_usize a i
        let z ← Slice.index_usize b i
        let p ← times y z
        let c ← plus x p
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) s i
        ok (.cont (it', back c))) (⟨0#usize, n⟩, out) ⦃ r => r.val.length = n.val ∧ (∀ x ∈ r.val, G x) ∧
      r.val.map φ = List.zipWith (· + ·) (out.val.map φ) (List.zipWith (· * ·) (a.val.map φ) (b.val.map φ)) ⦄ := by
  refine spec_mono (write_loop (·.val) _ (fun j v => G v ∧ φ v = φ out.val[j]! + φ a.val[j]! * φ b.val[j]!) _ out lo.ge ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [e, bind_tc_ok]
    refine spec_bind (cell_spec s i (by omega)) fun x hx => ?_
    refine spec_bind (Residue.slice_at_spec a i (by omega)) fun y hy => ?_
    refine spec_bind (Residue.slice_at_spec b i (by omega)) fun z hz => ?_
    refine spec_bind (h2 y z (hy ▸ get_all ha (by omega)) (hz ▸ get_all hb (by omega))) fun u hu => ?_
    refine spec_bind (h1 x u (by rw [hx, p]; exact get_all ho (by omega)) hu.1) fun c hc => ?_
    step as ⟨_, back, _, hb⟩
    exact ⟨_, c, rfl, by simp [hb], hc.1, by rw [hc.2, hu.2, ← p, ← hx, ← hy, ← hz]⟩
  · rintro it it' s e
    simp [e]
  · rintro r ⟨l, p, -⟩
    refine ⟨l.trans lo, all_of (by simp [l, lo, la, lb]) fun j hj => ?_⟩
    rw [get_zip _ (by simp; omega) (by simp; omega), get_zip _ (by simp; omega) (by simp; omega), get_map (by omega), get_map (by omega),
      get_map (by omega)]
    exact p j (by omega)

/-- The loop over the products of a form, for vectors that wrap holds. -/
theorem products_loop {P s x ring} (hs : Stands P s x) (c : Usize) (wrap : alloc.vec.Vec T → store.Data) (acc : store.Data → Result (Slice T))
    (inner : alloc.vec.Vec T → Slice T → Slice T → Result (alloc.vec.Vec T))
    (h1 : ∀ d v, IsVec (deg P) (deg P) ring c.val d v → v.There → ∃ l, d = wrap l) (h2 : ∀ l, acc (wrap l) = ok l.deref)
    (h3 : ∀ out a b u v w, IsVec (deg P) (deg P) ring c.val (wrap out) u → IsVec (deg P) (deg P) ring c.val (wrap a) v →
      IsVec (deg P) (deg P) ring c.val (wrap b) w → inner out a.deref b.deref ⦃ r => IsVec (deg P) (deg P) ring c.val (wrap r) (u.add (v.mul w)) ⦄)
    (l : alloc.vec.Vec (Wire × Wire)) (hl : ∀ p ∈ l.val, (IsWire P p.1.val ring c.val ∧ (x.points p.1.val).There) ∧
      IsWire P p.2.val ring c.val ∧ (x.points p.2.val).There) (out : alloc.vec.Vec T) {u} (ho : IsVec (deg P) (deg P) ring c.val (wrap out) u) :
    loop (fun (it, out) => do
      let (o, it') ← nextOf it
      match o with
      | none => ok (.done out)
      | some t =>
        let (w, _) ← cell l t
        let d ← store.Store.point s w
        let a ← acc d
        let (_, w') ← cell l t
        let d' ← store.Store.point s w'
        let b ← acc d'
        let out' ← inner out a b
        ok (.cont (it', out'))) (⟨0#usize, l.len⟩, out) ⦃ r => IsVec (deg P) (deg P) ring c.val (wrap r)
      (l.val.foldl (fun sum p => sum.add ((x.points p.1.val).mul (x.points p.2.val))) u) ⦄ := by
  refine index_loop _ (fun k r => IsVec (deg P) (deg P) ring c.val (wrap r)
    ((l.val.take k).foldl (fun sum p => sum.add ((x.points p.1.val).mul (x.points p.2.val))) u)) _ _ _ out (by simp) ho ?_ ?_
  · rintro i it it' r hi e h
    have hi' : i.val < l.val.length := by simpa using hi
    obtain ⟨⟨p1, t1⟩, p2, t2⟩ := hl _ (List.getElem_mem hi')
    have hc : cell l i = ok l.val[i.val] := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (cell_spec l i hi')
      rw [e, getElem!_pos l.val _ hi']
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [hc]
    simp only [bind_tc_ok]
    refine spec_bind (wire_spec hs _ p1) fun d hd => ?_
    obtain ⟨a, rfl⟩ := h1 _ _ hd t1
    rw [h2, bind_tc_ok]
    refine spec_bind (wire_spec hs _ p2) fun d' hd' => ?_
    obtain ⟨b, rfl⟩ := h1 _ _ hd' t2
    rw [h2, bind_tc_ok]
    refine spec_bind (h3 _ _ _ _ _ _ h hd hd') fun r' hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem hi', List.foldl_concat]
  · rintro it it' r e h
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Terms
end Refine.SeedEngine.Batch.Proof
