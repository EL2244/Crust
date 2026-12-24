import Refine.SeedEngine.Statement.DotTerms
import Refine.SeedEngine.Proof.Dot.Residues
import Refine.SeedEngine.Proof.Dot.Weigh
import Refine.SeedEngine.Proof.Terms.Weight
/-! # Forms modulo p and over the check ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

section Any
variable {T R : Type} [Inhabited T] [CommRing R] {G : T → Prop} {φ : T → R} {wrap : alloc.vec.Vec T → store.Data} {s : store.Store}
/-- Wire a holds x. -/
def Has (G : T → Prop) (φ : T → R) (wrap : alloc.vec.Vec T → store.Data) (s : store.Store) (a : Wire) (x : List R) : Prop :=
  x.length < cap ∧ ∃ l, s.points.val[a.val]? = some (wrap l) ∧ (∀ u ∈ l.val, G u) ∧ l.val.map φ = x
/-- The list holds g on c lanes. -/
def Lined (G : T → Prop) (φ : T → R) (c : ℕ) (l : List T) (g : ℕ → R) : Prop := (∀ u ∈ l, G u) ∧ l.map φ = (List.range c).map g
omit [Inhabited T] [CommRing R] in
theorem Lined.length {c l} {g : ℕ → R} (h : Lined G φ c l g) : l.length = c := by simpa using congrArg List.length h.2
theorem self_range (x : List R) {c} (h : x.length = c) : x = (List.range c).map (x.getD · 0) :=
  List.ext_getElem (by simp [h]) fun i a _ => by simp [List.getD_eq_getElem?_getD, a]
theorem point_eq {s : store.Store} {a : Wire} {d} (h : s.points.val[a.val]? = some d) : store.Store.point s a = ok d := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  have : store.Store.point s a ⦃ r => r = d ⦄ := by
    unfold store.Store.point
    step as ⟨r, hr⟩
    rw [hr, e]
  obtain ⟨y, g, g'⟩ := spec_imp_exists this
  rw [g, g']
omit [Inhabited T] in
theorem Has.lined {a x c} (h : Has G φ wrap s a x) (hc : x.length = c) :
    ∃ l, store.Store.point s a = ok (wrap l) ∧ Lined G φ c l.val (x.getD · 0) :=
  let ⟨_, l, e, g, v⟩ := h
  ⟨l, point_eq e, g, v.trans (self_range x hc)⟩

omit [Inhabited T] in
theorem start_raw {x : ℕ → List R} {c : ℕ} (acc : store.Data → Result (Slice T)) (inst : core.marker.Copy T) (h2 : ∀ l, acc (wrap l) = ok l.deref)
    (a : Option Wire) (ha : ∀ w ∈ a, Has G φ wrap s w (x w.val) ∧ (x w.val).length = c) (out : alloc.vec.Vec T)
    (ho : Lined G φ c out.val fun _ => 0) :
    (match (generalizing := false) a with
      | none => ok out
      | some a => do
        let (t, back) ← lift (alloc.vec.Vec.deref_mut out)
        let d ← store.Store.point s a
        let t1 ← acc d
        let t2 ← core.slice.Slice.copy_from_slice inst t t1
        ok (back t2)) ⦃ r => Lined G φ c r.val fun i => a.elim 0 fun w => (x w.val).getD i 0 ⦄ := by
  cases a with
  | none => exact (spec_ok _).2 ho
  | some w =>
    obtain ⟨l, e, p⟩ := (ha w rfl).1.lined (ha w rfl).2
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, e, h2]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec inst _ _
      (by simpa [p.length] using ho.length : out.val.length = l.deref.val.length)) fun t ht => ?_
    rw [spec_ok, ht, show (⟨l.deref⟩ : alloc.vec.Vec T) = l from alloc.vec.Vec.ext _ _ (by simp)]
    exact p

theorem products_raw {x : ℕ → List R} {c : ℕ} (acc : store.Data → Result (Slice T))
    (inner : alloc.vec.Vec T → Slice T → Slice T → Result (alloc.vec.Vec T)) (h2 : ∀ l, acc (wrap l) = ok l.deref)
    (h3 : ∀ out a b u v w, Lined G φ c out.val u → Lined G φ c a.val v → Lined G φ c b.val w →
      inner out a b ⦃ r => Lined G φ c r.val fun i => u i + v i * w i ⦄)
    (l : alloc.vec.Vec (Wire × Wire)) (hl : ∀ p ∈ l.val, (Has G φ wrap s p.1 (x p.1.val) ∧ (x p.1.val).length = c) ∧
      Has G φ wrap s p.2 (x p.2.val) ∧ (x p.2.val).length = c) (out : alloc.vec.Vec T) {u} (ho : Lined G φ c out.val u) :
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
        ok (.cont (it', out'))) (⟨0#usize, l.len⟩, out) ⦃ r => Lined G φ c r.val fun i =>
      u i + (l.val.map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum ⦄ := by
  refine index_loop _ (fun k r => Lined G φ c r.val fun i =>
    u i + ((l.val.take k).map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum) _ _ _ out (by simp) (by simpa using ho) ?_ ?_
  · rintro i it it' r hi e h
    have hi' : i.val < l.val.length := by simpa using hi
    obtain ⟨⟨p1, t1⟩, p2, t2⟩ := hl _ (List.getElem_mem hi')
    obtain ⟨a, ea, pa⟩ := p1.lined t1
    obtain ⟨b, eb, pb⟩ := p2.lined t2
    have hc : cell l i = ok l.val[i.val] := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (cell_spec l i hi')
      rw [e, getElem!_pos l.val _ hi']
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    rw [hc]
    simp only [bind_tc_ok]
    refine spec_bind (Pₘ := (· = wrap a)) (by erw [ea]; simp) ?_
    rintro _ rfl
    rw [h2, bind_tc_ok]
    refine spec_bind (Pₘ := (· = wrap b)) (by erw [eb]; simp) ?_
    rintro _ rfl
    rw [h2, bind_tc_ok]
    refine spec_bind (h3 _ _ _ _ _ _ h (by rwa [deref_val]) (by rwa [deref_val])) fun r' hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa only [List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton,
      add_assoc] using hr
  · rintro it it' r e h
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

omit [Inhabited T] in
theorem form_parts {x : ℕ → List R} {H : Wire → Prop} {f : Form} {c : ℕ} (h : ∀ a : Wire, a.val ∈ formWires f → H a ∧ (x a.val).length = c) :
    (∀ a ∈ f.linear, H a ∧ (x a.val).length = c) ∧
    ∀ p ∈ f.products.val, (H p.1 ∧ (x p.1.val).length = c) ∧ H p.2 ∧ (x p.2.val).length = c :=
  ⟨fun a ha => h a (List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.2 ha))), fun p hp =>
    ⟨h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)), h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩⟩
end Any

instance : Inhabited Fs := ⟨0⟩
instance : Inhabited P26 := ⟨0⟩
theorem addS : Does (·.val < 1021) resS fp.add (· + ·) := fun a b ha hb => fp.add_spec a b ⟨ha, rfl⟩ ⟨hb, rfl⟩
theorem addP26 : Does (fun a : fp.P => RedS a.val) elP fp.P.plus (· + ·) := fp.P.plus_spec
theorem mulP26 : Does (fun a : fp.P => RedS a.val) elP fp.P.times (· * ·) := fp.P.times_spec

theorem get_range {R : Type} [Inhabited R] (g : ℕ → R) {c j : ℕ} (h : j < c) : ((List.range c).map g)[j]! = g j := by
  rw [getElem!_pos _ j (by simpa), List.getElem_map, List.getElem_range]

theorem mul_add_short (out : alloc.vec.Vec U32) (a b : Slice U32) (c : Usize) {u v w : ℕ → Fs} (ho : Lined (·.val < 1021) resS c.val out.val u)
    (ha : Lined (·.val < 1021) resS c.val a.val v) (hb : Lined (·.val < 1021) resS c.val b.val w) :
    terms.evaluate_loop0_loop0 ⟨0#usize, c⟩ out a b ⦃ r => Lined (·.val < 1021) resS c.val r.val fun i => u i + v i * w i ⦄ := by
  have lo := ho.length
  have la := ha.length
  have lb := hb.length
  unfold terms.evaluate_loop0_loop0
  refine spec_mono (write_loop (·.val) _ (fun j (y : U32) => y.val < 1021 ∧ resS y = resS out.val[j]! + resS a.val[j]! * resS b.val[j]!)
    _ out lo.ge ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.evaluate_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec a i (by omega)) fun y hy => ?_
    refine spec_bind (Residue.slice_at_spec b i (by omega)) fun z hz => ?_
    have y1 : y.val < 1021 := hy ▸ get_all ha.1 (by omega)
    have z1 : z.val < 1021 := hz ▸ get_all hb.1 (by omega)
    have := Nat.mul_le_mul y1.le z1.le
    step as ⟨m, hm⟩
    refine spec_bind (cell_spec s i (by omega)) fun x hx => ?_
    have x1 : x.val < 1021 := by rw [hx, p]; exact get_all ho.1 (by omega)
    step as ⟨n, hn⟩
    have hm : m.val = y.val * z.val := by rw [hm, core.num.U32.wrapping_mul_val_eq, Nat.mod_eq_of_lt (by simp [U32.size_eq]; omega)]
    have hn : n.val = m.val + x.val := by rw [hn, core.num.U32.wrapping_add_val_eq, Nat.mod_eq_of_lt (by simp [U32.size_eq]; omega)]
    refine spec_bind (fp.reduce_spec n) fun k hk => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨_, k, rfl, by simp [hb], by omega, ?_⟩
    rw [← p, ← hx, ← hy, ← hz, resS, hk, ZMod.natCast_mod, hn, hm, Nat.cast_add, Nat.cast_mul, add_comm]; rfl
  · rintro it it' s e
    simp [terms.evaluate_loop0_loop0.body, e]
  · rintro r ⟨l, p, -⟩
    refine all_of (by simp [l, lo]) fun j hj => ?_
    have hj : j < c.val := by omega
    rw [get_range _ hj, ← get_range u hj, ← get_range v hj, ← get_range w hj, ← ho.2, ← ha.2, ← hb.2, get_map (by omega), get_map (by omega),
      get_map (by omega)]
    exact p j hj

variable {s : store.Store}
theorem evaluate_short {x : ℕ → List Fs} {f : Form} (c : Usize) (h : ∀ a : Wire, a.val ∈ formWires f → HasShort s a (x a.val) ∧ (x a.val).length = c.val) :
    terms.evaluate s .Short c f ⦃ r => ∃ v, r = .Residues v ∧ Lined (·.val < 1021) resS c.val v.val (formLane x f) ⦄ := by
  obtain ⟨hl, hp⟩ := form_parts h
  unfold terms.evaluate
  simp only [ringEq_eq, bind_tc_ok, decide_true, if_true]
  refine spec_bind (fromElem_spec _ _ rfl c) fun o ho => ?_
  refine spec_bind (start_raw (wrap := .Residues) (G := (·.val < 1021)) (φ := resS) store.Data.residues _ (fun _ => rfl) _ hl o
    ⟨by simp [ho], by simp [ho, resS, List.map_const']⟩) fun o1 h1 => ?_
  exact spec_bind (products_raw (wrap := .Residues) store.Data.residues (terms.evaluate_loop0_loop0 ⟨0#usize, c⟩) (fun _ => rfl)
    (fun out a b _ _ _ => mul_add_short out a b c) _ hp o1 h1) fun o2 h2 => (spec_ok _).2 ⟨_, rfl, h2⟩

theorem evaluate_whole {x : ℕ → List P26} {f : Form} (c : Usize) (h : ∀ a : Wire, a.val ∈ formWires f → HasWhole s a (x a.val) ∧ (x a.val).length = c.val) :
    terms.evaluate s .P26 c f ⦃ r => ∃ v, r = .P v ∧ Lined (fun a : fp.P => RedS a.val) elP c.val v.val (formLane x f) ⦄ := by
  obtain ⟨hl, hp⟩ := form_parts h
  unfold terms.evaluate
  simp only [ringEq_eq, bind_tc_ok, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  refine spec_bind (fromElem_spec _ _ rfl c) fun o ho => ?_
  refine spec_bind (start_raw (wrap := .P) (G := fun a : fp.P => RedS a.val) (φ := elP) store.Data.p _ (fun _ => rfl) _ hl o
    ⟨fun a h => by rw [ho] at h; rw [List.eq_of_mem_replicate h]; exact isP26_zero.1,
      by simp [ho, isP26_zero.2, List.map_const']⟩) fun o1 h1 => ?_
  refine spec_bind (products_raw (wrap := .P) store.Data.p (terms.evaluate_loop1_loop0 ⟨0#usize, c⟩) (fun _ => rfl) ?_ _ hp o1 h1)
    fun o2 h2 => (spec_ok _).2 ⟨_, rfl, h2⟩
  intro out a b u v w ho ha hb
  exact spec_mono (mul_add addP26 mulP26 out a b c ho.1 ha.1 hb.1 ho.length ha.length hb.length)
    fun r ⟨_, g, e⟩ => ⟨g, by rw [e, ho.2, ha.2, hb.2, zip_range, zip_range]⟩

theorem shiftsShort_holds : ShiftsShort := by
  refine ⟨fun a b l ra rb => ?_, fun a b l ra rb => ?_⟩ <;> unfold terms.shift
  · simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.residues, ringEq_eq, decide_true, if_true]
    exact spec_bind (zip_slice addS a.slice b.deref ra (by rwa [deref_val]) (by rw [deref_val]; exact l.symm)) fun r ⟨_, g, e⟩ =>
      (spec_ok _).2 ⟨_, rfl, g, by rwa [deref_val] at e⟩
  · simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.p]
    exact spec_bind (zip_slice addP26 a.slice b.deref ra (by rwa [deref_val]) (by rw [deref_val]; exact l.symm)) fun r ⟨_, g, e⟩ =>
      (spec_ok _).2 ⟨_, rfl, g, by rwa [deref_val] at e⟩

theorem weightShort_holds : WeightShort := fun t panel j s ht hp hj hs => spec_mono (weighs_holds t panel j s ht hp hj hs) fun _ h => h.short

end Refine.SeedEngine.Batch.Proof.Dots
