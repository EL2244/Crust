import Refine.Stateless.Proof.Total.AdderDefs
/-! # Facts on the shapes -/
noncomputable section
namespace Refine.Stateless.Total
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open Refine.Nunatak (vec_read slice_read vec_write set_at zeros clone32 clone64)

theorem All.nil {W : ℕ} : All W [] := fun _ h => by cases h
theorem All.concat {W : ℕ} {l : List Words} {v : Words} (h : All W l) (hv : v.val.length = W) : All W (l ++ [v]) :=
  fun x hx => by rcases List.mem_append.1 hx with hx | hx; exacts [h x hx, List.mem_singleton.1 hx ▸ hv]
theorem All.append {W : ℕ} {l m : List Words} (h : All W l) (h' : All W m) : All W (l ++ m) :=
  fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem All.set {W : ℕ} {l : List Words} {v : Words} (h : All W l) (hv : v.val.length = W) (i : ℕ) : All W (l.set i v) :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) (· ▸ hv)
theorem Under.nil {m : ℕ} : Under m [] := fun _ h => by cases h
theorem Under.concat {m : ℕ} {l : List Usize} {v : Usize} (h : Under m l) (hv : v.val < m) : Under m (l ++ [v]) :=
  fun x hx => by rcases List.mem_append.1 hx with hx | hx; exacts [h x hx, List.mem_singleton.1 hx ▸ hv]
theorem Under.append {m : ℕ} {l k : List Usize} (h : Under m l) (h' : Under m k) : Under m (l ++ k) :=
  fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem Under.set {m : ℕ} {l : List Usize} {v : Usize} (h : Under m l) (hv : v.val < m) (i : ℕ) : Under m (l.set i v) :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) (· ▸ hv)
theorem Under.mono {m n : ℕ} {l : List Usize} (h : Under m l) (e : m ≤ n) : Under n l := fun x hx => (h x hx).trans_le e
theorem RelOk.mono {W m n : ℕ} {r : adder.Rel} (h : RelOk W m r) (e : m ≤ n) : RelOk W n r :=
  ⟨h.1.trans e, h.2.1.trans e, h.2.2.1.trans e, h.2.2.2.1.trans e, h.2.2.2.2⟩
theorem Rels.mono {W : ℕ} {f g : ℕ → ℕ → ℕ} {t : Table} (h : Rels W f t) (e : ∀ i < 3, ∀ j < 2, f i j ≤ g i j) : Rels W g t :=
  fun i hi j hj => (h i hi j hj).mono (e i hi j hj)
theorem Loose.mono {a : adder.Adder} {m n : ℕ} (h : Loose a m) (e : m ≤ n) : Loose a n :=
  ⟨h.words, h.streams, ⟨h.wires.1, h.wires.2.1.trans e, h.wires.2.2⟩, ⟨h.products.1.trans e, h.products.2⟩,
    h.out.trans (by omega), h.inbox⟩
theorem Fit.mono {a : adder.Adder} {m n : ℕ} (h : Fit a m) (e : m ≤ n) : Fit a n := ⟨h.1.mono e, h.2.mono fun _ _ _ _ => e⟩
theorem LinOk.mono {ρ W m L m' L'} {x : adder.Lin} (h : LinOk ρ W m L x) (e : m ≤ m') (e' : L ≤ L') : LinOk ρ W m' L' x :=
  ⟨h.1.trans e', h.2.1.trans e', h.2.2.1.mono e, h.2.2.2⟩
theorem Built.mono {S D m m' e} (h : Built S D m e) (hm : m ≤ m') : Built S D m' e :=
  ⟨⟨h.a.1, h.a.2.mono hm⟩, ⟨h.pre.1, h.pre.2.mono hm⟩, h.lens,
    fun c hc hd => ⟨(h.lins c hc hd).1.mono hm le_rfl, fun x => ((h.lins c hc hd).2 x).mono hm le_rfl⟩⟩
theorem Pending.mono {S m m' c L} (h : Pending S m c L) (hm : m ≤ m') : Pending S m' c L :=
  ⟨h.1, fun x hx => ⟨(h.2 x hx).1.trans_le hm, (h.2 x hx).2.1.mono hm le_rfl, (h.2 x hx).2.2⟩⟩
theorem Core.refl (a : adder.Adder) : Core a a := ⟨rfl, le_rfl⟩
theorem Core.trans {a b c : adder.Adder} (h : Core a b) (h' : Core b c) : Core a c := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
theorem Core.role {a b : adder.Adder} (h : Core a b) : b.role = a.role := congrArg Still.role h.1
theorem Core.words {a b : adder.Adder} (h : Core a b) : b.words = a.words := congrArg Still.words h.1
theorem Core.plan {a b : adder.Adder} (h : Core a b) : b.plan = a.plan := congrArg Still.plan h.1
theorem Core.g {a b : adder.Adder} (h : Core a b) : b.g = a.g := congrArg Still.g h.1
theorem Core.p {a b : adder.Adder} (h : Core a b) : b.p = a.p := congrArg Still.p h.1
theorem Core.a {a b : adder.Adder} (h : Core a b) : b.a = a.a := congrArg Still.a h.1
theorem Core.pre {a b : adder.Adder} (h : Core a b) : b.pre = a.pre := congrArg Still.pre h.1
theorem Core.same {a b : adder.Adder} (h : Core a b) : Same a b := ⟨h.plan, h.role, h.words⟩
theorem Same.trans {a b c : adder.Adder} (h : Same a b) (h' : Same b c) : Same a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
/-- One relation of the table is replaced. -/
theorem Rels.put {W c : ℕ} {f : ℕ → ℕ → ℕ} {t t' : Table} (h : Rels W f t) {i j : ℕ} (hi : i < 3) (hj : j < 2)
    {x : Std.Array adder.Rel 2#usize} {r : adder.Rel} (hr : RelOk W (f i j + c) r) (e : t'.val = t.val.set i x)
    (e' : x.val = (t.val[i]!).val.set j r) : Rels W (fun k l => if k = i ∧ l = j then f i j + c else f k l) t' := by
  intro k hk l hl
  have lt : t.val.length = 3 := t.property
  have lx : (t.val[i]!).val.length = 2 := (t.val[i]!).property
  rw [e, set_at _ _ _ _ (by omega)]
  by_cases e1 : k = i
  · subst e1
    rw [if_pos rfl, e', set_at _ _ _ _ (by omega)]
    by_cases e2 : l = j
    · simpa [e2] using hr
    · simpa [e2] using h k hk l hl
  · simpa [e1] using h k hk l hl

theorem clone_vec {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := inst.clone) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem clone_w (v : Words) : alloc.vec.CloneVec.clone core.clone.CloneU64 v = ok v := clone_vec _ (fun _ => rfl) v
theorem clone_u (v : alloc.vec.Vec Usize) : alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := clone_vec _ (fun _ => rfl) v
theorem clone_ws (v : alloc.vec.Vec Words) :
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU64) v = ok v := clone_vec _ clone_words v
theorem clone_lin (x : adder.Lin) : adder.Lin.Insts.CoreCloneClone.clone x = ok x := by
  simp [adder.Lin.Insts.CoreCloneClone.clone, clone_w, clone_u, clone_ws]
theorem holds_eq (a : adder.Adder) (h : Usize) : adder.Adder.holds a h = ok (decide (Has a.role h.val)) := by
  unfold adder.Adder.holds
  cases a.role <;> simp [Has, UScalar.eq_equiv]
  rfl
theorem vec_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x ∈ v.val ⦄ := by
  step as ⟨x, e⟩
  exact e ▸ List.getElem_mem _
theorem slice_at {T : Type} (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x ∈ v.val ⦄ := by
  step as ⟨x, e⟩
  exact e ▸ List.getElem_mem _
theorem pair_at {T : Type} [Inhabited T] {N : Usize} (v : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  have : v.val.length = N.val := v.property
  step as ⟨x, e⟩
  rw [e, getElem!_pos]
theorem pair_put {T : Type} [Inhabited T] {N : Usize} (v : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  have : v.val.length = N.val := v.property
  step as ⟨x, back, e, eb⟩
  exact ⟨by rw [e, getElem!_pos], fun y => by simp [eb]⟩
theorem push_to {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length < 2 ^ 31) :
    alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  have := usize_big
  step as ⟨r, e⟩
  simp [e]

theorem bits32 : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
theorem shr_spec (x i : Usize) (h : i.val < 32) : (x >>> i) ⦃ r => r.val = x.val / 2 ^ i.val ⦄ := by
  have := bits32
  step as ⟨r, e⟩
  rw [e, Nat.shiftRight_eq_div_pow]
theorem pow_spec (n : Usize) (h : n.val ≤ 4) : (1#usize <<< n) ⦃ r => r.val = 2 ^ n.val ∧ 1 ≤ r.val ⦄ := by
  have := bits32
  have h8 : 2 ^ n.val ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h
  step as ⟨r, e⟩
  have : r.val = 2 ^ n.val := by
    rw [e, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
    have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by norm_num) this
    simp only [Usize.size, Usize.numBits, UScalarTy.numBits]; omega
  exact ⟨this, this ▸ Nat.one_le_two_pow⟩
theorem pow_le {n : ℕ} (h : n ≤ 3) : 2 ^ n ≤ 8 := Nat.pow_le_pow_right (by norm_num) h

end Refine.Stateless.Total
