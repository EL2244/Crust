import Refine.SeedEngine.Proof.Galois
import Rust.SeedEngineRings.Funs
import Rust.Std.Spec
/-! # The laws of the trait Word, and lists of words read in a ring -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R]

/-- The calls of the trait compute in R, as read through φ. -/
structure Laws (I : lam.Word W) (φ : W → R) : Prop where
  clone : ∀ a, I.coremarkerCopyInst.cloneInst.clone a = ok a
  zero : I.coredefaultDefaultInst.default ⦃ r => φ r = 0 ⦄
  wipe : ∃ z, I.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default = ok z
  of : ∀ x, I.of x ⦃ r => φ r = (x.val : R) ⦄
  add : ∀ a b, I.add a b ⦃ r => φ r = φ a + φ b ⦄
  sub : ∀ a b, I.sub a b ⦃ r => φ r = φ a - φ b ⦄
  mul : ∀ a b, I.mul a b ⦃ r => φ r = φ a * φ b ⦄
/-- A word read as its number. -/
def num (R : Type) [CommRing R] (val : W → ℕ) (a : W) : R := (val a : R)
/-- Words of w bits: they compute in each ring in which 2^w is zero, and wide gives their numbers. -/
structure Plain (I : lam.Word W) (w : ℕ) (val : W → ℕ) : Prop where
  laws : ∀ (R : Type) [CommRing R], (2 : R) ^ w = 0 → Laws I (num R val)
  wide : ∀ a, I.wide a ⦃ r => r.val = val a ⦄
  pos : 1 ≤ w

/-- Entry i of a list, and zero past its end. -/
def rd (φ : W → R) (l : List W) (i : ℕ) : R := (l[i]?.map φ).getD 0
/-- Entry i of an array. It reads a lane of an entry of eight lanes, and a coefficient of a polynomial. -/
def cell (φ : W → R) {N : Usize} (i : ℕ) (a : Array W N) : R := rd φ a.val i
/-- The sum of f i x^i over i under d. -/
def sm (x : R) (d : ℕ) (f : ℕ → R) : R := ∑ i ∈ range d, f i * x ^ i
/-- An array as a polynomial at x. -/
def ev (φ : W → R) (x : R) {N : Usize} (a : Array W N) : R := sm x N.val (rd φ a.val)
/-- Words of 64 bits in R. -/
abbrev w64 (R : Type) [CommRing R] : U64 → R := num R (·.val)

variable {φ : W → R} {x : R}
theorem rd_get {l : List W} {i : ℕ} (h : i < l.length) : φ l[i] = rd φ l i := by simp [rd, h]
theorem rd_past {l : List W} {i : ℕ} (h : l.length ≤ i) : rd φ l i = 0 := by simp [rd, h]
theorem rd_set (l : List W) (i j : ℕ) (v : W) : rd φ (l.set i v) j = if j = i ∧ i < l.length then φ v else rd φ l j := by
  by_cases e : i = j
  · subst e
    by_cases h : i < l.length <;> simp [rd, h]
  · simp [rd, List.getElem?_set_ne e, Ne.symm e]
theorem rd_drop (l : List W) (n j : ℕ) : rd φ (l.drop n) j = rd φ l (n + j) := by simp [rd]
theorem rd_take (l : List W) (n j : ℕ) : rd φ (l.take n) j = if j < n then rd φ l j else 0 := by
  split <;> simp [rd, *]
theorem rd_slice (l : List W) (a b j : ℕ) : rd φ (l.slice a b) j = if j < b - a then rd φ l (a + j) else 0 := by
  rw [List.slice, rd_take, rd_drop]
theorem rd_append (a b : List W) (j : ℕ) : rd φ (a ++ b) j = if j < a.length then rd φ a j else rd φ b (j - a.length) := by
  split
  · simp [rd, List.getElem?_append_left, *]
  · rw [rd, List.getElem?_append_right (by omega)]; rfl
theorem rd_setSlice (l s : List W) (a j : ℕ) (h : a + s.length ≤ l.length) :
    rd φ (l.setSlice! a s) j = if a ≤ j ∧ j < a + s.length then rd φ s (j - a) else rd φ l j := by
  have e : min s.length (l.length - a) = s.length := by omega
  have e' : (l.take a).length = a := by simp; omega
  simp only [List.setSlice!, e, List.take_length, rd_append, List.length_append, e', rd_take, rd_drop]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem rd_replicate (n : ℕ) {v : W} (h : φ v = 0) (j : ℕ) : rd φ (List.replicate n v) j = 0 := by
  by_cases c : j < n <;> simp [rd, c, h]
theorem rd_repeat (N : Usize) {v : W} (h : φ v = 0) (j : ℕ) : rd φ (Array.repeat N v).val j = 0 := by
  rw [Array.repeat_val]; exact rd_replicate _ h j
theorem rd_replicate' (n : ℕ) (v : W) (j : ℕ) : rd φ (List.replicate n v) j = if j < n then φ v else 0 := by
  by_cases c : j < n <;> simp [rd, c]
theorem rd_map {S : Type} [CommRing S] (f : R →+* S) (l : List W) (i : ℕ) : f (rd φ l i) = rd (fun a => f (φ a)) l i := by
  unfold rd; cases l[i]? <;> simp
theorem rd_num (val : W → ℕ) (l : List W) (i : ℕ) : rd (num R val) l i = (((l.map val)[i]! : ℕ) : R) := by
  by_cases h : i < l.length <;> simp [rd, num, h]
theorem rd_w64 (l : List U64) (i : ℕ) : rd (w64 R) l i = (((nats l)[i]! : ℕ) : R) := rd_num _ l i
theorem len_array {N : Usize} (a : Array W N) : a.val.length = N.val := a.property

theorem sm_congr {d : ℕ} {f g : ℕ → R} (h : ∀ i < d, f i = g i) : sm x d f = sm x d g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem sm_zero {d : ℕ} {f : ℕ → R} (h : ∀ i < d, f i = 0) : sm x d f = 0 := sum_eq_zero fun i hi => by rw [h i (mem_range.1 hi), zero_mul]
theorem sm_split (a b : ℕ) (f : ℕ → R) : sm x (a + b) f = sm x a f + x ^ a * sm x b fun i => f (a + i) := by
  simp only [sm, sum_range_add, mul_sum, pow_add]; congr 1; exact sum_congr rfl fun _ _ => by ring
theorem sm_succ (d : ℕ) (f : ℕ → R) : sm x (d + 1) f = sm x d f + f d * x ^ d := sum_range_succ ..
theorem sm_add (d : ℕ) (f g : ℕ → R) : sm x d (fun i => f i + g i) = sm x d f + sm x d g := by simp [sm, add_mul, sum_add_distrib]
theorem sm_sub (d : ℕ) (f g : ℕ → R) : sm x d (fun i => f i - g i) = sm x d f - sm x d g := by simp [sm, sub_mul, sum_sub_distrib]
theorem sm_mul (d : ℕ) (c : R) (f : ℕ → R) : sm x d (fun i => c * f i) = c * sm x d f := by simp [sm, mul_sum, mul_assoc]
theorem sm_cut {d k : ℕ} {f : ℕ → R} (hk : k ≤ d) (h : ∀ i, k ≤ i → i < d → f i = 0) : sm x d f = sm x k f := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sm_split, sm_zero (d := e) fun i hi => h _ (by omega) (by omega), mul_zero, add_zero]
theorem sm_window {d a k : ℕ} (g : ℕ → R) (h : a + k ≤ d) :
    sm x d (fun i => if a ≤ i ∧ i < a + k then g (i - a) else 0) = x ^ a * sm x k g := by
  rw [sm_cut h fun i h1 _ => if_neg (by omega), sm_split, sm_zero fun i hi => if_neg (by omega), zero_add]
  congr 1
  exact sm_congr fun i hi => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
theorem sm_one {d a : ℕ} (c : R) (h : a < d) : sm x d (fun i => if i = a then c else 0) = c * x ^ a := by
  simp [sm, h]
theorem sm_map {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (g : ℕ → R) : f (sm x d g) = sm (f x) d fun i => f (g i) := by
  simp [sm, map_sum]
theorem along_sm (d : ℕ) (f : ℕ → ℕ) : along x d f = sm x d fun i => (f i : R) := rfl
theorem ev_congr {N : Usize} {a : Array W N} {f : ℕ → R} (h : ∀ i < N.val, rd φ a.val i = f i) : ev φ x a = sm x N.val f := sm_congr h
theorem ev_map {S : Type} [CommRing S] (f : R →+* S) {N : Usize} (a : Array W N) : f (ev φ x a) = ev (fun w => f (φ w)) (f x) a := by
  simp only [ev, sm_map, rd_map]
theorem num_map {S : Type} [CommRing S] (f : R →+* S) (val : W → ℕ) : (fun w => f (num R val w)) = num S val := by
  funext w; simp [num]
theorem elL_ev (n : ℕ) (a : Array U64 256#usize) : elL n a = ev (w64 (Lam n)) (genL n) a := by
  rw [elL, along_sm, ev]; exact sm_congr fun i _ => (rd_w64 _ i).symm

/-- A claim for each lane gives one claim for all lanes. -/
theorem spec_all {α : Type} {f : Result α} {P : ℕ → α → Prop} {n : ℕ} (hn : 0 < n) (h : ∀ l < n, f ⦃ P l ⦄) : f ⦃ r => ∀ l < n, P l r ⦄ := by
  obtain ⟨r, e, -⟩ := spec_imp_exists (h 0 hn)
  subst e
  exact (spec_ok _).2 fun l hl => (spec_ok _).1 (h l hl)
theorem spec_and {α : Type} {f : Result α} {P Q : α → Prop} (h : f ⦃ P ⦄) (h' : f ⦃ Q ⦄) : f ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨r, e, p⟩ := spec_imp_exists h
  subst e
  exact (spec_ok _).2 ⟨p, (spec_ok _).1 h'⟩

theorem Laws.map {S : Type} [CommRing S] {I : lam.Word W} (L : Laws I φ) (f : R →+* S) : Laws I fun a => f (φ a) :=
  ⟨L.clone, spec_mono L.zero fun _ h => by simp [h], L.wipe, fun a => spec_mono (L.of a) fun _ h => by simp [h],
    fun a b => spec_mono (L.add a b) fun _ h => by simp [h], fun a b => spec_mono (L.sub a b) fun _ h => by simp [h],
    fun a b => spec_mono (L.mul a b) fun _ h => by simp [h]⟩

theorem plain32 : Plain U32.Insts.Seed_engineLamWord 32 (·.val) := by
  refine ⟨fun R _ h => ⟨fun _ => rfl, (spec_ok _).2 Nat.cast_zero, ⟨_, rfl⟩, fun a => (spec_ok _).2 ?_, fun a b => (spec_ok _).2 ?_,
    fun a b => (spec_ok _).2 ?_, fun a b => (spec_ok _).2 ?_⟩, fun a => (spec_ok _).2 (by simp), by norm_num⟩
  · simp only [num, UScalar.cast_val_eq]; exact cast_mod_pow h _
  · simp only [num, core.num.U32.wrapping_add_val_eq, ← Nat.cast_add]; exact cast_of_modEq h (by simp [U32.size, U32.numBits])
  · rw [eq_sub_iff_add_eq]
    simp only [num, core.num.U32.wrapping_sub_val_eq, ← Nat.cast_add]
    have : b.val < 2 ^ 32 := b.hBounds
    refine cast_of_modEq h ?_
    rw [show UScalar.size .U32 = 2 ^ 32 by simp [U32.size, U32.numBits], Nat.mod_add_mod, show a.val + (2 ^ 32 - b.val) + b.val = a.val + 2 ^ 32 by omega, Nat.add_mod_right]
  · simp only [num, core.num.U32.wrapping_mul_val_eq, ← Nat.cast_mul]; exact cast_of_modEq h (by simp [U32.size, U32.numBits])
theorem plain64 : Plain U64.Insts.Seed_engineLamWord 64 (·.val) := by
  refine ⟨fun R _ h => ⟨fun _ => rfl, (spec_ok _).2 Nat.cast_zero, ⟨_, rfl⟩, fun a => (spec_ok _).2 rfl, fun a b => (spec_ok _).2 ?_,
    fun a b => (spec_ok _).2 ?_, fun a b => (spec_ok _).2 ?_⟩, fun a => (spec_ok _).2 rfl, by norm_num⟩
  · simp only [num, core.num.U64.wrapping_add_val_eq, ← Nat.cast_add]; exact cast_of_modEq h (by simp [U64.size, U64.numBits])
  · rw [eq_sub_iff_add_eq]
    simp only [num, core.num.U64.wrapping_sub_val_eq, ← Nat.cast_add]
    have : b.val < 2 ^ 64 := b.hBounds
    refine cast_of_modEq h ?_
    rw [show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.mod_add_mod, show a.val + (2 ^ 64 - b.val) + b.val = a.val + 2 ^ 64 by omega, Nat.add_mod_right]
  · simp only [num, core.num.U64.wrapping_mul_val_eq, ← Nat.cast_mul]; exact cast_of_modEq h (by simp [U64.size, U64.numBits])

/-! ## Clones and wipes -/
theorem clone_array {N : Usize} {c : core.clone.Clone W} (h : ∀ a, c.clone a = ok a) (a : Array W N) :
    core.array.CloneArray.clone c a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec c a fun _ _ => h _)
  exact e
/-- A wipe that always returns. -/
def Wipes (z : zeroize.Zeroize W) : Prop := ∀ a, ∃ b, z.zeroize a = ok b
theorem Wipes.each {z : zeroize.Zeroize W} (h : Wipes z) (l : List W) : ∃ m, zeroize.each z.zeroize l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨b, hb⟩ := h a
    exact ⟨⟨b :: m.val, by simp [m.property]⟩, by simp only [zeroize.each, hb, hm, bind_tc_ok]⟩
theorem Wipes.array {z : zeroize.Zeroize W} (h : Wipes z) {N : Usize} (v : Array W N) :
    Array.Insts.ZeroizeZeroize.zeroize z v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := h.each v.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, hm]
theorem Wipes.vec {z : zeroize.Zeroize W} (h : Wipes z) (v : alloc.vec.Vec W) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize z v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := h.each v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]
theorem Wipes.arrays {z : zeroize.Zeroize W} (h : Wipes z) (N : Usize) : Wipes (Array.Insts.ZeroizeZeroize N z) := fun a => by
  obtain ⟨b, e, -⟩ := spec_imp_exists (h.array a)
  exact ⟨b, e⟩
theorem wipes_blanket {d : zeroize.DefaultIsZeroes W} (h : ∃ z, d.coredefaultDefaultInst.default = ok z) :
    Wipes (zeroize.Zeroize.Blanket d) := fun _ => h
theorem Laws.wipes {I : lam.Word W} (L : Laws I φ) : Wipes (zeroize.Zeroize.Blanket I.zeroizeDefaultIsZeroesInst) := wipes_blanket L.wipe

/-! ## Loans -/
theorem lend_vec (v : alloc.vec.Vec W) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ t, (back t).val = t.val ⦄ :=
  (spec_ok _).2 ⟨rfl, fun _ => rfl⟩
theorem lend_array {N : Usize} (a : Array W N) :
    lift (Array.to_slice_mut a) ⦃ s back => s.val = a.val ∧ ∀ t : Slice W, t.val.length = N.val → (back t).val = t.val ⦄ :=
  (spec_ok _).2 ⟨by simp, fun t h => by simp [Array.from_slice, h]⟩
theorem fill_spec {c : core.clone.Clone W} (s : Slice W) (v : W) (h : c.clone v = ok v) :
    core.slice.Slice.fill c s v ⦃ r => r.val = List.replicate s.val.length v ⦄ :=
  spec_mono (core.slice.Slice.fill.spec c s v (h ▸ (spec_ok _).2 rfl)) fun _ e => e.2
theorem copy_spec (c : core.marker.Copy W) (s t : Slice W) (h : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice c s t ⦃ r => r = t ⦄ := by
  rw [core.slice.Slice.copy_from_slice, if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
@[step] theorem least_spec (a b : Usize) : lam.least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold lam.least; split <;> simp only [spec_ok] <;> scalar_tac

/-! ## Loops -/
/-- A loop that writes place off + i at turn i. The state may carry more, under the invariant J. -/
theorem put_loop' {σ β : Type} (φ : W → R) (val : σ → List W) (out : β → List W) (J : σ → Prop)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (off : ℕ) (F : ℕ → R) (a b : Usize) (s : σ) (hab : a.val ≤ b.val)
    (hb : off + b.val ≤ (val s).length) (h0 : J s)
    (hs : ∀ (i : Usize) it it' t, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → J t → (val t).length = (val s).length →
      (∀ j, j < off + a.val ∨ off + i.val ≤ j → rd φ (val t) j = rd φ (val s) j) →
      body (it, t) ⦃ r => ∃ t' v, r = cont (it', t') ∧ val t' = (val t).set (off + i.val) v ∧ φ v = F i.val ∧ J t' ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) ⦃ r => ∃ y, r = done y ∧ out y = val t ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (out r).length = (val s).length ∧
      ∀ j, rd φ (out r) j = if off + a.val ≤ j ∧ j < off + b.val then F (j - off) else rd φ (val s) j ⦄ := by
  refine index_loop body (fun k t => a.val ≤ k ∧ J t ∧ (val t).length = (val s).length ∧
    ∀ j, rd φ (val t) j = if off + a.val ≤ j ∧ j < off + k then F (j - off) else rd φ (val s) j) _ a b s hab
    ⟨le_rfl, h0, rfl, fun j => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro i it it' t hi e ⟨h1, hJ, h2, h3⟩
    refine spec_mono (hs i it it' t h1 hi e hJ h2 fun j hj => by rw [h3, if_neg (by omega)]) ?_
    rintro _ ⟨t', v, rfl, e1, e2, hJ'⟩
    refine ⟨_, rfl, by omega, hJ', by rw [e1, List.length_set, h2], fun j => ?_⟩
    rw [e1, rd_set, h3, e2]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · rintro it it' t e ⟨-, -, h2, h3⟩
    refine spec_mono (hd it it' t e) ?_
    rintro _ ⟨y, rfl, e'⟩
    exact ⟨y, rfl, e' ▸ h2, e' ▸ h3⟩
theorem put_loop {σ : Type} (φ : W → R) (val : σ → List W) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (off : ℕ) (F : ℕ → R)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (hb : off + b.val ≤ (val s).length)
    (hs : ∀ (i : Usize) it it' t, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → (val t).length = (val s).length →
      (∀ j, j < off + a.val ∨ off + i.val ≤ j → rd φ (val t) j = rd φ (val s) j) →
      body (it, t) ⦃ r => ∃ t' v, r = cont (it', t') ∧ val t' = (val t).set (off + i.val) v ∧ φ v = F i.val ⦄)
    (hd : ∀ it it' t, nextOf it = ok (none, it') → body (it, t) ⦃ r => r = done t ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => (val r).length = (val s).length ∧
      ∀ j, rd φ (val r) j = if off + a.val ≤ j ∧ j < off + b.val then F (j - off) else rd φ (val s) j ⦄ :=
  put_loop' φ val val (fun _ => True) body off F a b s hab hb trivial
    (fun i it it' t h1 h2 e _ h3 h4 => spec_mono (hs i it it' t h1 h2 e h3 h4) fun _ ⟨t', v, e1, e2, e3⟩ => ⟨t', v, e1, e2, e3, trivial⟩)
    fun it it' t e => spec_mono (hd it it' t e) fun _ h => ⟨t, h, rfl⟩

/-- Reads of a cell, in the ring. -/
theorem get_array (φ : W → R) {N : Usize} (a : Array W N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ r => φ r = rd φ a.val i.val ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => e ▸ rd_get _
theorem get_slice (φ : W → R) (a : Slice W) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i ⦃ r => φ r = rd φ a.val i.val ⦄ :=
  spec_mono (Slice.index_usize_spec a i h) fun _ e => e ▸ rd_get _
/-- Ranges of arrays. -/
theorem range_array {N : Usize} (u : Array W N) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice W)) u ⟨a, b⟩ ⦃ s =>
      s.val = u.val.slice a.val b.val ∧ s.val.length = b.val - a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ u.to_slice hab (by simpa using hb)) fun s h => by
    simpa using h
theorem range_array_mut {N : Usize} (u : Array W N) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice W)) u ⟨a, b⟩ ⦃ s back =>
      s.val.length = b.val - a.val ∧ s.val = u.val.slice a.val b.val ∧ ∀ s' : Slice W, (back s').val = u.val.setSlice! a.val s'.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ u.to_slice hab (by simpa using hb)) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨l, by simpa using e, fun s' => ?_⟩
  simp [eb, Array.from_slice]
theorem from_array {N : Usize} (u : Array W N) (a : Usize) (h : a.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice W)) u ⟨a⟩ ⦃ s =>
      s.val = u.val.drop a.val ∧ s.val.length = N.val - a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ u.to_slice (by simpa using h)) fun s h => by
    simpa using h

end Refine.SeedEngine.Polys
