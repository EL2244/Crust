import Refine.Nunatak.Statement.Steps
import Refine.Nunatak.Proof.Wipe
/-! # Terms that the lemmas on the arithmetic of signing share -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak

/-- The transform of a challenge. -/
def IsHat (p : Mldsa.Poly) (c : Fin 256 → ℤ) : Prop :=
  Mldsa.Red p ∧ Mldsa.rq p = Fips204.ntt (Vector.ofFn fun k => (c k : Fq)) ∧ Ball c
/-- The first five polynomials hold Z. -/
def IsZ (z : Std.Array Mldsa.Poly 7#usize) (Z : Vec 5 Fq) : Prop :=
  Mldsa.AllRed z.val 5 ∧ Fips204.toVec (Mldsa.vq z.val 5) = Z
/-- The response z of a signature. -/
def zOf (g : Vec 5 (ZMod 8)) (psi : Vec 5 Fq) (U m : Vec 5 ℤ) : Vec 5 Fq :=
  fun i => ((((psi i).val + (g i).val - U i) / 8 : ℤ) : Fq) - (G : Fq) - (m i : Fq)

theorem assemble_ct (A t g ch sum d own u m) : (assemble A t g ch sum d own u m).ct = ch.2.1 := rfl
theorem assemble_z (A t g ch sum d own u m) : (assemble A t g ch sum d own u m).z =
    zOf g sum.1 (ditherSum (update d 1 u)) (maskOf (own 0) + m + maskOf (own 2)) := rfl
theorem assemble_h (A t g ch sum d own u m) (k) : (assemble A t g ch sum d own u m).h k = true ↔
    highBits (A.app (assemble A t g ch sum d own u m).z - scale ch.2.2 (scaleUp (high t))) k ≠ ch.1 k := by
  simp [assemble, signature]

/-! ## Lists of words, place by place -/

theorem nats_eq_iff {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} :
    nats l = List.ofFn f ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = f i := by
  constructor
  · intro h
    have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i => ?_⟩
    have := congrArg (fun x => x[i.val]?) h
    simp only [nats, List.getElem?_map, List.getElem?_ofFn, i.isLt, _root_.dite_true] at this
    rw [List.getElem?_eq_getElem (by omega)] at this
    rw [getElem!_pos l i.val (by omega)]
    simpa using this
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have := h ⟨i, by simpa using h2⟩
    rw [getElem!_pos l i (by simpa using h1)] at this
    simpa [nats] using this
theorem ints_eq_iff {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : Fin n → ℤ} :
    IntsAre l f ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = f i := by
  unfold IntsAre
  constructor
  · intro h
    have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun i => ?_⟩
    have := congrArg (fun x => x[i.val]?) h
    simp only [ints, List.getElem?_map, List.getElem?_ofFn, i.isLt, _root_.dite_true] at this
    rw [List.getElem?_eq_getElem (by omega)] at this
    rw [getElem!_pos l i.val (by omega)]
    simpa using this
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have := h ⟨i, by simpa using h2⟩
    rw [getElem!_pos l i (by simpa using h1)] at this
    simpa [ints] using this
theorem below_at {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} :
    Below m l x ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = (x i).val := nats_eq_iff
theorem fins_iff {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → Fin m} :
    Fins l x ↔ l.length = n ∧ ∀ i : Fin n, (l[i.val]!).val = (x i).val := nats_eq_iff
theorem q_num : q = 8380417 := rfl
theorem val_lt_q (x : Fq) : x.val < 8380417 := ZMod.val_lt (n := 8380417) x
/-- A word below m that is x modulo m holds the residue x. -/
theorem residue_of_cast {m a : ℕ} [NeZero m] {x : ZMod m} (h : a < m) (e : (a : ZMod m) = x) : a = x.val := by
  rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt h]
theorem nats_ext {ty ty' : UScalarTy} {l : List (UScalar ty)} {l' : List (UScalar ty')} {f : ℕ → ℕ}
    (hl : l.length = l'.length) (h : ∀ j < l'.length, (l[j]!).val = f (l'[j]!).val) : nats l = (nats l').map f := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have h1' : i < l.length := by simpa using h1
  have := h i (by omega)
  rw [getElem!_pos l i h1', getElem!_pos l' i (by omega)] at this
  simpa [nats] using this

/-! ## Constants -/

theorem commitLen : params.COMMIT_LEN.val = 1536 := by unfold params.COMMIT_LEN; rfl
theorem nonceLen : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
theorem g_val : params.G.val = 523776 := by unfold params.G; rfl
theorem gamma2_val : params.GAMMA2.val = 261888 := by unfold params.GAMMA2; rfl
theorem omega_val : params.OMEGA.val = 55 := by unfold params.OMEGA; rfl
theorem hint_up : params.HINT_UP.val = 432 := by unfold params.HINT_UP; rfl
theorem hint_down : params.HINT_DOWN.val = 429 := by unfold params.HINT_DOWN; rfl
theorem sig_len : params.SIG_LEN.val = 3309 := by unfold params.SIG_LEN; rfl
theorem ringQ : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
theorem lateBits : params.LATE_BITS.val = 7 := by unfold params.LATE_BITS; rfl

attribute [local simp] commitLen nonceLen g_val gamma2_val omega_val hint_up hint_down sig_len ringQ lateBits

/-! ## Loops -/

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem at_slice {T : Type} [Inhabited T] (v : Slice T) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx]; simp_lists
theorem at_vec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx]; simp_lists
theorem at_vecu {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx]; simp_lists
theorem set_twice {T : Type} {N : Usize} (x : Std.Array T N) (p : Usize) (a b : T) : (x.set p a).set p b = x.set p b := by
  apply Std.Array.ext; simp
theorem at_array {T : Type} [Inhabited T] {N : Usize} (v : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx]; simp_lists
theorem at_zero {T : Type} [Inhabited T] (v : Std.Array T 2#usize) : Array.index_usize v 0#usize ⦃ x => x = v.val[0]! ⦄ :=
  at_array v _ (by simp)
theorem at_one {T : Type} [Inhabited T] (v : Std.Array T 2#usize) : Array.index_usize v 1#usize ⦃ x => x = v.val[1]! ⦄ :=
  at_array v _ (by simp)
theorem set_same {T : Type} [Inhabited T] {N : Usize} (x : Std.Array T N) (p : Usize) : x = x.set p x.val[p.val]! :=
  (Array.set_getElem!_eq x p).symm
theorem zeros_spec {T : Type} (c : core.clone.Clone T) (x : T) (n : Usize) (h : c.clone x = ok x) :
    alloc.vec.from_elem c x n ⦃ v => v.val.length = n.val ⦄ := by
  refine WP.spec_mono (alloc.vec.from_elem_spec c x n h) ?_
  intro v hv; simp [hv]

/-- A loop that writes place i of a vector in turn i. -/
theorem fill_vec {T : Type} [Inhabited T] {β : Type}
    (body : core.ops.range.Range Usize × alloc.vec.Vec T → Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec T) β))
    (P : ℕ → T → Prop) (b : Usize) (s : alloc.vec.Vec T) (fin : alloc.vec.Vec T → β) (hb : s.val.length = b.val)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T), i.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') → x.val.length = b.val →
      body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, x) ⦃ r => r = .done (fin x) ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ x, r = fin x ∧ x.val.length = b.val ∧ ∀ j < b.val, P j x.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = b.val ∧ ∀ j < k, P j x.val[j]!) _ _ b s (by simp) ⟨hb, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1⟩
    refine WP.spec_mono (hs i it it' x hi e h0) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [h0], fun j hj => ?_⟩
    by_cases hji : j = i.val
    · subst hji; simp_lists; exact hv
    · have : (x.set i v).val[j]! = x.val[j]! := by simp_lists
      rw [this]; exact h1 j (by omega)
  · rintro it it' x e ⟨h0, h1⟩
    exact WP.spec_mono (hd it it' x e) fun r hr => ⟨_, hr, x, rfl, h0, h1⟩

/-- A loop that writes block p of 256 places of a vector. -/
theorem fill_block {T : Type} [Inhabited T]
    (body : core.ops.range.Range Usize × alloc.vec.Vec T →
      Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (P : ℕ → T → Prop) (p len : ℕ) (s : alloc.vec.Vec T) (hb : s.val.length = len) (hp : 256 * (p + 1) ≤ len)
    (h0 : ∀ i < 256 * p, P i s.val[i]!)
    (hs : ∀ (j : Usize) it it' (x : alloc.vec.Vec T), j.val < 256 →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some j, it') → x.val.length = len →
      body (it, x) ⦃ r => ∃ (i : Usize) (v : T), i.val = 256 * p + j.val ∧ P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it') →
      body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ x => x.val.length = len ∧ ∀ i < 256 * (p + 1), P i x.val[i]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = len ∧ ∀ j < 256 * p + k, P j x.val[j]!) _ _ _ s (by simp) ⟨hb, h0⟩ ?_ ?_
  · rintro j it it' x hj e ⟨l, h1⟩
    have hj : j.val < 256 := hj
    refine WP.spec_mono (hs j it it' x hj e l) ?_
    rintro _ ⟨i, v, hi, hv, rfl⟩
    refine ⟨_, rfl, by simp [l], fun k hk => ?_⟩
    by_cases hki : k = i.val
    · subst hki; simp_lists; exact hv
    · have : (x.set i v).val[k]! = x.val[k]! := by simp_lists
      rw [this]; exact h1 k (by omega)
  · rintro it it' x e ⟨l, h1⟩
    exact WP.spec_mono (hd it it' x e) fun r hr => ⟨_, hr, l, fun i hi => h1 i (by simpa [Nat.mul_add] using hi)⟩


end Refine.Nunatak
