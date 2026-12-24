import Refine.RimeEarned.Proof.Groups.Tools
import Refine.RimeEarned.Proof.Prime
import Refine.Mldsa.Proof.Ntt
import Refine.RimeEarned.Statement.GroupsDeal
import Rust.RimeEarnedGroups.Funs
/-! # Loops over the places of a vector -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
/-- v holds the pair keys, the seeds and the share of the party of k. -/
structure HasBody (v : groups.store.Body) (k : Seeds) (pair : ℕ → Bytes) (share : ℕ → ℤ) : Prop where
  (pairs : v.pairs.length = k.ρ.N ∧ ∀ j < k.ρ.N, j ≠ k.i → bytes (v.pairs.val[j]!).val = pair j)
  (own : bytes v.seeds.own.val = k.own)
  (shared : v.seeds.shared.val.map (bytes ·.val) = (holding k.ρ (2 ^ k.i)).map k.shared)
  (share : Words 7 v.share.val share ∧ ∀ p < 1792, share p < 2 ^ 20)
/-- v holds n polynomials with the residues x, each below p'. -/
def Residues (n : ℕ) (v : List Poly) (x : ℕ → ZMod prime) : Prop := Words n v fun p => (x p).val
namespace Deal
omit [rime_earned.Ext] in section
instance primeNeZero : NeZero prime := ⟨by unfold prime; norm_num⟩
theorem prime_eq : prime = 1048573 := by unfold prime; norm_num
/-- Place p of a list of polynomials. -/
def cell {T : Type} [Inhabited T] (v : List (Array T 256#usize)) (p : ℕ) : T := (v[p / 256]!).val[p % 256]!
theorem cell_set {T : Type} [Inhabited T] (v : List (Array T 256#usize)) (p : ℕ) (hp : p / 256 < v.length) (c : Usize) (hc : c.val = p % 256)
    (u : T) (p' : ℕ) : cell (v.set (p / 256) ((v[p / 256]!).set c u)) p' = if p' = p then u else cell v p' := by
  unfold cell
  rw [get_set _ _ _ _ hp]
  split_ifs with a b b
  · rw [Mldsa.set_get _ _ _ _ (by show c.val < 256; omega), if_pos (by omega)]
  · rw [Mldsa.set_get _ _ _ _ (by show c.val < 256; omega), if_neg (by omega), a]
  · omega
  · rfl
/-- A loop that writes place p of a list of polynomials at turn p. -/
theorem grid_loop {T σ β : Type} [Inhabited T] (v : σ → List (Array T 256#usize)) (body : Span × σ → Result (ControlFlow (Span × σ) β))
    (P : ℕ → T → Prop) (J : ℕ → σ → Prop) (post : β → Prop) (b : Usize) (s : σ) (hb : b.val = 256 * (v s).length) (h0 : J 0 s)
    (hs : ∀ (p : Usize) it it' x, p.val < b.val → nextOf it = ok (some p, it') → (v x).length = (v s).length →
      cell (v x) p.val = cell (v s) p.val → J p.val x → body (it, x) ⦃ r => ∃ y u, ∃ c : Usize, P p.val u ∧ c.val = p.val % 256 ∧
        v y = (v x).set (p.val / 256) (((v x)[p.val / 256]!).set c u) ∧ J (p.val + 1) y ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → (v x).length = (v s).length → (∀ p < b.val, P p (cell (v x) p)) → J b.val x →
      body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k x => (v x).length = (v s).length ∧ (∀ p < k, P p (cell (v x) p)) ∧
    (∀ p, k ≤ p → cell (v x) p = cell (v s) p) ∧ J k x) _ _ b s (by simp) ⟨rfl, fun p h => by simp at h, fun _ _ => rfl, h0⟩ ?_ ?_
  · rintro p it it' x hp e ⟨hl, h1, h2, h3⟩
    refine spec_mono (hs p it it' x hp e hl (h2 _ le_rfl) h3) ?_
    rintro _ ⟨y, u, c, hu, hc, hy, hJ, rfl⟩
    refine ⟨_, rfl, by rw [hy, List.length_set, hl], fun j hj => ?_, fun j hj => ?_, hJ⟩
    · rw [hy, cell_set _ _ (by omega) c hc]
      split_ifs with d
      exacts [d ▸ hu, h1 j (by omega)]
    · rw [hy, cell_set _ _ (by omega) c hc, if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨hl, h1, -, h3⟩
    exact hd it it' x e hl h1 h3
/-- A loop whose measure is not a function of its state. -/
theorem ghost_loop {α β : Type} (inv : ℕ → α → Prop) (post : β → Prop) (body : α → Result (ControlFlow α β))
    (h : ∀ k x, inv k x → body x ⦃ r => (∃ y, r = done y ∧ post y) ∨ ∃ x', r = cont x' ∧ ∃ k' < k, inv k' x' ⦄) (k : ℕ) :
    ∀ x, inv k x → loop body x ⦃ post ⦄ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx
    rw [loop]
    show (body x >>= _) ⦃ _ ⦄
    refine spec_bind (h k x hx) ?_
    rintro _ (⟨y, rfl, hy⟩ | ⟨x', rfl, k', hk, hx'⟩)
    exacts [(spec_ok _).2 hy, ih k' hk x' hx']
def Small (y : ℕ → ℤ) : Prop := ∀ p, |y p| < 2 ^ 21
theorem res_iff {a : ℕ} {x : ZMod prime} : (a : ℤ) = (x.val : ℕ) ↔ a < prime ∧ (a : ZMod prime) = x :=
  ⟨fun h => by have h : a = x.val := by exact_mod_cast h
               exact ⟨h ▸ ZMod.val_lt x, by rw [h, ZMod.natCast_zmod_val]⟩,
    fun h => by rw [← h.2, ZMod.val_natCast, Nat.mod_eq_of_lt h.1]⟩
theorem res_at {n v x} (h : Residues n v x) {p} (hp : p < 256 * n) : (cell v p).val < prime ∧ ((cell v p).val : ZMod prime) = x p :=
  res_iff.1 (h.2 p hp)
theorem res_of {n} {v : List Poly} {x} (hl : v.length = n) (h : ∀ p < 256 * n, (cell v p).val < prime ∧ ((cell v p).val : ZMod prime) = x p) :
    Residues n v x := ⟨hl, fun p hp => res_iff.2 (h p hp)⟩
theorem res_congr {n v x y} (h : Residues n v x) (e : ∀ p < 256 * n, x p = y p) : Residues n v y :=
  ⟨h.1, fun p hp => by rw [h.2 p hp]; simp only [e p hp]⟩
theorem poly_clone {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) {N : Usize} (a : Array T N) :
    (core.clone.CloneArray N i).clone a = ok a := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i a fun x _ => h x)
  exact e.trans (by rw [e'])
/-- n copies of an array. -/
theorem copies {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) {N : Usize} (a : Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N i) a n ⦃ v => v.val = List.replicate n.val a ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (poly_clone i h a)) fun _ hv => hv.1
theorem cell_replicate {T : Type} [Inhabited T] (z : T) (n p : ℕ) (hp : p < 256 * n) : cell (List.replicate n (Array.repeat 256#usize z)) p = z := by
  unfold cell
  rw [getElem!_pos (List.replicate n _) _ (by simp; omega), List.getElem_replicate, Mldsa.repeat_get _ _ _ (by show _ < 256; omega)]
theorem wide_fma (a b c : U64) {x y z : ℕ} (ha : a.val = x) (hb : b.val = y) (hc : c.val = z) (h : x * y + z < 2 ^ 64) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_mul a b) c).val = x * y + z := by
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq, ha, hb, hc]
  show (x * y % 2 ^ 64 + z) % 2 ^ 64 = _
  rw [Nat.mod_add_mod, Nat.mod_eq_of_lt h]
end
theorem append_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ 2 ^ 31) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
      ⦃ r => bytes r.val = bytes v.val ++ bytes s.val ∧ r.val.length = v.val.length + s.val.length ⦄ :=
  spec_mono (extend_spec v s (by have := @usize_big; omega)) fun r hr => by rw [hr]; simp
theorem array_len {T : Type} {N : Usize} (a : Array T N) : a.to_slice.val.length = N.val := by simp
/-- Reads place p of a slice. -/
theorem read_cell {T : Type} [Inhabited T] (v : Slice (Array T 256#usize)) (p i c : Usize) (hi : i.val = p.val / 256) (hc : c.val = p.val % 256)
    (hp : p.val / 256 < v.val.length) {β : Type} {f : T → Result β} {post : β → Prop} (h : f (cell v.val p.val) ⦃ post ⦄) :
    (do let a ← Slice.index_usize v i; let x ← Array.index_usize a c; f x) ⦃ post ⦄ :=
  spec_bind (slice_index v i (by omega)) fun a ha => spec_bind (array_index a c (by show _ < 256; omega)) fun x hx => by
    rw [hx, ha, hi, hc]; exact h
end Deal
open Deal
theorem step_spec (acc next : Slice Poly) {n a b} (ha : Residues n acc.val a) (hb : Residues n next.val b) (hn : n ≤ 15) (i : Usize)
    (hi : i.val < 32) : groups.shamir.step acc i next ⦃ r => Residues n r.val fun p => a p * (i.val + 1) + b p ⦄ := by
  have := @usize_big
  have la : acc.val.length = n := ha.1
  have lb : next.val.length = n := hb.1
  unfold groups.shamir.step
  step as ⟨e, he⟩
  have he : e.val = 256 * n := by simpa [la] using he
  unfold groups.shamir.step_loop
  refine grid_loop (·.val) _ (fun p (u : U32) => u.val < prime ∧ (u.val : ZMod prime) = a p * (i.val + 1) + b p) (fun _ _ => True) _ _ _
    (by rw [he, la]) trivial ?_ ?_
  · rintro p it it' x hp en hl hc -
    have lx : x.val.length = n := hl.trans la
    obtain ⟨a1, a2⟩ := res_at ha (he ▸ hp)
    obtain ⟨b1, b2⟩ := res_at hb (he ▸ hp)
    rw [prime_eq] at a1 b1
    unfold groups.shamir.step_loop.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine read_cell x p i1 i2 h1 h2 (by omega) ?_
    step as ⟨i6, h6⟩
    have h6 : i6.val = i.val + 1 := by rw [h6, usize_cast_u64]
    step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    refine read_cell next p i7 i8 h7 h8 (by omega) ?_
    refine spec_bind (reduce_spec _) fun r hr => ?_
    rw [wide_fma _ _ _ (x := (cell acc.val p.val).val) (z := (cell next.val p.val).val) (by rw [hc]; rfl) h6 rfl (by nlinarith)] at hr
    step as ⟨i13, h13⟩; step as ⟨i14, h14⟩
    step as ⟨y, back, hy, hback⟩
    step as ⟨z, hz⟩
    refine ⟨_, r, i14, by rw [hr]; exact Nat.mod_lt _ (by rw [prime_eq]; norm_num), ?_, h14, ?_, rfl⟩
    · rw [hr, ZMod.natCast_mod, ← a2, ← b2]; push_cast; rfl
    · rw [hback, hz, hy, Slice.set_val_eq, ← h13, getElem!_pos]
  · rintro it it' x en hl h -
    unfold groups.shamir.step_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, res_of (hl.trans la) (he ▸ h)⟩
theorem add_times_spec (sum share : Slice Poly) {n a b} (ha : Residues n sum.val a) (hb : Residues n share.val b) (hn : n ≤ 15)
    (w : U32) (hw : w.val < prime) : groups.shamir.add_times sum share w ⦃ r => Residues n r.val fun p => a p + b p * w.val ⦄ := by
  have := @usize_big
  have la : sum.val.length = n := ha.1
  have lb : share.val.length = n := hb.1
  rw [prime_eq] at hw
  unfold groups.shamir.add_times
  step as ⟨e, he⟩
  have he : e.val = 256 * n := by simpa [la] using he
  unfold groups.shamir.add_times_loop
  refine grid_loop (·.val) _ (fun p (u : U32) => u.val < prime ∧ (u.val : ZMod prime) = a p + b p * w.val) (fun _ _ => True) _ _ _
    (by rw [he, la]) trivial ?_ ?_
  · rintro p it it' x hp en hl hc -
    have lx : x.val.length = n := hl.trans la
    obtain ⟨a1, a2⟩ := res_at ha (he ▸ hp)
    obtain ⟨b1, b2⟩ := res_at hb (he ▸ hp)
    rw [prime_eq] at a1 b1
    unfold groups.shamir.add_times_loop.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine read_cell share p i1 i2 h1 h2 (by omega) ?_
    step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    refine read_cell x p i7 i8 h7 h8 (by omega) ?_
    refine spec_bind (reduce_spec _) fun r hr => ?_
    rw [wide_fma _ _ _ (x := (cell share.val p.val).val) (y := w.val) (z := (cell sum.val p.val).val) rfl rfl (by rw [hc]; rfl)
      (by nlinarith)] at hr
    step as ⟨i13, h13⟩; step as ⟨i14, h14⟩
    step as ⟨y, back, hy, hback⟩
    step as ⟨z, hz⟩
    refine ⟨_, r, i14, by rw [hr]; exact Nat.mod_lt _ (by rw [prime_eq]; norm_num), ?_, h14, ?_, rfl⟩
    · rw [hr, ZMod.natCast_mod, ← a2, ← b2]; push_cast; ring
    · rw [hback, hz, hy, Slice.set_val_eq, ← h13, getElem!_pos]
  · rintro it it' x en hl h -
    unfold groups.shamir.add_times_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, res_of (hl.trans la) (he ▸ h)⟩
end Refine.RimeEarned.Groups
