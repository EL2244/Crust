import Refine.RimeStamped.Proof.ContentBytes
import Rust.Rime.Funs.Content
/-! # content.rs: loops over all values of a list of polynomials -/
noncomputable section
namespace Rime.Mldsa87.StampedTie
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Finset Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- Value j of a list of rows of 256. -/
def flatAt {T : Type} [Inhabited T] (l : List (Array T 256#usize)) (j : ℕ) : T := (l[j / 256]!).val[j % 256]!
theorem flatAt_set {T : Type} [Inhabited T] (l : List (Array T 256#usize)) {n : ℕ} (hn : n < 256 * l.length) {i k : Usize}
    (hi : i.val = n / 256) (hk : k.val = n % 256) (v : T) (j : ℕ) :
    flatAt (l.set i.val ((l[i.val]!).set k v)) j = if j = n then v else flatAt l j := by
  rw [flatAt, get_set _ _ _ _ (by omega)]
  split_ifs with a b b
  · rw [Steer.array_set _ _ (by show _ < 256; omega), if_pos (by omega)]
  · rw [Steer.array_set _ _ (by show _ < 256; omega), if_neg (by omega), flatAt, a]
  · omega
  · rfl
theorem coef_flat (v : List Poly) (j : ℕ) : coef v j = (flatAt v j).val := rfl
/-- A loop that replaces value p at turn p. -/
theorem flat_loop {σ : Type} (v : σ → List Poly) (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (f : ℤ → ℤ) (b : Usize) (s : σ)
    (hb : b.val = 256 * (v s).length)
    (hs : ∀ (p : Usize) it it' (x : σ), p.val < b.val → nextOf it = ok (some p, it') → (v x).length = (v s).length → coef (v x) p = coef (v s) p →
      body (it, x) ⦃ r => ∃ y, ∃ (u : I32) (i k : Usize), u.val = f (coef (v s) p) ∧ i.val = p.val / 256 ∧ k.val = p.val % 256 ∧
        v y = (v x).set i.val (((v x)[i.val]!).set k u) ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => (v r).length = (v s).length ∧ ∀ j < b.val, coef (v r) j = f (coef (v s) j) ⦄ := by
  refine index_loop body (fun k x => (v x).length = (v s).length ∧ ∀ j, coef (v x) j = if j < k then f (coef (v s) j) else coef (v s) j) _ _ b s
    (Nat.zero_le _) ⟨rfl, fun j => by simp⟩ ?_ ?_
  · rintro p it it' x hp e ⟨hl, h⟩
    refine spec_mono (hs p it it' x hp e hl (by rw [h, if_neg (lt_irrefl _)])) ?_
    rintro _ ⟨y, u, i, k, hu, hi, hk, hy, rfl⟩
    refine ⟨_, rfl, by rw [hy, List.length_set, hl], fun j => ?_⟩
    rw [hy, coef_flat, flatAt_set _ (by omega) hi hk]
    split_ifs with a b b
    · rw [hu, a]
    · omega
    · rw [← coef_flat, h, if_pos (by omega)]
    · rw [← coef_flat, h, if_neg (by omega)]
  · rintro it it' x e ⟨hl, h⟩
    exact spec_mono (hd it it' x e) fun _ h' => ⟨x, h', hl, fun j hj => by rw [h, if_pos hj]⟩
theorem modulo_spec (m : U32) (hm : 0 < m.val ∧ m.val < 2 ^ 31) (v : Slice Poly) (hl : v.val.length ≤ 2 ^ 20)
    (hv : ∀ j < 256 * v.val.length, 0 ≤ coef v.val j) :
    content.modulo m v ⦃ r => r.val.length = v.val.length ∧ ∀ j < 256 * v.val.length, coef r.val j = coef v.val j % m.val ⦄ := by
  have := Sess.big
  unfold content.modulo content.modulo_loop
  step as ⟨n, hn⟩
  have hn' : n.val = 256 * v.val.length := by simpa using hn
  refine spec_mono (flat_loop (·.val) _ (· % m.val) n v hn' ?_ ?_) fun r h => hn' ▸ h
  · intro p it it' x hp e lx ex
    unfold content.modulo_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨k, hk⟩
    refine spec_bind (slice_index x i (by omega)) fun a ha => spec_bind (array_index a k (by show _ < 256; omega)) fun u hu => ?_
    have eu : u.val = coef v.val p := by rw [← ex, hu, ha, hi, hk]; rfl
    have u0 := hv p (by omega)
    have c : ((IScalar.hcast .U32 u).val : ℤ) = u.val := by
      have : u.val < 2 ^ 31 := by scalar_tac
      rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
    step as ⟨w, hw⟩
    step as ⟨i', hi'⟩
    step as ⟨k', hk'⟩
    step as ⟨a', back, ha', hb⟩
    step as ⟨z, hz⟩
    have lt : w.val < 2 ^ 31 := by rw [hw]; exact (Nat.mod_lt _ hm.1).trans hm.2
    refine ⟨_, UScalar.hcast .I32 w, i', k', ?_, hi', hk', by rw [hb, hz, ha', getElem!_pos _ _ (by omega)]; simp, rfl⟩
    rw [UScalar.hcast_val_eq, ← eu, ← c, ← Int.natCast_mod, ← hw]
    exact wrap32 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast lt)
  · intro it it' x e
    unfold content.modulo_loop.body
    simp [e]
variable [rime.Ext]
theorem lift_spec (b : Slice U8) (bits : U32) (count : Usize) (unit half : I32) (hb : 0 < bits.val ∧ bits.val ≤ 25)
    (h : 32 * bits.val * count.val ≤ b.length) (hc : count.val ≤ 2 ^ 20) (hu : 0 ≤ unit.val ∧ 2 ^ bits.val * unit.val ≤ 2 ^ 23)
    (hh : 0 ≤ half.val ∧ half.val ≤ 2 ^ 23) : content.lift b bits count unit half ⦃ r => r.val.length = count.val ∧
      ∀ j < 256 * count.val, coef r.val j = ((streamOf (bytes b.val)).field 0 bits.val j * unit.val + half.val) % q ⦄ := by
  have := Sess.big
  unfold content.lift content.lift_loop
  refine spec_bind (pack_take_spec b bits count hb h) fun v ⟨lv, ev, iv⟩ => ?_
  step as ⟨n, hn⟩
  refine spec_mono (flat_loop (·.val) _ (fun x => (x * unit.val + half.val) % q) n v (by rw [hn, lv]) ?_ ?_) fun r ⟨h1, h2⟩ =>
    ⟨h1.trans lv, fun j hj => by rw [h2 j (by omega), ev j hj]⟩
  · intro p it it' x hp e lx ex
    unfold content.lift_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (vec_index x i (by omega)) fun a ha => ?_
    step as ⟨k, hk⟩
    refine spec_bind (array_index a k (by show _ < 256; omega)) fun u hu' => ?_
    have eu : u.val = coef v.val p := by rw [← ex, hu', ha, hi, hk]; rfl
    have u0 := in_iff.1 iv p (by omega)
    have m : 0 ≤ u.val * unit.val ∧ u.val * unit.val ≤ 2 ^ 23 := by
      rw [eu]; exact ⟨mul_nonneg u0.1 hu.1, (mul_le_mul_of_nonneg_right u0.2.le hu.1).trans hu.2⟩
    step as ⟨w, hw⟩
    step as ⟨w', hw'⟩
    step as ⟨z, hz⟩
    step as ⟨i', hi'⟩
    refine spec_bind (Steer.vec_put' x i' (by omega)) ?_
    rintro ⟨a', back⟩ ⟨ha', hb'⟩
    step as ⟨k', hk'⟩
    step as ⟨y, hy⟩
    exact ⟨_, z, i', k', by rw [hz, hw', hw, eu], hi', hk', by rw [hb', hy, ha', getElem!_pos _ _ (by omega)], rfl⟩
  · intro it it' x e
    unfold content.lift_loop.body
    simp [e]
theorem put_sum_spec (all : Slice (alloc.vec.Vec U8)) (a count : Usize) (bits m : U32) (out : alloc.vec.Vec U8) (hb : 0 < bits.val ∧ bits.val ≤ 18)
    (hm : 0 < m.val ∧ m.val ≤ 2 ^ bits.val) (hl : all.val.length ≤ 8) (hc : count.val ≤ 2 ^ 10) (ho : out.val.length ≤ 2 ^ 20)
    (h : ∀ x ∈ all.val, a.val + 32 * bits.val * count.val ≤ x.val.length) :
    content.put_sum all a count bits m out ⦃ r => bytes r.val = bytes out.val ++ bitPack bits.val fun i : Fin (count.val * 256) =>
      ((owned all.val).map fun x => (streamOf (x.drop a.val)).field 0 bits.val i).sum % m.val ⦄ := by
  have := Sess.big
  have p18 : 2 ^ bits.val ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hb.2
  unfold content.put_sum content.put_sum_loop
  refine spec_bind (zeros_eq _) fun z hz => ?_
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec Poly) => s.val.length = count.val ∧ ∀ i < 256 * count.val, coef s.val i =
      ((((owned all.val).take j).map fun x => (streamOf (x.drop a.val)).field 0 bits.val i).sum : ℕ) ∧ coef s.val i ≤ j * 2 ^ 18)
    (fun s => s.val.length = count.val ∧ ∀ i < 256 * count.val, coef s.val i =
      (((owned all.val).map fun x => (streamOf (x.drop a.val)).field 0 bits.val i).sum : ℕ)) _ _ _ (by simp)
    ⟨by simp [hz], fun i _ => by simp [hz, coef_zeros]⟩ ?_ ?_) fun s ⟨ls, hs⟩ => ?_
  · rintro j it it' s hj e ⟨ls, hs⟩
    have hj' : j.val < all.val.length := by simpa using hj
    unfold content.put_sum_loop.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (slice_index all j hj') fun x hx => ?_
    have lx := h x (hx ▸ get_mem hj')
    step as ⟨t, ht, lt⟩
    refine spec_bind (pack_take_spec t bits count (by omega) (by rw [Slice.length, ht, List.length_drop]; omega)) fun v ⟨lv, ev, iv⟩ => ?_
    have bd (i) (hi : i < 256 * count.val) : 0 ≤ coef v.val i ∧ coef v.val i < 2 ^ 18 := by
      have := in_iff.1 iv i (lv ▸ hi); have : ((2 : ℤ) ^ bits.val) ≤ 2 ^ 18 := by exact_mod_cast p18
      omega
    have one : (1#i32).val = 1 := rfl
    refine spec_bind (add_times_spec 1#i32 v.deref s.slice (by simp [Slice.length, lv]; exact ls.symm) fun i hi => ?_) fun r ⟨r1, r2⟩ =>
      (spec_ok _).2 ⟨_, rfl, r1.trans ls, fun i hi => ?_⟩
    · have hi' : i < 256 * count.val := ls ▸ hi
      have := bd i hi'; have := hs i hi'
      show |_ * coef v.deref.val i| < _ ∧ |coef s.val i + _ * coef v.deref.val i| < _
      rw [deref_val, one, one_mul, abs_lt, abs_lt]; omega
    · have e := r2 i (by show i < 256 * s.val.length; omega)
      have := bd i hi; have h2 := hs i hi
      change coef r.val i = coef s.val i + _ * coef v.deref.val i at e
      rw [deref_val, one, one_mul] at e
      refine ⟨?_, by show coef r.val i ≤ _; push_cast; omega⟩
      show coef r.val i = _
      rw [e, h2.1, ev i hi, List.take_add_one, List.map_append, List.sum_append, ht, bytes_drop, owned, List.getElem?_map,
        List.getElem?_eq_getElem hj', hx, getElem!_pos all.val _ hj']
      simp
  · rintro it it' s e ⟨ls, hs⟩
    unfold content.put_sum_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ls, fun i hi => by rw [(hs i hi).1, List.take_of_length_le (show (owned all.val).length ≤ _ by simp [owned])]⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (modulo_spec m (by omega) s.slice (by show s.val.length ≤ _; omega) fun j hj => ?_) fun r ⟨r1, r2⟩ => ?_
  · show 0 ≤ coef s.val j; rw [hs j (ls ▸ hj)]; positivity
  have lr : r.val.length = count.val := r1.trans ls
  have m1 : 32 * bits.val * count.val ≤ 32 * 18 * 2 ^ 10 := by gcongr; exact hb.2
  generalize ez : alloc.vec.Vec.deref _ = t
  have et : t.val = r.val := by rw [← ez, deref_val]; rfl
  refine spec_mono (pack_put_spec out t bits (by omega) (by show out.val.length + 32 * bits.val * t.val.length ≤ _; rw [et, lr]; omega)) fun y hy => ?_
  rw [hy]
  refine congrArg (bytes out.val ++ ·) (bitPack_congr (show t.val.length = _ by rw [et, lr]) fun i => ?_)
  have hi := i.isLt
  have e := r2 i (by show _ < 256 * s.val.length; omega)
  change coef r.val i = coef s.val i % _ at e
  simp only [Fin.val_cast]
  rw [et, e, hs i (by omega), ← Int.natCast_mod]
  have := (Nat.mod_lt (((owned all.val).map fun x => (streamOf (x.drop a.val)).field 0 bits.val i).sum) hm.1).trans_le hm.2
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this), Int.toNat_natCast]
end Rime.Mldsa87.StampedTie
