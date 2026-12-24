import Refine.GraupelKeygen.Proof.WeightsBase
/-! # src/claims.rs: the halves of the rows at a prime -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Weigh
omit X
set_option maxRecDepth 20000

/-- The number of the first limb of row r. -/
def firstLimb (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, (shape i).primes.length
theorem flatMap_at {α β : Type} (g : α → List β) : ∀ (l : List α) (r i : ℕ) (hr : r < l.length), i < (g l[r]).length →
    (l.flatMap g)[((l.take r).map fun a => (g a).length).sum + i]? = (g l[r])[i]?
  | a :: l, 0, i, _, hi => by simp [List.getElem?_append_left (show i < (g a).length from hi)]
  | a :: l, r + 1, i, hr, hi => by
    rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem?_append_right (by omega), Nat.add_assoc,
      Nat.add_sub_cancel_left]
    exact flatMap_at g l r i (by simpa using hr) hi
theorem shape_eq {r} (hr : r < shapes.length) : shape r = shapes[r] := by simp [shape, List.getD_eq_getElem?_getD, hr]
theorem firstLimb_eq : ∀ r ≤ 72, firstLimb r = ((shapes.take r).map fun s => (s.primes.map (Form.mod · s.count)).length).sum
  | 0, _ => by simp [firstLimb]
  | r + 1, h => by
    have hr : r < shapes.length := by rw [shapes_length]; omega
    rw [firstLimb, Finset.sum_range_succ, ← firstLimb, firstLimb_eq r (by omega), List.take_succ_eq_append_getElem hr, shape_eq hr,
      List.map_append, List.sum_append]
    simp
theorem limb_form {r i} (hr : r < 72) (hi : i < (shape r).primes.length) :
    limbForms[firstLimb r + i]? = some (.mod (shape r).primes[i] (shape r).count) := by
  have hr' : r < shapes.length := by rwa [shapes_length]
  rw [firstLimb_eq r hr.le, limbForms, flatMap_at _ _ r i hr' (by simpa [← shape_eq hr'] using hi)]
  simp [← shape_eq hr', hi]
theorem pack_len (b : ℕ) (v : List ℕ) : (Wire.pack b v).length = (v.length * b + 7) / 8 := by simp [Wire.pack]
theorem write_piece : ∀ {fs : List Form} {vs : List (List ℕ)}, List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count) fs vs →
    ∀ n f, fs[n]? = some f → ((write fs vs).drop (len (fs.take n))).take f.len = Wire.pack f.bits (vs.getD n [])
  | _, _, .nil, n, f, h => by simp at h
  | g :: fs, v :: vs, .cons hv hs, 0, f, h => by
    obtain rfl : g = f := by simpa using h
    simp only [write, List.zipWith_cons_cons, List.flatten_cons, List.take_zero, len, List.map_nil, List.sum_nil, List.drop_zero, List.getD_cons_zero]
    exact List.take_left' (by rw [pack_len, hv, Form.len])
  | g :: fs, v :: vs, .cons hv hs, n + 1, f, h => by
    have := write_piece hs n f (by simpa using h)
    simp only [write, List.zipWith_cons_cons, List.flatten_cons, List.take_succ_cons, len, List.map_cons, List.sum_cons, List.getD_cons_succ] at this ⊢
    rw [← List.drop_drop, List.drop_left' (by rw [pack_len, hv, Form.len]), this]
theorem len_take_succ {fs : List Form} {n f} (h : fs[n]? = some f) : len (fs.take (n + 1)) = len (fs.take n) + f.len := by
  rw [List.take_add_one, h]; simp [len]
theorem len_take_le (fs : List Form) (n) : len (fs.take n) ≤ len fs := by
  conv_rhs => rw [← List.take_append_drop n fs, len, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _
theorem limb_fine {v : Public} (h : List.Forall₂ (fun (f : Form) (x : List ℕ) => x.length = f.count ∧ ∀ a ∈ x, a < f.modulus) limbForms v.limbs)
    {r i} (hr : r < 72) (hi : i < (shape r).primes.length) : (v.limbs.getD (firstLimb r + i) []).length = (shape r).count ∧
      ∀ a ∈ v.limbs.getD (firstLimb r + i) [], a < (shape r).primes[i] := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 (limb_form hr hi)
  have := List.forall₂_iff_get.1 h
  have h3 := this.2 _ h1 (this.1 ▸ h1)
  simp only [List.get_eq_getElem, h2] at h3
  rw [List.getD_eq_getElem _ _ (this.1 ▸ h1)]
  exact h3
theorem half_fine (seed : Bytes) (s : Shape) {p} (hp : 0 < p) : (half U seed s p).length = s.count ∧ ∀ a ∈ half U seed s p, a < p := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨upTo_length _ _, fun a ha => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
  exact ZMod.val_lt _
theorem words_lt {ty : UScalarTy} {l : List (UScalar ty)} {v : List ℕ} {B} (h : nats l = v) (hv : ∀ a ∈ v, a < B) : ∀ a ∈ l, a.val < B :=
  fun _ ha => hv _ (h ▸ List.mem_map_of_mem ha)
include X in
theorem limb_spec (h : Lawful U) (found) (y seed : Slice U8) (row r) (prime' p : U64) (x : List ℕ) (hr : r < 72) (hrow : RowIs row (shape r))
    (hs : seed.val.length = 32) (hp : prime'.val ∈ (shape r).primes) (hx : x.length = (shape r).count ∧ ∀ a ∈ x, a < prime'.val)
    (hy : bytes y.val = Wire.pack (bitsOf prime'.val) x) : claims.limb found y seed row prime' p ⦃ o => halvesOf o =
      if prime'.val = p.val then some (x, half U (bytes seed.val) (shape r) p.val) else halvesOf found ⦄ := by
  unfold claims.limb
  split
  · exact (spec_ok _).2 (if_neg (by scalar_tac)).symm
  · obtain rfl : prime' = p := by scalar_tac
    obtain ⟨-, -, -, hc, hn, -⟩ := shape_fine r hr
    obtain ⟨-, p1, p2⟩ := chain_fine _ (List.mem_cons_of_mem _ (hc _ hp))
    have : row.count.val ≤ 61440 := by rw [hrow.2.2.2, hn]; split <;> omega
    rw [← pack_eq (by omega)] at hy
    step with Refine.Graupel.read_spec y row.count prime' (by omega) (by omega) as ⟨o, ho⟩
    split
    · rename_i c0
      have e0 : nats c0.val.val = x := Refine.Graupel.pack_inj (by rw [nats_length, hx.1, ← hrow.2.2.2]; exact ho.1)
        (fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact ho.2.1 b hb) hx.2 (ho.2.2.trans hy)
      step as ⟨v, hv⟩
      subst hv
      step with narrow_spec c0.val.deref (fun a ha => (ho.2.1 a (by simpa using ha)).trans (by omega)) as ⟨v1, h1⟩
      step with half_spec h.2.2.1 h.2.2.2.2 seed row r prime' hs hr hrow hp as ⟨z, hz⟩
      step as ⟨v2, hv2⟩
      subst hv2
      step with narrow_spec z.val.deref (fun a ha => (words_lt hz (half_fine _ _ (by omega)).2 a (by simpa using ha)).trans (by omega)) as ⟨v3, h3⟩
      rw [deref_val] at h1 h3
      rw [if_true, ← e0, ← hz, ← h1, ← h3]; rfl
    · exact absurd hy.symm (ho.2 x (hx.1.trans hrow.2.2.2.symm) hx.2)
theorem seed_length (v : Public) : v.seed.length = 32 := by rw [Public.seed, Wire.le, pack_len, List.length_singleton]
theorem size_bits {m : ℕ} (hm : 2 ≤ m) : (m - 1).size = bitsOf m := by
  have := congrArg List.length (pack_eq hm (List.replicate 8 0))
  rw [Refine.Graupel.pack_length, pack_len, List.length_replicate] at this
  omega
include X in
theorem limbs_spec (h : Lawful U) {v : Public} (table : Slice U8) (rows : Slice _) (p : U64) (ht : bytes table.val = v.table)
    (hl : List.Forall₂ (fun (f : Form) (x : List ℕ) => x.length = f.count ∧ ∀ a ∈ x, a < f.modulus) limbForms v.limbs)
    (hrows : List.Forall₂ RowIs rows.val shapes) : claims.limbs table rows p ⦃ x => x.val.map halvesOf = upTo 72 (v.halves U p.val) ⦄ := by
  have lr : rows.val.length = 72 := hrows.length_eq.trans shapes_length
  have hl' := hl.imp fun _ _ h => h.1
  have big := usize_big
  have lt : table.val.length = 32 + len limbForms := by
    rw [← bytes_length, ht, Public.table, List.length_append, seed_length, write_length hl']
  have ll := limbForms_size.2.1
  have sv : graupel_keygen.graupel.table.SEED.val = 32 := by unfold graupel_keygen.graupel.table.SEED; rfl
  unfold claims.limbs claims.limbs_loop0
  refine index_loop _ (fun r (x : alloc.vec.Vec _ × Usize) => x.1.val.map halvesOf = upTo r (v.halves U p.val) ∧
    x.2.val = 32 + len (limbForms.take (firstLimb r))) _ _ _ _ (by simp) ⟨by simp [upTo], by simp [sv, firstLimb, len]⟩ ?_ ?_
  · rintro r it it' ⟨out, a⟩ hr e ⟨h1, h2⟩
    have hr : r.val < 72 := by simpa [lr] using hr
    dsimp only at h1 h2
    have hrow : RowIs (rows.val[r.val]'(by omega)) (shape r) := by
      rw [shape_eq (by rwa [shapes_length])]
      exact (List.forall₂_iff_get.1 hrows).2 _ _ _
    obtain ⟨nd, -, -, hc, hn, -⟩ := shape_fine r hr
    have lp : (rows.val[r.val]'(by omega)).primes.val.length = (shape r).primes.length := by rw [← hrow.2.2.1, nats_length]
    unfold claims.limbs_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨row, er⟩
    rw [← er] at hrow lp
    refine spec_bind (Pₘ := fun x : Usize × Option _ => x.1.val = 32 + len (limbForms.take (firstLimb (r + 1))) ∧
      halvesOf x.2 = v.halves U p.val r) ?_ fun ⟨a1, o⟩ ⟨e1, e2⟩ => ?_
    · unfold claims.limbs_loop0_loop0
      refine index_loop _ (fun i (x : Usize × Option _) => x.1.val = 32 + len (limbForms.take (firstLimb r + i)) ∧
        halvesOf x.2 = if p.val ∈ (shape r).primes.take i then v.halves U p.val r else none) _ _ _ _ (by simp) ⟨h2, by simp [halvesOf]⟩ ?_ ?_
      · rintro i it it' ⟨b, o⟩ hi0 e ⟨g1, g2⟩
        have hi : i.val < (shape r).primes.length := by simpa [lp] using hi0
        dsimp only at g1 g2
        have hf := limb_form hr hi
        have hnext := len_take_succ hf
        have hle := len_take_le limbForms (firstLimb r + i + 1)
        obtain ⟨-, p1, p2⟩ := chain_fine _ (List.mem_cons_of_mem _ (hc _ (List.getElem_mem hi)))
        have pv : (row.primes.val[i.val]'(by omega)).val = (shape r).primes[i.val] := by simp [← hrow.2.2.1, nats]
        have : row.count.val ≤ 61440 := by rw [hrow.2.2.2, hn]; split <;> omega
        unfold claims.limbs_loop0_loop0.body
        simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
        step as ⟨r1, er1⟩
        step as ⟨r2, er2⟩
        rw [← er] at er1 er2
        subst er1 er2
        step as ⟨x, ex⟩
        rw [← ex] at pv
        step with Refine.Graupel.length_spec r2.count x (by omega) (by omega) as ⟨k, hk⟩
        have ek : k.val = (Form.mod (shape r).primes[i.val] (shape r).count).len := by
          rw [hk, size_bits (by omega), pv, hrow.2.2.2]; rfl
        step as ⟨en, hen⟩
        step as ⟨s, s1, s2⟩
        step as ⟨sd, d1, d2⟩
        step as ⟨r3, er3⟩
        step as ⟨r4, er4⟩
        rw [← er] at er3 er4
        subst er3 er4
        step as ⟨x', ex'⟩
        obtain rfl : x' = x := ex'.trans ex.symm
        have es : bytes s.val = Wire.pack (bitsOf x'.val) (v.limbs.getD (firstLimb r + i) []) := by
          have := write_piece hl' _ _ hf
          rw [s1, List.slice, bytes_take, bytes_drop, ht, Public.table, g1, ← List.drop_drop, List.drop_left' (seed_length v), hen, g1,
            Nat.add_sub_cancel_left, ek, this, pv]; rfl
        have ed : bytes sd.val = v.seed := by
          rw [d1, List.slice, List.drop_zero, bytes_take, ht, Public.table, sv]; exact List.take_left' (seed_length v)
        step with limb_spec h o s sd r4 r x' p _ hr hrow (by rw [← bytes_length, ed, seed_length]) (pv ▸ List.getElem_mem hi)
          (pv ▸ limb_fine hl hr hi) es as ⟨o', ho'⟩
        refine ⟨_, rfl, by dsimp only; rw [← Nat.add_assoc]; omega, ?_⟩
        dsimp only
        rw [ho', List.take_succ_eq_append_getElem hi, ← pv]
        by_cases c : x'.val = p.val
        · have hm : p.val ∈ (shape r).primes := c ▸ pv ▸ List.getElem_mem hi
          rw [if_pos c, if_pos (by simp [c]), Public.halves, if_pos hm, ed, ← c, pv, nd.idxOf_getElem]; rfl
        · rw [if_neg c, g2]
          exact if_congr (by simp [Ne.symm c]) rfl rfl
      · rintro it it' ⟨b, o⟩ e ⟨g1, g2⟩
        unfold claims.limbs_loop0_loop0.body
        simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
        simp only [vec_len_val, lp, List.take_length] at g1 g2
        refine (spec_ok _).2 ⟨_, rfl, by rw [g1, firstLimb, firstLimb, Finset.sum_range_succ], g2.trans ?_⟩
        split
        · rfl
        · rw [Public.halves, if_neg ‹_›]
    · have : out.val.length = r.val := by simpa using congrArg List.length h1
      simp only [Std.uncurry_apply_pair]
      step as ⟨o', ho'⟩
      exact ⟨_, rfl, by rw [ho', List.map_append, h1, upTo_succ, ← e2]; rfl, e1⟩
  · rintro it it' ⟨out, a⟩ e ⟨h1, -⟩
    unfold claims.limbs_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lr] using h1⟩
end Weigh
end Refine.GraupelKeygen
