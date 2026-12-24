import Refine.AllLive.Proof.Party.Mask
/-! # One response: the nonce, the shift and the masks -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open Refine.Mldsa (rq si centre1 norm1 intProduct)

theorem product_at {n : ℕ} (c : Poly) (hc : Red c) (v : List SignedPoly) (i : Fin (n * 256)) :
    (intProduct (centre1 (rq c)) (si v[i.val / 256]!))[i.val % 256] = scale (chal c) (Refine.Gauss.flat n v) i := by
  have hi := i.isLt
  simp only [intProduct, Vector.getElem_ofFn]
  unfold scale ringMul
  refine Finset.sum_congr rfl fun k _ => ?_
  have get (j : Fin 256) : (centre1 (rq c))[j] = chal c j := congrFun (chal_get c hc) j
  rw [get, flat_apply, show (finProdFinEquiv (i.divNat, k)).val = 256 * (i.val / 256) + k.val by simp [finProdFinEquiv, add_comm],
    int_at _ _ _ k.isLt, Fin.getElem_fin, Refine.Mldsa.si_getElem]
  rfl
theorem norm_chal (c : Poly) (hc : Red c) (h : ∀ j, |chal c j| ≤ 1) : norm1 (centre1 (rq c)) ≤ 1 := by
  refine (Refine.Mldsa.norm1_le _ _).2 fun j => ?_
  have e : (centre1 (rq c))[j] = chal c j := congrFun (chal_get c hc) j
  have := h j
  generalize (centre1 (rq c))[j] = u at e ⊢
  rw [← e, Int.abs_eq_natAbs] at this; omega
variable [X : all_live.Ext] {φ : Fns} {O : Oracles} {r : Row}

/-- The mask of the pair with party j, with its sign, and none for the party itself. -/
def signedMask (O : Oracles) (a : Signer r) (lb : Dig) (k : ℕ) (j : r.Party) : Vec 5 Fq :=
  let m := AllLive.maskOf fun p => (O.h "mask" (bs (a.keys j) ++ bs lb ++ le16 k)).cut (10 * p.val) 10
  if j = a.i then 0 else if a.i < j then m else -m
omit X in
theorem run_masks (a : Signer r) (lb : Dig) (k : Fin r.K) :
    run (κ := φ) O (AllLive.masks a lb k) = ∑ j, signedMask O a lb k.val j := by
  simp only [AllLive.masks, value_bind, value_each, value_pure]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold signedMask
  by_cases e : j = a.i
  · simp only [if_pos e, value_pure, neg_zero, ite_self]
  · simp only [if_neg e, value_map]; rfl

theorem response_spec' (hX : Computes φ O) (hr : r ∈ rows) {x : party.Signer} {a : Signer r} (hx : IsSigner φ O x a)
    (label : Array U8 64#usize) (k : Usize) (hk : k.val < r.K) (c : Poly) (hc : Red c) (hc1 : ∀ j, |chal c j| ≤ 1)
    (y : piece.Pair) {p : Pair} (hy : IsPair y p) (hp : ∀ j, |p.1 j| ≤ 2 ^ 21) :
    party.Signer.response x label k c y ⦃ z => z.val.length = 5 ∧ AllRed z.val 5 ∧
      fqs 5 z.val = modq (p.1 + scale (chal c) a.x.1) + ∑ j, signedMask O a (dig label) k.val j ⦄ := by
  have ⟨_, k805⟩ := (tame hr).K
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have row := hx.row
  have x7 := (size_of_passes hr hx.passes).1
  have c1 := norm_chal c hc hc1
  have sum := weight_le c1
  have sum' : ∑ j, (chal c j).natAbs ≤ 256 := (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by
    have := hc1 j; rw [Int.abs_eq_natAbs] at this; omega).trans (by simp)
  have cx : size (scale (chal c) a.x.1) ≤ 1792 := (size_scale _ _).trans (Nat.mul_le_mul sum' x7)
  have p21 : size p.1 ≤ 2 ^ 21 := size_le_iff.2 fun j => by have := hp j; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  unfold party.Signer.response party.Signer.response_loop0 party.Signer.response_loop1
  rw [L_val]
  refine spec_bind (copies_spec core.clone.CloneU32 (fun _ => rfl) _ _) fun v hv => ?_
  step as ⟨z, hz⟩
  refine spec_bind (fill_held (fun s : alloc.vec.Vec Poly => s.val) (fun _ => True) (x, ·) _
    (fun l (u : Poly) => Red u ∧ rq u = Vector.zipWith (· + ·) (Fips204.toRq (si y.one.val[l]!))
      (Fips204.toRq (intProduct (centre1 (rq c)) (si x.piece.one.val[l]!)))) 5#usize z (by rw [hz, hv]; simp) trivial ?_ ?_) ?_
  · intro l it it' s hl e ls _ _
    have hl' : l.val < 5 := hl
    have ls' : s.val.length = 5 := ls
    unfold party.Signer.response_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (vec_index y.one l (by rw [hy.one]; exact hl')) fun b hb => ?_
    refine spec_bind (Refine.Mldsa.lifted_spec b (hb ▸ (norm_si hy.fst p21 hl').trans_lt (by decide))) fun u ⟨u1, u2⟩ => ?_
    step as ⟨_, back, _, hback⟩
    have lb : (back u).val.length = 5 := by rw [hback]; simp [ls']
    step as ⟨u', back', hu', hback'⟩
    have eu : u' = u := by subst hback; rw [hu']; simp
    refine spec_bind (vec_index x.piece.one l (by rw [hx.piece.one]; exact hl')) fun d hd => ?_
    have d7 := hd ▸ norm_si hx.piece.fst x7 hl'
    refine spec_bind (Refine.Mldsa.challenge_times_spec c d hc c1 ((Nat.mul_le_mul sum d7).trans_lt (by norm_num))) fun t ht => ?_
    have small : norm1 (si t) < q := lt_of_le_of_lt ((Refine.Mldsa.norm1_le _ 1792).2 fun j => by
      have e := product_at (n := 5) c hc x.piece.one.val ⟨256 * l.val + j.val, by have := j.isLt; omega⟩
      simp only [show (256 * l.val + j.val) / 256 = l.val by have := j.isLt; omega,
        show (256 * l.val + j.val) % 256 = j.val by have := j.isLt; omega] at e
      rw [ht, hd, Fin.getElem_fin, e, hx.piece.fst]
      exact size_le_iff.1 cx _) (by decide)
    refine spec_bind (Refine.Mldsa.lifted_spec t small) fun w ⟨w1, w2⟩ =>
      spec_bind (Refine.Mldsa.add_assign_spec u' w (eu ▸ u1) w1) fun o ⟨o1, o2⟩ => ?_
    refine (spec_ok _).2 ⟨back' o, o, o1, ?_, ?_, rfl⟩
    · rw [o2, eu, u2, w2, hb, ht, hd]
    · rw [hback', hback]; simp
  · intro it it' s e
    simp [party.Signer.response_loop0.body, e]
  rintro _ ⟨z1, rfl, -, l1, k1⟩
  simp only [uncurry_apply_pair]
  have base : fqs 5 z1.val = modq (p.1 + scale (chal c) a.x.1) := funext fun i => by
    have := i.isLt
    rw [fqs_apply, (k1 _ (by show _ < 5; omega)).2, Vector.getElem_zipWith, toRq_si, hy.fst, Fips204.toRq, Vector.getElem_map,
      product_at c hc, hx.piece.fst]
    exact (Int.cast_add _ _).symm
  have n : x.g.row.n.val = r.N := row.n
  step as ⟨top, htop⟩
  refine span_loop steps16 _ (fun m (s : alloc.vec.Vec Poly) => s.val.length = 5 ∧ AllRed s.val 5 ∧ fqs 5 s.val =
    fqs 5 z1.val + ∑ j : r.Party with j.val + 1 < m, signedMask O a (dig label) k.val j) _ _ _ _
    ⟨l1, ⟨l1.ge, fun l hl => (k1 l hl).1⟩, by simp⟩ ?_ ?_
  · rintro j it it' s j1 jn e ⟨ls, red, val⟩
    have j1 : 1 ≤ j.val := j1
    let t : r.Party := ⟨j.val - 1, by omega⟩
    have et : j.val = t.val + 1 := by show _ = j.val - 1 + 1; omega
    have split : ∑ i : r.Party with i.val + 1 < j.val + 1, signedMask O a (dig label) k.val i =
        ∑ i : r.Party with i.val + 1 < j.val, signedMask O a (dig label) k.val i + signedMask O a (dig label) k.val t := by
      rw [add_comm (Finset.sum _ _), ← Finset.sum_insert (by simp; omega)]
      refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hi := hx.i
    unfold party.Signer.response_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    split
    · rename_i ne
      have ne : t ≠ a.i := fun e => by
        have : j = x.i := UScalar.eq_of_val_eq (by rw [hi, ← e]; exact et)
        simp [this] at ne
      refine spec_bind (key_spec hr _ hx.keys j t et) fun key hkey => ?_
      rw [L_val]
      refine spec_bind (Usize.mul_spec (by have := usize_big; show 2560 * 5 ≤ _; omega)) fun len hlen => ?_
      have hlen : len.val = 12800 := hlen
      have kl : key.val.length = 32 := by rw [← bytes_length, hkey, List.length_ofFn]
      refine spec_bind (hX.mask key label _ len (by show key.val.length ≤ _; omega) (by omega)) fun b hb => ?_
      have bl : b.val.length = 12800 := by rw [← bytes_length, hb, first, List.length_ofFn, hlen]
      simp only [alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (add_mask_spec _ _ _ (by rw [deref_val]; exact bl) ls red) fun w ⟨w1, w2, w3⟩ => ?_
      refine (spec_ok _).2 (.inl ⟨_, rfl, w1, w2, w3.trans ?_⟩)
      have cast : (UScalar.cast .U16 k).val = k.val := by scalar_tac
      have read : (fun p : Fin (5 * 256) => part (bytes b.deref.val) (10 * p.val) 10) =
          fun p => (O.h "mask" (bs (a.keys t) ++ bs (dig label) ++ le16 k.val)).cut (10 * p.val) 10 := funext fun p => by
        have := p.isLt
        rw [deref_val, hb, part_first _ (by omega), hkey, bs_dig, cast]
      have up : decide (x.i < j) = true ↔ a.i < t := by
        rw [decide_eq_true_iff, Fin.lt_def]; show x.i.val < j.val ↔ _; omega
      rw [split, ← add_assoc, ← val, signedMask, if_neg ne, read]
      simp only [up]; rfl
    · rename_i eq
      have eq : t = a.i := Fin.ext (by
        have : j.val = x.i.val := by simpa using eq
        omega)
      refine (spec_ok _).2 (.inl ⟨_, rfl, ls, red, ?_⟩)
      rw [split, val, signedMask, if_pos eq, add_zero]
  · rintro it it' s e ⟨ls, red, val⟩
    unfold party.Signer.response_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ls, red, ?_⟩
    rw [val, base, Finset.filter_true_of_mem fun j _ => by have := j.isLt; show _ < max 1 top.val; omega]
end AllLive.Tie
