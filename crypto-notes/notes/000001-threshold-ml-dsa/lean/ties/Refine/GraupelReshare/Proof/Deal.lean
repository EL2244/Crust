import Refine.GraupelReshare.Proof.Run
import Refine.GraupelReshare.Proof.Values
import Refine.Graupel.Proof.Sampler
import Refine.Graupel.Proof.Prepared
/-! # The values that an old signer deals -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Deal
open Refine.Graupel.Sampler
theorem weights27 : ∀ i < 27, (if i + 1 = 27 then ((542 * 2 ^ 61 : ℕ) : ℤ) else graupel.sampler.WEIGHTS.val[i]!.val) =
    ((chainWeights 26 (542 * 2 ^ 61)).getD i 0 : ℕ) ∧ (chainWeights 26 (542 * 2 ^ 61)).getD i 0 ≤ 2 ^ 71 := by
  unfold graupel.sampler.WEIGHTS
  decide +kernel
/-- The bytes of one blind. -/
def Reads27 (x : List U8) (u : BlindBytes) : Prop := 432 ≤ x.length ∧ ∀ j : Fin 27, fixed 16 ((x.drop (16 * j)).take 16) = u j
theorem weighted27_spec (x : Slice U8) (count : Usize) (last : I128) (u : BlindBytes) (hc : count.val = 27) (hx : Reads27 x.val u)
    (hl : last.val = 542 * 2 ^ 61) :
    graupel.sampler.weighted x count last ⦃ r => r.val = blind u ⦄ := by
  have hw := weights27
  unfold graupel.sampler.weighted graupel.sampler.weighted_loop
  have hl' := hx.1
  refine spec_mono (index_loop _ (fun k (s : I128) => |s.val| ≤ k * 2 ^ 79 ∧
    s.val = ∑ j ∈ range k, ((chainWeights 26 (542 * 2 ^ 61)).getD j 0 : ℕ) * tableScan (u (.ofNat 27 j)))
    (fun s : I128 => s.val = blind u) _ _ _ (by scalar_tac) (by simp) ?_ ?_) fun s hs => hs
  · rintro k it it' s hk en ⟨hs1, hs2⟩
    unfold graupel.sampler.weighted_loop.body
    simp only [en, bind_tc_ok]
    obtain ⟨hw1, hw2⟩ := hw k.val (by omega)
    step as ⟨k1, hk1⟩
    have hweight : (if k1 = count then Result.ok last else Array.index_usize graupel.sampler.WEIGHTS k) ⦃ (t : I128) =>
        t.val = ((chainWeights 26 (542 * 2 ^ 61)).getD k.val 0 : ℕ) ⦄ := by
      split
      · rw [if_pos (by scalar_tac)] at hw1
        exact (spec_ok _).2 (by rw [hl]; exact_mod_cast hw1)
      · rw [if_neg (by scalar_tac)] at hw1
        step as ⟨t, ht⟩
        rw [← hw1, ht]; simp_lists
    step with hweight as ⟨t, ht⟩
    step as ⟨s0, back, hs0, hback⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨s1, hs1', hs1''⟩
    have : s0.length = s1.length := by rw [hs1'', Slice.length, hs0]; scalar_tac
    step as ⟨s2, hs2'⟩
    step with gauss_spec as ⟨g, hg⟩
    have e : fixed 16 (back s2).val = u (.ofNat 27 k.val) := by
      rw [hback, hs2', Array.from_slice_val _ _ (by scalar_tac), hs1', ← hx.2, List.slice, h4, h3, h2,
        Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), show 16 * (k.val + 1) - 16 * k.val = 16 by omega]
    rw [e] at hg
    have hb := abs_le.1 (scan_le (u (.ofNat 27 k.val)))
    step as ⟨g', hg'⟩
    have eg : g'.val = g.val := by rw [hg', cast128]
    step as ⟨p, hp⟩
    step as ⟨s', hs'⟩
    have hm : |(((chainWeights 26 (542 * 2 ^ 61)).getD k.val 0 : ℕ) : ℤ) * g.val| ≤ 2 ^ 71 * 155 := by
      rw [abs_mul, Nat.abs_cast, hg]
      exact mul_le_mul (by exact_mod_cast hw2) (scan_le _) (abs_nonneg _) (by norm_num)
    rw [abs_le] at hm hs1
    have ep : p.val = ((chainWeights 26 (542 * 2 ^ 61)).getD k.val 0 : ℕ) * g.val := by
      rw [hp, core.num.I128.wrapping_mul_val_eq, ht, eg, bmod128] <;> omega
    have es : s'.val = s.val + p.val := by rw [hs', core.num.I128.wrapping_add_val_eq, bmod128] <;> omega
    refine ⟨_, rfl, ?_, by rw [sum_range_succ, es, ep, hs2, hg]⟩
    rw [abs_le, Nat.cast_succ]; omega
  · rintro it it' s en ⟨_, hs⟩
    unfold graupel.sampler.weighted_loop.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, hc, blind, ← Fin.sum_univ_eq_sum_range (fun j => (((chainWeights 26 (542 * 2 ^ 61)).getD j 0 : ℕ) : ℤ) *
      tableScan (u (.ofNat 27 j))) 27]
    exact sum_congr rfl fun j _ => by rw [Fin.ofNat_val_eq_self]
theorem blind_le (u : BlindBytes) : |blind u| < 2 ^ 90 := by
  rw [blind]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans
    (?_ : ∑ j : Fin 27, (((chainWeights 26 (542 * 2 ^ 61)).getD j 0 : ℕ) : ℤ) * 155 ≤ 2 ^ 89))) (by norm_num)
  · rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (scan_le _) (Nat.cast_nonneg _)
  · decide +kernel

theorem point_val : graupel_reshare.POINT ⦃ n => n.val = 15400 ⦄ := by
  unfold graupel_reshare.POINT graupel_reshare.BLINDS; step*
theorem blinds_val : graupel_reshare.BLINDS.val = 40 := by unfold graupel_reshare.BLINDS; rfl
theorem limbs_of_pieces {n : ℕ} (g : ℕ → List U32) (x : ℕ → ZQ) (hl : ∀ i < 6, (g i).length = n)
    (h : ∀ i < 6, ∀ k < n, (g i)[k]!.val = (x k).val % prime i) : Limbs n ((List.range 6).flatMap g) x := by
  have e : (List.range 6).flatMap g = (List.range (6 * n)).map fun j => (g (j / n))[j % n]! := by
    rw [← Values.flatMap_range 6 n fun i k => (g i)[k]!]
    refine List.flatMap_congr fun i hi => ?_
    have hi := hl i (List.mem_range.1 hi)
    exact List.ext_getElem (by simp [hi]) fun k h1 _ => by simp [h1]
  rw [e]
  refine ⟨by simp, fun i hi k hk => ?_⟩
  have hk' : n * i + k < 6 * n := by nlinarith
  rw [getElem!_pos _ _ (by simpa using hk'), List.getElem_map, List.getElem_range, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, h i hi k hk]
theorem limbs_of_nats {n : ℕ} {v : List U32} {x : ℕ → ZQ} (h : nats v = Values.limbList n x) : Limbs n v x := by
  have hl : v.length = 6 * n := by rw [← nats_length, h, Values.limbList_length]
  refine ⟨hl, fun i hi k hk => ?_⟩
  have b : n * i + k < 6 * n := by nlinarith
  rw [← Values.limbList_get n x i k hi hk, ← h, getElem!_pos v _ (by omega), getElem!_pos (nats v) _ (by simp; omega)]
  simp [nats]
theorem piece_get {n : ℕ} {v : List U32} {x : ℕ → ZQ} (h : Limbs n v x) {i : ℕ} (hi : i < 6) :
    ((v.drop (n * i)).take n).length = n ∧ ∀ k < n, ((v.drop (n * i)).take n)[k]!.val = (x k).val % prime i := by
  have b : n * i + n ≤ 6 * n := by nlinarith
  have hl := h.1
  have l : ((v.drop (n * i)).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
  refine ⟨l, fun k hk => ?_⟩
  rw [← h.2 i hi k hk, getElem!_pos _ k (by omega), getElem!_pos v _ (by omega), List.getElem_take, List.getElem_drop]
/-- Two vectors modulo Q in a row, limb by limb. -/
theorem in_a_row_spec (a b : Slice U32) (m n : ℕ) (x y : ℕ → ZQ) (ha : Limbs m a.val x) (hb : Limbs n b.val y) (hm : m + n ≤ 2 ^ 20) :
    graupel_reshare.in_a_row a b ⦃ out => Limbs (m + n) out.val.val fun k => if k < m then x k else y (k - m) ⦄ := by
  have := usize_big
  have hla : a.val.length = 6 * m := ha.1
  have hlb : b.val.length = 6 * n := hb.1
  unfold graupel_reshare.in_a_row graupel_reshare.in_a_row_loop
  rw [Residues.limbs_val]
  step as ⟨m', hm'⟩
  step as ⟨n', hn'⟩
  have em : m'.val = m := by rw [hm']; simp [hla]
  have en : n'.val = n := by rw [hn']; simp [hlb]
  have hmn : m'.val + n'.val ≤ 2 ^ 20 ∧ 6 * (m'.val + n'.val) ≤ 6 * 2 ^ 20 := by rw [em, en]; omega
  clear hm
  step as ⟨s, hs⟩
  step as ⟨s2, hs2⟩
  simp only [Residues.zz_new, bind_tc_ok]
  refine spec_mono (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    o.val.val = (List.range k).flatMap fun i => (a.val.drop (m * i)).take m ++ (b.val.drop (n * i)).take n)
    (fun o : zeroize.Zeroizing (alloc.vec.Vec U32) => o.val.val = (List.range 6).flatMap fun i =>
      (a.val.drop (m * i)).take m ++ (b.val.drop (n * i)).take n) _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun o ho => ?_
  · intro k it it' o hk en' ho
    have hk' : k.val < 6 := by scalar_tac
    unfold graupel_reshare.in_a_row_loop.body
    simp only [en', bind_tc_ok, Residues.zz_mut]
    have hol : o.val.val.length ≤ 6 * (m + n) := by
      rw [ho, List.length_flatMap]
      calc _ ≤ ((List.range k.val).map fun _ => m + n).sum := List.sum_le_sum fun i _ => by simp; omega
        _ ≤ 6 * (m + n) := by simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; exact Nat.mul_le_mul (by omega) le_rfl
    have b1 : m * k.val + m ≤ 6 * m := by nlinarith
    have b2 : n * k.val + n ≤ 6 * n := by nlinarith
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    · rw [e2, em]; calc (k.val + 1) * m ≤ 6 * m := Nat.mul_le_mul_right _ (by omega)
        _ ≤ Usize.max := by omega
    have c1 : i1.val ≤ i3.val := by rw [e1, e3, e2]; exact Nat.mul_le_mul_right _ (by omega)
    have c2 : i3.val ≤ a.val.length := by rw [e3, e2, em, hla, Nat.mul_comm]; nlinarith
    step as ⟨s1, es1, ls1⟩
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o.val s1 (by
      rw [es1]; simp only [List.slice, List.length_take, List.length_drop]; omega) as ⟨o1, eo1⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    · rw [e5, en]; calc (k.val + 1) * n ≤ 6 * n := Nat.mul_le_mul_right _ (by omega)
        _ ≤ Usize.max := by omega
    have c3 : i4.val ≤ i6.val := by rw [e4, e6, e5]; exact Nat.mul_le_mul_right _ (by omega)
    have c4 : i6.val ≤ b.val.length := by rw [e6, e5, en, hlb, Nat.mul_comm]; nlinarith
    step as ⟨s2', es2', ls2'⟩
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o1 s2' (by
      rw [eo1, es2', es1]; simp only [List.length_append, List.slice, List.length_take, List.length_drop]; omega) as ⟨o2, eo2⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eo2, eo1, ho, es1, es2', List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    congr 2
    · rw [List.slice, e3, e2, e1, em, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left, Nat.mul_comm]
    · rw [List.slice, e6, e5, e4, en, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left, Nat.mul_comm]
  · intro it it' o en' ho
    unfold graupel_reshare.in_a_row_loop.body
    simp only [en', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · rw [ho]
    refine limbs_of_pieces _ _ (fun i hi => by rw [List.length_append, (piece_get ha hi).1, (piece_get hb hi).1]) fun i hi k hk => ?_
    obtain ⟨a1, a2⟩ := piece_get ha hi
    obtain ⟨b1, b2⟩ := piece_get hb hi
    rw [getElem!_pos _ k (by rw [List.length_append]; omega)]
    split
    · rename_i c
      rw [List.getElem_append_left (by omega), ← a2 k c, getElem!_pos _ k (by omega)]
    · rw [List.getElem_append_right (by omega), ← b2 (k - m) (by omega), getElem!_pos _ (k - m) (by omega)]
      simp only [a1]
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (x : graupel_reshare.Run) (o : Role C.L)
/-- The stream of points or of pads between this participant and k. -/
theorem point_stream_spec (other : Usize) (word : Slice U8) (k : Number) (rid : Digest) (pad : Bool)
    (hx : C.Joined c g r x o rid) (hk : k ∈ members o.q) (hne : k ≠ o.me) (ho : other.val = place (members o.q) k)
    (hw : bytes word.val = ascii (if pad then "pad" else "point")) :
    @graupel_reshare.Run.point_stream C.X x other word ⦃ out =>
      Limbs 15400 out.val.val (flat (C.F.prf (C.pairKey g r o k) (.point rid (min o.me k) (max o.me k) pad))) ⦄ := by
  have := usize_big
  set p := C.F.prf (C.pairKey g r o k) (.point rid (min o.me k) (max o.me k) pad) with hp
  unfold graupel_reshare.Run.point_stream graupel_reshare.Run.point_stream_loop0
  rw [Residues.limbs_val]
  step with pair_spec C c g x o other k hx.1 hk ho as ⟨lo, hi, hlo, hhi⟩
  step with point_val as ⟨n, hn⟩
  step as ⟨n6, hn6⟩
  simp only [Residues.zz_new, bind_tc_ok]
  refine index_loop _ (fun j (out : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    nats out.val.val = (List.range j).flatMap fun i => (List.range 15400).map fun m => (flat p m).val % prime i)
    _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro j it it' out hj en hout
    have hj' : j.val < 6 := by scalar_tac
    obtain ⟨e1, -, e3⟩ := Refine.Graupel.primes_val j.val hj'
    rw [getElem!_pos _ _ (by scalar_tac)] at e1
    have hol : out.val.val.length = j.val * 15400 := by
      rw [← nats_length, hout, Values.flatMap_range]; simp
    unfold graupel_reshare.Run.point_stream_loop0.body
    simp only [en, bind_tc_ok]
    step with key_spec C c g r x o other k rid hx hk hne ho as ⟨s, hs⟩
    step as ⟨q, hq⟩
    step with point_val as ⟨n1, hn1⟩
    refine spec_bind (C.prfs.point s x.id lo hi word j n1 q _ _ _ pad hs hlo hhi hw hj' hn1 (hq ▸ e1)) fun v hv => ?_
    rw [hx.2.1, ← hp] at hv
    step with point_val as ⟨n2, hn2⟩
    have hvl : v.val.val.length = 15400 := by rw [← nats_length, hv]; simp
    have inner : graupel_reshare.Run.point_stream_loop0_loop0 ⟨0#usize, n2⟩ out v ⦃ w =>
        nats w.val.val = nats out.val.val ++ nats v.val.val ⦄ := by
      unfold graupel_reshare.Run.point_stream_loop0_loop0
      refine index_loop _ (fun m (w : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
        nats w.val.val = nats out.val.val ++ (nats v.val.val).take m) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro m it2 it2' w hm en2 hw2
        have hm' : m.val < v.val.val.length := by omega
        have hwl : w.val.val.length ≤ 6 * 15400 := by
          rw [← nats_length, hw2, List.length_append, nats_length, List.length_take]; omega
        unfold graupel_reshare.Run.point_stream_loop0_loop0.body
        simp only [en2, bind_tc_ok, Residues.zz_mut, Residues.zz_get]
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨w', hw'⟩
        refine ⟨_, rfl, ?_⟩
        have lt : a.val < 2 ^ 28 := by
          have : a.val ∈ nats v.val.val := List.mem_map.2 ⟨a, ha ▸ List.getElem_mem _, rfl⟩
          rw [hv] at this
          obtain ⟨z, -, e⟩ := List.mem_map.1 this
          rw [← e]; exact (Nat.mod_lt _ (by have := (Residues.prime_bound _ hj').1; omega)).trans e3
        have eb : b.val = a.val := by rw [hb]; scalar_tac
        show nats w'.val = _
        rw [hw', nats_append, hw2, List.take_add_one, List.append_assoc]
        simp [nats, hm', eb, ha]
      · intro it2 it2' w en2 hw2
        unfold graupel_reshare.Run.point_stream_loop0_loop0.body
        simp only [en2, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rw [hw2, List.take_of_length_le (by simp; omega)]⟩
    step with inner as ⟨w, hw2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw2, hout, hv, List.range_succ (n := j.val), List.flatMap_append, List.flatMap_singleton]
  · intro it it' out en hout
    unfold graupel_reshare.Run.point_stream_loop0.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, limbs_of_nats ?_⟩
    rw [hout, show (6#usize).val = 6 from rfl, Values.flatMap_range]
/-- The blinds of an old signer. -/
theorem blinds_spec (rid : Digest) (hx : C.Joined c g r x o rid) :
    @graupel_reshare.blinds C.X x ⦃ out => Limbs 40 out.val.val fun l =>
      ((blind (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .blinds rid) (.ofNat 40 l)) : ℤ) : ZQ) ⦄ := by
  have := usize_big
  set u := C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .blinds rid) with hu
  have hlen : (drawBytes .blinds u).length = 17280 := by
    simp only [drawBytes]
    rw [flatMap_const_length (n := 432) (fun v => by rw [row_length]; simp)]; simp
  unfold graupel_reshare.blinds graupel_reshare.blinds_loop0 graupel_reshare.BLIND_DRAWS graupel_reshare.BLINDS
  rw [Residues.limbs_val]
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with coins_spec C c g x o s x.id i1 .blinds hx.1 (by rw [hs]; decide) (by rw [hx.2.1, ← hu, hlen]; scalar_tac) as ⟨y, hy⟩
  rw [hx.2.1, ← hu] at hy
  have hyl : y.val.val.length = 17280 := by rw [← bytes_length, hy, hlen]
  step as ⟨i2, hi2⟩
  step as ⟨v, hv⟩
  simp only [Residues.zz_new, bind_tc_ok]
  refine index_loop _ (fun k (out : zeroize.Zeroizing (alloc.vec.Vec U32)) => out.val.val.length = 240 ∧
    ∀ i < 6, ∀ l < k, out.val.val[40 * i + l]!.val = ((blind (u (.ofNat 40 l)) : ℤ) : ZQ).val % prime i)
    _ _ _ _ (by simp) ⟨by simp [hv]; scalar_tac, by simp⟩ ?_ ?_
  · rintro k it it' out hk en ⟨hl, hout⟩
    have hk' : k.val < 40 := hk
    unfold graupel_reshare.blinds_loop0.body graupel_reshare.BLIND_DRAWS graupel_reshare.BLIND_LAST
    simp only [en, bind_tc_ok, Residues.zz_get, Residues.limbs_val]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨s1, hs1⟩
    step as ⟨last, hlast⟩
    have hr : Reads27 s1.val (u (.ofNat 40 k.val)) := by
      have e : bytes s1.val = (drawBytes .blinds u).drop (432 * k.val) := by
        rw [hs1, bytes_drop, hy]; congr 1; scalar_tac
      have e' : (bytes s1.val).take 432 = row (List.ofFn (u (.ofNat 40 k.val))) := by
        rw [e]
        refine Prepared.flat_piece _ _ 432 _ (fun v _ => by rw [row_length]; simp) _ ?_
        rw [List.getElem?_ofFn, dif_pos hk']; congr 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt hk'])
      refine ⟨by rw [← bytes_length, e, List.length_drop, hlen]; omega, fun j => ?_⟩
      have := row_piece (List.ofFn (u (.ofNat 40 k.val))) j.val (u (.ofNat 40 k.val) j) (by rw [List.getElem?_ofFn, dif_pos j.2])
      rw [← e', List.drop_take, List.take_take, min_eq_left (by omega), ← bytes_drop, ← bytes_take] at this
      refine List.ofFn_injective ?_
      rw [ofFn_fixed 16 _ (by have := congrArg List.length this; simpa using this), this]
    step with weighted27_spec s1 27#usize last _ rfl hr (by rw [hlast]; simp [I128.size, I128.numBits]; decide) as ⟨w, hw⟩
    have inner : graupel_reshare.blinds_loop0_loop0 ⟨0#usize, 6#usize⟩ out k w ⦃ z => z.val.val.length = 240 ∧
        ∀ i < 6, ∀ l < k.val + 1, z.val.val[40 * i + l]!.val = ((blind (u (.ofNat 40 l)) : ℤ) : ZQ).val % prime i ⦄ := by
      unfold graupel_reshare.blinds_loop0_loop0
      refine index_loop _ (fun m (z : zeroize.Zeroizing (alloc.vec.Vec U32)) => z.val.val.length = 240 ∧
        ∀ i < 6, ∀ l < k.val + 1, (l < k.val ∨ i < m) →
          z.val.val[40 * i + l]!.val = ((blind (u (.ofNat 40 l)) : ℤ) : ZQ).val % prime i)
        _ _ _ _ (by simp) ⟨hl, fun i hi l _ h => hout i hi l (by simpa using h)⟩ ?_ ?_
      · rintro m it2 it2' z hm en2 ⟨zl, hz⟩
        have hm' : m.val < 6 := hm
        obtain ⟨e1, -, -⟩ := Refine.Graupel.primes_val m.val hm'
        rw [getElem!_pos _ _ (by scalar_tac)] at e1
        unfold graupel_reshare.blinds_loop0_loop0.body graupel_reshare.BLINDS
        simp only [en2, bind_tc_ok, Residues.zz_mut]
        step as ⟨q, hq⟩
        step with residue_spec w q m.val hm' (hq ▸ e1) (hw ▸ blind_le _) as ⟨t, ht⟩
        step as ⟨b, hb⟩
        step as ⟨b1, hb1⟩
        step as ⟨old, back, hold, hback⟩
        have eb : b1.val = 40 * m.val + k.val := by scalar_tac
        refine ⟨_, rfl, by simp [hback, zl], fun i hi l hl' h => ?_⟩
        by_cases e : 40 * i + l = b1.val
        · obtain ⟨rfl, rfl⟩ : i = m.val ∧ l = k.val := by omega
          rw [e, ← hw, ← ht]; simp [hback, zl]; rw [List.getElem?_set_self (by omega)]; rfl
        · rw [← hz i hi l hl' (by omega)]; simp [hback, List.getElem?_set, Ne.symm e]
      · rintro it2 it2' z en2 ⟨zl, hz⟩
        unfold graupel_reshare.blinds_loop0_loop0.body
        simp only [en2, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, zl, fun i hi l hl' => hz i hi l hl' (.inr hi)⟩
    step with inner as ⟨z, hz1, hz2⟩
    exact ⟨_, rfl, hz1, hz2⟩
  · rintro it it' out en h
    unfold graupel_reshare.blinds_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Deal
/-- The value at x of the polynomial through the vectors at the points 0, 1 and so on. -/
theorem value_at_spec (ring : graupel_fhe.opening.Ring) (hr : IsRing ring) (values : Slice (zeroize.Zeroizing (alloc.vec.Vec U32)))
    (u : U8) (y : ℕ → ℕ → ZQ) (n : ℕ) (h0 : 0 < values.val.length) (h128 : values.val.length ≤ 128) (hu : u.val ≤ 128)
    (hv : ∀ j, ∀ h : j < values.val.length, Limbs n values.val[j].val.val (y j)) :
    graupel_reshare.value_at ring values u ⦃ out => Limbs n out.val.val fun m =>
      ∑ j ∈ range values.val.length, basis (fun i : ℕ => (i : ZQ)) (range values.val.length) u.val j * y j m ⦄ := by
  have := usize_big
  have hr0 : values.len.val = values.val.length := by simp
  unfold graupel_reshare.value_at graupel_reshare.value_at_loop0 graupel_reshare.value_at_loop1
  -- the points 0, 1, …
  have l0 : loop (fun x => graupel_reshare.value_at_loop0.body x.1 x.2) (({ start := 0#usize, «end» := values.len } :
      core.ops.range.Range Usize), alloc.vec.Vec.with_capacity U8 values.len) ⦃ p =>
      nats p.val = List.range values.val.length ⦄ := by
    refine spec_mono (index_loop _ (fun k (p : alloc.vec.Vec U8) => nats p.val = List.range k)
      (fun p : alloc.vec.Vec U8 => nats p.val = List.range values.val.length) _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_) fun p h => h
    · intro k it it' p hk en hp
      unfold graupel_reshare.value_at_loop0.body
      simp only [en, bind_tc_ok]
      have hpl : p.val.length = k.val := by simpa using congrArg List.length hp
      step as ⟨b, hb⟩
      step as ⟨p', hp'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hp', nats_append, hp, List.range_succ]
      simp [nats]; scalar_tac
    · intro it it' p en hp
      unfold graupel_reshare.value_at_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hp, hr0]⟩
  simp only at l0 ⊢
  step with l0 as ⟨pts, hpts⟩
  have hnd : pts.val.Nodup := by
    have := List.nodup_range (n := values.val.length); rw [← hpts] at this; exact this.of_map _
  have hle : ∀ y ∈ pts.val, y.val ≤ 128 := fun y hy => by
    have : y.val ∈ nats pts.val := List.mem_map.2 ⟨y, hy, rfl⟩
    rw [hpts, List.mem_range] at this; omega
  have hfin : (nats pts.val).toFinset = range values.val.length := by rw [hpts, List.toFinset_range]
  let κ (j : ℕ) : ZQ := basis (fun i : ℕ => (i : ZQ)) (range values.val.length) u.val j
  have l1 : loop (fun x => graupel_reshare.value_at_loop1.body u pts x.1 x.2) (({ start := 0#usize, «end» := values.len } :
      core.ops.range.Range Usize), alloc.vec.Vec.with_capacity (Std.Array U64 6#usize) values.len) ⦃ w =>
      w.val.length = values.val.length ∧ ∀ j < values.val.length, Scalar w.val[j]! (κ j) ⦄ := by
    refine spec_mono (index_loop _ (fun k (w : alloc.vec.Vec (Std.Array U64 6#usize)) =>
      w.val.length = k ∧ ∀ j < k, Scalar w.val[j]! (κ j))
      (fun w : alloc.vec.Vec (Std.Array U64 6#usize) => w.val.length = values.val.length ∧
        ∀ j < values.val.length, Scalar w.val[j]! (κ j)) _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_) fun w h => h
    · rintro k it it' w hk en ⟨hl, hw⟩
      unfold graupel_reshare.value_at_loop1.body
      simp only [en, bind_tc_ok]
      have hk' : k.val < values.val.length := by scalar_tac
      step as ⟨b, hb⟩
      have hbv : b.val = k.val := by rw [hb]; simp; scalar_tac
      have hmem : b ∈ pts.val := by
        have : k.val ∈ nats pts.val := by rw [hpts, List.mem_range]; exact hk'
        obtain ⟨y, hy, e⟩ := List.mem_map.1 this
        rwa [show y = b from UScalar.eq_of_val_eq (by rw [e, hbv])] at hy
      step with lagrange_any pts.deref u b (by simpa using hnd) (by simpa using hle) hu (by simpa using hmem) as ⟨a, ha⟩
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, by simp [hw', hl], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [hw', getElem!_pos _ _ (by simp [hl]; omega), List.getElem_append_left (by omega), ← getElem!_pos]
        exact hw j hj
      · rw [hw', getElem!_pos _ _ (by simp [hl]), List.getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_cons_zero]
        have : (nats pts.deref.val).toFinset = range values.val.length := by simpa using hfin
        rw [this, hbv] at ha; exact ha
    · intro it it' w en hw
      unfold graupel_reshare.value_at_loop1.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [hr0] using hw⟩
  step with l1 as ⟨w, hwl, hw⟩
  exact Ring.combine_spec hr values w.deref n y κ h0 h128 (by simp [hwl]) hv
    fun j hj => by
      have hj' : j < w.val.length := by simpa using hj
      have := hw j (by omega); rw [getElem!_pos w.val j hj'] at this; simpa using this
end Refine.GraupelReshare
