import Refine.Seed.Proof.Batch.Inv
import Refine.Seed.Proof.Lock

/-! # The keys of a batch -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (dealing parts sharing checked slices maskedOf extract valuesOf)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {m : Member F (types st)}

/-! ## Secrets, seeds and blocks -/

theorem secretWith_congr {a a' q q' : List F} (ha : ∀ i < 8224, a.getD i 0 = a'.getD i 0) (hq : ∀ i < 8224, q.getD i 0 = q'.getD i 0) :
    secretWith a q = secretWith a' q' := by
  have e : ((List.range 8224).filter fun i => q.getD i 0 ≠ 0 ∧ HasRoot (q.getD i 0)) =
      (List.range 8224).filter fun i => q'.getD i 0 ≠ 0 ∧ HasRoot (q'.getD i 0) :=
    List.filter_congr fun i hi => by rw [hq i (List.mem_range.1 hi)]
  have lt : ∀ k, ((List.range 8224).filter fun i => q'.getD i 0 ≠ 0 ∧ HasRoot (q'.getD i 0)).getD k 0 < 8224 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases h : ((List.range 8224).filter fun i => q'.getD i 0 ≠ 0 ∧ HasRoot (q'.getD i 0))[k]? with
    | none => decide
    | some x => exact List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getElem? h))
  unfold secretWith
  dsimp only
  rw [e]
  generalize ((List.range 8224).filter fun i => q'.getD i 0 ≠ 0 ∧ HasRoot (q'.getD i 0)) = U at lt ⊢
  have c : (∀ i < 8224, q.getD i 0 = 0 ∨ HasRoot (q.getD i 0)) ↔ ∀ i < 8224, q'.getD i 0 = 0 ∨ HasRoot (q'.getD i 0) :=
    forall₂_congr fun i hi => by rw [hq i hi]
  by_cases d : (∀ i < 8224, q'.getD i 0 = 0 ∨ HasRoot (q'.getD i 0)) ∧ 8192 ≤ U.length
  · rw [if_pos d, if_pos ⟨c.2 d.1, d.2⟩]; simp only [ha _ (lt _), hq _ (lt _)]
  · rw [if_neg d, if_neg fun x => d ⟨c.1 x.1, x.2⟩]

theorem secretWith_some (a a' q : List F) : (secretWith a q).isSome = (secretWith a' q).isSome := by
  unfold secretWith
  dsimp only
  rw [Bool.eq_iff_iff, Option.isSome_ite, Option.isSome_ite]

theorem secretWith_length {a q b : List F} (h : secretWith a q = some b) : b.length = 2048 := by
  unfold secretWith at h
  dsimp only at h
  obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
  rw [← Option.some.inj h]; exact List.length_ofFn

theorem slice_getD (l : List F) (a n : ℕ) {i : ℕ} (hi : i < n) : ((l.drop a).take n).getD i 0 = (l.drop a).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem number_digit : ∀ (x : Common.Bytes) (i : ℕ) (h : i < x.length), Rust.number x / 256 ^ i % 256 = (x[i]).val
  | a :: x, 0, _ => by rw [number_cons]; simp
  | a :: x, i + 1, h => by
    rw [number_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (a.val + 256 * Rust.number x) / 256 = Rust.number x by
      have := a.isLt; omega]
    exact number_digit x i (by simpa using h)

theorem seed_bytes (r : Std.Array U8 32#usize) : nats r.val = List.ofFn fun i : Fin 32 =>
    Rust.number (Rust.bytes r.val) / 256 ^ i.val % 256 := by
  have l : r.val.length = 32 := by simp
  refine List.ext_getElem (by rw [List.length_ofFn, Rust.nats_length, l]) fun i h1 _ => ?_
  rw [List.getElem_ofFn, number_digit _ _ (by simpa [Rust.bytes, nats] using h1)]
  simp only [nats, Rust.bytes, List.getElem_map]; rfl

theorem blocks4 (l : List F) (h : l.length = 1024) : (List.finRange 4).flatMap (fun i => List.ofFn (block l i.val)) = l := by
  have := (flatMap_slices l (256 * ·) (fun _ => 256) 4 fun k _ => by omega).1
  rw [List.drop_zero, List.take_of_length_le (by omega), ← List.map_coe_finRange_eq_range, List.flatMap_map] at this
  exact Eq.trans (List.flatMap_congr fun i _ => ofFn_getD l _ 256 (by omega)) this

/-- The points of t and of the offset that one key adds. -/
noncomputable def keyPoints (H : Calls) (ρ : List ℕ) (b t : List F) : List F :=
  (List.finRange 4).flatMap (fun i => List.ofFn (∑ j : Fin 4,
      baseMul (block (H.matrix ρ i.val j.val) 0) (nttOne (block b j.val)) + nttOne (block b (4 + i.val)))) ++
    List.ofFn fun g : Fin 205 => _root_.Seed.Keys.pack (kvec b) g - t.getD g.val 0

theorem keyPoints_length (H : Calls) (ρ b t) : (keyPoints H ρ b t).length = 1229 := by
  rw [keyPoints, List.length_append, List.length_ofFn, List.length_flatMap]
  simp only [List.length_ofFn, List.map_const', List.sum_replicate, List.length_finRange]; rfl

theorem add_key_spec [varve_keys.Ext] (hH : CallsAre H) (big : 2 ^ 63 ≤ Usize.max) (both : Slice U16)
    (rho : Std.Array U8 32#usize) (tail : Slice U16) (list : alloc.vec.Vec U16) {b t lo : List F} (hb : Is both.val b)
    (lb : b.length = 2048) (ht : Is tail.val t) (lt : 205 ≤ t.length) (hl : Is list.val lo) (ll : lo.length ≤ 2 ^ 40) :
    varve_keys.batch.add_key both rho tail list ⦃ r => Is r.2.val (lo ++ keyPoints H (nats rho.val) b t) ⦄ := by
  have hV : varve_keys.ring.VECTOR.val = 1024 := by simp [varve_keys.ring.VECTOR]
  have l1 := hb.len
  have l2 := hl.len
  unfold varve_keys.batch.add_key
  step as ⟨s, e1, e1'⟩
  (try dsimp only); refine spec_bind (packs.2.1 s (by omega)) ?_; rintro v ⟨v1, v2, v3⟩
  have iv : Is v.val (List.ofFn (_root_.Seed.Keys.pack (kvec b))) := by
    refine is_iff.2 ⟨v2, fvs_eq _ _ (by rw [List.length_ofFn]; exact v1) fun g hg => ?_⟩
    have hg : g < 205 := v1 ▸ hg
    rw [getElem!_pos (List.ofFn _) g (by rwa [List.length_ofFn]), List.getElem_ofFn]
    refine (v3 ⟨g, hg⟩).trans (congrFun (congrArg _ (funext₂ fun i k => ?_)) _)
    rw [e1, (hb.slice 0 _).eq, hV]
    exact slice_getD b 0 _ (by omega)
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (sub_is v.slice tail iv ht (by rwa [List.length_ofFn])) ?_; rintro off ho
  (try dsimp only); refine spec_bind (transforms.1 both (by simp only [Slice.length]; omega)) ?_; rintro b1 ⟨n1, n2, n3⟩
  simp only [Slice.length] at n1 n3
  step as ⟨s4, e4, e4'⟩
  (try dsimp only); refine spec_bind (transforms.2.2 rho.to_slice s4 (by omega) fun i j _ _ => spec_mono (hH.2.2.2.2.2.2.2 _ i j) fun e he =>
    ⟨he.1, Is.red he.2⟩) ?_; rintro vec ⟨m1, m2, A, m3, m4⟩
  step as ⟨s6, e6, e6'⟩
  have i1 : Is b1.val (fvs b1.val) := is_iff.2 ⟨n2 hb.red, rfl⟩
  have l3 : (fvs vec.val).length = 1024 := by rw [fvs, List.length_map]; exact m1
  have l4 : (fvs b1.val).length = 2048 := by rw [fvs, List.length_map]; omega
  (try dsimp only); refine spec_bind (add_is vec.slice s6 (is_iff.2 ⟨m2, rfl⟩) (e6 ▸ i1.drop _) (by rw [List.length_drop]; simp only [Session.Proof.slice_val]; omega)) ?_; rintro s7 h7
  have l7 := h7.len
  have lo' := ho.len
  simp only [List.length_zipWith, List.length_drop, List.length_ofFn, Session.Proof.slice_val] at l7 lo'
  (try dsimp only); refine spec_bind (extend16 list _ (by omega)) ?_; rintro list1 e8
  (try dsimp only); refine spec_bind (extend16 list1 _ (by rw [e8, List.length_append]; omega)) ?_; rintro list2 e9
  refine ret ?_
  rw [e9, e8, keyPoints, ← List.append_assoc]
  refine (hl.append ?_).append ?_
  · rw [← blocks4 (List.zipWith _ _ _) (by rw [← h7.len]; omega)] at h7
    convert h7 using 4 with i
    funext k
    have eA : ∀ j : Fin 4, block (H.matrix (nats rho.val) i.val j.val) 0 = A i j := fun j => funext fun x => by
      obtain ⟨e, -, q2, -, q4⟩ := Locks.spec_both (m3 i j ⟨BitVec.ofNat _ i.val⟩ ⟨BitVec.ofNat _ j.val⟩
        (usize_mk_val _ (by omega)) (usize_mk_val _ (by omega)))
        (hH.2.2.2.2.2.2.2 rho.to_slice ⟨BitVec.ofNat _ i.val⟩ ⟨BitVec.ofNat _ j.val⟩)
      rw [usize_mk_val _ (by omega), usize_mk_val _ (by omega), to_slice_val] at q4
      rw [← q2 x, block, Nat.mul_zero, Nat.zero_add]
      exact (Is.getD q4 x.val).symm
    have eB : ∀ j : Fin 4, nttOne (block b j.val) = block (fvs s4.val) j.val := fun j => by
      rw [← hb.eq, ← n3 j (by omega), e4, (i1.slice 0 _).eq, hV]
      exact funext fun x => (slice_getD _ 0 _ (by omega)).symm
    simp only [eA, eB]
    rw [← m4 i, ← hb.eq, ← n3 _ (by omega)]
    simp only [block, Pi.add_apply, Session.Proof.slice_val]
    rw [List.getD_eq_getElem (List.zipWith _ _ _) _ (by rw [List.length_zipWith, List.length_drop]; omega), List.getElem_zipWith, List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    congr 2; omega
  · convert ho using 1
    refine List.ext_getElem (by simp only [List.length_zipWith, List.length_ofFn]; omega) fun g h1 _ => ?_
    rw [List.length_ofFn] at h1
    rw [List.getElem_ofFn, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem]

theorem keys_new_leaf [varve_keys.Ext] (hH : CallsAre H) (run : Std.Array U8 48#usize)
    (keys : alloc.vec.Vec (Option varve_keys.key.Key)) (hst : SetupOk st) (hc : keys.val.length ≤ st.plan.count.val)
    (hk : ∀ x ∈ keys.val, ∀ k ∈ x, k.ek.length = 1568 ∧ k.offset.length = 205 ∧ ∀ y ∈ k.offset.val, y.val < 4096) :
    varve_keys.key.Keys.new st run keys ⦃ ks => ks.sid = st.sid ∧ ks.run = run ∧ ks.keys = keys ∧
      ks.tree.val.map dig = nodesOf H.S.node ((List.range keys.val.length).map fun r =>
        H.keyLeaf (dig run) (viewOf st r) (Refine.Seed.leafBytes (keys.val.getD r none))) ⦄ := by
  have := usize_big
  have hp : PlanOk st.plan := hst.2.2.2.2
  have h14 : st.plan.count.val ≤ 2 ^ 14 := hp.2.2.2.1
  generalize hg : (fun r => H.keyLeaf (dig run) (viewOf st r) (Refine.Seed.leafBytes (keys.val.getD r none))) = g
  unfold varve_keys.key.Keys.new varve_keys.key.Keys.new_loop
  apply spec_bind (index_loop _ (fun k (x : alloc.vec.Vec (Std.Array U8 48#usize)) => x.val.map dig = (List.range k).map g)
    (fun x : varve.setup.Setup × alloc.vec.Vec (Std.Array U8 48#usize) =>
      x.1 = st ∧ x.2.val.map dig = (List.range keys.val.length).map g) _ _ _ (by simp) (by simp) ?_ ?_)
  · rintro ⟨st', leaves⟩ ⟨rfl, e⟩
    dsimp only at e
    have ll : leaves.val.length = keys.val.length := by simpa using congrArg List.length e
    change spec (Bind.bind (varve.tree.build (alloc.vec.Vec.deref leaves)) _) _
    apply spec_bind (Trees.build_spec (CallsAre.digests_is hH.1) _ (by simp only [Slice.length, Rust.deref_val]; omega))
    intro v hv
    rw [Rust.deref_val, e] at hv
    exact ret ⟨rfl, rfl, rfl, hv⟩
  · rintro k it it' x hk1 e hx
    unfold varve_keys.key.Keys.new_loop.body
    simp only [e, bind_tc_ok]
    have hk' : k.val < keys.val.length := by scalar_tac
    have lx : x.val.length = k.val := by simpa using congrArg List.length hx
    (try dsimp only); refine spec_bind (Trees.keyed_spec st.plan k hp (by omega)) ?_; rintro i hi
    step as ⟨o, ho⟩
    (try dsimp only); refine spec_bind (Locks.leaf_spec o (hk o (ho ▸ List.getElem_mem hk'))) ?_; rintro v hv
    have ev : nats v.val = Refine.Seed.leafBytes (keys.val.getD k.val none) := by
      rw [List.getD_eq_getElem _ _ hk', ← ho, hv]
      cases o <;> rfl
    (try dsimp only); refine spec_bind (hH.2.2.2.2.1 run i v.deref) ?_; rintro a ha
    step as ⟨x1, hx1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx1, List.map_append, hx, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ha,
      Rust.deref_val, ev, hi, ← hg]; rfl
  · rintro it it' x e hx
    unfold varve_keys.key.Keys.new_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, rfl, by rw [hx]; rfl⟩

theorem idxOf_concat (l : List ℕ) (a r : ℕ) :
    (l ++ [a]).idxOf? r = (l.idxOf? r).or (if r = a then some l.length else none) := by
  rw [List.idxOf?, List.findIdx?_append]
  by_cases c : r = a <;> simp [List.idxOf?, List.findIdx?_cons, c, Ne.symm]

section
variable [varve_keys.Ext] (hH : CallsAre H) (hr : Ready H st)
include hH hr

/-- The ranks, the seeds of the matrices, and the member's points of the keys and offsets. -/
theorem keyed_model (values squares digits tails : Slice U16) (y : _root_.Seed.Phase.Slot (types st) → F)
    (ω : Fin (keys st * 44) → F) (a : Fin (keys st * 8268) → F) (rest : List F) (tl : List F)
    (h1 : Is values.val (List.ofFn a ++ rest)) (h2 : Is squares.val (squaresList y)) (h3 : Is digits.val (List.ofFn ω))
    (h4 : Is tails.val tl) (h5 : tl = [] ∨ tl.length = keys st * 205) :
    varve_keys.batch.keyed st.plan.count values squares digits tails ⦃ r =>
      nats r.1.val = ranks y ∧ r.2.1.val.map (nats ·.val) = (ranks y).map (rhoBytes ω) ∧
      (tl ≠ [] → Is r.2.2.val.val (keysList H y ω (a, fun i => tl.getD i.val 0)) ∧
        r.2.2.val.val.length = (ranks y).length * 1229) ⦄ := by
  have big := hr.1
  have hk : keys st ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have ec : st.plan.count.val = keys st := rfl
  have dg : varve_keys.secret.DIGITS.val = 44 := by unfold varve_keys.secret.DIGITS; rfl
  have tv := VarveKeys.tail_val
  have l1 : keys st * 8268 ≤ values.val.length := by rw [h1.len, List.length_append, List.length_ofFn]; omega
  have l2 : squares.val.length = keys st * 8224 := by rw [h2.len, squaresList, listAt, List.length_map, List.length_range]
  have l3 : digits.val.length = keys st * 44 := by rw [h3.len, List.length_ofFn]
  have l4 := h4.len
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Bool, P = fun r => (secretWith [] ((squaresList y).drop (8224 * r))).isSome := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → List F, G = fun r => keyPoints H (rhoBytes ω r)
    ((secretWith ((List.ofFn a).drop (8224 * r)) ((squaresList y).drop (8224 * r))).getD []) (tl.drop (205 * r)) := ⟨_, rfl⟩
  have hV : varve_keys.ring.VECTOR.val = 1024 := by simp [varve_keys.ring.VECTOR]
  unfold varve_keys.batch.keyed
  (try dsimp only); refine spec_bind secrets.1 ?_; rintro roots ⟨r1, r2, r3⟩
  step as ⟨j, hj⟩
  have ej : j.val = 1229 := by rw [hj, hV, tv]
  step as ⟨j1, hj1⟩
  simp only [wraps]
  refine spec_bind (Pₘ := fun r => nats r.1.val = ranks y ∧ r.2.1.val.map (nats ·.val) = (ranks y).map (rhoBytes ω) ∧
    (tl ≠ [] → Is r.2.2.val (keysList H y ω (a, fun i => tl.getD i.val 0)) ∧
      r.2.2.val.length = (ranks y).length * 1229)) ?_ fun ⟨_, _, _⟩ h => by
        simp only [bind_tc_ok]; exact ret h
  unfold varve_keys.batch.keyed_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec (Std.Array U8 32#usize) × alloc.vec.Vec U16) =>
    nats x.1.val = (List.range k).filter P ∧ x.2.1.val.map (nats ·.val) = ((List.range k).filter P).map (rhoBytes ω) ∧
    (tl ≠ [] → Is x.2.2.val (((List.range k).filter P).flatMap G) ∧ x.2.2.val.length = ((List.range k).filter P).length * 1229))
    _ _ _ _ (by simp) ⟨rfl, rfl, fun _ => ⟨by simpa using Is.nil, by simp⟩⟩ ?_ ?_
  · rintro k it it' ⟨rk, sd, ls⟩ hk' e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have lf : ((List.range k.val).filter P).length ≤ k.val := (List.length_filter_le ..).trans (by simp)
    have lr : rk.val.length ≤ k.val := by rw [← Rust.nats_length, a1]; exact lf
    have ls' : sd.val.length ≤ k.val := by have := congrArg List.length a2; simp only [List.length_map] at this; omega
    unfold varve_keys.batch.keyed_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨fr, hf⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨t0, ht⟩
    have ef : fr.val = 8224 * k.val := by rw [hf, hi]; omega
    have et : t0.val = 8224 * k.val + 8224 := by rw [ht, hi1, hi2]; omega
    step as ⟨s, e1, e1'⟩
    step as ⟨s1, e2, e2'⟩
    have is := h1.slice fr.val t0.val
    have is1 := h2.slice fr.val t0.val
    rw [← e1, show t0.val - fr.val = 8224 by omega, ef] at is
    rw [← e2, show t0.val - fr.val = 8224 by omega, ef] at is1
    (try dsimp only); refine spec_bind (secrets.2.1 s s1 roots.slice (by omega) (by omega) is1.red r1 r2 r3) ?_; rintro o ⟨o1, o2⟩
    rw [is.eq, is1.eq, secretWith_congr (a' := (List.ofFn a).drop (8224 * k.val)) (q' := (squaresList y).drop (8224 * k.val))
      (fun i hi => by
        rw [slice_getD _ _ _ hi, getD_drop, getD_drop, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; omega)])
      fun i hi => slice_getD _ _ _ hi] at o2
    have eP : P k.val = o.isSome := by rw [hP, ← Option.isSome_map (f := fun v => fvs v.val.val), o2]; exact secretWith_some ..
    cases o with
    | none =>
      refine ret ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by simp [eP]), List.filter_nil, List.append_nil]
      exact ⟨a1, a2, a3⟩
    | some both =>
      have fl : (List.range (k.val + 1)).filter P = (List.range k.val).filter P ++ [k.val] := by
        rw [List.range_succ, List.filter_append, List.filter_cons_of_pos (by simp [eP]), List.filter_nil]
      dsimp only
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have e3 : i3.val = 44 * k.val := by rw [hi3, dg]; omega
      have e5 : i5.val = 44 * k.val + 44 := by rw [hi5, hi4, dg]; omega
      step as ⟨s3, e6, e6'⟩
      have is3 := h3.slice i3.val i5.val
      rw [← e6, show i5.val - i3.val = 44 by omega, e3] at is3
      (try dsimp only); refine spec_bind (packs.1 s3 (by omega) is3.red) ?_; rintro rho hrho
      have er : nats rho.val = rhoBytes ω k.val := by
        rw [seed_bytes, hrho, rhoBytes]
        simp only [is3.getD, slice_getD _ _ _ (Fin.isLt _), getD_drop]
      step as ⟨rk1, e7⟩
      step as ⟨sd1, e8⟩
      have b1 : nats rk1.val = (List.range (k.val + 1)).filter P := by rw [fl, e7, Session.Proof.nats_append, a1]; rfl
      have b2 : sd1.val.map (nats ·.val) = ((List.range (k.val + 1)).filter P).map (rhoBytes ω) := by
        rw [fl, e8, List.map_append, List.map_append, a2, List.map_singleton, List.map_singleton, er]
      have em : core.slice.Slice.is_empty tails = ok (decide (tails.val = [])) := by
        simp [core.slice.Slice.is_empty, Slice.length]
      rw [em, bind_tc_ok]
      split
      · rename_i c
        have : tl = [] := List.eq_nil_of_length_eq_zero (by rw [← l4, of_decide_eq_true c]; rfl)
        exact ret ⟨_, rfl, b1, b2, fun n => absurd this n⟩
      · rename_i c
        have ne : tl ≠ [] := fun n => c (decide_eq_true (List.eq_nil_of_length_eq_zero (by rw [l4, n]; rfl)))
        have lt := h5.resolve_left ne
        obtain ⟨a4, a5⟩ := a3 ne
        step as ⟨i6, hi6⟩
        have e9 : i6.val = 205 * k.val := by rw [hi6, tv]; omega
        step as ⟨s5, e10, e10'⟩
        (try dsimp only); refine spec_bind (add_key_spec hH big both.val.slice rho s5 ls (is_iff.2 ⟨o1 both rfl, rfl⟩) (secretWith_length o2.symm)
          (e10 ▸ h4.drop _) (by rw [List.length_drop]; omega) a4 (by rw [← a4.len]; omega)) ?_; rintro ⟨x, ls1⟩ h6
        dsimp only at h6
        have eG : keyPoints H (nats rho.val) (fvs both.val.slice.val) (tl.drop i6.val) = G k.val := by
          rw [hG, er, e9]; dsimp only; rw [← o2]; rfl
        rw [eG] at h6
        refine ret ⟨_, rfl, b1, b2, fun _ => ?_⟩
        rw [fl, List.flatMap_append, List.flatMap_singleton]
        refine ⟨h6, ?_⟩
        rw [h6.len, List.length_append, ← a4.len, a5, hG, keyPoints_length, List.length_append]; simp; omega
  · rintro it it' ⟨rk, sd, ls⟩ e ⟨a1, a2, a3⟩
    unfold varve_keys.batch.keyed_loop.body
    simp only [e, bind_tc_ok]
    rw [show (List.range st.plan.count.val).filter P = ranks y by rw [hP]; rfl] at a1 a2 a3
    refine ⟨_, rfl, a1, a2, fun ne => ⟨?_, (a3 ne).2⟩⟩
    have et : (List.ofFn fun i : Fin (keys st * 205) => tl.getD i.val 0) = tl := by
      have := ofFn_getD tl 0 (keys st * 205) (by rw [h5.resolve_left ne]; omega)
      simp only [Nat.zero_add, List.drop_zero] at this
      rw [this, List.take_of_length_le (h5.resolve_left ne).le]
    convert (a3 ne).1 using 1
    rw [hG, keysList]
    simp only [keyPoints, et, getD_drop]

/-- The keys of the opened list, with their tree and root. -/
theorem keys_model (run : Std.Array U8 48#usize) (hrun : dig run = γ.run) (rk : Slice Usize)
    (seeds : Slice (Std.Array U8 32#usize)) (list : Slice U16) (h1 : nats rk.val = ranks (m.squares.getD 0))
    (h2 : seeds.val.map (nats ·.val) = (ranks (m.squares.getD 0)).map (rhoBytes (m.digits.getD 0)))
    (h3 : Is list.val (listAt (keysWidth (m.squares.getD 0)) ((ranks (m.squares.getD 0)).length * 1229) (m.opened.getD 0)))
    (hk : keys st ≠ 0) :
    (do let v ← varve_keys.batch.opened st run rk seeds list
        varve_keys.key.Keys.new st run v) ⦃ k => KeysAre H st γ m k ⦄ := by
  have big := hr.1
  have hp : PlanOk st.plan := hr.2.1.2.2.2.2
  have hc : keys st ≤ 2 ^ 14 := hp.2.2.2.1
  have ec : st.plan.count.val = keys st := rfl
  have hV : varve_keys.ring.VECTOR.val = 1024 := by simp [varve_keys.ring.VECTOR]
  have tv := VarveKeys.tail_val
  unfold KeysAre keyLeaves keyAt
  dsimp only
  have nd : (ranks (m.squares.getD 0)).Nodup := List.nodup_range.filter _
  have lt : ∀ r ∈ ranks (m.squares.getD 0), r < keys st := fun r h => List.mem_range.1 (List.mem_of_mem_filter h)
  have lR : (ranks (m.squares.getD 0)).length ≤ keys st := (List.length_filter_le ..).trans (by simp)
  have ll := h3.len
  rw [listAt, List.length_map, List.length_range] at ll
  generalize listAt (keysWidth (m.squares.getD 0)) ((ranks (m.squares.getD 0)).length * 1229) (m.opened.getD 0) = L at *
  generalize ranks (m.squares.getD 0) = R at *
  generalize m.digits.getD 0 = ω at *
  have l1 : rk.val.length = R.length := by rw [← h1, Rust.nats_length]
  have l2 : seeds.val.length = R.length := by simpa using congrArg List.length h2
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → List ℕ × List F, G = fun r k =>
    (packF ((L.drop (1229 * k)).take 1024) ++ rhoBytes ω r, ((L.drop (1229 * k)).drop 1024).take 205) := ⟨_, rfl⟩
  have eG : ∀ r, (fun k => (packF ((L.drop (1229 * k)).take 1024) ++ rhoBytes ω r, ((L.drop (1229 * k)).drop 1024).take 205)) = G r :=
    fun r => (congrFun hG r).symm
  simp only [eG]
  let I (k : ℕ) (v : alloc.vec.Vec (Option varve_keys.key.Key)) : Prop := v.val.length = keys st ∧
    (∀ x ∈ v.val, ∀ y ∈ x, y.ek.length = 1568 ∧ y.offset.length = 205 ∧ ∀ z ∈ y.offset.val, z.val < 4096) ∧
    ∀ r < keys st, (v.val.getD r none).map (fun x => ((x.sid, dig x.run), x.view.val, octets x.ek, Session.words x.offset)) =
      (((R.take k).idxOf? r).map (G r)).map fun x => ((st.sid, γ.run), viewOf st r, x.1, residues x.2)
  refine spec_bind (?_ : _ ⦃ I R.length ⦄) fun v ⟨b1, b2, b3⟩ => ?_
  · unfold varve_keys.batch.opened varve_keys.batch.opened_loop
    (try dsimp only); refine spec_bind (alloc.vec.from_elem_spec _ none st.plan.count rfl) ?_; rintro v0 ⟨h0, -⟩
    refine index_loop _ I _ _ _ _ (by simp) ⟨by simp [h0], fun x hx => by rw [h0] at hx; simp [List.eq_of_mem_replicate hx],
      fun r hr => by simp [h0]⟩ ?_ ?_
    · rintro k it it' v hk' e ⟨a1, a2, a3⟩
      have hk' : k.val < R.length := by scalar_tac
      unfold varve_keys.batch.opened_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨i5, hi5⟩
      step as ⟨fr, hf⟩
      have ef : fr.val = 1229 * k.val := by rw [hf, hi5, hV, tv]; omega
      step as ⟨i6, hi6⟩
      have e6 : i6.val = R[k.val] := by simp only [← h1, nats, List.getElem_map, hi6]
      have r6 : i6.val < keys st := e6 ▸ lt _ (List.getElem_mem _)
      (try dsimp only); refine spec_bind (keyed_call hp i6 r6.le) ?_; rintro view hview
      step as ⟨i7, hi7⟩
      step as ⟨vec, e7, e7'⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨off, e8, e8'⟩
      step as ⟨ρ, hρ⟩
      have iv := h3.slice fr.val i7.val
      have io := h3.slice i8.val i10.val
      rw [← e7, show i7.val - fr.val = 1024 by omega, ef] at iv
      rw [← e8, show i10.val - i8.val = 205 by omega, show i8.val = 1229 * k.val + 1024 by omega, ← List.drop_drop] at io
      have eρ : nats ρ.val = rhoBytes ω i6.val := by
        have := List.getElem_of_eq h2 (i := k.val) (by simp; omega)
        simpa only [List.getElem_map, ← hρ, ← e6] using this
      (try dsimp only); refine spec_bind (Locks.key_new_spec st.sid run view vec ρ off iv.small (by omega)) ?_; rintro k1 ⟨⟨c0, c1⟩, c2, c3, c4⟩
      step as ⟨i11, hi11⟩
      obtain rfl : i11 = i6 := hi11.trans hi6.symm
      step as ⟨o, back, e9', e9⟩
      refine ⟨_, rfl, by simp [e9, a1], fun x hx => ?_, fun r hr' => ?_⟩
      · rw [e9, alloc.vec.Vec.set_val_eq] at hx
        rcases List.mem_or_eq_of_mem_set hx with hx | rfl
        · exact a2 x hx
        · rintro _ ⟨⟩
          have := congrArg List.length c3
          rw [Rust.nats_length, List.length_append, pack12_length, Rust.nats_length, Rust.nats_length] at this
          refine ⟨?_, ?_, c4 ▸ io.small⟩
          · simp only [Slice.length, packedLen, Array.length_eq] at *; simp at this ⊢; omega
          · simp only [Slice.length] at e8'; show k1.offset.val.length = _; rw [c4]; omega
      · rw [e9, alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem hk', ← e6, idxOf_concat]
        by_cases c : r = i11.val
        · subst c
          have : (R.take k.val).idxOf? i11.val = none := List.idxOf?_eq_none_iff.2 fun mem => by
            have := nd.sublist (List.take_sublist (k.val + 1) _)
            rw [List.take_succ_eq_append_getElem hk', ← e6] at this
            exact (List.nodup_append.1 this).2.2 _ mem _ (List.mem_singleton_self _) rfl
          rw [this, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
          simp only [if_true, Option.map_some, Option.none_or, List.length_take, min_eq_left hk'.le, hG]
          rw [c0, c1, c2, hrun, hview, octets, c3, eρ, show nats vec.val = _ from iv, Session.words, c4, show nats off.val = _ from io]
          rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getD_eq_getElem?_getD, a3 r hr', if_neg c,
            Option.or_none]
    · rintro it it' v e a
      unfold varve_keys.batch.opened_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [show (Slice.len rk).val = R.length by scalar_tac] at a⟩
  rw [List.take_length] at b3
  refine spec_mono (keys_new_leaf hH run v hr.2.1 (by omega) b2) ?_
  rintro ks ⟨c1, c2, rfl, c4⟩
  refine ⟨c1, by rw [c2, hrun], List.ext_getElem (by simp [b1]) fun r h4 _ => ?_, ?_⟩
  · have h4 : r < ks.keys.val.length := by simpa using h4
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← b3 r (by omega), List.getD_eq_getElem _ _ h4]
  · rw [c4, b1, hrun]
    refine congrArg _ (List.map_congr_left fun r hr' => congrArg _ ?_)
    have := b3 r (List.mem_range.1 hr')
    generalize ks.keys.val.getD r none = x at this
    generalize (R.idxOf? r).map (G r) = z at this
    cases x <;> cases z <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at this
    · rfl
    · show nats _ ++ pack12 (nats _) = _ ++ pack12 (residues _)
      rw [← this.2.2.1, ← this.2.2.2]; rfl

omit hr in
theorem root_model {k : varve_keys.key.Keys} (h : KeysAre H st γ m k) :
    varve_keys.key.Keys.root k ⦃ d => dig d = H.keysRoot (dig st.sid) γ.run
      (nodeAt H.S.node (keyLeaves H γ.run (m.squares.getD 0) (m.digits.getD 0) (m.opened.getD 0)) 1) ⦄ := by
  obtain ⟨e1, e2, -, e4⟩ := h
  have pos : ∀ n, 1 ≤ widthOf n := fun n => Nat.one_le_two_pow
  have l : 1 < k.tree.val.length := by
    have := congrArg List.length e4
    rw [List.length_map, nodesOf, List.length_map, List.length_range] at this
    have := pos (keyLeaves H γ.run (m.squares.getD 0) (m.digits.getD 0) (m.opened.getD 0)).length
    omega
  unfold varve_keys.key.Keys.root
  step as ⟨a, ha⟩
  refine spec_mono (hH.2.2.2.2.2.1 k.sid k.run a) fun d hd => ?_
  have := List.getElem_of_eq e4 (i := 1) (by simpa using l)
  simp only [nodesOf, List.getElem_map, List.getElem_range] at this
  rw [hd, e1, e2, ha, this]
end

end Refine.Seed.Batch.Proof
