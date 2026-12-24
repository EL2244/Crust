import Refine.RangeKeys.Proof.Coordinates
import Refine.Nilas.Proof.PublicKey
/-! # The coordinator in signing -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem request_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Key) (on : bytes x.counted.opened.group.val = g.mark) 
    (hx : KeyGood g x) (v : Usize) (ctx M : Slice U8)
    (hM : M.val.length < 2 ^ 61) : coordinator.Key.request x grp v ctx M ⦃ r =>
      Moves faultOf (attemptOf g.b) (AttemptGood g) r ((keyOf x).request O g v.val (bytes ctx.val) (bytes M.val)) ⦄ := by
  obtain ⟨-, -, -, -, -, s6, s7, -⟩ := group_sizes U.group.ok
  have big := usize_big
  have eb : grp.row.w_bits.val = g.b := by rw [U.group.row]; rfl
  have nm : Names g x.counted (layoutOf x.layout) := ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  have ny : x.layout.nonces.val ≤ 8192 := nm.1.2.2.1
  generalize hS : Key.request O g _ _ _ _ = S
  unfold Key.request at hS
  dsimp only [keyOf] at hS
  rw [bytes_length] at hS
  have en : (layoutOf x.layout).nonces = x.layout.nonces.val := rfl
  unfold coordinator.Key.request
  rw [on_yes U.group on, bind_tc_ok, Refine.Nilas.branch_ok, bind_tc_ok]
  dsimp only
  simp only [lift, bind_tc_ok]
  apply spec_bind (key_hash_spec U.runs _)
  intro tr htr
  apply spec_bind (message_hash_spec U.runs U.wide tr ctx M hM)
  rintro (_ | mu) hmu
  · simp only [core.option.Option.ok_or, bind_tc_ok, Refine.Nilas.branch_err, Refine.Nilas.residual_eq]
    exact (spec_ok _).2 (yes hS (Or.inl (by by_contra c; simp [c] at hmu)))
  have c : ¬ 255 < ctx.val.length := fun c => by simp [c] at hmu
  rw [if_neg c, htr, deref_val] at hmu
  simp only [core.option.Option.ok_or, bind_tc_ok, Refine.Nilas.branch_ok]
  split
  · exact (spec_ok _).2 (yes hS (Or.inr (by scalar_tac)))
  have hv : v.val < x.layout.nonces.val := by scalar_tac
  apply spec_bind (nonce_sum_spec U.group x.counted hx.1 _ v nm hv)
  rintro s ⟨r1, r2⟩
  apply spec_bind (to_vec_spec _)
  intro r0 h0
  apply spec_bind (put_pad_spec r0 _ _ _ k_val (by omega) (by omega) (by rw [to_slice_val]; exact s.property)
    (by rwa [to_slice_val, eb]) (by rw [h0, alen]; scalar_tac))
  intro r hr
  rw [to_slice_val, eb, r2] at hr
  refine (spec_ok _).2 ⟨?_, r1, by simp⟩
  rw [← no hS (by omega)]
  simp only [attemptOf, hr, h0, to_slice_val, u32_to_le, r2, ← Option.some.inj hmu,
    show (UScalar.cast .U32 v).val = v.val by scalar_tac, Option.map_none]
  rfl

theorem sought_spec (h : GroupIs grp g) (x : coordinator.Key) (hx : KeyGood g x) (v : Usize) (hv : v.val < x.layout.nonces.val) :
    coordinator.Key.sought x grp v ⦃ s => Seeks g x.counted s ((layoutOf x.layout).lots g v.val) ⦄ := by
  obtain ⟨-, -, -, -, s5, -⟩ := group_sizes h.ok
  have hf := h.f
  have big := usize_big
  have nm : Names g x.counted (layoutOf x.layout) := ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
  have ew : x.layout.width.val = g.f + 1 := nm.1.1
  unfold coordinator.Key.sought coordinator.Key.sought_loop
  step as ⟨e, he⟩
  let I (k : ℕ) (s : alloc.vec.Vec U8 × alloc.vec.Vec Usize × alloc.vec.Vec U8) : Prop :=
    let L := (List.range k).map ((layoutOf x.layout).place v.val)
    nats s.1.val = L.map (·.1) ∧ nats s.2.1.val = L.map (·.2) ∧
      bytes s.2.2.val = L.flatMap (fun e => (countedOf x.counted).cm g e.1 e.2) ∧ s.2.2.val.length = 64 * k
  apply spec_bind (index_loop _ I (I (g.f + 1)) 0#usize e (_, _, _) (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_)
  · rintro ⟨a, b, c⟩ ⟨h1, h2, h3, -⟩
    refine (spec_ok _).2 ⟨by simp [Layout.lots], h1, h2, h3, fun y hy => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    obtain ⟨n1, -, n3⟩ := nm.place hv (List.mem_range.1 hj)
    exact cm_length h.ok hx.1 n1 n3
  · rintro j it it' ⟨a, b, c⟩ hj e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have l1 : a.val.length = j.val := by simpa using congrArg List.length h1
    have l2 : b.val.length = j.val := by simpa using congrArg List.length h2
    obtain ⟨n1, -, n3⟩ := nm.place hv (show j.val < g.f + 1 by omega)
    unfold coordinator.Key.sought_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (place_spec h.ok _ nm.1 v j hv (by omega))
    rintro ⟨i, t⟩ hp
    replace hp : (i.val, t.val) = _ := hp
    rw [← hp] at n1 n3
    simp only [uncurry_apply_pair]
    apply spec_bind (vpush a i (by omega))
    rintro a1 ⟨b1, -⟩
    apply spec_bind (vpush b t (by omega))
    rintro b1' ⟨b2, -⟩
    apply spec_bind (cm_spec h x.counted hx.1 i t n1 n3)
    rintro d ⟨d1, d2⟩
    apply spec_bind (vext c d (by omega))
    rintro c1 ⟨b3, n3'⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, by dsimp only; omega⟩ <;> rw [List.range_succ, List.map_append, List.map_singleton, ← hp]
    · rw [List.map_append, b1, nats_append, h1]; rfl
    · rw [List.map_append, b2, nats_append, h2]; rfl
    · rw [List.flatMap_append, List.flatMap_singleton, b3, h3, d1]
  · rintro it it' ⟨a, b, c⟩ e' h'
    unfold coordinator.Key.sought_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [he, hf] at h'⟩

theorem ne_bytes {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = ok (decide (bytes a.val ≠ bytes b.val)) := by
  rw [array_ne]
  exact congrArg _ (decide_eq_decide.2 (not_congr ⟨fun e => e ▸ rfl, fun e => Std.Array.ext _ _ (bytes_inj.1 e)⟩))
theorem key_open_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Key) (on : bytes x.counted.opened.group.val = g.mark) 
    (hx : KeyGood g x) (t : coordinator.Attempt)
    (rs : Strings) (seed : A64) (ht : AttemptGood g t) : coordinator.Key.open x grp t rs seed ⦃ r u =>
      let s := (keyOf x).open O g (attemptOf g.b t) (owned rs.val) (bytes seed.val)
      Replies faultOf r s.1 ∧ attemptOf g.b u = s.2 ∧ AttemptGood g u ⦄ := by
  obtain ⟨-, -, -, -, -, s6, s7, -⟩ := group_sizes U.group.ok
  have eb : grp.row.w_bits.val = g.b := by rw [U.group.row]; rfl
  generalize hS : Key.open O g _ _ _ _ = S
  unfold Key.open at hS
  dsimp only [keyOf, attemptOf] at hS
  have en : (layoutOf x.layout).nonces = x.layout.nonces.val := rfl
  unfold coordinator.Key.open
  rw [on_yes U.group on, bind_tc_ok, Refine.Nilas.branch_ok, bind_tc_ok]
  dsimp only
  rw [ne_bytes, bind_tc_ok]
  split
  · rw [yes hS (.inl (of_decide_eq_true ‹_›))]
    exact (spec_ok _).2 ⟨rfl, rfl, ht⟩
  have hp : ¬ bytes t.plan.val ≠ bytes x.plan.val := fun c => ‹¬ _ = true› (decide_eq_true c)
  split
  · rw [yes hS (.inr (by scalar_tac))]
    exact (spec_ok _).2 ⟨rfl, rfl, ht⟩
  have hv : t.index.val < x.layout.nonces.val := by scalar_tac
  replace hS := no hS (not_or.2 ⟨hp, by omega⟩)
  apply spec_bind (sought_spec U.group x hx _ hv)
  intro s hs
  apply spec_bind (openings_spec U x.counted hx.1 s hs rs seed)
  rintro ⟨ops | k, nm⟩ ⟨hr, hnm⟩
  swap
  · simp only [uncurry_apply_pair, Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    rw [show Counted.openings O g _ _ _ _ = (.error (faultOf k), nats nm.val) from Prod.ext hr hnm.symm] at hS
    rw [← hS]
    exact (spec_ok _).2 ⟨rfl, rfl, ht⟩
  rw [show Counted.openings O g _ _ _ _ = (.ok (bytes ops.val), nats nm.val) from Prod.ext hr.1 hnm.symm] at hS
  simp only [uncurry_apply_pair, Refine.Nilas.branch_ok, bind_tc_ok]
  apply spec_bind (layout_open_spec U _ hx.2.1 _ _ _ t.sum _ eb hv (by rw [deref_val]; exact hr.2.ge) ht.1)
  rintro ⟨ds, w⟩ ⟨w1, w2⟩
  have w3 := congrArg Prod.snd w2
  rw [deref_val] at w3
  dsimp only at w1 w3 hS
  simp only [uncurry_apply_pair]
  apply spec_bind (nilas_vectors.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w _ (by omega) (by omega) (by rwa [eb]))
  rintro y ⟨y1, y2⟩
  rw [eb] at y2
  apply spec_bind (challenge_spec U w y t.mu w1 y1 y2)
  rintro c ⟨c1, c2, c3, -⟩
  rw [← hS]
  refine (spec_ok _).2 ⟨⟨rfl, trivial⟩, ?_, ht.1, fun _ e => Option.some.inj e ▸ ⟨c2, c3⟩⟩
  simp only [attemptOf, Option.map_some, c1, y2, w3]
  rfl

theorem key_assemble_spec (x : coordinator.Key) (hx : KeyGood g x) (y : nilas.challenge.Challenge) (v : Slice U32)
    (hk : y.kappa.val < 16) (hw : Within 16 6 y.w1.val) (hv : Red v.val) (hl : v.val.length = 1280) :
    coordinator.Key.assemble x y v ⦃ r => r.map (fun σ => bytes σ.val) = (keyOf x).assemble (foundOf y) (fq v.val) ⦄ := by
  obtain ⟨-, -, -, -, -, s65, kx⟩ := hx
  have big := usize_big
  unfold coordinator.Key.assemble coordinator.Key.assemble_loop
  simp only [lift, bind_tc_ok]
  apply spec_bind (index_loop _ (fun k (z : Std.Array Words 5#usize) => ∀ i < k, (z.val[i]!).val = cut v.val (256 * i) 256)
    (fun z => ∀ i < 5, (z.val[i]!).val = cut v.val (256 * i) 256) 0#usize nilas.suite.L _ (by simp) (by simp) ?_ ?_)
  rotate_left
  · intro i it it' z hi e h
    rw [l_val] at hi
    obtain ⟨a, ea, ha⟩ := times 256#usize 256 i (by omega)
    obtain ⟨j, ej, hj⟩ := more i (by omega)
    obtain ⟨b, eb, hb⟩ := times 256#usize 256 j (by omega)
    unfold coordinator.Key.assemble_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ea, ej, eb]
    step as ⟨p, back, _, hp⟩
    step as ⟨s, back', s0, hs⟩
    apply spec_bind (srange v a b 256 (by omega) (by omega))
    rintro u ⟨hu, lu⟩
    have l0 : s.length = u.length := by rw [Slice.length, Slice.length, s0, lu]; exact p.property
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have l5 : z.val.length = 5 := z.property
    rw [hp, Array.set_val_eq, set_get! _ _ _ (by omega)]
    split
    · rw [hs, hu', Array.from_slice_val _ _ lu, hu, ha, ‹k = _›]
    · exact h k (by omega)
  · intro it it' z e h
    unfold coordinator.Key.assemble_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [l_val] at h⟩
  intro z hz
  have ck : (UScalar.cast .Usize y.kappa).val = y.kappa.val := by scalar_tac
  have zi : ∀ i < 5, ∀ k < 256, (z.val[i]!).val[k]! = v.val[256 * i + k]! := fun i hi k hk => by rw [hz i hi, cut_get _ _ _ _ hk]
  simp only [aidx z 0#usize (by decide), aidx (z.val[(0#usize).val]!) (UScalar.cast .Usize y.kappa) (by scalar_tac), bind_tc_ok]
  rw [show (0#usize).val = 0 from rfl, ck, zi 0 (by omega) _ (by omega)]
  apply spec_bind (add_q _ 1#u32 (hv.get _) (by decide))
  rintro u ⟨u1, u2⟩
  step as ⟨p, back, hp, hb⟩
  step as ⟨p', hp'⟩
  apply spec_bind (vfill _ _ nilas.suite.SIG_LEN rfl)
  intro sig hsig
  have ls : sig.slice.val.length = 3309 := by
    show sig.val.length = _
    rw [hsig, List.length_replicate]; simp [nilas.suite.SIG_LEN]
  have l5 : z.val.length = 5 := z.property
  have l256 : p.val.length = 256 := p.property
  have ep : p = z.val[0]! := by rw [hp, getElem!_pos z.val 0 (by omega)]
  have word : ∀ i < 5, ∀ k < 256, ((back p').val[i]!).val[k]! =
      if i = 0 ∧ k = y.kappa.val then u else v.val[256 * i + k]! := fun i hi k hk => by
    rw [hb, Array.set_val_eq, set_get! _ _ _ (by simp)]
    split
    · obtain rfl : i = 0 := ‹_›
      rw [hp', Array.set_val_eq, set_get! _ _ _ (by omega), ck, ep, zi 0 hi k hk]
      simp
    · rw [if_neg fun c => ‹¬ _› c.1, zi i hi k hk]
  have red : Within q 5 (back p').to_slice.val := fun i hi => by
    rw [to_slice_val, Refine.Nilas.nat, word _ (by omega) _ (Nat.mod_lt _ (by decide))]
    split
    · exact u1
    · exact hv.get _
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have spec := Refine.Mldsa.assemble_spec x.key y.c_tilde.to_slice (back p').to_slice y.w1.to_slice sig.slice kx
    (by rw [s65]; exact Refine.Nilas.allRed_of_within (n := 5) (by simp) red) (by rw [s65]; simp [Refine.Mldsa.par])
  rw [s65] at spec
  have lct : y.c_tilde.val.length = 48 := y.c_tilde.property
  have hz' (i : Fin 5) (k : Fin 256) : ((((back p').val[i.val]!).val[k.val]!).val : Fq) =
      (fq v.val)[256 * i.val + k.val]! + if i.val = 0 ∧ k.val = y.kappa.val then 1 else 0 := by
    rw [word _ i.isLt _ k.isLt, fq_get]
    split
    · rename_i c
      rw [u2, c.1, c.2]; rfl
    · rw [add_zero]
  have hw' (i : Fin 6) (k : Fin 256) : (((y.w1.val[i.val]!).val[k.val]!).val : ℤ) =
      ((Refine.Nilas.nat y.w1.val (finProdFinEquiv (i, k)).val : ZMod 16).val : ℤ) := by
    have e : (finProdFinEquiv (i, k)).val = k.val + 256 * i.val := rfl
    have := k.isLt
    have := i.isLt
    rw [ZMod.val_natCast, e, Nat.mod_eq_of_lt (hw _ (by omega)), Refine.Nilas.nat,
      show (k.val + 256 * i.val) / 256 = i.val by omega, show (k.val + 256 * i.val) % 256 = k.val by omega]
  have model : Fips204.assemble (Refine.Mldsa.par .MlDsa65) Fips204.real Refine.Mldsa.used (keyOf x).pk
      ((bytes y.c_tilde.to_slice.val).take ((Refine.Mldsa.par .MlDsa65).lambda / 4)) (Refine.Mldsa.vq (back p').to_slice.val _)
      (Refine.Mldsa.vi y.w1.to_slice.val _) = (keyOf x).assemble (foundOf y) (fq v.val) := by
    rw [to_slice_val, to_slice_val, to_slice_val, List.take_of_length_le (by rw [bytes_length, lct]; decide), Key.assemble]
    refine congrArg₂ (Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used (keyOf x).pk (bytes y.c_tilde.val)) ?_ ?_
    · exact congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun k => hz' i k))
    · exact congrArg Vector.ofFn (funext fun i => congrArg Vector.ofFn (funext fun k => hw' i k))
  apply spec_bind spec
  rintro ⟨ok', r⟩ ⟨a1, -, a3⟩
  rw [model] at a1 a3
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 (a3 ‹_›).symm
  · refine (spec_ok _).2 (Option.not_isSome_iff_eq_none.1 fun c => ‹¬ _› (a1.2 ⟨?_, ls, c⟩)).symm
    rw [to_slice_val, lct]; decide

theorem combine_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Key) (on : bytes x.counted.opened.group.val = g.mark) 
    (hx : KeyGood g x) (t : coordinator.Attempt)
    (rs : Strings) (seed : A64) (ht : AttemptGood g t) : coordinator.Key.combine x grp t rs seed ⦃ r =>
      Gives faultOf outcomeOf (fun _ => True) r ((keyOf x).combine O g (attemptOf g.b t) (owned rs.val) (bytes seed.val)) ⦄ := by
  obtain ⟨-, -, -, -, s5, -⟩ := group_sizes U.group.ok
  have hf := U.group.f
  have big := usize_big
  generalize hS : Key.combine O g _ _ _ _ = S
  unfold Key.combine at hS
  dsimp only [attemptOf] at hS
  obtain ⟨d, ed, hd⟩ := more grp.f (by omega)
  obtain ⟨n, en, hn⟩ := times 256#usize 256 nilas.suite.L (by rw [l_val]; omega)
  obtain ⟨a, ea, ha⟩ := times 2#usize 2 256#usize (by scalar_tac)
  obtain ⟨m, em, hm⟩ := times a 512 nilas.suite.L (by rw [l_val]; omega) ha
  rw [l_val] at hn hm
  unfold coordinator.Key.combine
  rw [on_yes U.group on, bind_tc_ok, Refine.Nilas.branch_ok, bind_tc_ok]
  dsimp only
  rw [ne_bytes, bind_tc_ok]
  split
  · exact (spec_ok _).2 (yes hS (of_decide_eq_true ‹_›))
  replace hS := no hS fun c => ‹¬ _ = true› (decide_eq_true c)
  cases hc : t.challenge with
  | none =>
    rw [hc] at hS
    exact (spec_ok _).2 hS.symm
  | some y =>
  obtain ⟨y1, y2⟩ := ht.2 y hc
  rw [hc, show (1280 : ℕ) = n.val from hn.symm, show (2560 : ℕ) = m.val from hm.symm, ← hf, ← hd, hf] at hS
  simp only [ed, en, ea, em, bind_tc_ok]
  apply spec_bind (vectors_spec U.group rs n (by omega))
  rintro ⟨pts, rows⟩ ⟨v1, v2, v3, v4, v5⟩
  rw [← v1] at hS
  dsimp only [Option.map] at hS
  rw [nats_length] at hS
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  have many : d.val ≤ pts.val.length := by scalar_tac
  replace hS := no hS (by omega)
  have row : ∀ j < d.val, (rows.val[j]!).val.length = n.val := fun j hj => v5 _ (get_mem (by omega))
  apply spec_bind (at_zero_spec _ _ d (by rw [deref_val]; exact fun p hp => (v2.2 _ (mem_nats hp)).2.trans_lt (by decide))
    (by rwa [deref_val]) (by omega) (by omega) (by rwa [deref_val]) (by rw [deref_val]; omega)
    (by rw [deref_val]; exact fun j hj => (row j hj).trans (row 0 (by omega)).symm))
  rintro v ⟨z1, z2, z3⟩
  rw [deref_val, row 0 (by omega)] at z2
  rw [deref_val, deref_val, fq_eq_points pts.val] at z3
  apply spec_bind (key_assemble_spec x hx y _ y1 y2 (by rwa [deref_val]) (by rw [deref_val]; omega))
  rw [deref_val, z3]
  rintro (_ | σ) ho
  swap
  · rw [← ho] at hS
    exact (spec_ok _).2 ⟨hS.symm, trivial⟩
  rw [← ho] at hS
  dsimp only [Option.map] at hS ⊢
  apply spec_bind (label_coordinator_spec U.runs seed m)
  rintro w ⟨w1, w2, w3⟩
  apply spec_bind (robust_spec _ _ grp.f _ n.val (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val]) (by omega)
    (by rwa [deref_val, deref_val]) (by rwa [deref_val]) (by rw [deref_val]; omega))
  rintro o ⟨o1, o2⟩
  rw [deref_val, deref_val, deref_val, w3, hf] at o1
  rw [← o1] at hS
  rcases o with _ | ⟨u, liars⟩
  · simp only [core.option.Option.ok_or, bind_tc_ok, Refine.Nilas.branch_err, Refine.Nilas.residual_eq]
    exact (spec_ok _).2 hS.symm
  obtain ⟨r1, r2, -⟩ := o2 _ rfl
  dsimp only [Option.map] at hS r1 r2
  simp only [core.option.Option.ok_or, bind_tc_ok, Refine.Nilas.branch_ok, uncurry_apply_pair]
  apply spec_bind (key_assemble_spec x hx y _ y1 y2 (by rwa [deref_val]) (by rw [deref_val]; omega))
  rw [deref_val]
  rintro (_ | σ) ho' <;> rw [← ho'] at hS <;> exact (spec_ok _).2 ⟨hS.symm, trivial⟩

theorem combines (O : Oracles) (g : Group) : Combines O g := fun grp U x hx => by
  intro o
  refine ⟨fun v ctx M hM => ?_, fun t rs seed ht => ⟨?_, ?_⟩, (spec_ok _).2 (by rw [deref_val]; rfl), (spec_ok _).2 rfl,
    (spec_ok _).2 rfl⟩ <;> by_cases on : bytes x.counted.opened.group.val = g.mark
  · simp only [o, gate_yes on]; exact request_spec U x on (hx on) v ctx M hM
  · unfold coordinator.Key.request
    simp only [o, gate_no on]
    rw [on_no U.group on, bind_tc_ok, Refine.Nilas.branch_err, bind_tc_ok]
    simp only [Refine.Nilas.residual_eq]; exact (spec_ok _).2 rfl
  · refine spec_mono (key_open_spec U x on (hx on) t rs seed ht) fun r h => ?_
    exact ⟨by simp only [o, gate_yes on]; exact h.1, h.2.1.trans (if_pos on).symm, h.2.2⟩
  · unfold coordinator.Key.open
    rw [on_no U.group on, bind_tc_ok, Refine.Nilas.branch_err, bind_tc_ok]
    simp only [Refine.Nilas.residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨(gate_no on _).symm ▸ rfl, (if_neg on).symm, ht⟩
  · simp only [o, gate_yes on]; exact combine_spec U x on (hx on) t rs seed ht
  · unfold coordinator.Key.combine
    simp only [o, gate_no on]
    rw [on_no U.group on, bind_tc_ok, Refine.Nilas.branch_err, bind_tc_ok]
    simp only [Refine.Nilas.residual_eq]; exact (spec_ok _).2 rfl

end Refine.RangeKeys
