import Refine.Ogive.Proof.Stage.Reclaim
import Refine.Ogive.Proof.Stage.Claim
import Refine.Ogive.Proof.Stage.Coin
import Refine.Ogive.Proof.Stage.Coded
import Refine.Ogive.Proof.Stage.Public
/-! # Release -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
variable {x : keeper.Keeper} {K : Keeper}

theorem add_masks (n : Usize) (hn : n.val = 640) (m mask : alloc.vec.Vec U32) {a b : List ℕ} (ha : nats m.val = a) (hb : nats mask.val = b)
    (sa : a.length = 640 ∧ ∀ v ∈ a, v < P) (sb : b.length = 640 ∧ ∀ v ∈ b, v < P) :
    stage.Keeper.release_loop0 ⟨0#usize, n⟩ m mask ⦃ r => nats r.val = plus P a b ⦄ := by
  have la : m.val.length = 640 := by rw [← nats_length, ha, sa.1]
  have lb : mask.val.length = 640 := by rw [← nats_length, hb, sb.1]
  unfold stage.Keeper.release_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U32 × alloc.vec.Vec U32) => y.2 = mask ∧ y.1.val.length = 640 ∧
    (∀ j < k, (y.1.val[j]!).val = (a[j]! + b[j]!) % P) ∧ ∀ j, k ≤ j → y.1.val[j]! = m.val[j]!) _ _ _ _ (by simp)
    ⟨rfl, la, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨v, w⟩ hi e ⟨h0, h1, h2, h3⟩
    dsimp only at h0 h1 h2 h3
    subst w
    have a0 := below_at ha sa.2 (i := i.val) (by omega)
    have b0 := below_at hb sb.2 (i := i.val) (by omega)
    rw [← h3 _ le_rfl] at a0
    simp only [stage.Keeper.release_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ _ (by omega)) fun _ e1 => spec_bind (vec_at _ _ (by omega)) fun _ e2 => ?_
    subst e1 e2
    refine spec_bind (addP _ _ a0.2 b0.2) fun u hu => spec_bind (vec_put _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hk⟩ =>
      (spec_ok _).2 ⟨_, rfl, rfl, by simp [hk, h1], fun j hj => ?_, fun j hj => ?_⟩
    · dsimp only
      rw [hk, set_at _ _ _ (by omega)]
      split
      · rename_i c; rw [hu.1, a0.1, b0.1, c]
      · exact h2 j (by omega)
    · dsimp only
      rw [hk, set_at _ _ _ (by omega), if_neg (by omega)]; exact h3 j (by omega)
  · rintro it it' ⟨v, w⟩ e ⟨-, h1, h2, -⟩
    simp only [stage.Keeper.release_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (nats_upTo h1 (hn ▸ h2)).trans (List.ext_getElem (by simp [plus, sa.1, sb.1]) fun i i1 i2 => ?_)⟩
    have hi : i < 640 := by simpa using i1
    simp only [plus, upTo, List.getElem_map, List.getElem_range, List.getElem_zipWith, getElem!_pos a i (by omega), getElem!_pos b i (by omega)]
omit X in
theorem partners_three {p : ℕ} : ∃ u v, u < 3 ∧ v < 3 ∧ partners .three p = [u, v] := ⟨_, _, by omega, by omega, if_pos rfl⟩
theorem sent_keys (hX : Computes φ) {z s y a} (hs : IsSigner z s) (hf : s.g.τ.form = .three) (ha : IsPool s.g.τ y a) (lb : Array U8 64#usize)
    (others : alloc.vec.Vec Usize) (ho : nats others.val = partners .three a.p) (out : alloc.vec.Vec U8) (hl : out.val.length ≤ 1600) :
    stage.Keeper.release_loop1 ⟨0#usize, 2#usize⟩ z.g.terms.form z.g.terms.row z.g.terms.t z.g.terms.n z.g.terms.team z.g.terms.blocks z.g.did
      z.g.gid z.g.sid z.g.ids z.g.images z.g.a z.g.pk z.g.tr z.g.public z.g.steering z.g.sampler z.g.scale z.g.trials z.i z.keys z.held
      z.seeds z.pieces z._fill y.places y.at y.links lb others out ⦃ r => bytes r.val = bytes out.val ++ (partners .three a.p).flatMap fun p =>
        xor (s.sealKey φ a.places[p]! a.places[p]! (bytes lb.val))
          ((a.links[if p = (a.p + 1) % 3 then 1 else 0]!).H φ "cover" [bytes lb.val] 32) ⦄ := by
  obtain ⟨l3, p3, k2, -, pp⟩ := ha.three hf
  obtain ⟨u, v, hu, hv, e⟩ := partners_three (p := a.p)
  have ep := ha.places.2.2.1
  generalize hF : (fun p => xor (s.sealKey φ a.places[p]! a.places[p]! (bytes lb.val))
    ((a.links[if p = (a.p + 1) % 3 then 1 else 0]!).H φ "cover" [bytes lb.val] 32)) = F
  rw [e] at ho ⊢
  have l2 : others.val.length = 2 := by rw [← nats_length, ho]; rfl
  unfold stage.Keeper.release_loop1
  refine index_loop _ (fun k (w : alloc.vec.Vec U8) => bytes w.val = bytes out.val ++ (([u, v] : List ℕ).take k).flatMap F ∧
    w.val.length ≤ 1600 + 32 * k) _ _ _ _ (by simp) ⟨by simp, by simpa using hl⟩ ?_ ?_
  · rintro m it it' w hm e' ⟨h1, h2⟩
    have hm : m.val < 2 := hm
    have := usize_big
    simp only [stage.Keeper.release_loop1.body, e', bind_tc_ok, lift, full_at]
    refine spec_bind (vec_at _ _ (by omega)) fun o eo => ?_
    have eo' : o.val = ([u, v] : List ℕ)[m.val]! := by rw [eo, ← nats_at, ho]
    have o3 : o.val < 3 := by rw [eo']; interval_cases m.val <;> assumption
    refine spec_bind (ha.place _ (by omega)) fun l el => spec_bind (vec_at _ _ (by omega)) fun o' eo2 => ?_
    obtain rfl : o = o' := eo.trans eo2.symm
    refine spec_bind (size_add _ _ (by simp; omega)) fun i hi => spec_bind (size_mod _ _ (by simp)) fun j hj => ?_
    have hj : j.val = (a.p + 1) % 3 := by rw [hj, hi, ep]; rfl
    have ei : (core.convert.num.FromUsizeBool.from (decide (o = j))).val = if o.val = (a.p + 1) % 3 then 1 else 0 := by
      rw [← hj]
      by_cases c : o = j
      · simp [c, core.convert.num.FromUsizeBool.from]
      · have : o.val ≠ j.val := fun n => c (UScalar.eq_of_val_eq n)
        simp [c, this, core.convert.num.FromUsizeBool.from]
    refine spec_bind (vec_rel ha.links.1 _ ei (by split <;> omega)) fun G hG => ?_
    refine spec_bind (covered_spec hX hs l (el ▸ pp _ o3) hG lb) fun c hc => spec_bind (extend_spec _ _ (by simp; omega)) fun w' hw => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [hw]; omega⟩
    have : F o.val = bytes c.val := by rw [hc, el, ← hF]
    rw [hw, bytes_append, h1, to_slice_val, ← this, eo', List.append_assoc]
    interval_cases m.val <;> simp
  · rintro it it' w e' ⟨h1, -⟩
    simp only [stage.Keeper.release_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem release_spec (hX : Computes φ) (h : IsKeeper x K) (b : Slice U8) : stage.Keeper.release x b ⦃ r x' =>
    Gave Same r (K.release φ (bytes b.val)).2 ∧ IsKeeper x' (K.release φ (bytes b.val)).1 ⦄ := by
  unfold stage.Keeper.release Keeper.release
  refine stage_on_list h b _ (fun self1 val1 => _) fun x K y l h16 h hl room load => ?_
  refine spec_bind (pool_spec h _) fun r hr => ?_
  rw [hl.names.2.1] at hr
  obtain ⟨q, n, rfl, e, rfl⟩ | ⟨w, rfl, e⟩ := hr.cases
  swap
  · simp only [e, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [e, branch_ok, bind_tc_ok, step_ok, bytes_length]
  refine spec_bind (pools_index h q (Keeper.pool_ok e).1) fun p ⟨ha, _⟩ => spec_bind (reader_new _) fun r0 h0 => ?_
  generalize K.pools[q.val]! = a at ha ⊢
  refine spec_bind (skip_ok h0 b _ (by simpa using h16)) fun ⟨_, r1⟩ ⟨⟨_, e1, _⟩, h1⟩ => ?_
  subst e1
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
  by_cases c : 17 ≤ b.val.length
  swap
  · rw [byte_err h1 b (by simpa using h16) (by simpa using c), need_neg c]
    simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [need_pos c]
  refine spec_bind (byte_ok h1 b (by simpa using c)) fun ⟨_, r2⟩ ⟨⟨k8, e2, hk⟩, h2⟩ => ?_
  subst e2
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, lift, step_ok]
  refine spec_bind (rest_ok h2 b (by simpa using c)) fun ⟨_, r3⟩ ⟨⟨told, e3, ht⟩, _⟩ => ?_
  subst e3
  have ht : told.val = b.val.drop 17 := ht
  simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, form_ne, step_ne, h.s.group.terms.form, hl.names.2.2.2.2.2.2, form_three,
    decide_eq_true_eq]
  generalize hk' : core.convert.num.FromUsizeU8.from k8 = k
  have ek : k.val = num (bytes b.val) 16 1 := by rw [← hk', ← show k8.val = num (bytes b.val) 16 1 from hk]; simp
  rw [← ek]
  have hs := hl.stage.1
  have lp : (alloc.vec.Vec.len y.stage.places).val = l.stage.places.length := by rw [← hs.places.1]; simp
  by_cases d : K.s.g.τ.form = .three ∧ l.last = .tested ∧ 1 ≤ k.val ∧ k.val ≤ l.stage.places.length
  swap
  · rw [need_neg d]
    split_ifs with d1 d2 d3 d4
    any_goals exact (spec_ok _).2 ⟨rfl, h⟩
    exact absurd ⟨by simpa using d1, by_contra fun n => d2 n, by scalar_tac, by scalar_tac⟩ d
  obtain ⟨hf, d2, d3, d4⟩ := id d
  have s64 := hs.places.2
  rw [need_pos d, if_neg (by simp [hf]), if_neg (show ¬ l.last ≠ last .Tested from fun n => n d2), if_neg (by scalar_tac), if_neg (by scalar_tac)]
  obtain ⟨l3, p3, k2, -, pp⟩ := ha.three hf
  have ep := ha.places.2.2.1
  refine spec_bind (size_sub _ _ d3) fun i1 e1 => spec_bind (shl_spec _ _ (by simp at e1; omega) (by decide)) fun cl hcl => ?_
  have e1 : i1.val = k.val - 1 := e1
  refine spec_bind (claim_spec hX h.s.group.terms.row _ (by omega) hs _ cl k d4) fun ⟨r, st⟩ hr => ?_
  rw [deref_val, ht, bytes_drop, hcl, e1, ep, show (1#u64).val * 2 ^ (k.val - 1) = 2 ^ (k.val - 1) from Nat.one_mul _] at hr
  obtain ⟨_, s', rfl, e', hs'⟩ | ⟨w, rfl, e'⟩ := Gave.cases hr
  swap
  · simp only [step_ok, e', Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have same := claim_same e'
  simp only [step_ok, e', Std.uncurry_apply_pair, branch_ok, bind_tc_ok, full_at, full_mut, step_pure]
  refine spec_bind (h_lit hX .Three "call") fun f hf' => spec_bind (part_spec hX hf' _) fun f1 g1 => spec_bind (word_spec hX g1 _) fun f2 g2 =>
    spec_bind (secret_spec hX g2 _) fun lb hlb => spec_bind (asked_spec hX _ _) fun pb hpb => ?_
  rw [word_cast _ (by omega), to_slice_val, hs'.names.1] at hlb
  rw [hs'.names.2.1] at hpb
  replace hlb : bytes lb.val = φ.H .three "call" [s'.d, le 2 k.val] := hlb
  rw [← hlb, ← hpb]
  refine spec_bind (partners_spec _ _ (by omega)) fun others ho => ?_
  rw [ep, form_three] at ho
  obtain ⟨u, v, hu, hv, eo⟩ := partners_three (p := a.p)
  have l2 : others.val.length = 2 := by rw [← nats_length, ho, eo]; rfl
  refine spec_bind (vec_at _ _ (by simp; omega)) fun o0 e0 => ?_
  have e0 : o0.val = (partners .three a.p)[0]! := by rw [e0, ← nats_at, ho]; rfl
  have b0 : o0.val < 3 := by rw [e0, eo]; exact hu
  refine spec_bind (ha.place _ (by omega)) fun j0 f0 => spec_bind (stage_key_spec hX h.s _ _ (f0 ▸ pp _ b0) lb) fun k0 hk0 => ?_
  refine spec_bind (vec_at _ _ (by simp; omega)) fun o1 e2 => ?_
  have e2 : o1.val = (partners .three a.p)[1]! := by rw [e2, ← nats_at, ho]; rfl
  have b1 : o1.val < 3 := by rw [e2, eo]; exact hv
  refine spec_bind (ha.place _ (by omega)) fun j1 f1' => spec_bind (stage_key_spec hX h.s _ _ (f1' ▸ pp _ b1) lb) fun k1 hk1 => ?_
  refine spec_bind (xor_spec _ _ (by simp)) fun z ⟨z1, z2⟩ => spec_bind (size_sub _ _ d3) fun i8 e8 => ?_
  have e8 : i8.val = k.val - 1 := e8
  have ez : bytes (k0.from_slice z).val = xor (K.s.sealKey φ a.places[(partners .three a.p)[0]!]! K.s.i (bytes lb.val))
      (K.s.sealKey φ a.places[(partners .three a.p)[1]!]! K.s.i (bytes lb.val)) := by
    rw [Array.from_slice_val _ _ (by simpa using z1), z2, to_slice_val, to_slice_val, hk0, hk1, f0, f1', e0, e2, h.s.party.1]
  rw [← ez]
  have hl' : IsListing K.s.g.τ { y with stage := { st with pb := pb } } { l with stage := { s' with pb := bytes pb.val } } :=
    ⟨hl.names, hl.slots, hl.attempts, hl.done, ⟨⟨⟨hs'.names.1, rfl, hs'.names.2.2⟩, hs'.places, hs'.picks, hs'.kits, hs'.o⟩,
      by rw [same]; exact hl.stage.2.1, by rw [same]; exact hl.stage.2.2⟩, hl.chain, hl.far⟩
  refine spec_bind (coded_spec hX hf ha hl' i8 (by rw [same]; show _ < l.stage.places.length; omega) lb) fun m hm => ?_
  replace hm : nats m.val = coded φ a l (k.val - 1) (bytes lb.val) := by rw [hm, e8, same]; rfl
  refine spec_bind (sealing_spec hX _ _ _) fun mask hmask => spec_bind half_z_spec fun n hn => ?_
  rw [to_slice_val, h.s.party.1] at hmask
  refine spec_bind (add_masks n hn _ _ hm hmask (coded_shape ..) (mask_shape _)) fun m1 hm1 => spec_bind part_len_spec fun i10 e10 => ?_
  have lm1 : (nats m1.val).length = 640 := by rw [hm1]; simp [plus, (coded_shape ..).1, sealing, (mask_shape _).1]
  refine spec_bind (size_add _ _ (by simp; omega)) fun i11 _ => spec_bind (packed_spec _ (by simpa using lm1)) fun w hw => ?_
  rw [deref_val] at hw
  have lw : w.val.length = 1600 := by rw [← bytes_length, hw, pack20_length lm1]
  have := usize_big
  refine spec_bind (extend_spec _ _ (by simp [lw]; omega)) fun out hout => ?_
  refine spec_bind (sent_keys hX h.s hf ha lb others ho out (by simp [hout, lw])) fun out2 hout2 => spec_bind (size_sub _ _ d3) fun i12 e12 => ?_
  have e12 : i12.val = k.val - 1 := e12
  have lp' : st.places.val.length = l.stage.places.length := by rw [← nats_length, hs'.places.1, same]
  refine spec_bind (vec_at _ _ (by omega)) fun cd hcd => spec_bind (stage_new_spec K.s.g.τ pb) fun sn hsn => ?_
  have ecd : cd.val = s'.places[k.val - 1]! := by rw [hcd, ← nats_at, hs'.places.1, e12]
  have ll : x.lists.val.length < 16 := by rw [h.lists.1.length_eq]; exact room
  step as ⟨v', hv'⟩
  refine ⟨?_, h.pushList (y := { y with step := .Released, stage := { sn with d := lb, «seal» := k0.from_slice z, called := cd } })
    (l := { l with last := .released, stage := { Stage.new (bytes pb.val) with
      d := bytes lb.val, sealed := bytes (k0.from_slice z).val, called := s'.places[k.val - 1]! } }) ⟨⟨hl.names.1, hl.names.2.1, hl.names.2.2.1, hl.names.2.2.2.1, hl.names.2.2.2.2.1, hl.names.2.2.2.2.2.1, rfl⟩,
    hl.slots, hl.attempts, hl.done, ⟨⟨⟨rfl, hsn.names.2.1, rfl, ecd⟩, hsn.places, hsn.picks, hsn.kits, hsn.o⟩, by simp [Stage.new], fun _ => ?_⟩,
    hl.chain, nofun, fun n => absurd hf n, hl.far.2.2⟩ room load hv'⟩
  · show bytes out2.val = _
    rw [hout2, hout, with_capacity_val, List.nil_append, deref_val, hw, hm1]
  · show s'.places[k.val - 1]! < l.attempts.length
    rw [same]
    show l.stage.places[k.val - 1]! < _
    rw [getElem!_pos l.stage.places _ (by omega)]
    exact (hl.stage.2.1 _ (List.getElem_mem _)).trans_le hl.done.2
end Refine.Ogive
