import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.FipsSign
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.SteerJoin
import Rust.MoulinMajorityFull.Funs.Signing
open Common
open Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof Finset
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
open Classical
variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem centred_spec (z : field.Fq) (hz : FqOk z) : signing.centred z ⦃ r => r.val = (fqOf z).valMinAbs ⦄ := by
  unfold FqOk at hz
  simp only [q] at hz
  have hv : (fqOf z).val = z.val := by unfold fqOf; rw [ZMod.val_natCast_of_lt (by simpa [q] using hz)]
  rw [ZMod.valMinAbs_def_pos, hv]
  have hQ : (field.Q : U32).val = 8380417 := by unfold field.Q; rfl
  have hq : (q : ℕ) = 8380417 := rfl
  unfold signing.centred
  step*
  have h1 : i1.val = z.val := by
    rw [i1_post, UScalar.hcast_val_eq, i_post]; simp only [IScalarTy.numBits]; rw [Int.bmod_eq_of_le] <;> omega
  rw [hQ] at i3_post
  have hc : (UScalar.hcast IScalarTy.I64 field.Q).val = 8380417 := by rw [UScalar.hcast_val_eq, hQ]; rfl
  split <;> step*

theorem signature_spec' {key : fips.PublicKey} {rho : Shared.Gauss.Key} {A : Mat} {T : Vec 6 Fq} (hk : PublicKeyIs key rho A T)
    (mu : Array U8 64#usize) {pick : moulin_majority_full.pick.Pick} {P : Digits} {y : Pick} (hp : Steer.PickIs A P pick y)
    (full : Fips.Full (X.H y.ct)) {pub opened : Slice field.Fq} {pv ov : ℕ → Fq} (hpub : Audit.Tab IsQ pub.val 1280 pv)
    (hop : Audit.Tab IsQ opened.val 1280 ov) :
    signature key mu pick pub opened ⦃ r =>
      let s := Fips.hintedSig X.H ⟨rho, A, high T⟩ y.ct (fun k => ov k + pv k + Chain.shiftOf y.k k)
        (bucket (moved A P y.k))
      r.map (bytes ·.val) = if #{i | s.h i} ≤ 55 ∧ Fips.Accepts X.H ⟨rho, A, high T⟩ (bytes mu.val) s then some (sigEncode s)
        else none ⦄ := by
  let sv : ℕ → Fq := fun k => ov k + pv k + ((Fips.wide (Steer.shiftInt y.k) k : ℤ) : Fq)
  have lpub := hpub.1
  have lop := hop.1
  unfold signature
  refine spec_bind (Steer.shift_spec pick y.k hp.1) fun sh hsh => ?_
  have lsh : sh.val.length = 1280 := by
    have := congrArg List.length hsh; rw [ints, List.length_map, List.length_ofFn] at this; exact this
  have gsh : ∀ i (h : i < sh.val.length), sh.val[i].val = Fips.wide (Steer.shiftInt y.k) i := fun i h => by
    have e := congrArg (·[i]?) hsh
    simp only [ints, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some] at e
    rw [List.getElem?_ofFn, Fips.wide_lt _ (by omega)] at *
    rw [dif_pos (by omega)] at e
    exact Option.some.inj e
  have hcount : ∀ c : Usize, c.val = 1280 →
      (do
        let z1 ← signature_loop0 { start := 0#usize, «end» := c } pub opened sh (alloc.vec.Vec.with_capacity I64 c)
        let w11 ← signature_loop1 { start := 0#usize, «end» := alloc.vec.Vec.len pick.w1 } pick.w1
          (alloc.vec.Vec.with_capacity I64 (alloc.vec.Vec.len pick.w1))
        fips.PublicKey.signature key mu pick.ctilde (alloc.vec.Vec.deref z1) (alloc.vec.Vec.deref w11)) ⦃ r =>
      let s := Fips.hintedSig X.H ⟨rho, A, high T⟩ y.ct (fun k => ov k + pv k + Chain.shiftOf y.k k)
        (bucket (moved A P y.k))
      r.map (bytes ·.val) = if #{i | s.h i} ≤ 55 ∧ Fips.Accepts X.H ⟨rho, A, high T⟩ (bytes mu.val) s then some (sigEncode s)
        else none ⦄ := by
    intro c hc
    have hshT : Audit.Tab (fun (x : I64) (v : ℤ) => x.val = v) sh.val 1280 (Fips.wide (Steer.shiftInt y.k)) :=
      ⟨lsh, fun i h => gsh i h⟩
    have L0 : signature_loop0 ⟨0#usize, c⟩ pub opened sh (alloc.vec.Vec.with_capacity I64 c) ⦃ z1 =>
        z1.val.length = 1280 ∧ ∀ i (h : i < z1.val.length), z1.val[i].val = (sv i).valMinAbs ⦄ := by
      unfold signature_loop0
      refine spec_mono (Fips.push_loop _ (fun i (x : I64) => x.val = (sv i).valMinAbs) c c (fun i => do
          let f ← Slice.index_usize opened i
          let f1 ← Slice.index_usize pub i
          let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I64) sh i
          let f3 ← field.Fq.from_i64 i1
          let f4 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f2 f3
          signing.centred f4) ?_ ?_ ?_) ?_
      · intro i it it' v e; simp only [signature_loop0.body, e, bind_tc_ok, LawfulMonad.bind_assoc]; rfl
      · intro it v e; simp only [signature_loop0.body, e, bind_tc_ok]; rfl
      · intro i hi
        refine spec_bind (Audit.tab_slice opened i hop (by omega)) fun a ha => ?_
        refine spec_bind (Audit.tab_slice pub i hpub (by omega)) fun b hb => ?_
        refine spec_bind (fq_add_spec a b ha.1 hb.1) fun s hs => ?_
        refine spec_bind (Audit.tab_vec sh i hshT (by omega)) fun d hd => ?_
        refine spec_bind (fq_from_i64_spec d) fun f3 hf3 => ?_
        refine spec_bind (fq_add_spec s f3 hs.1 hf3.1) fun f4 hf4 => ?_
        refine spec_mono (centred_spec f4 hf4.1) fun r hr => ?_
        have ha2 : fqOf a = ov i.val := ha.2
        have hb2 : fqOf b = pv i.val := hb.2
        rw [hr, hf4.2, hs.2, hf3.2, hd, ha2, hb2]
      · rintro r ⟨h1, h2⟩; exact ⟨by rw [h1, hc], h2⟩
    have L1 : signature_loop1 ⟨0#usize, alloc.vec.Vec.len pick.w1⟩ pick.w1
        (alloc.vec.Vec.with_capacity I64 (alloc.vec.Vec.len pick.w1)) ⦃ w =>
        w.val.length = pick.w1.val.length ∧ ∀ i (h : i < w.val.length) (h' : i < pick.w1.val.length),
          w.val[i].val = (pick.w1.val[i]).val ⦄ := by
      unfold signature_loop1
      refine spec_mono (Fips.push_loop _ (fun i (x : I64) => ∀ h' : i < pick.w1.val.length, x.val = (pick.w1.val[i]).val)
        (alloc.vec.Vec.len pick.w1) (alloc.vec.Vec.len pick.w1) (fun i => do
          let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) pick.w1 i
          Std.lift (UScalar.hcast .I64 i1)) ?_ ?_ ?_) ?_
      · intro i it it' v e; simp only [signature_loop1.body, e, bind_tc_ok, LawfulMonad.bind_assoc]; rfl
      · intro it v e; simp only [signature_loop1.body, e, bind_tc_ok]; rfl
      · intro i hi
        have hi' : i.val < pick.w1.val.length := by simpa [alloc.vec.Vec.len] using hi
        step as ⟨b, hb⟩
        simp only [Std.lift, spec_ok]
        intro _
        have h8 : b.val < 256 := by scalar_tac
        rw [UScalar.hcast_val_eq]
        simp only [IScalarTy.numBits]
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
        simp [hb]
      · rintro r ⟨h1, h2⟩; exact ⟨by rw [h1]; simp [alloc.vec.Vec.len], fun i h h' => h2 i h h'⟩
    refine spec_bind L0 fun z1 ⟨z1l, z1g⟩ => spec_bind L1 fun w11 ⟨wl, wg⟩ => ?_
    let x : Vec 5 ℤ := fun k => (sv k).valMinAbs
    have hz : IntsAre (alloc.vec.Vec.deref z1).val x := by
      rw [Audit.deref_val]
      exact Fips.ints_eq z1l fun i h => by rw [z1g i h, Fips.wide_lt _ (by omega)]
    have hx : ∀ i, |x i| ≤ 4190208 := fun i => by
      have h := ZMod.natAbs_valMinAbs_le (sv i)
      have hq : (q : ℕ) / 2 = 4190208 := rfl
      rw [hq] at h
      rw [Int.abs_eq_natAbs]; exact_mod_cast h
    have hb := hp.2.1
    have lw1 : pick.w1.val.length = 6 * 256 := by
      have := congrArg List.length hb; rw [nats, List.length_map, List.length_ofFn] at this; exact this
    have hw : IntsAre (alloc.vec.Vec.deref w11).val fun i => ((bucket (moved A P y.k)) i).val := by
      rw [Audit.deref_val]
      refine Fips.ints_eq (by rw [wl, lw1]) fun i h => ?_
      rw [wg i h (by omega), Fips.wide_lt _ (by omega)]
      have e := congrArg (·[i]?) hb
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i < pick.w1.val.length by omega),
        Option.map_some] at e
      rw [List.getElem?_ofFn, dif_pos (by omega)] at e
      exact_mod_cast Option.some.inj e
    have hfull : Fips.Full (X.H (bytes pick.ctilde.val)) := by rw [hp.2.2.1]; exact full
    refine spec_mono (Fips.signature_spec hk mu pick.ctilde hfull hz hx hw) fun r hr => ?_
    have hm : modq x = fun k : Fin (5 * 256) => ov k + pv k + Chain.shiftOf y.k k := funext fun k => by
      simp only [modq, x, sv]
      rw [ZMod.coe_valMinAbs, Fips.wide_lt _ k.isLt, ← congrFun (Steer.modq_shiftInt y.k) k]
      rfl
    simp only [hp.2.2.1, hm] at hr
    exact hr
  have e1 : (Slice.len opened).val = 1280 := by simp [Slice.len, lop]
  have e2 : (Slice.len pub).val = 1280 := by simp [Slice.len, lpub]
  have e3 : (alloc.vec.Vec.len sh).val = 1280 := by simp [alloc.vec.Vec.len, lsh]
  dsimp only
  split <;> simp only [bind_tc_ok] <;> split <;> simp only [bind_tc_ok] <;> exact hcount _ (by scalar_tac)

end Refine.MoulinMajorityFull.Online
