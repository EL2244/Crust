import Refine.MoulinMajorityFull.Proof.OpenFitBase
import Refine.MoulinMajorityFull.Proof.WireBitsValues
open MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {F O : Type} {m : ℕ} [Fact m.Prime] {G : Setup}

def openedL (t : MoulinMajority.Task G) (listed : List (ZMod m)) : List (ZMod m) × Option ℕ :=
  (FitL.coefficients (t.partyList.map G.point) t.f).read listed

@[step] theorem open_opened_spec (OpI : open.Opens F) (OI : open.Opener O) (L : Laws OpI.fieldScalarInst m)
    {cr : Quorum} {t : MoulinMajority.Task G} (Inv : O → Prop) (hp : PartyIs OI cr t Inv) (hmeet : ∀ p (a b : Slice F), Inv p → OI.meet OpI.fieldScalarInst p a b ⦃ r => r.1 = .Ok () ∧ Inv r.2 ⦄)
    (self : open.Symbols F) (party : O) (hInv : Inv party) (listed : alloc.vec.Vec F) (hg : Goods L listed.val)
    (hr : listed.val.length = listed.val.length / t.partyList.length * t.partyList.length) (hc : listed.val.length < 2 ^ 32)
    (hm : listed.val.length * t.partyList.length ≤ Usize.max) :
    open.Symbols.opened OpI OI self party listed ⦃ p => (match p.1 with
      | .Ok v => (openedL t (listed.val.map L.val)).2 = none ∧ Goods L v.val ∧
          v.val.map L.val = ((openedL t (listed.val.map L.val)).1).take self.count.val
      | .Err e => (openedL t (listed.val.map L.val)).2 ≠ none ∧ e = End.Failed Test.OpenedDegree) ∧ Inv p.2 ⦄ := by
  have hf := f_lt_olds hp.task
  have h128 := olds_le hp.ok hp.task
  have hsm := hp.small
  unfold Small at hsm
  have hmax := usize_32
  unfold open.Symbols.opened
  step with hp.quorum_eq party hInv as ⟨a, ha⟩
  simp only [alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
  step with hmeet party _ _ hInv as ⟨r, party', hr, hI'⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ha]
  have hold : cr.old.deref.val.map (fun x => x.val) = t.partyList.map G.point := by simpa [alloc.vec.Vec.deref] using hp.is.old
  have hol : cr.old.deref.val.length = t.partyList.length := by simpa using congrArg List.length hold
  have hf1 : cr.f.val = t.f := hp.is.f
  step with points_Fit_coefficients_spec L cr.old.deref cr.f (by omega) (by omega) as ⟨fit, hfit⟩
  rw [hold, hf1] at hfit
  obtain ⟨FL, hFL⟩ : ∃ FL : FitL (ZMod m), FL = FitL.coefficients (t.partyList.map G.point) t.f := ⟨_, rfl⟩
  rw [← hFL] at hfit
  have hseats : fit.parties.val = t.partyList.length := by rw [hfit.1, hFL]; simp [FitL.coefficients, FitL.new]
  have hwl : fit.weights.val.length ≤ t.partyList.length := by
    have := congrArg List.length hfit.2.2.1
    simp only [List.length_map] at this
    rw [this, hFL]
    simp only [FitL.coefficients, FitL.new, List.length_append, coefL, List.length_range, List.length_map,
      List.length_drop, numL]
    omega
  have hopens : fit.opens.val = t.f + 1 := by
    rw [hfit.2.1, hFL]; simp only [FitL.coefficients, FitL.new, coefL, List.length_map, List.length_range]
  have hol2 : openedL t (listed.val.map L.val) = FL.read (listed.val.map L.val) := by rw [hFL]; rfl
  step with points_Fit_read_spec L fit FL hfit listed.deref (by simpa [alloc.vec.Vec.deref] using hg)
    (by omega) (by omega) (by omega) (by simpa [alloc.vec.Vec.deref, hseats] using hr)
    (by simpa [alloc.vec.Vec.deref] using hc)
    (le_trans (Nat.mul_le_mul_left _ hwl) (by simpa [alloc.vec.Vec.deref] using hm)) as ⟨values, misfit, hgv, hval, hmis'⟩
  have hlv : ∀ h, (Slice.from listed.val h).val = listed.val := fun _ => by simp
  simp only [alloc.vec.Vec.deref, hlv] at hval hmis'
  cases misfit with
  | none =>
    simp only [Option.isNone_none]
    rw [check_ite Test.OpenedDegree (p := True) (by simp), if_pos trivial, bind_tc_ok]
    simp only [bind_tc_ok]
    simp only [alloc.vec.Vec.truncate, bind_tc_ok, spec_ok]
    have hv2 : values.val.map L.val = (openedL t (listed.val.map L.val)).1 := by
      rw [hol2, hval]
    have hn : (openedL t (listed.val.map L.val)).2 = none := by
      rw [hol2]; simpa [alloc.vec.Vec.deref] using hmis'.symm
    refine ⟨⟨hn, fun x hx => hgv x (List.mem_of_mem_take (by simpa using hx)), ?_⟩, hI'⟩
    simp [List.map_take, hv2]
  | some first =>
    simp only [Option.isNone_some]
    rw [check_ite Test.OpenedDegree (p := False) (by simp), if_neg not_false, bind_tc_ok]
    simp only [bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    exact ⟨⟨by rw [hol2, ← hmis']; simp, rfl⟩, hI'⟩

omit X [Fact (Nat.Prime m)] in
@[step] theorem open_symbol_form_spec (I : field.Scalar F) (L : Laws I m) {b : U32} (hB : I.BITS = ok b)
    (cr : Quorum) (count : Usize) (hf : cr.f.val + 1 ≤ Usize.max) :
    open.symbol_form I cr count ⦃ v => v.count.val = groupsN count.val cr.f.val ∧ v.bits = b ∧ v.modulus.val = m ⦄ := by
  unfold open.symbol_form wire.Vector.of
  step with points_groups_spec count cr.f hf as ⟨g, hg⟩
  rw [hB, bind_tc_ok]
  refine spec_bind L.modulus fun r hr => ?_
  simp only [spec_ok]
  exact ⟨hg, trivial, hr⟩

omit X [Fact (Nat.Prime m)] in
@[step] theorem open_entry_spec (OpI : open.Opens F) (L : Laws OpI.fieldScalarInst m) {b : U32}
    (hB : OpI.fieldScalarInst.BITS = ok b) (hb : b.val ≤ 64) (self : open.Symbols F) (hg : Goods L self.values.val)
    (fits : self.values.val.length * b.val ≤ Usize.max) :
    open.Symbols.entry OpI self ⦃ r => Rust.bytes r.val = Bits.wrote b.val (Bits.residues L self.values.val) ⦄ := by
  unfold open.Symbols.entry
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref, bind_tc_ok]
  refine spec_mono (Bits.write_values_spec L hB hb _ (by simpa [Goods] using hg) (by simpa using fits)) fun r hr => by simpa using hr

theorem open_open_at_spec (OpI : open.Opens F) (OI : open.Opener O) (L : Laws OpI.fieldScalarInst m)
    {cr : Quorum} {t : MoulinMajority.Task G} (Inv : O → Prop) (hp : PartyIs OI cr t Inv) (hmeet : ∀ p (a b : Slice F), Inv p → OI.meet OpI.fieldScalarInst p a b ⦃ r => r.1 = .Ok () ∧ Inv r.2 ⦄)
    (self : open.Symbols F) (party : O) (hInv : Inv party) (landed : link.received.Received) (i vector : Usize)
    (R : ℕ → List (ZMod m))
    (hE : ∀ p : Usize, p.val < t.partyList.length → ∀ out : alloc.vec.Vec F, Goods L out.val →
      out.val.length + (R p.val).length ≤ Usize.max →
      open.append_entry OpI.fieldScalarInst out landed cr i vector p ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
        l.map L.val = R p.val ⦄)
    (hlen : ∃ k, ∀ p < t.partyList.length, (R p).length = k) (hc : ((List.range t.partyList.length).flatMap R).length < 2 ^ 32)
    (hm : ((List.range t.partyList.length).flatMap R).length * t.partyList.length ≤ Usize.max) :
    open.Symbols.open_at OpI OI self party landed i vector ⦃ p => (match p.1 with
      | .Ok v => (openedL t ((List.range t.partyList.length).flatMap R)).2 = none ∧ Goods L v.val ∧
          v.val.map L.val = ((openedL t ((List.range t.partyList.length).flatMap R)).1).take self.count.val
      | .Err e => (openedL t ((List.range t.partyList.length).flatMap R)).2 ≠ none ∧ e = End.Failed Test.OpenedDegree) ∧ Inv p.2 ⦄ := by
  have hmax := usize_32
  obtain ⟨k, hk⟩ := hlen
  have hflat : ((List.range t.partyList.length).flatMap R).length = t.partyList.length * k := by
    rw [List.length_flatMap]
    rw [List.sum_eq_card_nsmul _ k (by intro x hx; simp only [List.mem_map, List.mem_range] at hx; obtain ⟨p, hp', rfl⟩ := hx; exact hk p hp')]
    simp [mul_comm]
  unfold open.Symbols.open_at
  step with hp.quorum_eq party hInv as ⟨a, ha⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, ha, bind_tc_ok]
  step with hp.quorum_eq party hInv as ⟨a1, ha1⟩
  rw [ha1]
  step with quorum_places_spec hp.is hp.small Side.Old as ⟨r, hr1, hr2⟩
  simp only [placesOf] at hr1 hr2
  step with open_rows_at_spec L landed cr i vector r R
    (fun p hp1 hp2 out hout hroom => by
      rw [hr1, Nat.sub_zero] at *
      exact hE p (by omega) out hout hroom)
    (by rw [hr1, hr2, Nat.sub_zero, ← List.length_flatMap]; omega) as ⟨rows, hgr, hrows⟩
  rw [hr1, hr2, Nat.sub_zero] at hrows
  have hrl : rows.val.length = t.partyList.length * k := by rw [← List.length_map L.val, hrows, hflat]
  have hpos : 0 < t.partyList.length := by have := f_lt_olds hp.task; omega
  have hspec := open_opened_spec OpI OI L Inv hp hmeet self party hInv rows hgr
    (by rw [hrl, Nat.mul_div_cancel_left _ hpos, mul_comm]) (by rw [hrl, ← hflat]; exact hc) (by rw [hrl, ← hflat]; exact hm)
  rw [hrows] at hspec
  exact hspec
end Refine.MoulinMajorityFull
