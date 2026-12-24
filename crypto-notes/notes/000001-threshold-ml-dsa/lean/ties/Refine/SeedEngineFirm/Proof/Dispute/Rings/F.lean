import Refine.SeedEngineFirm.Proof.Dispute.Rings.Prime
import Refine.SeedEngineFirm.Proof.Slots.Rings
/-! # The laws in F -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngine.Proof.Residue
variable {P : Plan} {b : field.Base}

theorem residuesF : Residues deadF (AdjoinRoot.of _) where
  cls := .inl rfl
  one := have := isField_F.nontrivial; one_ne_zero
  sizes := ⟨rfl, rfl, by norm_num [q], by norm_num [q]⟩
  read _ := rfl
  point _ := rfl
  slot _ _ := rfl
theorem algebraF (h : Valid P.terms) : Algebra deadF P where
  shape := ⟨le_rfl, by decide, by decide, le_rfl, by show q ≤ 256 ^ 3; norm_num [q], rfl, by decide, trivial, .inr (.inl rfl)⟩
  coords := residuesF.coords
  zero := ⟨residuesF.zero.1, residuesF.zero.2.1, residuesF.zero.2.2, Nat.cast_zero⟩
  classes r _ e := by
    have e : classOf r = 1 := e
    cases r <;> simp [classOf] at e
    exacts [⟨nofun, fun _ => rfl⟩, ⟨fun _ => rfl, fun k => absurd trivial k⟩]
  weight U j s := residuesF.weight U j s P.terms
  picks := ⟨fun _ => rfl, fun s => by show inF (-s) = -s; simp [inF], by show -((0 : ℕ) : F) = 0; simp⟩
  units := residuesF.units h
  numbers w := absurd w residuesF.plain
  narrow r e := by cases e; exact ⟨id, rfl⟩
  sizes := ⟨rfl, rfl, (if_neg residuesF.plain).symm, residuesF.congr⟩
  bits w := absurd w residuesF.plain
theorem sizesF (h : Valid P.terms) : Sizes deadF (deg P) := (algebraF h).sized rfl fun w => absurd w residuesF.plain
theorem vecF {m planes count d v} (h : IsVec m planes .Residue count d v) (t : v.There) : ∃ l, d = .Residues l ∧ l.val.length = count ∧
    Red l.val ∧ deadF.lanes v = l.val.map fun x => (x.val : F) := by
  cases d <;> cases v <;> simp only [IsVec] at h
  case None.none => exact absurd rfl t
  case Residues.q l x => exact ⟨l, rfl, h.2.1, h.2.2.1, by rw [← h.2.2.2]; show (l.val.map res).map inF = _; simp [inF_res]⟩
  case Wide.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  case L.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  all_goals cases h.1
theorem coreF (h : Valid P.terms) (hb : IsBase deadF P b) : Core deadF P b := by
  have S := sizesF h
  have c : b.«class» = .Long := hb.1
  have sub : ∀ a a' x y, Near deadF a x → Near deadF a' y → field.Base.sub b a a' ⦃ r => deadF.IsPt r (x - y) ⦄ := fun a a' x y hx hy => by
    unfold field.Base.sub
    refine residuesF.head S hx fun u z hu ez => residuesF.head S hy fun u' z' hu' ez' => ?_
    simp only [c]
    exact spec_bind (subQ_spec _ _ hu hu') fun r hr => spec_mono (residuesF.pt S hr) fun _ k => by rwa [map_sub, ez, ez'] at k
  exact { S with
    sub := sub
    mul := fun a a' x y hx hy => by
      unfold field.Base.mul
      refine residuesF.head S hx fun u z hu ez => residuesF.head S hy fun u' z' hu' ez' => ?_
      simp only [c]
      exact spec_bind (mulQ_spec _ _ hu hu') fun r hr => spec_mono (residuesF.pt S hr) fun _ k => by rwa [map_mul, ez, ez'] at k
    inverse := fun a x hx => by
      unfold field.Base.inverse
      refine residuesF.head S hx fun u z hu ez => ?_
      simp only [c]
      exact spec_bind (inverseQ_spec _ hu.1) fun r hr => spec_mono (residuesF.pt S hr) fun _ k => by
        rwa [residuesF.inverse, show res u = z from hu.2, ez] at k
    holder := residuesF.holder S h hb
    slot := residuesF.slot_at S (algebraF h) h hb sub
    power := residuesF.power S hb
    lane := fun ring planes count i d v hr _ hv t _ hi => by
      cases hr
      obtain ⟨l, rfl, ll, red, e⟩ := vecF hv t
      refine spec_mono (residuesF.lane S (algebraF h) hb l count i (ll ▸ hi) red) fun r k => ?_
      simpa only [e, map_natCast] using k
    factor := fun a w _ k => ⟨k.1, (residuesF.small _).trans (congrArg inF k.2)⟩
    wideFactor := fun _ _ w => absurd w residuesF.plain }

theorem lanes_F (l : alloc.vec.Vec U32) (red : Red l.val) (count first : Usize) (f : Slice fq.F) (hf : RedF f.val)
    (hl : first.val + f.val.length ≤ l.val.length) : fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes b (.Residues l) count first f ⦃ r =>
      IsF r (∑ i ∈ range f.val.length, (f.val.map elF).getD i 0 * (l.val.map fun x => (x.val : F)).getD (first.val + i) 0) ⦄ := by
  unfold fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
  refine spec_bind (Batch.Proof.residues_spec _) fun s es => ?_
  have es : s.val = l.val := es
  have := l.property
  refine index_loop _ (fun k r => IsF r (∑ i ∈ range k, (f.val.map elF).getD i 0 * (l.val.map fun x => (x.val : F)).getD (first.val + i) 0))
    _ _ _ _ (by simp) (by simpa using isF_zero) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < f.val.length := by simpa using hi
    simp only [fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec f i hi) fun y ey => spec_bind (Usize.add_spec (by scalar_tac)) fun k ek => ?_
    have hk : k.val < l.val.length := by omega
    refine spec_bind (Slice.index_usize_spec s k (show k.val < s.val.length from es ▸ hk)) fun u eu => ?_
    simp only [es] at eu
    refine spec_bind (scaleF_spec y u (ey ▸ hf _ (List.getElem_mem _)) (eu ▸ red _ (List.getElem_mem _))) fun z hz => ?_
    refine spec_bind (plusF_spec x z hx.1 hz.1) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.1, hr.2.trans ?_⟩
    rw [sum_range_succ, hx.2, hz.2, inF_res, ← ek, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hk), ey, eu]
    simp
  · intro it it' x e hx
    simp only [fq.F.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem same_F (a c : fq.F) (ha : Red a.val) (hc : Red c.val) : fq.F.Insts.CoreCmpPartialEqF.eq a c ⦃ r => (r = true ↔ elF a = elF c) ⦄ :=
  spec_mono (eqF_spec a c) fun _ e => e.trans ⟨congrArg elF, faithful.2.1 a c ha hc⟩
theorem take_F (W : Words64) (x : Slice U8) (hx : x.val.length = 32) :
    fq.F.Insts.Seed_engineFirmDisputeFieldWhole.take x ⦃ r => Option.Rel IsF r (deadF.take True (bytes x.val)) ⦄ := by
  have e : deadF.take True (bytes x.val) = (unpackQ 11 (bytes x.val)).map fun l => fOf (l.take 11) := by
    have l : (bytes x.val).take 32 = bytes x.val := List.take_of_length_le (by simp [hx])
    rw [Dead.take, if_pos trivial]
    show (((unpackRing true 1 _).map _).map _) = _
    rw [unpackRing, if_pos rfl, if_pos (by simp [hx])]
    cases k : unpackQ 11 (bytes x.val) <;> simp [l, k, deadF, fieldF, checkF, Vec.fs]
  unfold fq.F.Insts.Seed_engineFirmDisputeFieldWhole.take
  refine spec_bind (take_f_spec W x) fun r hr => ?_
  rw [e]
  cases k : unpackQ 11 (bytes x.val) <;> cases r <;> simp only [k, orElse, Matches] at hr
  · exact (spec_ok _).2 .none
  · next l a =>
    refine (spec_ok _).2 (.some ⟨fun y hy => ?_, ?_⟩)
    · exact of_decide_eq_true (Option.filter_eq_some_iff.1 k).2 _ (hr ▸ List.mem_map_of_mem hy)
    · show fOf _ = fOf (l.take 11)
      rw [← hr, List.take_of_length_le (by simp)]

theorem lawsF (W : Words64) {P : Plan} (h : Valid P.terms) : Laws deadF P fq.F.Insts.Seed_engineFirmDisputeFieldWhole :=
  { (Slots.weighsF W P).toLaws, algebraF h with
    known := .f
    rings := ⟨congrArg ok (by unfold fq.F.Insts.Seed_engineFirmDisputeFieldWhole.RING; rfl),
      congrArg ok (by unfold fq.F.Insts.Seed_engineFirmDisputeFieldWhole.SMALL; rfl)⟩
    base := base_of
    smalls := fun h _ hb => (coreF h hb).smalls W (algebraF h) hb
    small := fun b a y hb ha => residuesF.head (sizesF h) ((sizesF h).near (ha.isPt residuesF.plain)) fun u z hu ez =>
      spec_mono (embedF_spec u hu.1) fun r hr => ⟨hr.1, hr.2.trans ((congrArg inF hu.2).trans ez)⟩
    same := same_F
    is_zero := fun a ha => by
      show (do let t ← fq.F.Insts.CoreDefaultDefault.default; fq.F.Insts.CoreCmpPartialEqF.eq a t) ⦃ _ ⦄
      rw [defaultF, bind_tc_ok]
      exact spec_mono (same_F a _ ha isF_zero.1) fun _ e => by rwa [isF_zero.2] at e
    power := fun i hi => power_at zero_val genF (by norm_num [q]) i hi
    along := fun x hx lt => along_at zero_val genF (by norm_num [q]) x hx (lt residuesF.plain)
    coin := fun st t i z j g e => by
      obtain ⟨⟨l, k⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e3, rfl⟩ := Prod.mk.inj e2
      obtain ⟨ll, lt, -⟩ := manyBelowQ_facts e1
      refine spec_mono (drawF_spec st g e1) ?_
      rintro ⟨r, st'⟩ ⟨hr, g'⟩
      refine ⟨⟨fun y hy => lt _ (hr ▸ List.mem_map_of_mem hy), ?_⟩, g'⟩
      show fOf (nats r.val) = z
      rw [hr, ← (List.cons.inj e3).1]
      exact congrArg fOf (List.take_of_length_le (by simp [ll])).symm
    put := fun a out ha ho => by
      have e : deadF.put True (elF a) = fBytes (elF a) := (if_pos trivial).trans (List.flatMap_singleton ..)
      refine spec_mono (put_f_spec W out a ho ha) fun r hr => ⟨hr.trans (congrArg _ e.symm), ?_⟩
      show (deadF.put True (elF a)).length = _
      rw [e, fBytes, fCoeffs_elF a ha, Dead.size, if_pos trivial]
      simp [pack, deadF, fieldF, checkF, ringBytes]
    take := fun x hx => take_F W x (hx.trans (if_pos trivial))
    lanes := fun b ring planes count first d v f _ hr _ hv t _ _ hl hf => by
      cases hr
      obtain ⟨l, rfl, ll, red, e⟩ := vecF hv t
      rw [e]
      exact lanes_F (b := b) l red count first f hf (by omega)
    group := fun b ring planes count a z d v _ hr _ hv t hc az hz hg => by
      cases hr
      obtain ⟨l, rfl, ll, red, e⟩ := vecF hv t
      rw [e]
      exact group_at zero_val genF (by norm_num [q]) W fq.DEGREE degree_val l a z red (ll ▸ hc) az (ll ▸ hz) hg
    groupWide := fun _ _ _ _ _ _ _ w => absurd w residuesF.plain }

end Refine.SeedEngineFirm.Dispute
