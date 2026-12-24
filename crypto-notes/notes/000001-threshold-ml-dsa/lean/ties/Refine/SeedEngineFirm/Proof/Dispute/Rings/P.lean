import Refine.SeedEngineFirm.Proof.Dispute.Rings.Prime
import Refine.SeedEngineFirm.Proof.Slots.Rings
/-! # The laws in the ring over p -/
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
variable {P : Plan} {b : field.Base}

theorem residuesP : Residues deadP (AdjoinRoot.of _) where
  cls := .inr rfl
  one := have := isField_P26.nontrivial; one_ne_zero
  sizes := ⟨rfl, rfl, by norm_num, by norm_num⟩
  read _ := rfl
  point _ := rfl
  slot _ _ := rfl
theorem algebraP (h : Valid P.terms) : Algebra deadP P where
  shape := ⟨le_rfl, by decide, by decide, by decide, by decide, rfl, by decide, trivial, .inr (.inr (.inr (.inr (.inl rfl))))⟩
  coords := residuesP.coords
  zero := ⟨residuesP.zero.1, residuesP.zero.2.1, residuesP.zero.2.2, Nat.cast_zero⟩
  classes r _ e := by
    have e : classOf r = 2 := e
    cases r <;> simp [classOf] at e
    exacts [⟨nofun, fun _ => rfl⟩, ⟨fun _ => rfl, fun k => absurd trivial k⟩]
  weight U j s := residuesP.weight U j s P.terms
  picks := ⟨fun _ => rfl, fun s => by show inP (-s) = -s; simp [inP], by show -((0 : ℕ) : P26) = 0; simp⟩
  units := residuesP.units h
  numbers w := absurd w residuesP.plain
  narrow r e := by cases e; exact ⟨id, rfl⟩
  sizes := ⟨rfl, rfl, (if_neg residuesP.plain).symm, residuesP.congr⟩
  bits w := absurd w residuesP.plain
theorem sizesP (h : Valid P.terms) : Sizes deadP (deg P) := (algebraP h).sized rfl fun w => absurd w residuesP.plain
theorem vecP {m planes count d v} (h : IsVec m planes .Short count d v) (t : v.There) : ∃ l, d = .Residues l ∧ l.val.length = count ∧
    RedS l.val ∧ deadP.lanes v = l.val.map fun x => (x.val : P26) := by
  cases d <;> cases v <;> simp only [IsVec] at h
  case None.none => exact absurd rfl t
  case Residues.ten l x => exact ⟨l, rfl, h.2.1, h.2.2.1, by rw [← h.2.2.2]; show (l.val.map resS).map inP = _; simp [inP_res]⟩
  case Wide.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  case L.sized => obtain ⟨⟨_, e, -⟩, -⟩ := h; cases e
  all_goals cases h.1
theorem coreP (h : Valid P.terms) (hb : IsBase deadP P b) : Core deadP P b := by
  have S := sizesP h
  have c : b.«class» = .Short := hb.1
  have sub : ∀ a a' x y, Near deadP a x → Near deadP a' y → field.Base.sub b a a' ⦃ r => deadP.IsPt r (x - y) ⦄ := fun a a' x y hx hy => by
    unfold field.Base.sub
    refine residuesP.head S hx fun u z hu ez => residuesP.head S hy fun u' z' hu' ez' => ?_
    simp only [c]
    exact spec_bind (fp.sub_spec _ _ hu hu') fun r hr => spec_mono (residuesP.pt S hr) fun _ k => by rwa [map_sub, ez, ez'] at k
  exact { S with
    sub := sub
    mul := fun a a' x y hx hy => by
      unfold field.Base.mul
      refine residuesP.head S hx fun u z hu ez => residuesP.head S hy fun u' z' hu' ez' => ?_
      simp only [c]
      exact spec_bind (fp.mul_spec _ _ hu hu') fun r hr => spec_mono (residuesP.pt S hr) fun _ k => by rwa [map_mul, ez, ez'] at k
    inverse := fun a x hx => by
      unfold field.Base.inverse
      refine residuesP.head S hx fun u z hu ez => ?_
      simp only [c]
      exact spec_bind (fp.inverse_spec _ hu) fun r hr => spec_mono (residuesP.pt S hr) fun _ k => by
        rwa [residuesP.inverse, ez] at k
    holder := residuesP.holder S h hb
    slot := residuesP.slot_at S (algebraP h) h hb sub
    power := residuesP.power S hb
    lane := fun ring planes count i d v hr _ hv t _ hi => by
      cases hr
      obtain ⟨l, rfl, ll, red, e⟩ := vecP hv t
      refine spec_mono (residuesP.lane S (algebraP h) hb l count i (ll ▸ hi) red) fun r k => ?_
      simpa only [e, map_natCast] using k
    factor := fun a w _ k => ⟨k.1, (residuesP.small _).trans (congrArg inP k.2)⟩
    wideFactor := fun _ _ w => absurd w residuesP.plain }

theorem lanes_P (l : alloc.vec.Vec U32) (red : RedS l.val) (count first : Usize) (f : Slice fp.P) (hf : RedPs f.val)
    (hl : first.val + f.val.length ≤ l.val.length) : fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes b (.Residues l) count first f ⦃ r =>
      IsP26 r (∑ i ∈ range f.val.length, (f.val.map elP).getD i 0 * (l.val.map fun x => (x.val : P26)).getD (first.val + i) 0) ⦄ := by
  unfold fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop
  refine spec_bind (Batch.Proof.residues_spec _) fun s es => ?_
  have es : s.val = l.val := es
  have := l.property
  refine index_loop _ (fun k r => IsP26 r (∑ i ∈ range k, (f.val.map elP).getD i 0 * (l.val.map fun x => (x.val : P26)).getD (first.val + i) 0))
    _ _ _ _ (by simp) (by simpa using isP26_zero) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < f.val.length := by simpa using hi
    simp only [fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec f i hi) fun y ey => spec_bind (Usize.add_spec (by scalar_tac)) fun k ek => ?_
    have hk : k.val < l.val.length := by omega
    refine spec_bind (Slice.index_usize_spec s k (show k.val < s.val.length from es ▸ hk)) fun u eu => ?_
    simp only [es] at eu
    refine spec_bind (fp.P.scale_spec y u (ey ▸ hf _ (List.getElem_mem _)) (eu ▸ red _ (List.getElem_mem _))) fun z hz => ?_
    refine spec_bind (fp.P.plus_spec x z hx.1 hz.1) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.1, hr.2.trans ?_⟩
    rw [sum_range_succ, hx.2, hz.2, inP_res, ← ek, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hk), ey, eu]
    simp
  · intro it it' x e hx
    simp only [fp.P.Insts.Seed_engineFirmDisputeFieldWhole.lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem same_P (a c : fp.P) (ha : RedS a.val) (hc : RedS c.val) : fp.P.Insts.CoreCmpPartialEqP.eq a c ⦃ r => (r = true ↔ elP a = elP c) ⦄ :=
  spec_mono (eqP_spec a c) fun _ e => e.trans ⟨congrArg elP, elP_inj ha hc⟩
theorem take_P (W : Words64) (x : Slice U8) :
    fp.P.Insts.Seed_engineFirmDisputeFieldWhole.take x ⦃ r => Option.Rel IsP26 r (deadP.take True (bytes x.val)) ⦄ := by
  have e : deadP.take True (bytes x.val) = (unpackS 26 (bytes x.val)).map fun l => pOf (l.take 26) := by
    rw [Dead.take, if_pos trivial]
    show (((unpackS 26 _).map _).map _) = _
    cases unpackS 26 (bytes x.val) <;> simp [deadP, fieldP, checkP, Vec.ts, pList]
  unfold fp.P.Insts.Seed_engineFirmDisputeFieldWhole.take
  refine spec_bind (fp.take_spec W x _ (by rw [degreeP_val]; norm_num)) fun r hr => ?_
  rw [degreeP_val] at hr
  rw [e]
  cases k : unpackS 26 (bytes x.val) <;> cases r <;> simp only [k, orElse, Matches] at hr
  · exact (spec_ok _).2 .none
  · next l a =>
    obtain ⟨k1, k2⟩ := Option.filter_eq_some_iff.1 k
    have ll : a.val.length = 26 := by
      unfold unpack at k1
      split at k1
      · rw [← nats_length, show nats a.val = l from hr, ← Option.some.inj k1]; simp [split]
      · cases k1
    refine spec_bind (along_at zeroP_val genP (p := 1021) (by norm_num) a.deref (by simp [ll]) fun y hy => ?_) fun r k => (spec_ok _).2 (.some ⟨k.1, ?_⟩)
    · exact of_decide_eq_true k2 _ (hr ▸ List.mem_map_of_mem (by simpa using hy))
    · show pOf _ = pOf (l.take 26)
      rw [← show nats a.val = l from hr, List.take_of_length_le (by simp [ll])]
      exact k.2.trans (by rw [deref_val]; rfl)

theorem lawsP (W : Words64) {P : Plan} (h : Valid P.terms) : Laws deadP P fp.P.Insts.Seed_engineFirmDisputeFieldWhole :=
  { (Slots.weighsP W P).toLaws, algebraP h with
    known := .p
    rings := ⟨congrArg ok (by unfold fp.P.Insts.Seed_engineFirmDisputeFieldWhole.RING; rfl),
      congrArg ok (by unfold fp.P.Insts.Seed_engineFirmDisputeFieldWhole.SMALL; rfl)⟩
    base := base_of
    smalls := fun h _ hb => (coreP h hb).smalls W (algebraP h) hb
    small := fun b a y hb ha => residuesP.head (sizesP h) ((sizesP h).near (ha.isPt residuesP.plain)) fun u z hu ez =>
      spec_mono (fp.P.embed_spec u hu.1) fun r hr => ⟨hr.1, hr.2.trans ((congrArg inP hu.2).trans ez)⟩
    same := same_P
    is_zero := fun a ha => by
      show (do let t ← fp.P.Insts.CoreDefaultDefault.default; fp.P.Insts.CoreCmpPartialEqP.eq a t) ⦃ _ ⦄
      exact spec_bind fp.P.default_spec fun z e => e ▸ spec_mono (same_P a _ ha isP26_zero.1) fun _ e => by rwa [isP26_zero.2] at e
    power := fun i hi => power_at zeroP_val genP (by norm_num) i hi
    along := fun x hx lt => along_at zeroP_val genP (by norm_num) x hx (lt residuesP.plain)
    coin := fun st t i z j g e => by
      obtain ⟨⟨l, k⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨e3, rfl⟩ := Prod.mk.inj e2
      obtain ⟨ll, lt, -⟩ := manyBelowP_facts e1
      refine spec_mono (fp.P.draw_spec st g e1) ?_
      rintro ⟨r, st'⟩ ⟨hr, g'⟩
      refine ⟨⟨fun y hy => lt _ (hr ▸ List.mem_map_of_mem hy), ?_⟩, g'⟩
      show pOf (nats r.val) = z
      rw [hr, ← (List.cons.inj e3).1]
      exact congrArg pOf (List.take_of_length_le (by simp [ll])).symm
    put := fun a out ha ho => by
      have e : deadP.put True (elP a) = pack 10 (nats a.val) :=
        (if_pos trivial).trans (congrArg (pack 10) ((List.flatMap_singleton ..).trans (faithfulP_holds a ha)))
      show (do let s ← lift (Array.to_slice a); wire.put_values out s 10#usize) ⦃ _ ⦄
      simp only [lift, bind_tc_ok]
      refine spec_mono (put_values_spec W out _ _ ho (by simp) (by simp) fun x hx => (ha x (by simpa using hx)).trans (by simp)) fun r hr =>
        ⟨hr.trans (congrArg _ (by rw [to_slice_val]; exact e.symm)), ?_⟩
      show (deadP.put True (elP a)).length = _
      rw [e, Dead.size, if_pos trivial]
      simp [pack, deadP, fieldP, checkP, ringBytes]
    take := fun x _ => take_P W x
    lanes := fun b ring planes count first d v f _ hr _ hv t _ _ hl hf => by
      cases hr
      obtain ⟨l, rfl, ll, red, e⟩ := vecP hv t
      rw [e]
      exact lanes_P (b := b) l red count first f hf (by omega)
    group := fun b ring planes count a z d v _ hr _ hv t hc az hz hg => by
      cases hr
      obtain ⟨l, rfl, ll, red, e⟩ := vecP hv t
      rw [e]
      exact group_at zeroP_val genP (by norm_num) W fp.DEGREE degreeP_val l a z red (ll ▸ hc) az (ll ▸ hz) hg
    groupWide := fun _ _ _ _ _ _ _ w => absurd w residuesP.plain }

end Refine.SeedEngineFirm.Dispute
