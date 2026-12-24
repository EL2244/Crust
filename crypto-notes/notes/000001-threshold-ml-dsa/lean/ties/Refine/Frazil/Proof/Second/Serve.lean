import Refine.Frazil.Proof.Second.Turns
import Refine.Frazil.Proof.Coordinator.Fields
import Refine.Frazil.Proof.Keygen.Calls
import Refine.Frazil.Proof.Party.Start
/-! # Parties and coordinators for fixed signers -/
noncomputable section
namespace Refine.Frazil.Second.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.fixed (Moved Layout Masks Mover Host)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp RedP)
open Refine.Frazil.Proof Refine.Frazil.Proof.Keys
open Keygen.Proof (passed_on)
open Refine.Frazil.Proof.View
variable [X : Ext]

theorem offsets_on {aes R} (hX : Real X aes) (g : Group) (hg : GroupOn R g) : view.offsets g ⦃ t => HasTable t g ⦄ := by
  have lp := hg.pk.1
  simp only [view.offsets, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = 32 := by simpa using ls
  step as ⟨s2, h2⟩
  have e : List.ofFn (fixed 32 ((Array.repeat 32#usize 0#u8).from_slice s2).val) = rho g := by
    rw [Array.from_slice_val _ _ (by simpa [h2] using ls), h2, ofFn_fixed _ _ ls, hs, rho]
    simp [List.slice, bytes_take]
  have ex := expands (e ▸ hg.matrix.1)
  rw [← hX.hashes] at ex
  exact spec_bind (Refine.Moulin.Fips.expand_spec _ ex) fun m hm => Refine.Moulin.Steer.new_spec hm
theorem of_spec {aes} (hX : Real X aes) (g : Group) (t : Terms) (s) (hg : GroupOn (fun p => p.firm = false ∧ Tabled p) g) :
    coordinator.Coordinator.of g t s ⦃ r => match r with
      | .Ok c => (Serves t g.profile ∧ Desk.Suits s) ∧ c.group = g ∧ c.terms = t ∧ c.schedule = s ∧ HasTable c.table g ∧
          c.batches.val = [] ∧ c.work = none ∧ c.task = none ∧ c.run = none ∧ c.index = false
      | .Err e => e = .Order ∧ ¬ (Serves t g.profile ∧ Desk.Suits s) ⦄ := by
  unfold coordinator.Coordinator.of
  step with Mldsa.public_expand_spec as ⟨o, ho1, ho2⟩
  have hs : o.isSome := by
    rw [ho1]
    refine ⟨by simp [hg.pk.1]; rfl, ?_⟩
    have := hg.matrix.1
    simp only [rho] at this
    simp [Fips204.pkDecode, Fips204.part, Mldsa.par, this]
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hs
  simp only [show g.profile.firm = false from hg.row.1, Bool.false_eq_true, if_false]
  step with Frazil.Proof.valid_spec as ⟨b0, hb0⟩
  rw [if_pos (hb0.2 hg.row.2)]
  step with Refine.Frazil.Proof.fits_spec as ⟨b1, hb1⟩
  split
  · rename_i c1
    step with Desk.Proof.schedule_fits as ⟨b2, hb2⟩
    split
    · rename_i c2
      step with group_clone_spec as ⟨g', hg'⟩
      step with offsets_on hX g hg as ⟨ot, hot⟩
      step with Desk.Proof.counts_default as ⟨cn, hcn⟩
      step with Desk.Proof.empties_spec as ⟨ow, how⟩
      exact ⟨hb1.1 c1, hb2.1 c2, hg', hot, rfl⟩
    · exact (spec_ok _).2 ⟨rfl, fun h => ‹¬ _› (hb2.2 h.2)⟩
  · exact (spec_ok _).2 ⟨rfl, fun h => ‹¬ _› (hb1.2 h.1)⟩
omit X in
theorem meets_holds : Meets := by
  intro sh k k' m s p h f ⟨_, mo⟩ w sk sk' ht sv bit e1 e2 e3 hl ho hu e4
  obtain ⟨a, b, c, d, u, z, v, y⟩ := s
  dsimp only at e1 e2 e3 hl ho hu e4
  subst e1 e2 e3 e4
  have plain : b.«seal» = none := Option.not_isSome_iff_eq_none.1 fun c => by
    have := (h.group.row.guards (mo.2.2.2.2.2.1.2 c)).1
    rw [sv.1] at this; cases this
  have ll : m.lanes.val.length = lanes p := f.lanes.1.trans (if_pos bit)
  have row : Served (signing sh.group m.names.signers).profile :=
    ⟨⟨h.group.row.row, h.group.row.kind, h.group.row.seeds, .inr sv, h.group.row.approval, h.group.row.firm, h.group.row.guards,
      h.group.row.levers⟩, fun _ => sv⟩
  refine ⟨⟨⟨row, h.group.t, h.group.pk, h.group.tr, h.group.matrix, h.group.spare⟩, h.me, ⟨h.vectors.lane, h.vectors.ring, h.vectors.gamma⟩⟩,
    ⟨sk, mo⟩, hl, ho, ?_, ⟨w.1, sk', ht, ⟨ll, f.lanes.2⟩, fun t => ⟨f.gamma.1.trans (if_pos ⟨bit, t⟩), f.gamma.2⟩⟩, (ownOf_plain _ plain).symm⟩
  rw [Turns, ll] at hu
  exact hu
theorem serve_holds : Serve := by
  refine fun aes A => ⟨fun sh on k h hk => ⟨fun c => ?_, fun on' k' m hk' f => ?_⟩, fun g t s hg => ⟨fun c => ?_, fun n => ?_⟩⟩
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (valid_spec sh.group.profile)
    unfold party.Party.new
    split
    · rfl
    rw [e, bind_tc_ok, if_pos (hb.2 h.group.row), fixed_eq, bind_tc_ok, if_pos (decide_eq_true c)]
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (valid_spec sh.group.profile)
    obtain ⟨b1, e1, h1⟩ := spec_imp_exists (share_fits_on A.words sh on k h hk)
    obtain ⟨b2, e2, h2⟩ := spec_imp_exists (fits_spec' A.words sh k' m h hk' f)
    obtain ⟨b0, e0, h0⟩ := spec_imp_exists (serves_on h.group.row.sizes.2.2.2.2.1 m.names.signers)
    unfold party.Party.for_signers
    rw [e0, bind_tc_ok, e, bind_tc_ok, if_pos (hb.2 h.group.row), e1, bind_tc_ok, e2]
    split
    swap
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (h0.2 c.1)⟩
    have y0 := h0.1 ‹_›
    split
    swap
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (h1.2 c.2.1)⟩
    have y1 := h1.1 ‹_›
    rw [bind_tc_ok]
    split
    swap
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (h2.2 c.2.2)⟩
    have y2 := h2.1 ‹_›
    obtain ⟨l, el, hl⟩ := spec_imp_exists (layer_on on k sh.group.kid hk)
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (turns_any A.words sh h m f m.names.signers)
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (offsets_on A (signing sh.group m.names.signers) (R := fun _ => True)
      ⟨trivial, h.group.t, h.group.pk, h.group.tr, h.group.matrix, h.group.spare⟩)
    unfold party.Party.of list.Signer.new
    unfold signing at eu eo
    simp only [el, eu, eo, sealed.own, keys_sealed, hk.plain, Option.isSome_none, Bool.false_eq_true, if_false, stock.Stock.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
      uncurry_apply_pair]
    exact (spec_ok _).2 ⟨⟨y0, y1, y2⟩, rfl, rfl, rfl, hl, ho, hu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold coordinator.Coordinator.new
    rw [fixed_eq, bind_tc_ok, if_pos (decide_eq_true c)]
  · unfold coordinator.Coordinator.for_signers
    have := hg.row.sizes
    step with Frazil.Proof.valid_spec as ⟨b0, hb0⟩
    rw [if_pos (hb0.2 hg.row)]
    step with serves_on (p := g.profile) (by omega) n.signers as ⟨b, hb⟩
    split
    swap
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (hb.2 c.1)⟩
    have sv := hb.1 ‹_›
    step with group_clone_spec as ⟨g', hg'⟩
    subst hg'
    refine spec_bind (of_spec A (signing g' n.signers) t s ⟨⟨Bool.eq_false_iff.2 fun c => profile.Seeds.noConfusion (sv.1.symm.trans (hg.row.firm_facts c).2.2.2.1),
      { hg.row with signers := .inr sv }⟩, hg.t, hg.pk, hg.tr, hg.matrix, hg.spare⟩) fun r hr => ?_
    cases r with
    | Err e => simpa [core.result.Result.Insts.CoreOpsTry.branch, passed_on] using ⟨hr.1, fun _ a b => hr.2 ⟨a, b⟩⟩
    | Ok c =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (names_spec n) fun v hv => (spec_ok _).2 ?_
      obtain ⟨a, b, c, d, e, f⟩ := hr
      exact ⟨sv, a.1, a.2, b, c, d, e, hv, f⟩
theorem enters_holds : Enters := by
  intro aes A sh on k on' k' m P h hk hk' f sk sk' ht bit e
  have t := ((serve_holds aes A).1 sh on k h hk).2 on' k' m hk' f
  rw [e, spec_ok] at t
  obtain ⟨⟨sv, y1, y2⟩, e1, e2, e3, hl, ho, hu, -, w, em, -, es, en, ea⟩ := t
  exact ⟨meets_holds sh k k' m _ h f y1 y2 sk sk' ht sv bit e1 e2 e3 hl ho hu es, em ▸ Holder.FitMemory.empty _ _, fun c => by simp [w] at c,
    (if_neg fun c => profile.Seeds.noConfusion (sv.1.symm.trans (h.group.row.guards (by rw [e1] at c; exact c.guarded)).1)).mpr en⟩

end Refine.Frazil.Second.Proof
