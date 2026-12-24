import Refine.Frazil.Proof.Coordinator.Fields
/-! # A coordinator for named signers, and the form of later lists -/
noncomputable section
namespace Refine.Frazil.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open Refine.SeedEngine hiding sixFrom sixBytes unpackP IsSix
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.key (Group)
open frazil.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open seed_engine.relay (Relay)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P unpackP sixFrom sixBytes IsSix)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec Proof.sent_bytes_spec Proof.lane_weight_spec Proof.term_bytes_spec Proof.body_bytes_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served
attribute [local step] Proof.modulus_served Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served
attribute [local step] Proof.in_slot_served Proof.order_fits_served Proof.sent_bytes_on Proof.lane_weight_on Proof.term_bytes_on Proof.body_bytes_on
variable [X : Ext]

theorem for_named_spec {aes} (hX : Real X aes) (g : Group) (t : seed_engine.keys.Terms) (sc : Schedule) (S : U32) (hg : GroupOn Loose g) :
    Coordinator.for_named g t sc S ⦃ r => match r with
      | .Ok c => At c (fresh sc g.profile.n.val) ∧ c.group = { g with profile := { g.profile with guards := .Signers S } } ∧ c.terms = t ∧
          c.without.val = 0 ∧ g.profile.guards = .Signers 0#u32 ∧ S.val ≠ 0
      | .Err e => e = .Order ∧ ¬ (g.profile.guards = .Signers 0#u32 ∧ Quorum g.profile S.val ∧ Serves t g.profile ∧ Suits sc) ⦄ := by
  have row := hg.row.toTabled
  unfold Coordinator.for_named
  refine spec_bind (new_spec hX g t sc hg) fun r hr => ?_
  rcases r with c | e <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  swap
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, bind_tc_ok, spec_ok]
    refine ⟨hr.1, fun k => hr.2 ⟨k.2.2.1, k.2.2.2, Bool.eq_false_iff.2 fun z => ?_⟩⟩
    have := (row.firm z).2.1
    rw [k.1] at this; cases this
  have eq : sealed.Guards.Insts.CoreCmpPartialEqGuards.eq g.profile.guards (.Signers 0#u32) = ok (decide (g.profile.guards = .Signers 0#u32)) := by
    cases g.profile.guards <;> simp [sealed.Guards.Insts.CoreCmpPartialEqGuards.eq, read_discriminant, sealed.Guards.read_discriminant, lift,
      core.cmp.impls.PartialEqU32.eq]
  simp only [sealed.Profile.with_guards, eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun x => (x = true ↔ g.profile.guards = .Signers 0#u32 ∧ S.val ≠ 0 ∧ Tabled { g.profile with guards := .Signers S })) ?_ fun x hx => ?_
  · by_cases a : g.profile.guards = .Signers 0#u32 <;> simp only [a, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, spec_ok, false_and]
    split
    · exact spec_mono (valid_spec _) fun _ k => by rw [k]; exact (and_iff_right trivial).symm.trans (and_congr_right fun _ => (and_iff_right (by scalar_tac)).symm)
    · exact (spec_ok _).2 ⟨nofun, fun k => absurd (by scalar_tac) k.2.1⟩
  split
  · obtain ⟨a, n, tb⟩ := hx.1 ‹_›
    obtain ⟨⟨⟨-, f2, f3, f4, f5, f6⟩, a1, ⟨a2, -⟩, a3, a4, a5⟩, rfl, et, w, -⟩ := hr
    have idle : c.run = none := by generalize c.run = o at a4; cases a4; rfl
    exact (spec_ok _).2 ⟨⟨⟨⟨⟨tb, fun z => absurd z hg.row.loose⟩, hg.t, hg.pk, hg.tr, hg.matrix, hg.spare⟩, f2, f3, f4, f5, f6⟩, a1,
      ⟨a2, by simp [idle]⟩, a3, a4, fresh_fit a5.schedule⟩, rfl, et, w, a, n⟩
  · refine (spec_ok _).2 ⟨rfl, fun k => ‹¬ _› (hx.2 ⟨k.1, fun z => ?_, ?_⟩)⟩
    · have := k.2.1.2
      have := row.late_eq
      simp [z, members] at *; omega
    · have gd := row.guards (by rw [Guarded, k.1]; nofun)
      refine { row with firm := fun z => ?_, guards := fun _ => ⟨gd.1, gd.2.1, fun _ => ⟨(gd.2.2 ⟨_, k.1⟩).1, .inr k.2.1⟩⟩, levers := fun z => ?_ }
      · have := (row.firm z).2.1
        rw [k.1] at this; cases this
      · exact absurd (by rw [Guarded, k.1]; nofun) (row.levers z).2.2.2.1
omit X in
theorem index_first_spec {c b} (h : At c b) (on : Bool) : coordinator.levers.Coordinator.index_first c on ⦃
    Gave id c (if Pulls c.group.profile 4 then (.ok (), { b with index := on }) else (.error .Order, b)) ⦄ := by
  unfold coordinator.levers.Coordinator.index_first
  by_cases k : Pulls c.group.profile 4 <;> simp only [pulls_index, k, bind_tc_ok, decide_true, decide_false, if_true, Bool.false_eq_true, if_false, spec_ok]
  · exact ⟨rfl, ⟨h.fixed, h.plain, ⟨rfl, h.form.2⟩, h.batches, h.run, { h.fit with index := ⟨fun _ => k, h.fit.index.2⟩ }⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, .refl h⟩

theorem of_refuses (g : Group) (t : seed_engine.keys.Terms) (sc : Schedule) (h : ¬ Tabled g.profile) :
    Coordinator.of g t sc ⦃ r => r = .Err .Order ∨ r = .Err .Malformed ∧ ¬ GroupOn (fun _ => True) g ⦄ := by
  unfold Coordinator.of
  step with Mldsa.public_expand_spec as ⟨o, ho1, ho2⟩
  rcases o with _ | v
  · refine (spec_ok _).2 (.inr ⟨rfl, fun hg => absurd (ho1.2 ⟨by simp [hg.pk.1]; rfl, ?_⟩) (by simp)⟩)
    have := hg.matrix.1
    simp only [rho] at this
    simp [Fips204.pkDecode, Fips204.part, Mldsa.par, this]
  simp only
  split
  · exact (spec_ok _).2 (.inl rfl)
  step with Frazil.Proof.valid_spec as ⟨b, hb⟩
  rw [if_neg (mt hb.1 h)]
  exact (spec_ok _).2 (.inl rfl)
theorem new_refuses (g : Group) (t : seed_engine.keys.Terms) (sc : Schedule) (h : ¬ Tabled g.profile) :
    Coordinator.new g t sc ⦃ r => r = .Err .Order ∨ r = .Err .Malformed ∧ ¬ GroupOn (fun _ => True) g ⦄ := by
  unfold Coordinator.new
  rw [fixed_eq, bind_tc_ok]
  split
  · exact (spec_ok _).2 (.inl rfl)
  · exact of_refuses g t sc h
theorem offTable_holds : OffTable := fun _ g t s h => by
  refine ⟨new_refuses g t s h, fun S => ?_, fun n => ?_⟩
  · unfold Coordinator.for_named
    refine spec_bind (new_refuses g t s h) ?_
    rintro _ (rfl | ⟨rfl, c⟩) <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from, spec_ok]
    exacts [.inl trivial, .inr ⟨trivial, c⟩]
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (Frazil.Proof.valid_spec g.profile)
    unfold Coordinator.for_signers
    rw [e, bind_tc_ok, if_neg (mt hb.1 h)]

theorem fields_holds : Fields := fun _ hX =>
  ⟨fun g t s hg => new_spec hX g t s hg, fun g t s S hg => for_named_spec hX g t s S hg,
   fun c b h => ⟨by simp only [Coordinator.impl.schedule, spec_ok]; exact h.plain.1.symm, reschedule_spec h, index_first_spec h, free_spec h,
     held_at_spec h, ask_spec h, discard_spec h, fun attempts short hs ha => order_spec hX.words h hs attempts short ha
       (by have := h.fit.schedule.2.2.2.2.1; omega) (by have := h.fit.schedule.2.2.2.2.2; omega)⟩⟩

end Refine.Frazil.Desk.Proof
