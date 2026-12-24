import Refine.FrazilRobust.Proof.Coordinator.Trial
import Refine.FrazilRobust.Proof.Coordinator.Round
import Refine.FrazilRobust.Proof.Holder
import Refine.Frazil.Proof.Keys.Group
import Refine.Mldsa.Proof.Verify
/-! # A new coordinator, and the calls that read or set a field -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

omit X in
theorem fits_spec (s) : coordinator.fits s ⦃ r => (r = true ↔ Scheduled s) ⦄ := by
  have : frazil.profile.MOST_POSITIONS.val = 16 := by simp [frazil.profile.MOST_POSITIONS]
  unfold coordinator.fits Scheduled
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 0 < s.width.val ∧ s.width.val ≤ 16 ∧ s.ahead.val ≤ 16) ?_ fun b hb => ?_
  · split_ifs <;> rw [spec_ok] <;> scalar_tac
  · split_ifs <;> rw [spec_ok] <;> simp only [hb] at * <;> scalar_tac
theorem new_spec : Opens' := fun aes hs g t H s fresh few ht hg => by
  unfold Coordinator.new
  simp only [uncurry_apply_pair, frazil.key.Group.impl.pk, bind_tc_ok]
  step with Mldsa.public_expand_spec as ⟨o, ho1, ho2⟩
  have some' : o.isSome := by
    rw [ho1]
    refine ⟨by simp [hg.pk.1]; rfl, ?_⟩
    have := hg.matrix.1
    simp only [rho] at this
    simp [Fips204.pkDecode, Fips204.part, Mldsa.par, this]
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 some'
  obtain ⟨-, vp⟩ := ho2 v rfl
  dsimp only
  refine spec_bind (((rosters_holds hs.words).2.2.1 H few).2 g t) fun r hr => ?_
  by_cases c : Seated g t H
  swap; · rw [if_neg c] at hr; simp [hr, c]
  rw [if_pos c] at hr
  obtain ⟨x, rfl, hx⟩ := hr
  have G : Ground g t := ⟨⟨aes, hs⟩, { hg with row := c.2.1 }, ht, c.2.2.1⟩
  have := G.sizes
  simp only [SeedEngineFirm.Proof.branch_ok, bind_tc_ok]
  step with Ground.all_spec G as ⟨all, hall⟩
  step with fits_spec as ⟨b, hb⟩
  split
  swap; · simp [mt hb.2 ‹_›]
  have sc := hb.1 ‹_›
  simp only [c, sc, and_self, if_true]
  step with Frazil.Proof.group_clone_spec as ⟨g', hg'⟩
  step with (Frazil.Proof.picks_holds aes hs g G.on).1 as ⟨ot, hot⟩
  step as ⟨z, hz⟩
  step as ⟨v0, h0, _⟩
  step with empties_spec _ clone_pair as ⟨v1, h1⟩
  step as ⟨v2, h2, _⟩
  step with empties_spec _ clone_pair as ⟨v3, h3⟩
  step with empties_spec _ clone_pair as ⟨v4, h4⟩
  refine spec_bind (Pₘ := fun k => scoreIn k = ⟨0, 0, 0, 0, 0, 0, [0, 0, 0], 0, 0, 0, 0⟩) ?_ fun k hk => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
  · unfold coordinator.Counts.Insts.CoreDefaultDefault.default
    simp [core.default.DefaultArray.default, scoreIn, nats, core.default.DefaultU64.default, Array.repeat]
    rfl
  · have n : t.n.val = g.profile.n.val := by omega
    refine ⟨⟨hg', rfl, hx, hot, by simpa [deref_val] using vp⟩, ⟨trivial, .none⟩, ?_⟩
    simp [h0, h1, h2, h3, h4, hk, hz, n, ← hall, nats, partsIn]
  · have := everyone_lt g.profile
    have e : (Script.set (everyone g.profile)).val = everyone g.profile := by rw [← hall, set_self]
    refine Inv.fit (a := 0) (β := none) ⟨⟨G.group, ht, G.terms.2, by simp [boardOf, owned, c.2.2.2.2.1], sc, by simp [Chooses, e, this]⟩, by simp, by simp, by simp,
      by simp, Light.empty _, Light.empty _, Light.empty _, rfl, ⟨by simp [loose, aside], by simp, by simp, by simp, by simp, by simp [loose, aside]⟩,
      by simp [loose, aside], rfl, ⟨rfl, nofun⟩, by simp, nofun, by simp, ⟨by simp, by simp⟩⟩ (.inl rfl)

/-- The state less its job, and the state of a coordinator that is not busy. -/
theorem idle_st (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) :
    St g t B C.roster 0 O.beside { C with job := .None } { O with work := .none } (listedIn O.work) :=
  ⟨G.sound, h.move { h.fields with } rfl ⟨trivial, h.work.2⟩, rfl, (fit_inv fit room).1⟩
theorem rest_st (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) (e : O.work = .none) :
    St g t B C.roster 0 O.beside C O [] ∧ (O.beside = none ∨ O.broken) := by
  have := (fit_inv fit room).1
  rw [show ({ O with work := .none } : Office) = O by rw [← e], e] at this
  refine ⟨⟨G.sound, h, rfl, this⟩, fit.work.1.imp (fun k => ?_) fun k => k.1⟩
  rw [e] at k; simpa [FitWork] using k
theorem free_st (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) (c : ¬ O.Busy) : St g t B C.roster 0 none C O [] := by
  obtain ⟨s, k⟩ := rest_st G h fit room (by_contra fun e => c (.inr e))
  exact k.resolve_right (fun e => c (.inl e)) ▸ s
theorem active_any (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) : Coordinator.active C ⦃ r => r.val = O.active g ⦄ := by
  have := active_spec (idle_st G h fit room)
  exact this
omit X in
theorem busy_spec (h : IsOffice g t B C O) : Coordinator.busy C ⦃ r => (r = true ↔ O.Busy) ⦄ := by
  unfold Coordinator.busy Office.Busy
  rw [← h.fields.broken, ne_eq, ← job_none h.work.1]
  split
  · simp [*]
  · split <;> simp [*]
theorem name_spec (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) (b : Slice U8) x :
    namedIn g t B (bytes b.val) = some x → Coordinator.name C b ⦃ r C' => if O.Busy then r = .Err .Order ∧ C' = C else match x with
      | .error e => r = .Err e ∧ C' = C
      | .ok U => let N := O.settle g ⟨U, 0⟩; Holds' g t B C C' N ∧ if N.broken then r = .Err .Test else ∃ V, r = .Ok V ∧ V.val = U ⦄ := fun e => by
  obtain ⟨aes, hs⟩ := G.sound
  have := G.sizes
  unfold Coordinator.name
  step with busy_spec h as ⟨y, hy⟩
  split
  · simp [hy.1 ‹_›]
  have c := mt hy.2 ‹_›
  simp only [if_neg c]
  have s := free_st G h fit room c
  rw [h.fixed.1, h.fixed.2.1]
  refine spec_bind ((judges_holds aes hs g t b G.group G.terms.1).1 _ B x G.terms.2 h.fixed.2.2.1 (by have := fit.fixed.2.2.2.1; omega) e) fun r hr => ?_
  rcases x with x | U
  · simp [matches_err' hr]
  obtain ⟨V, rfl, rfl⟩ := matches_ok' hr
  simp only [SeedEngineFirm.Proof.branch_ok, bind_tc_ok]
  step with settle_spec s (by omega) ⟨V, 0#u32⟩ (y := ⟨V.val, 0⟩) rfl
    (any_lt.2 ⟨namedIn_lt G.terms.2 fit.fixed.2.2.2.1 e, Nat.two_pow_pos _⟩) as ⟨C', h'⟩
  have k : Holds' g t B C C' (O.settle g ⟨V.val, 0⟩) := ⟨h'.is, h'.inv.fit (.inl rfl), h'.roster⟩
  rw [← h'.fields.broken]
  split <;> simp [*]
theorem relink_spec (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) (j : Usize) :
    Coordinator.relink C j ⦃ r C' => if j.val < t.n.val ∧ ¬ O.written.testBit j.val then r = .Ok () ∧ C' = C else
      if ¬ O.Busy ∧ j.val < t.n.val then r = .Ok () ∧ Holds' g t B C C' (O.settle g ⟨0, 2 ^ j.val⟩) else r = .Err .Order ∧ C' = C ⦄ := by
  have := G.sizes
  unfold Coordinator.relink
  rw [h.fixed.2.1]
  split
  swap
  · have ge : ¬ j.val < t.n.val := by scalar_tac
    step with busy_spec h as ⟨y, hy⟩
    split
    · simp [ge]
    rw [if_pos (by scalar_tac)]
    simp [ge]
  have lt : j.val < t.n.val := by scalar_tac
  step with has_spec C.written j (by omega) as ⟨s, _, hs⟩
  rw [h.fields.written] at hs
  simp only [Std.lift, bind_tc_ok]
  split
  · exact (spec_ok _).2 ((if_pos ⟨lt, hs.1 ‹_›⟩).mpr ⟨rfl, rfl⟩)
  have w : ¬ (j.val < t.n.val ∧ ¬ O.written.testBit j.val) := fun k => ‹¬ _› (hs.2 k.2)
  step with busy_spec h as ⟨y, hy⟩
  split
  · simp [hy.1 ‹_›]
  have c := mt hy.2 ‹_›
  rw [if_neg (by scalar_tac)]
  step with bit_spec j (by omega) as ⟨i, hi⟩
  step with settle_spec (free_st G h fit room c) (by omega) ⟨0#u32, i⟩ (y := ⟨0, 2 ^ j.val⟩) (by simp [blamed, hi])
    (any_lt.2 ⟨Nat.two_pow_pos _, Nat.pow_lt_pow_right (by omega) (by omega)⟩) as ⟨C', h'⟩
  exact (if_pos ⟨c, lt⟩).mpr ⟨h'.is, h'.inv.fit (.inl rfl), h'.roster⟩
theorem discard_spec (G : Ground g t) (h : IsOffice g t B C O) (fit : FitOffice g t B O) (room : Room O) :
    Coordinator.discard C ⦃ C' => Holds' g t B C C' (O.discard g) ⦄ := by
  have := G.sizes; have i := (fit_inv fit room).1
  unfold Coordinator.discard
  step with empties_spec _ clone_pair as ⟨v, hv⟩
  simp only [clone_vec _ (clone_vecs _ clone_pair), bind_tc_ok, spec_ok]
  have e : partsOf v = .replicate g.profile.n.val [] := by simp [partsOf, hv, h.fixed.2.1, partsIn]; omega
  refine ⟨h.move { h.fields with batches := rfl, free := rfl, owed := e, riding := e, again := e, task := rfl, docket := rfl } rfl
    ⟨trivial, .none⟩, Inv.fit (a := 0) (β := none) { i with
      holders := ⟨i.holders.1, by simp [Office.discard], i.holders.2.2.1, by simp [Office.discard], by simp [Office.discard]⟩
      owed := Light.empty _, riding := Light.empty _, again := Light.empty _, free := rfl
      stock := ⟨by simp [loose, aside, Office.discard], .nil, nofun, nofun, nofun, by simp [loose, aside, Office.discard]⟩
      few := by simp [loose, aside, Office.discard], beside := ⟨rfl, nofun⟩, docket := ⟨by simp [Office.discard], nofun⟩, task := nofun } (.inl rfl), rfl⟩
theorem tells_spec : Tells := fun aes hs g t B C O h fit room => by
  have G : Ground g t := ⟨⟨aes, hs⟩, fit.fixed.1, fit.fixed.2.1, fit.fixed.2.2.1⟩
  have f := h.fields
  refine ⟨fun s => ?_, fun c => ?_, name_spec G h fit room, discard_spec G h fit room, ?_, active_any G h fit room, (spec_ok _).2 f.named,
    (spec_ok _).2 f.broken, ?_, (spec_ok _).2 f.choice, (spec_ok _).2 f.score, relink_spec G h fit room⟩
  · unfold Coordinator.reschedule
    step with fits_spec as ⟨b, hb⟩
    split <;> rw [spec_ok]
    · have k := hb.1 ‹_›
      exact (if_pos k).mpr ⟨rfl, h.move { f with schedule := rfl } rfl h.work,
        { fit with fixed := ⟨fit.fixed.1, fit.fixed.2.1, fit.fixed.2.2.1, fit.fixed.2.2.2.1, k, fit.fixed.2.2.2.2.2⟩ }, rfl⟩
    · exact (if_neg (mt hb.2 ‹_›)).mpr ⟨rfl, rfl⟩
  · have : audit.MOST.val = 8 := by simp [audit.MOST]
    unfold Coordinator.choose
    simp only [Std.lift, bind_tc_ok]
    step with St.all_spec (idle_st G h fit room) as ⟨i, hi⟩
    step with busy_spec h as ⟨b, hb⟩
    have among : (c.preparers ||| c.signers) &&& ~~~i = 0#u32 ↔ c.preparers.val ||| c.signers.val < 2 ^ g.profile.n.val := by
      rw [UScalar.eq_equiv, and_not, hi, UScalar.val_or, show (0#u32).val = 0 from rfl, ldiff_zero, sub_iff]
      exact ⟨fun k => lt_of_bits fun j c => by simpa [testBit_everyone] using k j c, fun k j c => by simpa [testBit_everyone] using bit_lt k c⟩
    have no : ¬ (¬ O.Busy ∧ Chooses g c) → ok (core.result.Result.Err Abort.Order, C) ⦃ r C' => if ¬ O.Busy ∧ Chooses g c then
        r = .Ok () ∧ Holds' g t B C C' { O with choice := c } else r = .Err .Order ∧ C' = C ⦄ := fun k => (spec_ok _).2 ((if_neg k).mpr ⟨rfl, rfl⟩)
    split
    · exact no fun k => k.1 (hb.1 ‹_›)
    rename_i c1
    split
    swap; · exact no fun k => ‹¬ _ = 0#u32› (among.2 k.2.1)
    rename_i c2
    split
    · exact no fun k => by have := k.2.2.1; scalar_tac
    split
    · exact no fun k => by have := k.2.2.2; scalar_tac
    · have k : Chooses g c := ⟨among.1 c2, by scalar_tac, by scalar_tac⟩
      have idle : O.work = .none := by_contra fun e => c1 (hb.2 (.inr e))
      exact (spec_ok _).2 <| (if_pos (⟨mt hb.2 c1, k⟩ : ¬ O.Busy ∧ Chooses g c)).mpr ⟨rfl, h.move { f with choice := rfl } rfl h.work, { fit with
        fixed := ⟨fit.fixed.1, fit.fixed.2.1, fit.fixed.2.2.1, fit.fixed.2.2.2.1, fit.fixed.2.2.2.2.1, k⟩
        work := ⟨fit.work.1, fit.work.2.1, fit.work.2.2.1, fit.work.2.2.2.1, by simp [idle]⟩ }, rfl⟩
  · unfold Coordinator.impl.certificates
    simp only [take_eq, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨f.certificates, h.move { f with certificates := rfl } rfl h.work, { fit with }, rfl⟩
  · obtain ⟨f0, f1, f2, ef⟩ := List.length_eq_three.1 C.free.property
    unfold Coordinator.impl.free
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    simp [← f.free, freeOf, ef, hu, hv, hw, nats]

end Refine.FrazilRobust.Proof.Bureau
