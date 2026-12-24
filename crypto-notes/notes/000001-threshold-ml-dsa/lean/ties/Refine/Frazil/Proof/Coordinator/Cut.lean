import Refine.Frazil.Proof.Coordinator.Heads
import Refine.Frazil.Proof.Coordinator.Round
/-! # Answers on a list that sends the index first -/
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

theorem cut_bytes_spec (W : Words64) {p r f} (hp : Served p) (hr : IsLive r f) (he : Ends p r f) (h : if f.due = [] then FitLive p f else FitDue p f)
    (c : f.Cuts) : coordinator.Run.bytes r p ⦃ n => n.val = f.cutBytes p ⦄ := by
  have := bodyBytes_le hp; have := hp.sizes; have := late_le hp; have := hp.bundles_le
  have k := fit_cases h
  have z8 := he.form.2
  unfold coordinator.Run.bytes coordinator.levers.Run.cut_bytes Live.cutBytes
  simp only [cuts_eq hr, c, bind_tc_ok, decide_true, if_true]
  step with parts_spec hp hr (fun t => by
    by_cases z : f.due = []
    exacts [(k.2.1 z).order.1, by simpa [t] using (k.2.2.1 z).order.2.1]) as ⟨x, hx⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  step as ⟨e, he'⟩
  have em : e = true ↔ f.due = [] := by rw [he', ← he.due, List.isEmpty_iff, owned, List.map_eq_nil_iff]
  split
  · have := parts_le (k.2.1 (em.1 ‹_›))
    have hf : f.bodiesFrom p ≤ 32 * 25 + 37 * 11 := by unfold Live.bodiesFrom; omega
    rw [if_pos (em.1 ‹_›)]
    step with head_bytes_on W hp r.zeros z8.le as ⟨i, hi⟩
    have : i.val * x.bodies.val ≤ 3800 * 16 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with wide_bytes_spec x.masks 49#usize (by scalar_tac) as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    rw [hi4, hi2, hi1, hi, hi3, h1, h2, h5, z8]; rfl
  · rw [if_neg (mt em.2 ‹_›)]
    step with bundles_served hp as ⟨i, hi⟩
    exact spec_mono (wide_bytes_spec i 23#usize (by scalar_tac)) fun _ e => by rw [e, hi]; rfl

/-- The reading of answers with first parts. -/
def IsHead (p : Profile) : coordinator.Read → Bytes ⊕ List Bytes → Live → Prop
  | .Reply v, .inl y, f => IsRead p (.Reply v) (.inl y) f
  | .Due a, .inr y, f => owned a.val = y ∧ FitDue p { f with due := y }
  | _, _, _ => False

theorem read_heads_spec (W : Words64) {c b r f} (h : At c b) (hn : Small b) (S : U32) (hS : Signers c.group.profile S.val) (μ : Digest)
    (hr : IsLive r f) (he : Ends c.group.profile r f) (hf : FitLive c.group.profile f) (cut : f.Cuts) (hd : f.due = [] ∧ (f.index → Pulls c.group.profile 4))
    (m : Messages) (sz : Sizes (owned m.val) c.group.profile.t.val (f.cutBytes c.group.profile)) (x)
    (hx : b.readsHeads c.group S.val f (owned m.val) = some x) :
    coordinator.levers.Coordinator.read_cut c r S μ m ⦃ o c' r' => Moved c c' x.2 ∧ Counted (2 ^ 33) b x.2 ∧ Ends c.group.profile r' f ∧
      Matches (fun a y => IsHead c.group.profile a y.1 y.2 ∧ IsLive r' y.2 ∧ Mid c.group.profile y.2) o x.1 ⦄ := by
  have hp := h.fixed.1.row
  have := hp.sizes; have := hp.late_eq; have := late_le hp; have := bodyBytes_le hp; have := parts_le hf; have := hf.order; have hpk := hf.picks
  have hb : headBytes c.group.profile = termsBytes c.group.profile + 8 := rfl
  obtain ⟨-, -, f3, f4, f5, f6, -, -, -⟩ := hr.fields
  have lm : m.val.length = c.group.profile.t.val := by rw [← sz.1]; simp [owned]
  have lv : ∀ v ∈ m.val, v.val.length = f.cutBytes c.group.profile := fun v hv => by
    rw [← sz.2 _ (List.mem_map_of_mem hv)]; simp [bytes]
  simp only [Live.cutBytes, if_pos hd.1, Live.headsEnd] at lv
  have em := cut.2
  unfold coordinator.levers.Coordinator.read_cut
  unfold Board.readsHeads at hx
  dsimp only at hx
  step as ⟨e, he'⟩
  rw [if_pos (by rw [he', List.isEmpty_iff]; exact List.map_eq_nil_iff.1 (he.due.trans hd.1))]
  have s64 : f.shown.length = 64 := hf.shown.resolve_left fun k => em k.1
  have ct : c.counts.bodies.val = b.counts.bodies ∧ c.counts.masked.val = b.counts.masked := by rw [h.plain.2.1]; exact ⟨rfl, rfl⟩
  have lt : b.counts.bodies < 2 ^ 63 ∧ b.counts.masked < 2 ^ 63 := ⟨hn.1 _ (by simp), hn.1 _ (by simp)⟩
  step with parts_spec hp hr (fun _ => hf.order.1) as ⟨y, hy⟩
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  step as ⟨i1, hi1⟩
  have e1 : i1.val = y.bodies.val := by rw [hi1, cast64]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have e3 : i3.val = y.masks.val := by rw [hi3, cast64]
  step as ⟨i4, hi4⟩
  have m1 := h.counts { c.counts with masked := i4, bodies := i2 }
  have eb : ({ b with counts := tally { c.counts with masked := i4, bodies := i2 } } : Board) = { b with counts := { b.counts with
      bodies := b.counts.bodies + f.bodies c.group.profile, masked := b.counts.masked + f.masks c.group.profile } } := by
    rw [h.plain.2.1]; simp only [tally, hi2, hi4, e1, e3, y1, y2]
  rw [eb] at m1
  have r1 : Counted (2 ^ 32 + 16) b { b with counts := { b.counts with
      bodies := b.counts.bodies + f.bodies c.group.profile, masked := b.counts.masked + f.masks c.group.profile } } :=
    ⟨rfl, fun y hy => by
      have := ((small_room hn).mono (Nat.le_add_right _ 16)).1
      simp only [List.cons_append, List.nil_append, List.mem_cons, forall_eq_or_imp] at this hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | hy <;> first | omega | tauto, ((small_room hn).mono (Nat.le_add_right _ 16)).2⟩
  have bf : f.bodiesFrom c.group.profile = 32 * y.keys.val + 37 * y.keepers.val := by rw [y3, y4]; rfl
  have lc : r.chains.val.length = f.chains.length := by rw [← f6]; simp
  have hch := hf.chains
  have all : 0 < f.bodies c.group.profile → f.chains.length + f.keys c.group.profile = c.group.profile.t.val := fun k => by
    unfold Live.keys; split_ifs at hch ⊢ <;> omega
  have none' : f.bodies c.group.profile = 0 → f.keys c.group.profile = 0 ∧ f.keepers c.group.profile = 0 := fun k => by
    unfold Live.keys Live.keepers; rw [k]; simp
  step as ⟨v, hv⟩
  have lv' : v.val.length = c.group.profile.t.val := by rw [← hS.length, ← hv]; simp [nats]
  step with start_spec W r v.deref m y.keys c.without (by rw [deref_val, lv']; omega)
    (fun u hu => by rw [lv u hu]; omega) (by split_ifs at hch <;> omega) as ⟨r1', g1, g2⟩
  rw [deref_val, hv, start_eq he f3 f4, y3, show chs r = f.chains from f6] at g2
  have l1 : r1'.chains.val.length = f.chains.length + f.keys c.group.profile := by simpa using congrArg List.length g2
  step with keepers_spec W r1' m y c.without (by by_cases z : f.bodies c.group.profile = 0 <;> [have := none' z; have := all (by omega)] <;> omega)
    (fun u hu => by rw [lv u hu]; omega) (by omega) (by omega) as ⟨ok2, r2, g3, g4, g5⟩
  have g := g1.trans g3
  have ends : Ends c.group.profile r2 f := by rw [g.eq]; exact { he with }
  rw [y3, y4] at g4 g5
  rcases ek : keeperKeys (owned m.val) (32 * f.keys c.group.profile) (f.keepers c.group.profile) with _ | keys <;> rw [ek] at hx g4 g5
  · obtain rfl := Option.some.inj hx
    rw [if_neg (by simpa using g4)]
    exact (spec_ok _).2 ⟨m1, ⟨rfl, r1.room.mono (by norm_num)⟩, ends, rfl⟩
  rw [if_pos (g4.2 rfl)]
  have z8 := ends.form.2
  step with head_bytes_on W hp r2.zeros z8.le as ⟨i5, hi5⟩
  rw [z8, ← hb] at hi5
  have : headBytes c.group.profile * y.bodies.val ≤ 3800 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have e7 : i7.val = f.headsEnd c.group.profile := by rw [hi7, hi6, hi5, y5, y1]; rfl
  have live := g.live hr
  rw [show List.map _ r2.chains.val = _ from g5 keys rfl, g2] at live
  dsimp only at hx
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hx
  step with open_heads_spec W m1.1 r1.room (by norm_num) S hS live { ends with } y (by dsimp only; omega) hpk
    (fun k => by simp only [List.length_mapIdx, List.length_append, List.length_map, List.length_range]; exact all (by omega)) m lm
    (fun u hu => by rw [lv u hu, y5, y1]; exact Nat.le_add_right ..) z (by rw [y1, y5]; exact hz) as ⟨o, c3, r3, q1, q2⟩
  obtain ⟨m3, n3, e3, k3⟩ := q1
  dsimp only at m3 n3 e3 k3
  have m4 := m1.trans m3
  have n4 : Counted (2 ^ 33) b z.2 := ⟨(r1.trans n3).eq, n3.room.mono (by norm_num)⟩
  have e4 : Ends c.group.profile r3 f := { e3 with }
  rcases z with ⟨_ | ⟨_ | p, f3'⟩, b3⟩ <;> rcases o with (_ | a) | a <;> simp only [Matches] at k3 <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, spec_ok]
    exact ⟨m4, n4, e4, k3⟩
  · have o3 : f3'.opened = f.opened + y.bodies.val := by simpa using q2 _ rfl
    have p3 : f3'.picks = f.picks ∧ f3'.named = f.named ∧ f3'.asked = f.asked ∧ f3'.positions = f.positions ∧ f3'.shown = f.shown := by
      rw [k3.2.2.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have l3 : f3'.chains.length = f.chains.length + f.keys c.group.profile := by simpa using k3.2.2.length
    step with masked_spec W m i7 y.masks (fun u hu => by rw [lv u hu, e7]; exact Nat.le_add_right ..) (by omega) as ⟨w, hw⟩
    rw [e7, y2] at hw
    rcases ew : maskedSums (owned m.val) (f.headsEnd c.group.profile) (f.masks c.group.profile) with _ | u <;> rw [ew] at hw <;>
      rcases w with w | w <;> simp only [orElse, Matches] at hw <;>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, spec_ok]
    · exact ⟨m4, n4, e4, hw⟩
    · refine ⟨m4, n4, e4, ⟨hw.1, by omega, fun c2 => ?_, p3.2.2.2.2 ▸ s64, ?_⟩, k3.2.1, ?_, ?_, by rw [k3.2.2.eq]; exact hd⟩
      · have : f.bodies c.group.profile = f.asked := if_neg c2
        have := hf.order.2.2.2 c2
        dsimp only; omega
      · by_cases z : f.bodies c.group.profile = 0
        · have := none' z; dsimp only; rw [l3, o3]; simpa [this.1, y1, z] using hch
        · have := all (by omega); dsimp only; rw [if_neg (by omega)]; omega
      · dsimp only; rw [p3.2.1, p3.2.2.1, p3.2.2.2.1]; omega
      · dsimp only; rw [p3.1, p3.2.1, p3.2.2.1]; exact hpk
  · cases k3.1
  · cases k3.1
  · have o3 : f.opened < f3'.opened ∧ f3'.opened ≤ f.opened + y.bodies.val := by simpa using q2 _ rfl
    have p3 : f3'.picks = f.picks ∧ f3'.named = f.named ∧ f3'.asked = f.asked ∧ f3'.positions = f.positions ∧ f3'.shown = f.shown ∧ f3'.index = f.index := by
      rw [k3.2.2.eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have l3 : f3'.chains.length = f.chains.length + f.keys c.group.profile := by simpa using k3.2.2.length
    obtain ⟨k1, k2, k4⟩ := k3
    cases k1
    rename_i due
    refine (spec_ok _).2 ⟨m4, n4, e4, ⟨due.1, ⟨by dsimp only; omega, ?_, by dsimp only; rw [p3.2.1, p3.2.2.1, p3.2.2.2.1]; omega,
      by dsimp only; rw [p3.2.2.2.1]; omega⟩, by dsimp only; rw [p3.1, p3.2.1, p3.2.2.1]; exact hpk, l3.trans (all (by omega)),
      ⟨p3.2.2.2.2.2 ▸ cut.1, p3.2.2.2.2.1 ▸ s64⟩, due.2⟩, k2, ?_, ?_, by rw [k4.eq]; exact hd⟩
    · have := hf.order
      unfold Live.bodies at y1
      dsimp only; rw [p3.2.1, p3.2.2.1]
      split <;> rename_i z <;> simp only [z, if_true, if_false, not_false_iff, forall_true_left] at y1 this <;> omega
    · dsimp only; rw [p3.2.1, p3.2.2.1, p3.2.2.2.1]; omega
    · dsimp only; rw [p3.1, p3.2.1, p3.2.2.1]; exact hpk

end Refine.Frazil.Desk.Proof
