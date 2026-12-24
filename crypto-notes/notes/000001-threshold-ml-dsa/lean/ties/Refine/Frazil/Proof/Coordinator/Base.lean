import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Proof.Profile.Options
import Refine.Frazil.Proof.View
import Refine.Frazil.Proof.Commit.Add
import Refine.Frazil.Proof.Commit.Places
import Refine.Frazil.Proof.Garble.Base
import Refine.Frazil.Proof.Garble.Open
import Refine.SeedEngine.Proof.Plan.Calls
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Name
import Refine.Mldsa.Proof.Verify
/-! # Bounds, moves and the calls of other files -/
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

/-- Counts lie under 2^63 + n, and lists and debts under n. -/
def Room (n : ℕ) (b : Board) : Prop :=
  (∀ x ∈ [b.counts.lists, b.counts.masked, b.counts.bodies, b.counts.tested, b.counts.passed] ++ b.counts.spent, x < 2 ^ 63 + n) ∧
  (∀ l ∈ [b.attempts, b.kits, b.coins], l.length < n) ∧ b.batches.length < n ∧ ∀ o ∈ b.owed, o.length < n
omit X in
theorem Room.mono {n m : ℕ} {b : Board} (h : Room n b) (e : n ≤ m) : Room m b :=
  ⟨fun x hx => (h.1 x hx).trans_le (Nat.add_le_add_left e _), fun x hx => (h.2.1 x hx).trans_le e, h.2.2.1.trans_le e, fun x hx => (h.2.2.2 x hx).trans_le e⟩
omit X in
theorem small_room {b : Board} (h : Small b) : Room (2 ^ 32) b := ⟨fun x hx => Nat.lt_add_right _ (h.1 x hx), h.2⟩
omit X in
theorem _root_.Refine.Frazil.Desk.Moved.refl {c : Coordinator} {b : Board} (h : At c b) : Moved c c b := ⟨h, rfl, rfl, rfl, rfl, rfl⟩
omit X in
theorem _root_.Refine.Frazil.Desk.Moved.trans {c c' c'' : Coordinator} {b b' : Board} (h : Moved c c' b) (k : Moved c' c'' b') : Moved c c'' b' :=
  ⟨k.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1, k.2.2.2.2.2.trans h.2.2.2.2.2⟩
omit X in
theorem _root_.Refine.Frazil.Desk.Gave.after {α β : Type} {ρ : α → β} {c c' : Coordinator} {b : Board} {x : Move β} {r} (h : Moved c c' b) (k : Gave ρ c' x r) :
    Gave ρ c x r := ⟨k.1, h.trans k.2⟩
/-- The list reads the form of the key and eight zero bytes. -/
abbrev Formed (p : Profile) (r : coordinator.Run) : Prop := r.sealed = (decide (Guarded p), decide (Guarded p)) ∧ r.zeros.val = 8
/-- What the end of a list reads of it, and its form. -/
structure Ends (p : Profile) (r : coordinator.Run) (f : Live) : Prop where
  coin : ident r.coin = f.coin
  positions : pairs r.positions.val = f.positions
  named : r.named.val = f.named
  asked : r.asked.val = f.asked
  order : f.named + f.asked ≤ f.positions.length ∧ f.positions.length ≤ 16
  due : owned r.due.val = f.due
  form : Formed p r
omit X in
theorem _root_.Refine.Frazil.Desk.IsLive.ends {p r f} (h : IsLive r f) (k : f.named + f.asked ≤ f.positions.length ∧ f.positions.length ≤ 16)
    (u : Formed p r) : Ends p r f := by
  have e := h.2
  exact ⟨by rw [e], by rw [e], by rw [e], by rw [e], k, by rw [e], u⟩
omit X in
/-- A list in work owes no rest unless its coin has opened with the index first. -/
theorem fit_cases {p : Profile} {f : Live} (h : if f.due = [] then FitLive p f else FitDue p f) :
    (f.named + f.asked ≤ f.positions.length ∧ f.positions.length ≤ 16) ∧ (f.due = [] → FitLive p f) ∧ (f.due ≠ [] → FitDue p f) ∧
      (¬ f.Cuts → f.due = []) := by
  by_cases c : f.due = [] <;> simp only [c, if_true, if_false] at h
  · exact ⟨⟨h.order.2.1, h.order.2.2.1⟩, fun _ => h, fun k => absurd c k, fun _ => c⟩
  · exact ⟨h.order.2.2, fun k => absurd k c, fun _ => h, fun k => absurd ⟨h.shown.1, fun z => by simpa [z] using h.shown.2⟩ k⟩
omit X in
theorem key_le (p : Profile) : keyBytes p ≤ 64 := by unfold keyBytes; split <;> omega
omit X in
theorem pulls_index (p : Profile) : levers.Profile.pulls p levers.INDEX = ok (decide (Pulls p 4)) := by
  have e : levers.INDEX.val = 2 ^ 4 := by simp [levers.INDEX]
  simp only [levers.Profile.pulls, lift, bind_tc_ok]
  congr 1
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and, e, Nat.and_two_pow, decide_eq_true_eq, Pulls]
  cases p.levers.val.testBit 4 <;> simp
theorem head_bytes_on (W : Words64) {p : Profile} (hp : Served p) (z : Usize) (hz : z.val ≤ 8) :
    view.head_bytes p z ⦃ r => r.val = termsBytes p + z.val ⦄ := ((digests_holds W).2.1 p hp).2.2 z hz

omit X in
@[step] theorem members_spec (U : U32) : seed_engine.program.members U ⦃ r => nats r.val = rising U.val ⦄ :=
  Refine.SeedEngine.Batch.Proof.members_spec U
omit X in
theorem garbleBytes_lt {p : Profile} (hp : InTwo p) (τ a j : ℕ) : garbleBytes p τ a j < 2 ^ 15 := hp.sent_lt τ a j
theorem garble_bytes_spec (W : Words64) {p : Profile} (hp : InTwo p) (τ a j : Usize) (h1 : τ.val < 2 ^ 32) (h2 : a.val < 2 ^ 32) (h3 : j.val < 32) :
    garble.sent_bytes p τ a j ⦃ r => r.val = garbleBytes p τ.val a.val j.val ⦄ :=
  Frazil.Proof.garble_bytes_spec W hp τ a j h1 h2 h3
theorem garble_keep_spec (W : Words64) {p : Profile} (hp : InTwo p) (τ a : Usize) (parts : Messages) (h1 : τ.val < 2 ^ 32) (h2 : a.val < 2 ^ 32) :
    garble.keep p τ a parts ⦃ r => Matches (fun l L => tablesOf l = L ∧ FitTables p L) r (keepParts p τ.val a.val (owned parts.val)) ⦄ :=
  Frazil.Proof.keep_spec W hp τ a parts h1 h2
theorem garble_open_spec (W : Words64) (g : Group) (hp : InTwo g.profile) (l : garble.Left) (hl : FitTables g.profile (tablesOf l))
    (batch : Digest) (a : Usize) (terms : Messages) (without : U64) (y) (hy : openKeys g (bytes batch.val, a.val) (tablesOf l) (owned terms.val) = some y) :
    garble.open g (batch, a) l terms without ⦃ r => r.map (·.val.map (·.val.map (bytes ·.val))) = y.map (fun k => [k.1, k.2]) ∧
      ∀ k ∈ y, k.1.length = g.profile.n.val ∧ k.2.length = g.profile.n.val ⦄ :=
  spec_mono (Frazil.Proof.open_spec W g hp l hl batch a terms without hy) fun _ h =>
    ⟨h, fun k hk => by cases hk; exact ⟨(openKeys_sizes hy).1, (openKeys_sizes hy).2.1⟩⟩
theorem plan_admits (W : Words64) {p : Profile} (hp : Served p) {t o plan} (h : batch.plan p t o = ok (.Ok plan)) : Admits p o := by
  by_contra c
  have : batch.Layout.new p t o 0#u64 ⦃ r => r = .Err .Order ⦄ := by
    unfold batch.Layout.new
    step with Frazil.Proof.valid_spec as ⟨v, hv⟩
    split
    swap
    · rw [spec_ok]
    step as ⟨b, hb⟩
    split
    · step as ⟨b1, hb1⟩
      rw [if_neg (mt hb1.1 c), spec_ok]
    · rw [spec_ok]
  obtain ⟨r, e, rfl⟩ := spec_imp_exists this
  simp [batch.plan, e, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h

end Refine.Frazil.Desk.Proof
