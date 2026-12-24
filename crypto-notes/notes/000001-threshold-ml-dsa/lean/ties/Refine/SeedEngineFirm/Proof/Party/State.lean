import Refine.SeedEngineFirm.Proof.Party.Base
import Refine.SeedEngine.Proof.Tags
/-! # Firm parties: what a stop keeps, and the small calls -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.run.firm (Phase)
variable {r : run.Run} {x : Member}

/-- The part of Acts that a stop does not erase. -/
structure Remains (r : run.Run) (x : Member) : Prop where
  fixed : r.plan = x.plan ∧ r.me.val = x.me ∧ bytes r.setup.val = x.setup ∧ bytes r.rid.val = x.rid ∧ IsSmall r.small (deg x.plan)
  view : bytes r.g.val = x.g ∧ r.done.val = x.done
  publics : Shows x.plan r.store.publics.val x.mem.publics
  waiting : r.waiting.val.map (nats ·.val) = x.waiting ∧ rounds x.plan < x.waiting.length ∧ x.waiting.length ≤ cap ∧
    ∀ l ∈ x.waiting, l.length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op
  tables : (x.plan.run → r.dropped.val.map (nats ·.val) = List.replicate x.waiting.length []) ∧ nats r.given.val = givens x.plan
  panels : (r.panels.val.map fun w => (w.panel, w.slot)).Nodup ∧
    ∀ w ∈ r.panels.val, w.slot.val < x.plan.terms.slots.val ∧ IsWeight x.plan.terms w.panel.val x.me w.slot.val w
  bounds : x.me ∈ listed (preparers x.plan) ∧ x.done ≤ rounds x.plan
  unused : r.coins = none ∧ x.coins = none ∧
    (r.z.val = [] ∨ 0 < firmBits x.plan ∧ ArePowersL (deg x.plan) (firmBits x.plan) r.z.val)
  names : r.names.val.map (bytes ·.val) = x.names
  seals : r.print.map (bytes ·.val.val) = x.print ∧ x.print = none ∧ bytes r.sum.val.val = x.sum
  firm : (∃ s, r.firm = some s ∧ s.phase = x.phase ∧ bytes s.appended.val = x.more ∧
    s.views.val.map (bytes ·.val) = x.views ∧ s.sent.val.map (bytes ·.val) = x.sent ∧ s.passed.val = x.passed) ∧
    r.dead.map (·.asked.val) = x.asked
  logs : x.views.length = x.done + 1 ∧ x.views[0]! = x.rid ∧ x.views[x.done]! = x.g ∧ 1 ≤ x.sent.length ∧ x.sent.length ≤ x.done + 2 ∧
    x.passed.length < cap
  joining : x.phase = .Joining → x.plan.run = false ∧ x.done = 0 ∧ x.sent.length = 1

theorem _root_.Refine.SeedEngineFirm.Acts.remains (R : Acts r x) : Remains r x := by
  obtain ⟨⟨s, e, S⟩, d⟩ := R.firm
  obtain ⟨l1, l2, l3, l4, l5, -, l7, -⟩ := R.logs
  exact ⟨R.fixed, ⟨R.view.1, R.view.2.2.1⟩, R.store.publics, R.waiting, R.tables, R.panels, ⟨R.bounds.1, R.bounds.2.1⟩,
    ⟨R.unused.2.2.1, R.unused.2.2.2.1, R.unused.2.2.2.2.2.2⟩, R.names, R.seals,
    ⟨⟨s, e, S.fixed.2.1, S.fixed.2.2.2, S.logs⟩, d⟩, ⟨l1, l2, l3, l4, l5, l7⟩, R.joining⟩

/-- An inner step gives the answer and the state of the machine, or its refusal and what a stop keeps. -/
def Ends {α β : Type} (rel : α → β → Prop) (o : core.result.Result α Abort) (r : run.Run) (a : Member.Move β) : Prop :=
  match o, a.1 with
  | .Ok u, .ok v => rel u v ∧ Acts r a.2
  | .Err e, .error e' => e = e' ∧ Remains r a.2
  | _, _ => False

theorem me_bit (R : Remains r x) : x.me < 32 ∧ (preparers x.plan).testBit x.me := mem_listed.1 R.bounds.1
theorem me_lt (h : Framed x.plan) (R : Remains r x) : x.me < x.plan.terms.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt Nat.left_le_or h.parties.1) (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))
  simp [(me_bit R).2] at this

theorem phaseEq_eq (a b : Phase) : run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq, read_discriminant, run.firm.Phase.read_discriminant]
theorem phaseNe_eq (a b : Phase) :
    core.cmp.PartialEq.ne.trait_default run.firm.Phase.Insts.CoreCmpPartialEqPhase a b = ok (decide (a ≠ b)) := by
  rw [ne_of_eq _ (phaseEq_eq a b)]; simp
theorem state_eq {s} (e : r.firm = some s) : run.firm.Run.state r = ok s := by simp [run.firm.Run.state, e]
theorem state_mut_eq {s} (e : r.firm = some s) : run.firm.Run.state_mut r = ok (s, fun t => { r with firm := some t }) := by
  simp [run.firm.Run.state_mut, e]
theorem phase_eq (R : Acts r x) : run.firm.Run.phase r = ok x.now := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  simp only [run.firm.Run.phase, stageEq_eq, bind_tc_ok, state_eq e, Member.now, R.view.2.1, S.fixed.2.1]
  split <;> simp_all
theorem holds_eq (r : run.Run) (u : U64) : run.Run.holds r u = ok true := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (runHolds_spec r u)
  rw [e, h]

theorem fits_spec (W : Words64) (R : Remains r x) (k : keys.Keys) : run.Run.fits r k ⦃ b => (b = true ↔ x.On k) ⦄ := by
  obtain ⟨h1, h2, h3, -⟩ := R.fixed
  unfold run.Run.fits
  step with ((tags_holds W).1 k).2 r.print as ⟨b, hb⟩
  simp only [array_eq, termsEq_eq, bind_tc_ok, Party.On, ← h1, ← h2, ← h3, bytes_inj, ← R.seals.1, ← hb]
  have e : k.«name».val = r.setup.val ↔ k.«name» = r.setup := ⟨Std.Array.ext _ _, fun h => by rw [h]⟩
  rw [e]
  split_ifs with a b c <;> simp_all [nums]

theorem each_spec {Z : Type} (f : Z → Result Z) (p : Z → Prop) (h : ∀ a, f a ⦃ p ⦄) :
    ∀ l : List Z, zeroize.each f l ⦃ m => ∀ a ∈ m.val, p a ⦄
  | [] => by simp [zeroize.each]
  | a :: l => by
    rw [zeroize.each]
    step with h as ⟨y, hy⟩
    step with each_spec f p h l as ⟨m, hm⟩
    simpa [hy] using hm
theorem wipe_array (a : Array U8 32#usize) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ b => bytes b.val = List.replicate 32 0 ⦄ := by
  simp only [Array.Insts.ZeroizeZeroize.zeroize, all_zero, bind_tc_ok, spec_ok]
  rw [Array.from_val, show a.val.length = 32 from a.property]; rfl
theorem wipe_key (a : Array (Array U8 32#usize) 2#usize) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a ⦃ b => b.val.map (bytes ·.val) = [Member.noKey.1, Member.noKey.2] ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  step with each_spec _ _ wipe_array as ⟨m, hm⟩
  obtain ⟨u, v, e⟩ : ∃ u v, m.val = [u, v] := List.length_eq_two.1 (m.property.trans a.property)
  rw [Array.from_val, e]
  rw [e] at hm
  simp [hm u (by simp), hm v (by simp), Member.noKey]

theorem stop_spec (R : Remains r x) : run.Run.stop r ⦃ r' => Acts r' x.stop ⦄ := by
  obtain ⟨⟨s, e, s1, s2, s3⟩, d⟩ := R.firm
  unfold run.Run.stop
  step with helps_holds.1 as ⟨a, ha⟩
  step with helps_holds.1 as ⟨b, hb⟩
  step with helps_holds.1 as ⟨c, hc⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  step with wipe_spec as ⟨d1, hd⟩
  step with wipe_spec as ⟨d2, hl⟩
  simp only [run.firm.Run.stop_firm, e, alloc.vec.Vec.clear, bind_tc_ok]
  step with wipe_key as ⟨z, hz⟩
  have p := R.fixed.1
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := R.logs
  refine ⟨R.fixed, ⟨R.view.1, rfl, R.view.2, by simp [hd, Member.stop, Online.stop, Party.stop],
    by simp [hl, Member.stop, Online.stop, Party.stop]⟩, ⟨?_, ?_, R.publics, ?_, .nil, nofun⟩, ⟨.none, nofun⟩, R.waiting, R.tables, R.panels,
    ⟨R.bounds.1, R.bounds.2, nofun⟩, ⟨rfl, rfl, R.unused.1, R.unused.2.1, rfl, rfl, R.unused.2.2⟩, R.names, R.seals,
    ⟨⟨_, rfl, ⟨rfl, s1, hz, s2⟩, s3, .none, .nil⟩, d⟩, nofun, ⟨l1, l2, l3, l4, l5, nofun, l6, by simp [Member.stop, cap_eq]⟩, R.joining⟩ <;>
    simp [Member.stop, Online.stop, Party.stop, ha, hb, hc, p]

theorem ends_spec {α β : Type} {rel : α → β → Prop} {o : core.result.Result α Abort} {a : Member.Move β} (E : Ends rel o r a) :
    run.Run.ends r o ⦃ o' r' => Matches rel o' (Member.ends a).1 ∧ Acts r' (Member.ends a).2 ⦄ := by
  obtain ⟨e, x⟩ := a
  unfold run.Run.ends
  cases o <;> cases e <;> simp only [Ends] at E <;> simp only [core.result.Result.is_err, bind_tc_ok, Member.ends]
  · simpa [Matches] using E
  · rw [if_pos trivial]
    step with stop_spec E.2 as ⟨r', h⟩
    exact ⟨E.1, h⟩

end Refine.SeedEngineFirm.Proof
