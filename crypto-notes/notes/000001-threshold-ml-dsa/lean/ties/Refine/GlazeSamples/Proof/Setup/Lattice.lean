import Refine.GlazeSamples.Statement.SetupLattice
import Refine.GlazeSamples.Proof.Setup.Request
import Refine.GlazeSamples.Proof.Plan
import Refine.GlazeLasting.Proof.Setup.Lattice
/-! # The set-up on the lattice engine -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open GlazeLasting.Setup (Ask Desk past)
open Shape.Own (layout_spec)
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Box Stocks Wide calls)

theorem expands [glaze_lasting_samples.Ext] : Expands := fun w q a L c hq e ex room => by
  have w := GlazeLasting.Setup.wide_of w
  have hL := (show _ ∧ _ by have := layout_spec hq.1; rwa [e, spec_ok] at this).1; have few := hq.1.2.2.2.2.2.2
  unfold setup.Request.expand
  refine spec_bind (seed_spec hq) fun s hs => spec_bind (task_spec hq) fun t ⟨_, _, ht⟩ => ?_
  simp only [e, bind_tc_ok]
  have mem {i} (hi : i ∈ t.signers.val) : i.val ∈ a.indices := ht ▸ List.mem_map_of_mem hi
  have inside (i) (hi : i ∈ t.signers.val) : 1 ≤ i.val ∧ i.val ≤ 128 := by have := List.mem_range'_1.1 (mem hi); omega
  have len : t.signers.val.length ≤ 128 := by
    have e := congrArg List.length ht
    rw [nats, List.length_map, Ask.indices, List.length_range'] at e
    omega
  refine spec_mono (JoinedGates.Boxes.expand_grows w ex (some s) (l := t.signers.deref) (by simpa using inside) (by simpa using len)
    (hL.cts_eq ▸ hL.small.1) room) fun d ⟨d1, d2, d3, d4, d5, d6⟩ => ⟨d1, ⟨d2, fun i hi => ?_⟩,
      fun L s S ⟨a, b⟩ => ⟨a.trans d3, fun i hi => let ⟨k, hk, x⟩ := b i hi; ⟨k, d4.subset hk, x⟩⟩, d5⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ht ▸ hi)
  obtain ⟨k, hk, a, b⟩ := d6 x (by simpa using hx)
  exact ⟨k, hk, by rw [a, ← hs]; rfl, b⟩
theorem take_ask {d d' : Desk} {i y} (h : take d i y = .ok d') : d'.ask = d.ask := by
  unfold take at h
  cases e : d.gather <;> simp only [e] at h
  · cases h
  obtain ⟨_, h⟩ := past h
  split at h
  swap
  · cases h
  obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h; obtain ⟨_, h⟩ := past h
  cases h; rfl
theorem close_ask {ε ω O} {E : MoulinUnaided.Wire.Engine ε ω} {d d' : Desk} {x} (h : close O E d = .ok (x, d')) : d'.ask = d.ask := by
  unfold close at h
  cases e : d.gather <;> simp only [e] at h
  · cases h
  obtain ⟨_, h⟩ := past h
  have := Except.ok.inj h
  split at this <;> cases this <;> rfl
theorem boxed [glaze_lasting_samples.Ext] (w : Wide) {s a L} (hs : ShapeIs s a) (e : s.layout = ok L) {G} {D : Moulin.Engine.Scene G} {j σ} (S : a.Sits D j σ) :
    ∃ B : Box lattice.moulin_mpcengineEngineInst L (MoulinUnaided.Engine.lattice calls j D Ask.opened a.held) σ,
      (∀ c, MoulinUnaided.Engine.Expanded calls c → Stocks c L σ.crs σ.signers → B.Ready c) ∧ Plan.Stages B s a (a.plan MoulinUnaided.Met.read) := by
  obtain ⟨f, T, N⟩ := s
  obtain rfl : f = params.Form.SAMPLES := hs.1
  obtain ⟨B, -, -, ready, weighs⟩ := GlazeLasting.Setup.boxed w (Plan.old T N) a L ⟨rfl, hs.2⟩ ((Plan.layout_eq T N).symm.trans e) G D j σ S
  exact ⟨B, ready, Plan.claim w _ a L hs e _ _ _ _ _ _ _ B weighs⟩
theorem OnLattice.claim : OnLattice.Claim := fun party desk _ w q a hq place hp => by
  obtain ⟨L, e, -⟩ := spec_imp_exists (layout_spec hq.1)
  obtain ⟨G, D, j, S⟩ := GlazeLasting.Setup.Engine.claim.1 a ⟨a.indices, place, some a.seed⟩ hq.1.2.2.2 rfl hp
  obtain ⟨B, ready, st⟩ := boxed (GlazeLasting.Setup.wide_of w) hq.1 e S
  have p c := party w _ _ _ lattice _ _ q a L B _ c hq e rfl rfl st
  obtain ⟨new, rounds⟩ := desk w _ _ _ _ _ _ q a L B hq e rfl
  refine ⟨L, e, G, D, j, S, ⟨fun s r => RunIs B s r ∧ s.request = q, fun c m μ task count fresh hm seat => ?_, fun c => (p c).2.1,
    fun c s r y ex h => Glaze.Runs.mono ((p c).2.2 (ready c ex) s r y h.1 h.2) fun _ z _ g => by cases z <;> exact g⟩, fun c d => DeskIs _ L c d ∧ d.ask = a, spec_mono new fun r h => ⟨⟨h.1, rfl⟩, h.2⟩,
    fun c d h => ⟨fun i y => spec_mono ((rounds c d h.1 h.2).1 i y) fun r g => ?_, spec_mono (rounds c d h.1 h.2).2 fun r g => ?_⟩⟩
  · exact (p c).1 m μ task count fresh hm seat.symm
  · cases e : take d i.val (bytes y.val) <;> rw [e] at g
    exacts [g, ⟨g.1, g.2, (take_ask e).trans h.2⟩]
  · rcases e : close _ _ d with _ | ⟨x, d'⟩ <;> rw [e] at g
    exacts [g, ⟨g.1, g.2, (close_ask e).trans h.2⟩]
end Refine.GlazeSamples.Setup
