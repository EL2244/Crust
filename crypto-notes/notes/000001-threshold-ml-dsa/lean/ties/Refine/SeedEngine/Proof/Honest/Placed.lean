import Refine.SeedEngine.Proof.Honest.PlacedClose
import Refine.SeedEngine.Proof.Run.SafeMem
import Refine.SeedEngine.Proof.Check.Facts
/-! # The plans of the builder are placed -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

theorem last_slots {R : Type} [CommRing R] {C : Check.Checks R} {P : Plan} {f : Folds} (h : Check.FoldsOk C P f) {a} (ha : a ∈ f.last) :
    P.parties.folds = true ∧ a.1.val < P.nodes.val.length ∧ a.2.val < P.steps.val.length := by
  have l := h.last
  rw [Option.mem_def.1 ha] at l
  refine ⟨?_, l.2.1.1, l.2.2.1.1⟩
  have c := h.counts.2
  split at c
  · rename_i o; exact o.1
  · exact absurd c l.1
theorem last_wide {k : ℕ} {P : Plan} {f : Folds} (h : Check.WideOk P f k) {a} (ha : a ∈ f.last) :
    P.parties.folds = true ∧ a.1.val < P.nodes.val.length ∧ a.2.val < P.steps.val.length := by
  have l := h.ring.last
  rw [Option.mem_def.1 ha] at l
  refine ⟨?_, (h.last a ha).1.1, l.2.2.1⟩
  have c := h.counts
  dsimp only at c
  split at c
  · rename_i o; exact o.1
  · exact absurd c l.1

theorem _root_.Refine.SeedEngine.Batch.Proof.builtPlaced_holds : BuiltPlaced := by
  intro c n h P e
  obtain ⟨run, flow, binds, keeps, -⟩ := finish_ok h e
  obtain ⟨ok0, -, ok, rfl⟩ := finish_some e
  have p := closed_put h ok ok0
  have st := (staged h).inv.2 (settle_ok ok).1
  have big : ∀ w, Spread (closed c).plan w → (node (closed c).plan w).ring = .K := fun w ⟨L, hL, s, l⟩ => by
    have := (st.2.lines L hL).2
    rw [s] at this
    obtain ⟨a, ha, t⟩ := this.2.2.2.2.2.2
    rw [Option.mem_def.1 ha] at l
    cases l
    exact t.2.1
  have hs := (staged h).inv.1
  have also : ∀ s ∈ (closed c).plan.steps.val, s.also.val = [] := fun s m => (hs.steps s m).2.2.2.1
  have tie : ∀ w < (closed c).plan.nodes.val.length, ∀ m, (node (closed c).plan w).ring = tieRing m → m = 0 := fun w hw m e => by
    by_contra n
    have : RingOk (node (closed c).plan w).ring := (hs.nodes _ (get_mem hw)).1
    rw [e, tieRing, if_neg n] at this
    simp [RingOk, PlainRing, WideRing] at this
  have pa := (h.core ok0).parties
  have pn := (h.put.2 ok0).2
  generalize (closed c).plan = P at *
  have drawn : ∀ w u, DrawnFrom P w u → ¬ Spread P w := fun w u ⟨G, a, e, _⟩ s => by
    rw [(p.spread w s).2] at e; rcases e with e | e <;> cases e
  have side : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val = 0 := fun i hi w hw => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact (p.ties _ (get_mem hi) v hv).2
  refine ⟨?_, ⟨p.wires.1, p.told.1⟩, fun w hw => ⟨fun a ha => ⟨((p.sums w hw).1 a ha).2, fun s => ?_⟩, (p.sums w hw).2.1, fun s => (p.spread w s).2,
    fun s => (flow.shown w hw s).imp fun _ a => ⟨a.1, a.2.1.resolve_right (by simp [also _ a.1])⟩⟩, p.masks, fun L hL s hs w hw => (p.lines L hL s hs w hw).2,
    fun f hf => ⟨fun a ha => ?_, fun s hs => ⟨(p.blinds f hf s hs).2, drawn _ .Blind ?_⟩, fun _ => .inr side⟩, fun d hd w hw => ?_,
    fun i hi w hw s => ?_⟩
  · rw [preparers, keeps.fixed.1, keeps.fixed.2.1]
    exact ⟨pa.2.2.2.2.1, pa.2.2.2.2.2.1, pn⟩
  · by_cases lw : ∃ b, (node P w).op = .Low b
    · obtain ⟨b, e⟩ := lw
      have k := (run.plain.nodes w hw).2.2.2.2
      rw [e] at k ha
      obtain rfl := List.mem_singleton.1 ha
      obtain ⟨_, k⟩ := k.2.2.1
      rw [big _ s] at k; cases k
    · have := (Proof.Safe.operand_bit (run.plain.nodes w hw) fun b e => lw ⟨b, e⟩).1 a ha
      rw [big a s] at this; cases this
  · have k := run.check.2 f (List.mem_append_left _ hf)
    obtain ⟨a1, a2, a3⟩ : P.parties.folds = true ∧ a.1.val < P.nodes.val.length ∧ a.2.val < P.steps.val.length := by
      split at k
      exacts [last_slots k ha, last_wide k ha, last_slots k.1 ha, last_slots k ha, last_slots k.1 ha, last_slots k ha]
    have one := run.check.1 a1
    have b1 := (run.plain.nodes _ a2).2.2.2.1
    have b2 := (run.plain.steps _ a3).2.2.2.2.2.2.2.1
    refine ⟨by omega, fun ⟨L, hL, _, l⟩ => binds.last f hf a ha L hL ?_, by omega⟩
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 l
    exact mem_reads (by simp [formWires, hy, e])
  · have lt : s < (nats (f.blinds :: f.further.val)).length := by simp; omega
    obtain ⟨v, hv, e⟩ := List.mem_map.1 (get_mem lt)
    exact e ▸ (flow.folds f hf).2 v hv
  · cases l : P.link with
    | none => simp [dealers, l] at hd
    | some x =>
      obtain ⟨b1, -, -, b3, -⟩ := (flow.link x l).2.2.2.2 d hd
      obtain ⟨b1, b2⟩ := b1 w hw
      have k := run.link
      rw [if_pos (by simp [l])] at k
      obtain ⟨u, hu, e⟩ := List.mem_map.1 hw
      have r := ((k.1.dealers d hd).sums u hu).1.2.1
      rw [e] at r
      rw [tie _ b1.1 _ r] at r
      refine ⟨(p.sums _ b1.1).2.2 (fun z => ?_) r, drawn _ _ b2⟩
      have := b3 w (by simp [hw])
      rw [Knows, z] at this
      simp at this
  · have k := run.link
    split at k
    · have := (k.1.ties i hi).2 w hw
      rw [tie _ this.1 _ this.2, big w s] at this; cases this.2
    · simp [k] at hi

end Refine.SeedEngine.Batch.Build
