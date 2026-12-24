import Refine.SeedEngineFirm.Proof.BuiltRules.Keep
import Refine.SeedEngineFirm.Proof.Honest.Joins.Rules
/-! # The plans of runs and audits -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Honest (checkPlaces Sited Once)
variable {c d : Program} {n : ℕ} {P : Plan}

theorem sited_of (F : FirmOk P) (g : (P.steps.val.flatMap gives).Nodup) (a : (tallies P).Pairwise fun a b => (checkPlaces a).Disjoint (checkPlaces b))
    (t : ∀ k ∈ tallies P, ∀ t ∈ k.tests.val, TestAt 0 P t) : Sited P := by
  refine ⟨g, List.nodup_flatMap.2 ⟨fun k hk => Honest.Joins.check_places (F.tallies.2 k hk), a⟩, fun k hk u hu => ?_⟩
  obtain ⟨t1, -, t2⟩ := t k hk u hu
  refine ⟨fun p hp a ha => congrArg (·.val) ((t1 p hp).2 a ha).2, fun l hl a b G H i j ha hb x y => ?_⟩
  obtain ⟨f, z⟩ : Pieces P l := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    exacts [t2.1, t2.2]
  obtain ⟨-, G', x1, -, -, -, -, x2⟩ := z a ha
  obtain ⟨-, H', y1, -, -, -, -, y2⟩ := z b hb
  cases x.symm.trans x1
  cases y.symm.trans y1
  exact ⟨rfl, by rw [x2, y2]⟩
theorem mem_slotted {L : Line} {w : ℕ} : w ∈ rowWires { L with parts := .new _ } ↔
    w ∈ reads L.form ∨ (∃ o ∈ L.wire, o.val = w) ∨ ∃ e ∈ L.dot, e.left.wire.val = w ∨ e.right.wire.val = w := by
  cases L.wire <;> cases L.dot <;> simp [rowWires, nats, eq_comm]
theorem aligned_of (F : FirmOk P) (h : (∀ x ∈ P.nodes.val, NodeAt P x) ∧ ∀ s ∈ P.steps.val, StepAt P s)
    (l : ∀ L ∈ P.lines.val, RowOf P L ∨ LateRow P L ∨ InSlot P L) : Aligned P := by
  have masks s (hs : s ∈ P.steps.val) a (ha : a ∈ s.mask) o (ho : o ∈ s.out) : (node P o.val).slot = (node P a.val).slot :=
    let ⟨_, x, y⟩ := ((h.2 s hs).1 a ha).1 o ho; y.2.trans x.2.symm
  have place s (hs : s ∈ P.steps.val) f (hf : f ∈ s.form) w (hw : w ∈ nats s.mask.toList ++ reads f ++ dotWires s) : (node P w).slot = s.slot := by
    obtain ⟨y1, -, y⟩ := h.2 s hs
    obtain ⟨y2, -, y3, -⟩ := y f hf
    simp only [reads, List.mem_append] at hw y2
    rcases hw with (o | o | o) | o
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 o
      exact ((y1 v (Option.mem_toList.1 hv)).2 (by simp [show s.form = some f from hf])).2
    · exact (y2 w (.inl o)).2
    · obtain ⟨a, ha, -⟩ := List.mem_flatMap.1 o
      obtain ⟨p, hp, rfl⟩ := Batch.Proof.Safe.exists_step hs
      obtain ⟨_, -, z⟩ := ((F.steps p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f hf).1.1 a (Option.mem_toList.1 ha)
      exact (y3 (z.elim (·.1) fun z => by have := (F.places _ hs).1; rcases z.1 with z | z <;> simp [z, FirmRing, PlainRing, ShortRing] at this) w o).2
    · exact (y2 w (.inr o)).2
  have kept s (hs : s ∈ P.steps.val) (k : s.kind = .Kept) f (hf : f ∈ s.form) o (ho : o ∈ s.out) : (node P o.val).slot = s.slot := by
    obtain ⟨p, hp, rfl⟩ := Batch.Proof.Safe.exists_step hs
    obtain ⟨a, _, ha, -⟩ := Proof.Safe.masked_of (F.steps p hp) (.inl k)
    exact (masks _ hs a ha o ho).trans (place _ hs f hf _ (by simp [ha, nats]))
  refine ⟨fun x hx a ha => ((h.1 x hx).1 a ha).2, masks, fun s hs f hf => ⟨place s hs f hf, ((h.2 s hs).2.2 f hf).2.2.2⟩, fun L hL w hw => ?_⟩
  rcases l L hL with ⟨s, hs, x1, x2, -, x3, -, -, x4, x5⟩ | ⟨s, hs, t, ht, e, he, y, hy, -, x1, x2, -, ⟨-, -, x4, x5⟩, t1, t2, -, -, t3⟩ | x
  · rw [x4, eq_comm, Option.some_inj]
    rcases mem_slotted.1 hw with o | ⟨v, hv, rfl⟩ | ⟨e, he, o⟩
    · exact place s hs _ x1 w (by simp [o])
    · obtain ⟨k, y1, -⟩ := x5.resolve_right fun z => by simp [z.2.1] at hv
      exact kept s hs k _ x1 v (y1 ▸ hv)
    · exact place s hs _ x1 w (by simpa [dotWires, x3, ← x2, show L.dot = some e from he] using .inr (.inr (o.imp .symm .symm)))
  · rw [x4, eq_comm, Option.some_inj]
    rcases mem_slotted.1 hw with o | ⟨v, hv, rfl⟩ | ⟨e', he', o⟩
    · exact place s hs _ x1 w (by simp [o])
    · obtain ⟨k, y1, -⟩ := x5.resolve_right fun z => by simp [z.2.1] at hv
      exact kept s hs k _ x1 v (y1 ▸ hv)
    · cases x2.symm.trans he'
      rcases o with rfl | rfl
      exacts [place s hs _ x1 _ (by simp [dotWires, show s.dot = some e from he]), (kept t ht t1 _ t2 y hy).trans t3]
  · exact x w hw
theorem run_rules : RunRules := fun c h P hP => by
  obtain ⟨n, b, -, hc⟩ := h
  obtain ⟨F, run, -⟩ := grown_holds.1 c ⟨n, b, trivial, hc⟩ P hP
  have x : Tidied (grow c).2 := (tidied b).next b.sound (.old .grow) trivial hc
  obtain ⟨rfl, ok⟩ := grow_some hP
  generalize (grow c).2 = d at *
  have O := F.online run
  have s := sited_of F x.gives.1 (List.pairwise_map.1 (x.tests ok).1 :) fun k hk =>
    (x.tests ok).2 { k with rule := 0#u64 } (List.mem_map.2 ⟨k, hk, rfl⟩)
  have l (L) (hL : L ∈ d.plan.lines.val) : RowOf d.plan L ∨ LateRow d.plan L ∨ IsCopy d.plan L :=
    ((x.rows ok).1 L hL).2.resolve_left fun y => by simpa [y.1.2.1, y.1.2.2] using (O.lines L hL).1
  refine ⟨s, l, fun y => aligned_of F (x.slots ok) fun L hL => (l L hL).imp_right (.imp_right (y L hL)), fun y e w p => ⟨e ▸ s.wires.sublist ?_, e ▸ s.checks, e ▸ fun L hL k r => ?_, p⟩⟩
  · rw [List.filterMap_eq_flatMap_toList]
    exact List.Sublist.flatMap_right _ fun _ _ => List.sublist_append_left ..
  · have z {t} (ht : t ∈ d.plan.steps.val) (o : Build.Rowed t L) : k.val = 17 := by
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ht
      exact ((O.places q hq).2 k (Batch.Proof.step_eq hq ▸ o.1.symm.trans r)).2.1
    rcases l L hL with ⟨t, ht, o⟩ | ⟨t, ht, _, _, _, _, _, _, -, -, -, -, o, -⟩ | o
    exacts [z ht o.2.2.2.2, z ht o, w L hL o k r]

end Refine.SeedEngineFirm.Builder.Tidy
