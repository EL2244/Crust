import Refine.NunatakCores.Proof.Layout.Batch
/-! # The script returns, and its plan has Lays -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Batch.Build (calls_holds closes_holds)
variable {p : Profile} {o : items.Order} {terms : seed_engine.keys.Terms} {preparers : U32}

theorem accepts_valid (h : Accepts p terms preparers o) : Valid terms := by
  obtain ⟨hp, ⟨a, b, c⟩, -⟩ := h
  have := hp.holders; have := hp.slots; have := hp.f_le
  unfold Valid; rw [a, b, c]; omega
theorem accepts_one (h : Accepts p terms preparers o) : terms.slots.val = 1 ∨ decide (p.slots.val = 1) = false := by
  rw [h.2.1.2.2]; by_cases c : p.slots.val = 1 <;> simp [c]
theorem accepts_roles (h : Accepts p terms preparers o) :
    IsRoles p ⟨o.signers, preparers, vec ((order o.signers.val preparers.val).map word)⟩ := by
  have lt : ∀ j ∈ order o.signers.val preparers.val, j < 32 := fun j hj =>
    (List.mem_append.1 hj).elim (fun h => listed_small (List.mem_of_mem_filter h)) listed_small
  have len : (order o.signers.val preparers.val).length ≤ 64 := by
    have a : ∀ U, (listed U).length ≤ 32 := fun U => (List.length_filter_le ..).trans (by simp)
    have := List.length_filter_le (!o.signers.val.testBit ·) (listed preparers.val)
    have := a preparers.val; have := a o.signers.val
    simp only [order, List.length_append]; omega
  refine ⟨h.2.2.2.1, ?_⟩
  show nats (Batch.Build.vec _).val = _
  rw [vec_val (by simp; omega), nats, List.map_map]
  exact (List.map_congr_left fun j hj => word_val ((lt j hj).trans (by norm_num))).trans (List.map_id _)

theorem program_ok (W : Words64) (ho : attempts o ≤ 64) (h : Accepts p terms preparers o) : program p terms preparers o ⦃ r => match r with
    | .Ok x => x.2.terms = terms ∧ Lays p o preparers x.1 x.2 ∧ RunOk x.2 ∧ FlowOk x.2 ∧ (if p.sealed then Batch.GuardedFields x.2 else Batch.OnFields x.2) ∧
        Batch.guards x.2 = (if p.sealed then o.signers.val else 0) ∧ ∀ k : seed_engine.keys.Keys, p.sealed = k.«seal».isSome → Batch.GuardedAs x.2 k
    | .Err e => e = .Order ⦄ := by
  have hr := accepts_roles h
  unfold program
  refine spec_bind (spec_of_eq (Q := fun x => x = _) ((calls_holds W).1 _ _ (accepts_valid h)) rfl) ?_
  rintro _ rfl
  rw [begun_runs, bind_tc_ok]
  refine spec_bind (batch_ok W (c := ⟨_, preparers⟩) h ho hr rfl ⟨⟨⟨1, le_rfl, begun_built (accepts_valid h) (accepts_one h)⟩,
    by simp [begun, Batch.Build.new]⟩, by simp [latest, begun, Batch.Build.new]⟩) ?_
  rintro ⟨L, c⟩ ⟨e, ⟨_, ⟨n, -, b⟩, tidy⟩, live, a, last, l⟩
  obtain ⟨f1, f2⟩ := closes_holds W _ n b
  refine spec_bind (spec_of_eq (Q := fun x => x = _) f1 rfl) ?_
  rintro _ rfl
  cases hP : Batch.Build.finish c.program with
  | none => exact .ret rfl
  | some P =>
    obtain ⟨r1, r2, -, k, -⟩ := f2 P hP
    have l' := (grows_of_keeps k).laid l
    have t : P.terms = terms := k.fixed.1.trans e.1.fixed.1
    have q := k.fixed.2.1.trans e.1.fixed.2
    have hT := h.1.T_le
    have s1 : sumsAt P L = _ := l'.difference.1.2.2.2.2.2
    have s2 : tagsAt P L = last := by
      have := (l'.tags.2 0 (by have := l'.tags.1; omega)).2.1.2.2.2.2.2
      rwa [tagsAt, getElem!_pos _ _ (by have := l'.tags.1; omega)]
    refine .ret ⟨t, ⟨⟨t ▸ h, ho, by rw [q]; rfl, by rw [q]; rfl⟩, by rw [l'.roles]; exact ⟨hr, rfl, rfl⟩, l'.from, ?_, ?_, l'.voids, ?_, ⟨?_, ?_⟩, ?_, fun x hx w hw => ?_, fun w hw => ?_⟩, r1, r2,
      begun_fields W b hP (fun y hy => (tidy y hy).2 trivial) e.2.1.2 fun z => by
        have := h.2.2.2.1.1; simp [z, members, T] at this,
      begun_kept e.2.1.2 k r1.plain⟩
    · rw [knownAt, s1, s2, l'.rounds, l'.roles]; exact l'.slots
    · rw [l'.rounds]; exact l'.difference
    · rw [s2, l'.roles]; exact l'.tags
    · intro x hx w hw
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨lo, up⟩ := l.slots.2 s hs
      simp only [List.mem_append, List.mem_flatMap, Option.mem_toList] at hw
      rw [k.fixed.2.2]
      rcases hw with hw | ⟨z, hz | hz, hw⟩
      exacts [(up.w.2 w hw).1.1.1, ((lo.nonces.2 z hz).kept.2 w hw).1.1, ((lo.blocks.2 z hz).kept.2 w hw).1.1]
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
      rw [k.fixed.2.2]
      exact ⟨(l.tags.2 v hv).1.2.2.1, (l.tags.2 v hv).2.2.2.1⟩
    · rw [knownAt, s1, s2, l'.rounds]; exact l'.early
    · exact Lives.stands (live x hx w hw) k r2
    · rw [k.fixed.2.2] at hw
      obtain ⟨-, u1, -, u2, -, u3, -⟩ := (grows_of_keeps k).node w hw
      have m : node c.program.plan w ∈ c.program.plan.nodes.val := by simp [node, hw]
      rw [u1, u2, u3]
      exact ⟨(tidy _ m).1.1.1, (tidy _ m).1.1.2, (e.2.2 _ m).resolve_right (by simp [begun, Batch.Build.new]), fun a ha => ((tidy _ m).1.2 a ha).stands k r2⟩

end Refine.NunatakCores.Proof
