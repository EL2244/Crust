import NistP.Small.Across.Sound
import NistP.Small.Served.A64Base
import NistP.Small.X86.Settled
/-! # From the checks of the runs: their results depend on the words of the call only -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym
variable {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p} {d : Done} {D : Dump}

theorem check_nIn {j : Job} {c f} (h : check p j = some (c, f)) : f.nIn = j.nArg := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, rfl⟩ := check_parts (check_small h).1; rfl

theorem check2_nIn {j : Job} {out ins n m c f} (h : check2 p j out ins n m = some (c, f)) : f.nIn = j.nArg := by
  simp only [check2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, ef, -, rfl⟩ := h
  unfold Job.finish at ef
  split at ef
  · cases ef
  dsimp only at ef
  split at ef <;> cases ef
  rfl

theorem cut_of {f : Fn} {F n} (e : f.nIn = n) (x) : f.eval F x = f.eval F (words x (List.range n)) := e ▸ Inv.eval_cut _ x

theorem digest_cells {D : Dump} {n mo} : ∀ k < memoryWords, k ∈ mo ++ (digestRun D n).keeps ∨ k ∈ (digestRun D n).memOut := fun k hk => by
  simp only [digestRun, number9, List.mem_append, List.mem_filter, List.mem_range, List.mem_range'_1, Bool.or_eq_true, decide_eq_true_eq]; omega

set_option maxRecDepth 8000
section
open Small.X86
variable {F : Field} {vs v i}

theorem secret_told (hl : Loaded env p) (P : Planned env p C R X F d) (h : caseOk p F X.le d D (vs, i)) (hv : v ∈ vs) (s : ((D.paced v).run i).secret) : Told env p sysV (call p F ((D.paced v).run i)) := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  obtain ⟨f, -, h⟩ := caseOk_elim h hv
  unfold runOk at h
  simp only [s, if_true] at h
  obtain ⟨n, h⟩ := foundOk_elim h
  simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨c, f⟩, w, rfl, y, -⟩ := h
  obtain ⟨v, o, r, -⟩ := Done.over_sound hl hp g w
  exact .of_tidy (.of_over v) o r (cut_of (check2_nIn (Option.filter_eq_some_iff.1 w).1)) (Bool.and_eq_true_iff.1 y).1 (.sysV (.of_over v) o r)

theorem call_cells {r : Run} (h : ∀ k < memoryWords, k ∈ [] ++ r.keeps ∨ k ∈ r.memOut) : ∀ k < memoryWords, k ∈ (call p F r).keeps ∨ k ∈ (call p F r).memOut :=
  fun k hk => (h k hk).imp_left (List.mem_append_right _)
theorem call_out {r : Run} (h : r.out = 0) : (call p F r).out = 0 := h

theorem whole_told {g n c f} (hl : Loaded env p) (P : Planned env p C R X F d) (w : d.whole p sysV g n = some (c, f)) (k : g.unwritten p.data.length c) (z : g.out = 0)
    (all : ∀ k < memoryWords, k ∈ g.keeps ∨ k ∈ g.memOut) : Told env p sysV g := by
  obtain ⟨⟨G, hp, y⟩, -⟩ := P
  obtain ⟨u, o, r, -⟩ := Done.whole_sound hl hp y w
  have e : f.nIn = g.nArg := by
    unfold Done.whole at w
    split at w <;> [skip; cases w]
    split at w <;> cases w
    exact check_nIn ‹_›
  exact .of_unwritten (.of_valid u o z) o r (cut_of e) k all (.sysV (.of_valid u o z) o r)

theorem digest_told (hl : Loaded env p) (P : Planned env p C R X F d) (h : digestOk p F X.le d D (vs, i)) (hv : v ∈ vs) : Told env p sysV (call p F (digestRun (D.paced v) i)) :=
  let ⟨_, _, _, w, _, _, k⟩ := digestOk_elim h hv
  whole_told hl P w k (call_out rfl) (call_cells digest_cells)
end

section
open Small.A64
variable {U : Setup}

theorem spares {dit c} (h : A64.keeps dit c) : Spares (aapcs dit) c := fun l hl v e => by
  simp only [A64.keeps, Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
  simp only [still, aapcs, List.map_cons, List.map_nil, Option.isSome_some, if_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · rcases h.2 with q | q <;> rw [q] at e <;> cases e
    exact ⟨_, rfl, .head _⟩
  · rw [h.1.1] at e; cases e
  · rw [h.1.2] at e; cases e

theorem mode_nIn {q k x g dit} (h : modeRuns q p d k x g dit) : x.fn.nIn = g.nArg := by
  unfold modeRuns at h
  obtain ⟨n, h⟩ := foundOk_elim h
  obtain ⟨⟨c, f⟩, w, h⟩ := Option.any_eq_true .. |>.1 h
  rw [← beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).2]
  split at w
  exacts [check2_nIn w, check_nIn w]

theorem run_cut {k run ms h pe ps p0 p8 p16} (e : runPasses p pe ps p0 p8 p16 U d k run D ms h) : ∀ m ∈ ms, h.nIn = (call p U.F (run (forMode D m.1))).nArg := fun m hm => by
  unfold runPasses at e
  obtain ⟨x, e⟩ := foundOk_elim e
  obtain ⟨r, -, t⟩ := Option.any_eq_true .. |>.1 e
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true (l := ms)] at t
  have := (Bool.and_eq_true_iff.1 (t.2 m hm)).1
  have q : x.fn.nIn = (call p U.F (run (forMode D m.1))).nArg := by split_ifs at this <;> exact mode_nIn this
  rw [← q]
  have nm {kb t d g k a h} (e : Word.normAt kb t d g k a = some h) : h.nIn = k := by
    unfold Word.normAt at e
    dsimp only at e
    split at e <;> [cases e; skip]
    revert e; cases (_ && _ : Bool) <;> intro e <;> cases e
    rfl
  obtain ⟨l, fl⟩ := foundOk_elim t.1.1.2
  replace fl := beq_iff_eq.1 fl
  unfold Word.flatten at fl
  split at fl <;> [cases fl; skip]
  exact (nm fl).trans (nm ‹_›)

theorem Runs.ends {k g m f} (h : Runs env p k g m f) (z : k.over = false → g.out = 0) : ∃ c, Halts env p c f ∧ g.opens (aapcs m.2) p.data.length c ∧ g.returns (aapcs m.2) p.data.length c ∧ Spares (aapcs m.2) c ∧
    (k.wipes → g.tidy (aapcs m.2) p.data.length c) ∧ (k.unwritten → confined p.data.length c k.also) := by
  obtain ⟨⟨c, v, o, r, kp, w, u, -⟩, -⟩ := h
  refine ⟨c, ?_, o, r, spares kp, fun a => (Bool.and_eq_true_iff.1 (w a).1).1, u⟩
  split at v <;> rename_i s
  exacts [.of_over v, .of_valid v o (z (by simpa using s))]
theorem Halts.lift {q c y} (h : Halts (onlyEnv q env) (A64.only q p) c y) : Halts env p c y := fun β x s u l l' a =>
  let ⟨n, s', e, r, b, z⟩ := h β x s u ⟨l.1, l.2, l.3, l.4⟩ ⟨l'.1, l'.2, l'.3, l'.4⟩ ⟨a.1, a.2, a.3⟩; ⟨n, s', e, (only_run r).1, ⟨b.1, b.2, b.3, b.4⟩, z⟩
theorem Kept.base {A F r} (h : Kept (onlyEnv A64.plain env) base A (call base F r)) : Kept env machine A (call machine F r) := by
  rw [base_call, ← base_eq] at h
  exact let ⟨c, y, v, k⟩ := h; ⟨c, y, v.lift, k⟩
theorem Told.base {A F r} (h : Told (onlyEnv A64.plain env) base A (call base F r)) : Told env machine A (call machine F r) := by
  refine ⟨?_, h.2.base⟩
  replace h := h.1
  rw [base_call, ← base_eq] at h
  exact let ⟨c, y, v, k⟩ := h; ⟨c, y, v.lift, k⟩

/-- What the checks give for the mode m: all of the runs on secrets, and of the others that x18, FPCR and DIT stay. -/
structure Tells (env : Env) (p : Program) (F : A64.Field) (E : Dump) (dit : W) : Prop where
  secret : ∀ i ∈ E.numbers, i < 100 → (E.run i).secret → Told env p (aapcs dit) (call p F (E.run i))
  open' : ∀ i ∈ E.numbers, i < 100 → (E.run i).out = 0 → Kept env p (aapcs dit) (call p F (E.run i))
  digest : ∀ n ≤ E.form.size, Told env p (aapcs dit) (call p F (digestRun E n))
  wipe : Kept env p (aapcs dit) (call p F (wipeRun E))
  piece : ∀ i < 4, ∀ x ∈ E.pieces i, Kept env p (aapcs dit) (call p F (writerRun E x.1))

theorem Tells.base {F E dit} (h : Tells (onlyEnv A64.plain env) base F E dit) : Tells env machine F E dit :=
  ⟨fun i a b c => (h.1 i a b c).base, fun i a b c => (h.2 i a b c).base, fun i a => (h.3 i a).base, h.4.base, fun i a x b => (h.5 i a x b).base⟩

theorem tells {R : ℕ} {X : Format C.p} (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (A64.only (offered 0) p) C R X d) {groups} (h : Checked p U d D groups) (le : U.le = X.le) (ok : D.Ok C R)
    {m} (hm : m ∈ groups.flatten) (cpu pace : ℕ) : Tells env p U.F (inMode D m.1 cpu pace) m.2 := by
  have prog (i) (hi : i ∈ D.numbers) (lt : i < 100) : ∃ f, Runs env p (kind D i) (call p U.F ((inMode D m.1 cpu pace).run i)) m f ∧ ∀ x, f x = f (words x (List.range (call p U.F ((inMode D m.1 cpu pace).run i)).nArg)) := by
    obtain ⟨ms, a, b⟩ := of_groups h.programs hm (i := i) (by simp only [Dump.numbers, List.mem_append, List.mem_range, List.mem_range'_1, List.mem_cons, List.not_mem_nil] at hi ⊢; omega)
    unfold programPasses at b
    obtain ⟨f, e⟩ := foundOk_elim b
    replace e := (Bool.and_eq_true_iff.1 e).1
    obtain ⟨F, -, r⟩ := runPasses_sound hl P e
    rw [call_run]
    exact ⟨_, r m a, cut_of (run_cut e m a)⟩
  refine ⟨fun i hi lt s => ?_, fun i hi lt z => ?_, fun n hn => ?_, ?_, fun i hi x hx => ?_⟩
  · obtain ⟨f, r, cut⟩ := prog i hi lt
    have s : (D.run i).secret := by simpa only [inMode, A64.run_with] using s
    rw [kind, if_pos s] at r
    obtain ⟨c, v, o, t, sp, w, -⟩ := Runs.ends r nofun
    exact .of_tidy v o t cut (w rfl) ⟨c, f, v, o, t, sp⟩
  · obtain ⟨f, r, -⟩ := prog i hi lt
    obtain ⟨c, v, o, t, sp, -⟩ := Runs.ends r fun _ => z
    exact ⟨c, f, v, o, t, sp⟩
  · obtain ⟨ms, a, b⟩ := of_groups h.digests hm (List.mem_range.2 (Nat.lt_succ_of_le hn))
    unfold digestPasses at b
    obtain ⟨f, e⟩ := foundOk_elim b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨short, e⟩, -⟩ := e
    obtain ⟨F, -, r⟩ := runPasses_sound hl P e
    have r : Runs env p digest (call p U.F (digestRun (inMode D m.1 cpu pace) n)) m (f.eval F) := by
      have := call_in (p := p) (F := U.F) (D := D) (m := m.1) (a := cpu) (b := pace) { digestRun D n with keeps := [] }
      refine Runs.keeping rfl (l := unasked (digestRun D n) ++ []) ?_
      simp only [digestRun] at this
      have r := r m a
      simp only [digestRun, ← this] at r
      exact r
    obtain ⟨c, v, o, t, sp, -, un⟩ := Runs.ends r fun _ => rfl
    exact .of_unwritten v o t (cut_of (run_cut e m a)) (unwritten_of (un rfl) (by simpa [inMode] using short)) (digest_cells (D := inMode D m.1 cpu pace) (n := n) (mo := unasked (digestRun (inMode D m.1 cpu pace) n))) ⟨c, _, v, o, t, sp⟩
  · obtain ⟨c, v, o, t, k, -⟩ := h.wipes hl P hm cpu pace
    exact ⟨c, _, .of_valid v o rfl, o, t, spares k⟩
  · obtain ⟨ms, a, b⟩ := List.mem_flatten.1 hm
    obtain ⟨steps, s, -⟩ := writtenPasses_steps hl P (List.all_eq_true.1 h.writers ms a) le ok hi m.1 cpu pace
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨-, f, r, -⟩ := List.forall₂_iff_get.1 s |>.2 j hj (s.length_eq ▸ hj)
    obtain ⟨c, v, o, t, sp, -⟩ := Runs.ends (r m b cpu pace) fun _ => rfl
    exact ⟨c, f, v, o, t, sp⟩
end

end NistP.Small.Across
