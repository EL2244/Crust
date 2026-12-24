import Refine.SeedEngine.Proof.Full.Rules.Built
/-! # What stands on the checks of a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Code
variable {c d : Program} {m n : ℕ} {P Q : Plan}

def Inside (k : runs.Checked) (w : ℕ) : Prop := k.wires.1.val ≤ w ∧ w < k.wires.2.val
/-- The rules on one check. -/
structure Done (P : Plan) (k : runs.Checked) : Prop where
  rings : k.folds.val ≠ [] ∧ (k.folds.val.map (·.ring)).Sublist [.K, .F, .P26]
  made : ∀ f ∈ k.folds.val, Made P k.verdict.val k.wires.1.val k.regions.1.val f
  inside : ∀ f ∈ k.folds.val, (∀ x ∈ f.last, x.1.val < k.wires.2.val) ∧ ∀ w ∈ f.blinds :: f.further.val, ∀ G x, (node P w.val).op = .Drawn G x →
    G.val < k.regions.2.val ∧ (region P G.val).«name».1 = k.«name»
  lives : ∀ s ∈ P.steps.val, ∀ a ∈ spent s, Inside k a.val → s.round.val < k.verdict.val
  bound : k.wires.2.val ≤ P.nodes.val.length
structure Dues (P : Plan) : Prop where
  done : ∀ k ∈ P.checks.val, P.run = true ∧ Done P k
  apart : ∀ k ∈ P.checks.val, ∀ j ∈ P.checks.val, ∀ w, Inside k w → Inside j w → k.verdict = j.verdict
  verdicts : (P.checks.val.map (·.verdict)).Nodup
theorem Done.mono {k} (W : Wider P Q) (hl : Lined P Q) (hr : P.run = true)
    (hs : ∀ s ∈ Q.steps.val, s ∈ P.steps.val ∨ ∀ x ∈ spent s, P.nodes.val.length ≤ x.val) (h : Done P k) : Done Q k := by
  refine ⟨h.rings, fun f hf => (h.made f hf).mono W hl hr hs, fun f hf => ⟨(h.inside f hf).1, fun w hw G x e => ?_⟩,
    fun s y a ha i => (hs s y).elim (fun o => h.lives s o a ha i) fun o => ?_, h.bound.trans W.nodes⟩
  · obtain ⟨y1, G', x', y2, -, y3, -⟩ := (h.made f hf).blinds w hw
    obtain ⟨rfl, rfl⟩ := Op.Drawn.inj (y2.symm.trans ((W.op y1).symm.trans e))
    rw [(W.parts y3).2.2.2.2.2.2.1]
    exact (h.inside f hf).2 w hw _ _ y2
  · have := o a ha; have := i.2; have := h.bound; omega
theorem Done.mark {k : runs.Checked} (h : Done P k) (r : U64) : Done P { k with rule := r } := { h with }
theorem of_bare (e : bareChecks Q = bareChecks P) {k} (hk : k ∈ Q.checks.val) : ∃ j ∈ P.checks.val, k = { j with rule := k.rule } := by
  have : ({ k with rule := 0#u64 } : runs.Checked) ∈ bareChecks P := e ▸ List.mem_map_of_mem hk
  obtain ⟨j, hj, y⟩ := List.mem_map.1 this
  refine ⟨j, hj, ?_⟩
  cases j; cases k; cases y; rfl
theorem Dues.mono (W : Wider P Q) (hl : Lined P Q) (hs : ∀ s ∈ Q.steps.val, s ∈ P.steps.val ∨ ∀ x ∈ spent s, P.nodes.val.length ≤ x.val)
    (e : bareChecks Q = bareChecks P) (h : Dues P) : Dues Q := by
  refine ⟨fun k hk => ?_, fun k hk j hj w => ?_, ?_⟩
  · obtain ⟨j, hj, y⟩ := of_bare e hk
    rw [y]
    exact ⟨W.run.trans (h.done j hj).1, ((h.done j hj).2.mono W hl (h.done j hj).1 hs).mark _⟩
  · obtain ⟨k', hk', y⟩ := of_bare e hk
    obtain ⟨j', hj', z⟩ := of_bare e hj
    rw [y, z]
    exact h.apart k' hk' j' hj' w
  · have := congrArg (List.map (·.verdict)) e
    simp only [bareChecks, List.map_map, Function.comp_def] at this
    exact this ▸ h.verdicts
theorem Dues.marks (h : Dues c.plan) (a : Marks c d m) : Dues d.plan := h.mono a.wider a.lines a.fresh a.fixed.2.2.1
theorem Dues.check (h : Firm c n) (r : Ruled c) (t : Turning c) (after : Usize) (hc : n + (after.val + 2 ^ 18) < 2 ^ 31)
    (u : c.refused = false → Dues c.plan) (ok : (runCheck after c).2.refused = false) : Dues (runCheck after c).2.plan := by
  obtain ⟨⟨m, s⟩, k0, e, ek, ⟨k1, k2⟩, ⟨k3, k4⟩, y⟩ := check_stage h r after hc rfl rfl rfl
  have mb := before_marks h after
  have rb := before_ruled h r after
  have e1 : (before c after).plan.nodes = c.plan.nodes := rfl
  have e2 : (before c after).plan.regions = c.plan.regions := rfl
  have e3 : (before c after).«name».1 = (newCheck c after).«name» := rfl
  rw [e] at ok ⊢
  generalize (allFolds (Full.settle c) after).2 = x at *
  generalize newCheck c after = k at *
  generalize before c after = b at *
  have ok' := s.marks.refused ok
  obtain ⟨run, y1, y2, y3⟩ := y ok
  have all := mb.trans s.marks
  have u := u (all.refused ok)
  have md := y3 (t.marks h mb ok').placed
  obtain ⟨N, U, T, a, a2, a3⟩ := s.app
  have g := (rb ok').1
  have new : Done x.plan k := by
    refine ⟨⟨y2, k0⟩, md, fun f hf => ⟨fun z hz => k2 ▸ ((md f hf).last z hz).1.1, fun w hw G i o => ?_⟩, fun s hs z hz i => ?_, k2.le⟩
    · obtain ⟨-, G', i', z1, z2, z3, -⟩ := (md f hf).blinds w hw
      obtain ⟨rfl, rfl⟩ := Op.Drawn.inj (z1.symm.trans o)
      have := s.marks.regions _ z3
      rw [if_neg (by rw [e2, ← k3]; omega)] at this
      exact ⟨k4 ▸ z3, by rw [this.2.2, e3]⟩
    · rcases List.mem_append.1 (a.steps ▸ hs) with q | q
      · have := (g.masks.2 s q z hz).1; have := i.1; rw [e1] at *; omega
      · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ y2
        have := (md f hf).weighed; have := (a3 s q).2; omega
  have W : Wider x.plan ({ x with slot := c.slot, plan.checks := Build.snoc c.plan.checks k } : Program).plan := { Wider.refl x.plan with }
  have xr := all.wider.run.trans run
  have far (j) (hj : j ∈ c.plan.checks.val) (w) (a : Inside j w) (b : Inside k w) : False := by
    have := (u.done j hj).2.bound; have := a.2; have := b.1; omega
  refine ⟨fun j hj => ⟨xr, Done.mono W ⟨le_rfl, fun _ _ => .refl _⟩ xr (fun _ => .inl) ?_⟩, fun i hi j hj w a b => ?_, ?_⟩
  · exact (List.mem_append.1 (ek ▸ hj)).elim (fun q => (u.done j q).2.mono all.wider all.lines run all.fresh) fun q => List.mem_singleton.1 q ▸ new
  · rcases List.mem_append.1 (ek ▸ hi) with p | p <;> rcases List.mem_append.1 (ek ▸ hj) with q | q
    · exact u.apart i p j q w a b
    · exact (far i p w a (List.mem_singleton.1 q ▸ b)).elim
    · exact (far j q w b (List.mem_singleton.1 p ▸ a)).elim
    · rw [List.mem_singleton.1 p, List.mem_singleton.1 q]
  · show (List.map _ (Build.snoc c.plan.checks k).val).Nodup
    rw [ek, List.map_append]
    refine List.nodup_append.2 ⟨u.verdicts, by simp, fun v hv w hw e => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
    exact y1 j hj (e.trans (by simpa using hw))
theorem Ripe.dues (x : Ripe c d) (h : Dues c.plan) : Dues d.plan :=
  h.mono x.settles.wider x.lined (fun _ y => .inl (x.settles.same.2.1 ▸ y)) (by unfold bareChecks; rw [x.same.2.1])
theorem Dues.call (b : Built c n) (x : Call) (hx : x.Ok c) (e : n + x.cost c < 2 ^ 31) (ih : c.refused = false → Dues c.plan)
    (ok : (x.next c).refused = false) : Dues (x.next c).plan := by
  have h := b.firm.1
  have s := h.small
  by_cases h1 : x = .grow
  · subst h1
    have y := ripe_of h b.both.2 b.ordered ok
    have a := (Marks.refl h.under).settle (by omega)
    exact y.dues ((ih (a.refused y.refused)).marks a)
  by_cases h2 : ∃ i π, x = .named i π
  · obtain ⟨i, π, rfl⟩ := h2
    have a := ((Marks.refl h.under).need (c.plan.run ∧ π.val < 2 ^ 16)).settle (by omega)
    have y := (ih (a.refused ok)).marks a
    exact y
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨a, rfl⟩ := h3; exact Dues.check h b.ruled b.both.2 a e ih ok
  have a := h.marks x (h.fine hx) (by omega) h1 (fun i π e => h2 ⟨i, π, e⟩) (not_exists.1 h3)
  exact (ih (a.refused ok)).marks a
theorem Built.dues (h : Built c n) : c.refused = false → Dues c.plan := by
  induction h with
  | new t p => exact fun _ => ⟨by simp [Build.new], by simp [Build.new], by simp [Build.new]⟩
  | run t U => exact fun _ => ⟨by simp [Full.run, Build.need, Build.new], by simp [Full.run, Build.need, Build.new],
      by simp [Full.run, Build.need, Build.new]⟩
  | call x b hx e f ih => exact Dues.call b x hx (lt_of_le_of_lt e f) ih
  | within x b hx e _ _ _ ih => exact Dues.call b x hx e ih

end Refine.SeedEngine.Batch.Full
