import Refine.Gyre.Proof.ShadowMove
import Refine.Gyre.Proof.Task
/-! # A round of products ends -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable [gyre.Ext] {O : Party.Oracles} {k : Core} {p : Node}

/-- The values that a node opens by sums. -/
def sumsOf : Plan Fq → ℕ | .sum v _ => v.length | _ => 0
theorem round_sums (d : Party.Lead) (P : Plan Fq) : (d.round P).sums = List.replicate (sumsOf P) 0 := by
  cases P <;> simp [Party.Lead.round, sumsOf, List.map_const']
theorem keep_d (ready : alloc.vec.Vec circuit.Ready) (v : alloc.vec.Vec Words) (hv : v.val = []) :
    coordinator.Coordinator.after_products_loop0 ⟨0#usize, ready.len⟩ v ready ⦃ r => r.val = ready.val.map (·.d) ⦄ := by
  unfold coordinator.Coordinator.after_products_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec Words) => r.val = (ready.val.take j).map (·.d)) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · intro j it it' r hj e h
    have hj : j.val < ready.val.length := by simpa using hj
    have := ready.property
    simp only [coordinator.Coordinator.after_products_loop0.body, e, bind_tc_ok, clone32]
    step as ⟨a, ha⟩
    have : r.val.length ≤ j.val := by rw [h]; simp
    step as ⟨r', hr⟩
    exact ⟨_, rfl, by rw [hr, h, take_succ_getElem _ hj, ha, List.map_append]; rfl⟩
  · intro it it' r e h
    simp only [coordinator.Coordinator.after_products_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
/-- After a round of products: another one, or the first challenge of the check. -/
theorem after_products_spec {c : coordinator.Coordinator} (h : (core c).Products p) {u} (hu : Holds c.sums.val u) (hl : u.length = p.sums)
    {v g} (e : p.plan = .sum v g) : coordinator.Coordinator.after_products c ⦃ r c' =>
      c' = { c with shadow := c'.shadow, live := c'.live, left := c'.left, d := c'.d } ∧ r.1.val ≤ 2 ^ 23 ∧ c'.d.val.length ≤ 64 ∧
      ((r.2 = .Products ∧ (∃ v' g', g u = .sum v' g') ∧ sumsOf (g u) = r.1.val ∧ (core c').Products { p with plan := g u, sums := r.1.val }) ∨
      (r.2 = .Folding ∧ ∃ f, g u = .coin f ∧ ∀ ρ, sumsOf (f ρ) = r.1.val ∧ f ρ ≠ .stop ∧
        (core c').Folding { p with plan := f ρ, sums := r.1.val })) ⦄ := by
  obtain ⟨h1, h2, h3, ⟨v', g', e', hv⟩, w, n, After, hw, hS, hA⟩ := h
  obtain ⟨rfl, rfl⟩ := Plan.sum.inj (e.symm.trans e')
  obtain _ | n := n
  · exact hS.elim
  obtain ⟨v', g', e', -, l1, -, l2, hS⟩ := hS
  obtain ⟨rfl, rfl⟩ := Plan.sum.inj (e.symm.trans e')
  have lu := hu.length
  have big := @usize_big
  have l2 : c.left.val + v.length ≤ 2 ^ 24 := l2
  have f480 : check.FOLD_VALUES.val = 480 := by unfold check.FOLD_VALUES; rfl
  unfold coordinator.Coordinator.after_products
  step as ⟨i1, hi1⟩
  have hi1 : i1.val = c.left.val + v.length := by rw [hi1]; simp; omega
  rw [show c.shadow = some w from hw]
  simp only [core.option.Option.take]
  refine spec_bind hS ?_
  rintro ⟨_, w1⟩ hS
  refine spec_bind (hS _ u (deref_val c.sums ▸ hu) (hl.trans hv.symm)) fun w2 hS => spec_bind (live_spec w2) fun i2 hi2 =>
    spec_bind (taken_spec w2) fun i3 hi3 => spec_bind (rounds_of _) fun i4 hi4 => ?_
  subst hi3
  have fin (c1 : ¬ (w2.taken.val < roundsOf c.task.kind ∧ 0 < liveOf w2)) : (do
      let ready ← work.Work.ready w2
      let v ← coordinator.Coordinator.after_products_loop0 ⟨0#usize, ready.len⟩ c.d ready
      ok ((check.FOLD_VALUES, coordinator.Stage.Folding), { c with shadow := none, live := i2, left := i1, d := v })) ⦃ r c' =>
      c' = { c with shadow := c'.shadow, live := c'.live, left := c'.left, d := c'.d } ∧ r.1.val ≤ 2 ^ 23 ∧ c'.d.val.length ≤ 64 ∧
      ((r.2 = .Products ∧ (∃ v' g', g u = .sum v' g') ∧ sumsOf (g u) = r.1.val ∧ (core c').Products { p with plan := g u, sums := r.1.val }) ∨
      (r.2 = .Folding ∧ ∃ f, g u = .coin f ∧ ∀ ρ, sumsOf (f ρ) = r.1.val ∧ f ρ ≠ .stop ∧
        (core c').Folding { p with plan := f ρ, sums := r.1.val })) ⦄ := by
    obtain ⟨cs, K, e1, e2, e3, e4, hK⟩ := (if_neg c1).mp hS
    have e2 : cs.length = c.left.val + v.length := e2
    have hK := hA _ _ hK
    obtain ⟨f, ef, hf⟩ := check_folds (by omega) e4 K
    have rd : work.Work.ready w2 ⦃ rs => ∀ v : alloc.vec.Vec Words, v.val = rs.val.map (·.d) → v.val.length ≤ 64 ∧
        Core.Next (core { c with shadow := none, live := i2, left := i1, d := v }) p K ⦄ := by
      have f0 : c.first.val = 0 := h1.2.2.2.2
      unfold Core.Ending at hK
      unfold Core.Next
      dsimp only [core] at hK ⊢
      split at hK
      · obtain ⟨s, hs, B, hB, hK, -⟩ := hK
        refine spec_mono hK fun rs ⟨ms, r1, r2, r3⟩ v hv => ⟨by rw [hv, List.length_map, r1.length_eq]; omega, ⟨by dsimp only; omega,
          by dsimp only; rw [hv, List.length_map, r1.length_eq]; omega⟩, s, hs, ms, _, ?_, by simp; omega, r3⟩
        rw [Core.rest]; dsimp only
        rw [f0, List.drop_zero, hv]
        exact List.forall₂_map_left_iff.2 (r1.imp fun _ _ h => h.pub)
      · exact spec_mono hK.1 fun rs e v hv => ⟨by simp [hv, e], by have := hK.2; simp only [hi2]; exact this⟩
      · exact hK.elim
    refine spec_bind rd fun rs hrs => spec_bind (keep_d rs c.d h2) fun v hv' => (spec_ok _).2 ⟨rfl, by dsimp only; omega, (hrs v hv').1, .inr ⟨rfl, f, e1.trans ef, fun ρ => ?_⟩⟩
    obtain ⟨v', f', e5, e6, -⟩ := (hf ρ).more e3
    refine ⟨by rw [e5]; exact e6.trans f480.symm, by rw [e5]; nofun, h1, by dsimp only [core]; omega, f480, K, (hrs v hv').2, ?_⟩
    dsimp only [core]
    rw [hi1, ← e2]
    exact hf ρ
  split
  · rename_i c1
    have c1 : w2.taken.val < roundsOf c.task.kind := by rw [← hi4]; exact c1
    split
    · rename_i c2
      have c2 : 0 < liveOf w2 := by rw [liveOf, ← hi2]; exact c2
      have hS := (if_pos ⟨c1, c2⟩).mp hS
      obtain _ | n := n
      · exact hS.elim
      obtain ⟨v', g', e1, e2, e3, -⟩ := id hS
      refine spec_bind (taken_spec w2) fun i5 hi5 => ?_
      subst hi5
      refine spec_bind (opens_size _ _ c1) fun i6 hi6 => ?_
      have e4 : i2.val * i6.val = v'.length := by rw [e2, hi2, hi6]; rfl
      refine spec_bind (Pₘ := fun i7 : Usize => i7.val = i2.val * i6.val) (by step*) fun i7 hi7 => (spec_ok _).2 ?_
      refine ⟨rfl, by dsimp only; omega, by rw [show c.d.val = [] from h2]; simp, .inl ⟨rfl, ⟨_, _, e1⟩, by rw [e1, hi7, e4]; rfl, h1, h2, h3, ⟨_, _, e1, by rw [← e4, ← hi7]⟩, w2, n + 1, After, rfl, ?_, hA⟩⟩
      dsimp only [core]
      rw [hi1]; exact hS
    · rename_i c2
      exact fin fun c => c2 (by have := c.2; rw [liveOf, ← hi2] at this; exact this)
  · rename_i c1
    exact fin fun c => c1 (by have := c.1; rw [← hi4] at this; exact this)
end Refine.Gyre
