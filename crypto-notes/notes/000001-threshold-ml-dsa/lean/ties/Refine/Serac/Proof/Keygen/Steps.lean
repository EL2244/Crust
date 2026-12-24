import Refine.Serac.Proof.Keygen.Work
/-! # The steps of a holder -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
variable {r r' : run.Run} {g : keygen.Keygen} {y : State}

/-- The code answers as work does. -/
def Went (g : keygen.Keygen) (z : Except Abort State × run.Run) (a : core.result.Result Unit Abort) (g' : keygen.Keygen) (r' : run.Run) : Prop :=
  match z.1 with
  | .ok v => a = .Ok () ∧ r' = z.2 ∧ Now g g' v
  | .error e => a = .Err e
theorem Now.refl (H : Holds g y) : Now g g y := ⟨H, _, _, _, _, rfl⟩
theorem tail_spec {g1 y1 r1 d z} (n : Now g g1 y1) (hd : r1.done.val = d) (e : climbing g.layout d y1 r1 = some z) : (do
    let (g2, r2) ← keygen.Keygen.climb g1 r1
    ok (core.result.Result.Ok (), g2, r2) : Result (core.result.Result Unit Abort × _ × _)) ⦃ a g' r' => Went g z a g' r' ⦄ := by
  obtain ⟨H, _, _, _, _, rfl⟩ := n
  subst hd
  refine spec_bind (climb_spec H e) fun ⟨g2, r2⟩ ⟨y', h, H', _, _, _, _, e'⟩ => (spec_ok _).2 ?_
  subst h
  exact ⟨rfl, rfl, H', _, _, _, _, e'⟩
/-- A turn that may refuse, and then the tree. -/
theorem then_spec {x : Turn State} {d z} (hd : r.done.val = d) (e : (x >>= climbing g.layout d) r = some z)
    {call : Result (core.result.Result Unit Abort × keygen.Keygen × run.Run)} (h : ∀ w, x r = some w → call ⦃ a g' r' => Gave r w a r' (Now g g') ⦄) : (do
    let (a, g1, r1) ← call
    let cf ← core.result.Result.Insts.CoreOpsTry.branch a
    match cf with
    | .Continue _ =>
      let (g2, r2) ← keygen.Keygen.climb g1 r1
      ok (core.result.Result.Ok (), g2, r2)
    | .Break residual =>
      let b ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit (core.convert.FromSame Abort) residual
      ok (b, g1, r1) : Result (core.result.Result Unit Abort × _ × _)) ⦃ a g' r' => Went g z a g' r' ⦄ := by
  rcases bind_some e with ⟨_, _, e1, rfl⟩ | ⟨_, _, e1, e⟩ <;> refine spec_bind (h _ e1) fun ⟨a, g1, r1⟩ k => ?_
  · obtain rfl : a = _ := k
    simp only [Std.uncurry, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
  · obtain ⟨rfl, rfl, m, n⟩ := k
    simp only [Std.uncurry, Roots.branch_ok, bind_tc_ok]
    exact tail_spec n (m.done ▸ hd) e

theorem work_spec {z} (H : Holds g y) (e : work g.layout y r = some z) : keygen.Keygen.work g r ⦃ a g' r' => Went g z a g' r' ⦄ := by
  unfold work at e
  replace e := done_bind e
  change (_ >>= climbing g.layout r.done.val) r = _ at e
  unfold keygen.Keygen.work
  simp only [run.Run.impl.done, bind_tc_ok]
  generalize hd : r.done.val = d at e
  split
  · have := Keys.gamma_val
    simp only [bind_assoc, pure_bind] at e
    obtain ⟨r1, -, m1, g1, e⟩ := primes_bind e
    obtain ⟨r2, -, m2, g2, e⟩ := primes_bind e
    simp only [arr_at (n := 2#usize) _ 0#usize 0 rfl (by decide), arr_at (n := 2#usize) _ 1#usize 1 rfl (by decide), bind_tc_ok]
    refine spec_bind (zeros_spec _) fun v hv => ?_
    rw [g1 v (by rw [hv, this]; exact holdsP_zeros 128), bind_tc_ok]
    refine spec_bind (zeros_spec _) fun v hv => ?_
    rw [g2 v (by rw [hv]; exact holdsP_zeros 1), bind_tc_ok]
    exact tail_spec (.refl H) ((m1.trans m2).done ▸ hd) e
  · have := then_spec hd e (call := do let (a, g1) ← keygen.Keygen.candidates g r; ok (a, g1, r)) fun w h =>
      spec_bind (candidates_spec H h) fun ⟨_, _⟩ k => (spec_ok _).2 k
    simp only [bind_assoc_eq, Std.uncurry, bind_tc_ok] at this
    exact this
  · rcases bind_some e with ⟨_, _, e1, rfl⟩ | ⟨_, _, e1, e2⟩ <;> refine spec_bind (first_spec e1) ?_ <;>
      rintro ⟨a, r1⟩ (⟨err, rfl, h⟩ | ⟨rfl, m, h⟩) <;> simp only [Std.uncurry, Roots.branch_err, Roots.branch_ok, Roots.residual, bind_tc_ok]
    · cases h; exact (spec_ok _).2 rfl
    · exact then_spec (x := secondPart g.layout y) (m.done ▸ hd) (by rw [turn_bind, h]; rfl) fun _ => second_spec H
    · cases h
    · exact then_spec (x := secondPart g.layout y) (m.done ▸ hd) (by rw [turn_bind, h]; exact e2) fun _ => second_spec H
  · have := then_spec hd e (call := do let (g1, r1) ← keygen.Keygen.other_forms g r; ok (.Ok (), g1, r1)) fun w h =>
      spec_bind (other_spec H h) fun ⟨_, _⟩ k => (spec_ok _).2 k
    simp only [bind_assoc_eq, Std.uncurry, bind_tc_ok, Roots.branch_ok] at this
    exact this
  · exact then_spec hd e fun _ => masks_spec H
  · have := then_spec hd e (call := do let g1 ← keygen.Keygen.compare_masks g r; ok (.Ok (), g1, r)) fun w h =>
      spec_bind (compare_spec H h) fun _ k => (spec_ok _).2 k
    simp only [bind_assoc_eq, Std.uncurry, bind_tc_ok, Roots.branch_ok] at this
    exact this
  · have := then_spec hd e (call := do let a ← keygen.Keygen.key_test g r; ok (a, g, r)) fun w h => by
      obtain ⟨s, x, e1, hx, lx, -, h⟩ := told_bind h
      have := hx.length
      have b := hx.at (i := 0) (by omega)
      unfold keygen.Keygen.key_test
      simp only [e1, bind_tc_ok, slice_at s 0#usize (by simp; omega)]
      split
      · rename_i c
        rw [if_pos (by rw [← b.2, ← isP_one.2]; exact congrArg resP c)] at h
        cases pure_some h
        rw [bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, .refl _, .refl H⟩
      · rename_i c
        rw [if_neg fun d => c (UScalar.eq_of_val_eq (by erw [b.val, isP_one.val, d]))] at h
        cases h
        rw [bind_tc_ok]
        exact (spec_ok _).2 rfl
    simp only [bind_assoc_eq, Std.uncurry, bind_tc_ok] at this
    exact this
  · have := then_spec hd e (call := do let (a, r1) ← keygen.Keygen.public_key g r; ok (a, g, r1)) fun w h => by
      rcases bind_some h with ⟨_, _, e1, rfl⟩ | ⟨_, _, e1, h⟩ <;> refine spec_bind (public_spec H e1) fun ⟨a, r1⟩ k => (spec_ok _).2 ?_
      · exact k
      · cases pure_some h; exact ⟨k.1, k.2.1, k.2.2.1, .refl H⟩
    simp only [bind_assoc_eq, Std.uncurry, bind_tc_ok] at this
    exact this
  · split at e <;> try contradiction
    exact tail_spec (.refl H) hd e

variable [X : serac.Ext]
theorem round_spec (k : keys.Keys) (b : Slice U8) {x a} (H : Holds g y) (hx : g.run = some x) (e : Keygen.round g.layout y x k b = ok (some a)) :
    keygen.Keygen.round g k b ⦃ o g' => Matches (fun u v => u = v.1 ∧ g'.run = some v.2.1 ∧ g'.waiting = g.waiting ∧ Same g g' ∧ Holds g' v.2.2) o a ⦄ := by
  obtain ⟨⟨o, r1⟩, e1, e⟩ := NunatakCores.Proof.bind_ok e
  unfold keygen.Keygen.round
  simp only [hx, core.option.Option.take, core.option.Option.ok_or, Roots.branch_ok, bind_tc_ok, Std.uncurry, e1]
  cases o with
  | Err err =>
    cases Result.ok_injective e
    simp only [Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
  | Ok u =>
    simp only [Roots.branch_ok, bind_tc_ok]
    dsimp only at e
    cases hw : work g.layout y r1 with
    | none => rw [hw] at e; cases Result.ok_injective e
    | some z =>
      rw [hw] at e
      refine spec_bind (work_spec (g := { g with run := none }) ⟨H.fixed, H.bits, H.nodes, H.s₁, H.s₂⟩ hw) fun ⟨a, g1, r2⟩ k => ?_
      obtain ⟨err | y', r3⟩ := z
      · obtain rfl : a = _ := k
        cases Result.ok_injective e
        simp only [Std.uncurry, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]; rfl
      obtain ⟨rfl, rfl, H', _, _, _, _, rfl⟩ := k
      obtain ⟨⟨o, r4⟩, e2, e⟩ := NunatakCores.Proof.bind_ok e
      simp only [Std.uncurry, Roots.branch_ok, bind_tc_ok, e2]
      cases o <;> cases Result.ok_injective e <;> simp only [Std.uncurry, Roots.branch_ok, Roots.branch_err, Roots.residual, bind_tc_ok, spec_ok]
      · exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨H'.fixed, H'.bits, H'.nodes, H'.s₁, H'.s₂⟩⟩
      · rfl

/-- step after the test of the keys. -/
theorem step_keys (W : Words64) (k : keys.Keys) (hk : Either k) (b : Slice U8) {post : core.result.Result (keygen.Keygen × alloc.vec.Vec U8) Abort → Prop}
    (h1 : Seal.delta k ≠ bytes g.keys.val → post (.Err .Order))
    (h2 : Seal.delta k = bytes g.keys.val → (match g.waiting with
      | none => do
        let (r, g1) ← keygen.Keygen.round { g with waiting := none } k b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue v => ok (.Ok (g1, v))
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) residual
      | some p => do
        let (r, g1) ← keygen.Keygen.join { g with waiting := none } k p.1 p.2 b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue v => ok (.Ok (g1, v))
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual _ (core.convert.FromSame Abort) residual :
        Result (core.result.Result (keygen.Keygen × alloc.vec.Vec U8) Abort)) ⦃ post ⦄) : keygen.Keygen.step g k b ⦃ post ⦄ := by
  unfold keygen.Keygen.step
  refine spec_bind (digest_either W k hk) fun a ha => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, NunatakCores.Proof.Keys.full_slice]
  refine spec_bind (same_spec _ _) fun c hc => ?_
  have : c = true ↔ Seal.delta k = bytes g.keys.val := by rw [hc, ← ha, bytes_inj, to_slice_val, to_slice_val]
  split
  · have := h2 (this.1 ‹_›)
    simp only [core.option.Option.take, Std.uncurry]
    cases hw : g.waiting <;> rw [hw] at this <;> exact this
  · exact (spec_ok _).2 (h1 (mt this.2 ‹_›))

end Refine.Serac.Proof.Keygen
