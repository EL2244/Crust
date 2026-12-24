import Refine.SeedEngine.Proof.Setup.Start
import Refine.SeedEngine.Proof.Setup.Relay
import Refine.SeedEngine.Proof.Setup.Make
import Refine.SeedEngine.Proof.Setup.Echo
import Refine.SeedEngine.Proof.Setup.Honest
import Refine.SeedEngine.Proof.Setup.Met
/-! # The set-up -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)

/-- A step, and then the count of rounds. -/
theorem Setup.counted {x : Result (core.result.Result (alloc.vec.Vec U8) Abort × setup.Setup)} {y : Except Abort (Holder × Bytes)} {k : ℕ}
    (h1 : 1 ≤ k) (hk : k ≤ 3) (hy : ∀ z, y = .ok z → z.1.round = k) (hx : x ⦃ r s => Setup.Gave r s y ⦄) : (do
      let (r, s) ← x
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val =>
        let v := alloc.vec.Vec.deref val
        ct.open_slice core.marker.CopyU8 v
        let i ← s.round + 1#usize
        ok (core.result.Result.Ok ({ s with round := i }, val))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (setup.Setup × alloc.vec.Vec U8) (core.convert.FromSame Abort) residual)
      ⦃ r => Matches Sent r (y.map fun x : Holder × Bytes => ({ x.1 with round := x.1.round + 1 }, x.2)) ⦄ := by
  step with hx as ⟨r, s, G⟩
  rcases y with e | z
  · obtain rfl : r = .Err e := G
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Matches, Except.map]
  · obtain ⟨m, rfl, H, e⟩ := G
    have := H.round.trans (hy z rfl)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step
    step as ⟨i, hi⟩
    exact ⟨⟨H.keys, hi.trans (congrArg (· + 1) H.round), H.kems, fun c => by have := hy z rfl; dsimp only at c; omega,
      fun c => by have := hy z rfl; dsimp only at c; omega, H.own, H.fresh, H.salt, H.held, H.without, H.sealing⟩, e⟩

theorem makers_holds : Makers := Setup.makers_spec
theorem starts_holds : Starts := Setup.starts_holds
theorem startsBeside_holds : StartsBeside := Setup.startsBeside_holds
theorem steps_holds : Steps := by
  intro W X κ K s h H b
  have e := H.round
  unfold setup.Setup.step Holder.step
  split <;> rename_i c
  · rw [if_pos (e ▸ c), Holder.second]
    step with Setup.named_spec W H b as ⟨r, s1, G⟩
    generalize h.named (bytes b.val) = y at G
    rcases y with err | g
    · subst G
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        Matches, Except.map]
    obtain ⟨rfl, H1, -⟩ := G
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have H2 : Is { s1 with round := 2#usize } { g with round := 2 } :=
      ⟨H1.keys, rfl, H1.kems, by simp, by simp, H1.own, H1.fresh, H1.salt, H1.held, H1.without, H1.sealing⟩
    step with Setup.seeds_spec' W H2 as ⟨o, s2, H3, ho⟩
    have two : s2.round.val = 2 := H3.round
    step
    step as ⟨i, hi⟩
    exact ⟨⟨H3.keys, by rw [hi, two], H3.kems, by simp, by simp, H3.own, H3.fresh, H3.salt, H3.held, H3.without, H3.sealing⟩, ho⟩
  · rw [if_neg (by omega), if_pos (e ▸ c)]
    refine Setup.counted (k := h.round) (by omega) (by omega) (fun z hz => ?_) (Setup.encapsulate_spec K W H (e ▸ c) b)
    unfold Holder.encapsulate Holder.named at hz
    dsimp only at hz
    generalize (if h.sealing.isSome then sealedName else id) _ = sid at hz
    split_ifs at hz <;> simp only [Except.bind, reduceCtorEq] at hz
    split_ifs at hz
    cases hz; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_pos (e ▸ c)]
    refine Setup.counted (k := h.round) (by omega) (by omega) (fun z hz => ?_) (Setup.make_spec K W H b)
    unfold Holder.make at hz
    dsimp only at hz
    split_ifs at hz
    cases hz; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (e ▸ c)]
    refine Setup.counted (k := h.round) (by omega) (by omega) (fun z hz => ?_) (Setup.echo_spec W H b)
    unfold Holder.echo at hz
    dsimp only at hz
    split_ifs at hz
    cases hz; rfl
  · rename_i z a b
    rw [if_neg (e ▸ z), if_neg (e ▸ a), if_neg (e ▸ b), if_neg (e ▸ c)]
    simp [Matches, Except.map]
theorem finishes_holds : Finishes := Setup.finishes_holds
theorem relays_holds : Relays := Setup.relays_holds
theorem honest_holds : Honest := Setup.honest_holds
theorem honestBeside_holds : HonestBeside := Setup.honestBeside_holds
theorem met_holds : Met := Setup.met_holds

end Refine.SeedEngine.Proof
