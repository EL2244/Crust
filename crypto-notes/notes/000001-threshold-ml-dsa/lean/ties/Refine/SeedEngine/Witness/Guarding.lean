import Refine.SeedEngine.Main
import Refine.SeedEngine.Witness.Guards
/-! # Plans with guards, and keys of a sealed run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Guarding.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Refine.SeedEngine.Batch.Witness
open seed_engine.program hiding Ring Unit

open Build Build.Wide Build.Wide.Guards in
/-- finish gives a plan with guards that lies on fields without them. -/
theorem built_fields : ∃ c n, Build.Built c n ∧ ∃ P ∈ finish c, GuardedFields P := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 Guards.passes
  refine ⟨d5, _, Guards.built, P, hP, ((Guarding.built _ _ Guards.built P hP).1 ?_).2 ?_⟩
  · simp (disch := first | decide | norm_num) [d5, Guards.under, made, m4, m3, Guards.m2, Guards.m1, mine, vec_val, wireOf, PlainRing]
  · obtain ⟨-, -, -, keeps, -⟩ := finish_ok Guards.built hP
    simpa [d5, Guards.under] using congrArg Option.isSome keeps.seals

def leanIf (lean : Bool) : Plan := { spread with seals := some ⟨spread.parties.preparers, lean, us [], false⟩ }
/-- A lean plan keeps the rules of a batch and the rule on guards, and the word lean alone takes the seal off one of its places. -/
theorem lean_met : ∃ P S, P.seals = some S ∧ S.lean ∧ RunOk P ∧ FlowOk P ∧ Rule P ∧
    ∃ p < P.steps.val.length, ¬ Sealed P p ∧ Sealed { P with seals := some { S with lean := false } } p := by
  refine ⟨leanIf true, _, rfl, rfl, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rintro _ ⟨⟩
    decide +kernel
  obtain ⟨p, hp, a, b⟩ : ∃ p < spread.steps.val.length, (step spread p).packed.isSome ∧ (step spread p).round.val ≠ 1 := by decide +kernel
  have r : spread.run = false := by decide +kernel
  refine ⟨p, hp, ?_, _, rfl, .inr ?_⟩
  · rintro ⟨_, ⟨⟩, c | c⟩
    · revert c; simp [us, v, nats]
    · refine c (.inr ?_)
      show if spread.run then _ else true = true ∧ (step spread p).packed.isSome ∨ _
      rw [if_neg (by simp [r])]
      exact .inl ⟨rfl, a⟩
  · show ¬ ((_ ∧ (step spread p).packed = none ∧ _) ∨ if spread.run then _ else false = true ∧ _ ∨ (step spread p).round.val = 1)
    rw [if_neg (by simp [r])]
    rintro (⟨-, c, -⟩ | ⟨c, -⟩ | c)
    · simp [c] at a
    · simp at c
    · exact b c

def lone : Plan := { adder with seals := some ⟨s 4, false, us [0], false⟩ }
/-- The rules that parties need admit a plan that breaks the rule on guards. Its one guard seals place 0 on no tag. -/
theorem lone_guard : ∃ P, RunOk P ∧ FlowOk P ∧ GuardedFields P ∧ ¬ Rule P ∧ Sealed P 0 ∧ Sends (step P 0) 2 ∧
    ∀ (k : keys.Keys) r g, k.me.val = 2 → tagsIn k r g (guards P) = [] := by
  refine ⟨lone, by decide +kernel, by decide +kernel, ⟨fields_met adder (by simp [plans]), by decide +kernel⟩, fun h => ?_,
    ⟨_, rfl, .inl (by decide +kernel)⟩, by unfold Sends; decide +kernel, fun k r g e => ?_⟩
  · exact absurd (h _ rfl).1 (by decide +kernel)
  · have : besides (guards lone) 2 = [] := by decide +kernel
    rw [tagsIn, e, this]; rfl

/-- On all valid terms a new process loads the form of sealed keys whose origin is a run, and the loaded keys draw a salt. -/
theorem run_keys (W : Words64) (t) (V : Valid t) (build kid share fresh) : ∃ k p b k' p', Seal.Sealed k ∧ k.origin = .Run ∧ k.terms = t ∧
    sealed.Process.new build = .ok p ∧ keys.Keys.encode k = .ok b ∧ sealed.load b.val.deref p = .ok (.Ok k', p') ∧
    ∃ x k'', name.Salt.sealed k' kid share fresh = .ok (.Ok x, k'') := by
  obtain ⟨k0, l, p, k1, p1, b1, F, e1, e2, ep, ea, -⟩ := sealedKeysMet.1 W t V 0 (by have := V.2.1; omega) build kid share fresh
  obtain ⟨p', ep', L⟩ := spec_imp_exists (sealedKeys.2.1 build)
  obtain rfl : p = p' := by simpa [ep] using ep'
  obtain ⟨⟨r, q⟩, er, A⟩ := spec_imp_exists (sealedKeys.2.2.2.1 W p _ L k0 l (.inl ((SeedEngine.Proof.kinds_holds k0).2 F)))
  obtain ⟨rfl, rfl⟩ : r = .Ok k1 ∧ q = p1 := by simpa [ea, eq_comm] using er
  split at A
  · exact absurd A.1 (by simp)
  obtain ⟨s, -, -, S, -⟩ := A
  let k : keys.Keys := { k0 with «seal» := some s, origin := .Run, salt := .repeat 64#usize 0#u8 }
  have G := S.1.fit
  have SK : Seal.Sealed k :=
    ⟨⟨⟨G.valid, G.me, G.pairs, G.own, G.sets, G.seeds, G.crews, G.covers, G.tag, by simp [NameFits, bytes, k]; rfl, rfl⟩, S.1.marks⟩, rfl⟩
  obtain ⟨b, eb, hb⟩ := spec_imp_exists ((sealedKeys.1 W).1 k SK.1).1
  have can : ∃ x, Seal.Sealed x ∧ Seal.form x = bytes b.val.deref.val := ⟨k, SK, by rw [← hb]; simp [alloc.vec.Vec.deref]⟩
  obtain ⟨⟨r, u⟩, e, H⟩ := spec_imp_exists (sealedKeys.2.2.1 W p _ L b.val.deref)
  obtain ⟨x, -, S', P', M', -⟩ := (if_pos can).mp H
  have tk : (Seal.Process.takes ⟨bytes build.val, 0, []⟩ x).1 = .ok x := by simp [Seal.Process.takes, Seal.Process.Spent]
  rw [tk] at M'
  rcases r with y | _
  swap
  · exact M'.elim
  obtain rfl : y = x := M'
  obtain ⟨s', es⟩ := Option.isSome_iff_exists.1 S'.2
  obtain ⟨⟨r, w⟩, e2', H2⟩ := spec_imp_exists (sealedKeys.2.2.2.2.2 y kid share fresh)
  rw [es, Option.filter_some_pos (by simp [(P' s' es).2])] at H2
  obtain ⟨z, -, rfl, -⟩ := H2
  exact ⟨k, p, b, y, u, SK, rfl, e1, ep, eb, e, z, w, e2'⟩

end Refine.SeedEngine.Batch.Guarding.Witness
