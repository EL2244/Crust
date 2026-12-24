import Refine.Serac.Proof.Honest.Lies
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Exact
import Fips204.Main
/-! # Layer keys, and the end of an attempt -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical

theorem agrees_holds : Agrees := fun k k' kid hk hk' et en ep em => by
  have a : k.me.val < k.terms.n.val := hk.fit.me
  have b : k'.me.val < k'.terms.n.val := hk'.fit.me
  rw [← et] at b
  simp only [layerKeys, ← et]
  rw [getElem!_pos _ _ (by simpa using b), getElem!_pos _ _ (by simpa using a), List.getElem_map, List.getElem_map, List.getElem_range,
    List.getElem_range]
  by_cases e : k'.me.val = k.me.val
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg (Ne.symm e), tape, tape, padTape, padTape, SeedEngine.pairTape, SeedEngine.pairTape, ep, en, em, min_comm, max_comm]

theorem finishes_holds : Finishes := fun c b x z M s top fit hM mu w1 ct ec sig hsig => by
  have lh : (Fips204.real.h (s.mu ++ Fips204.w1Encode Fips204.ml65 (afterTop c.group.profile s top).w1) 48).length = 48 := by
    simp [Fips204.Xof.h]
  have e48 : (afterTop c.group.profile s top).ct.take 48 =
      Fips204.real.h (s.mu ++ Fips204.w1Encode Fips204.ml65 (afterTop c.group.profile s top).w1) 48 := List.take_left' lh
  have good := Fips204.Main.assembleSound Fips204.ml65 (.inr (.inl rfl)) _ _ _ M.2 _ _ _ sig (by simp [fit.pk.1]; rfl) (mu ▸ e48) hsig
  have hA : Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (Fips204.pkDecode Fips204.ml65 (bytes c.group.pk.val)).1 =
      some (matrix c.group) := by rw [Fips204.pkDecode_form]; exact fit.matrix.1
  obtain ⟨ch, hc⟩ : ∃ ch, Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used ((afterTop c.group.profile s top).ct.take 48) = some ch := by
    by_contra no
    have hsig' := Option.mem_def.1 hsig
    rw [Fips204.assemble, hA, Option.eq_none_iff_forall_ne_some.2 fun a ha => no ⟨a, ha⟩] at hsig'
    split at hsig' <;> cases hsig'
  have on := Mldsa.assemble_on (NunatakCores.byPlace 5 (z[·]!)) (afterTop c.group.profile s top).w1 hA hc
  have ech : x.view.c = Fips204.toRq ch := by
    rw [Mldsa.sampleInBall_total, e48] at hc
    split at hc
    · rw [ec, ← Option.some.inj hc]; rfl
    · cases hc
  rw [Option.mem_def, on, ← Mldsa.assembleOn_centre1 _ ech, ← w1, ← ct] at hsig
  simp only [Board.finish, hM, Option.bind_some, hsig, Option.filter_some, good, decide_true, if_true]

end Refine.Serac.Proof.Honest
