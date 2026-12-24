import GyreHelped.Engine.Proof.Carry.ThetaJoin
import GyreHelped.Engine.Proof.Carry.Step.Local
/-! # Each part's link reads the draws only at its own places

The key generation's link (`KeyLinked`) reads the simulator's draws only at the key generation's places (its dealing, keys and
blinds, and the key's draws), and a signing batch's link (`SignLinked`) only at the batch's dealing and its hand-offs' draws
(`keyLinkedLocal`, `signLinkedLocal`), by the locality of the game's reads of the table (`Step.Local`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField}

/-- **The key generation's link is local.** -/
theorem keyLinkedLocal : KeyLinkedLocal := by
  intro p L sl H expandA gp n π r ω₁ x y hxy hK
  have hka : KeyAgree r x.1 y.1 :=
    ⟨fun k a b z => hxy (.slot (r, .inr (), k, a, b, z)) ⟨rfl, rfl⟩, fun i e => hxy (.key r i e) rfl,
      fun a e => hxy (.blind r a e) rfl⟩
  have hrho : x.2.1 = y.2.1 := hxy .rho trivial
  have hsec : x.2.2.1 = y.2.2.1 := hxy .sec trivial
  have hk0 : x.2.2.2.1 = y.2.2.2.1 := hxy .k0 trivial
  have hpk : x.pk expandA = y.pk expandA := by simp only [Draws.pk, hrho, hsec]
  have hnamed : ∀ s, namedK expandA sl x s r = namedK expandA sl y s r := fun s => by
    funext i; simp only [namedK, hka.heldKey_eq expandA sl, hk0]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK
  refine ⟨fun s mv n' hr hl hmv hrun => ?_, fun s j hr hl => ?_, fun s i hr hl => ?_, fun s i l hr hl hi hlv ht => ?_,
    fun l hl i => ?_, ?_⟩
  · have := h1 s mv n' hr hl hmv hrun
    obtain ⟨z, hz, hzr⟩ : ∃ z, s.keys[n']? = some z ∧ z.run = r := by
      simp only [State.procRun, Option.map_eq_some_iff] at hrun; exact hrun
    have e := hka.procStep_eq (Q := Empty) (R := fun _ => Unit) expandA sl (plant := planting gp (x.pk expandA) x.1)
      (plant' := planting gp (y.pk expandA) y.1) mv hz hzr fun s₀ => by rw [hpk, hka.planting_eq]
    cases mv <;> simp only [Move.proc, Option.some.injEq, reduceCtorEq] at hmv <;> subst hmv <;>
      (simp only [answerWith] at this e ⊢; rwa [← e])
  · rw [← hka.helperKey_eq expandA sl]; exact h2 s j hr hl
  · obtain ⟨e1, e2⟩ := h3 s i hr hl
    refine ⟨by rw [← hka.holderKey_eq expandA sl]; exact e1, fun ht k₁ k₂ pub₁ pub₂ hk₁ hk₂ => ?_⟩
    rw [← hka.holderKey_eq expandA sl] at hk₂
    obtain ⟨f1, f2⟩ := e2 ht k₁ k₂ pub₁ pub₂ hk₁ hk₂
    refine ⟨by rw [← hpk]; exact f1, ?_⟩
    rw [f2, hnamed, hka.ownSecret_eq expandA sl, hrho, hsec]
  · rw [h4 s i l hr hl hi hlv ht, hka.heldKey_eq expandA sl, hka.key_eq, hk0]
  · obtain ⟨P, hP1, hP2, hP3, hP4⟩ := h5 l hl i
    refine ⟨P, hP1, hP2, fun s' e => ?_, fun b hb o₁ o₂ ho₁ ho₂ => ?_⟩
    · rw [hP3 s' e, hnamed, hka.heldKey_eq expandA sl]
    · rw [← hka.helperKey_eq expandA sl] at ho₂
      exact hP4 b hb o₁ o₂ ho₁ ho₂
  · rw [h6, hpk]

/-- **A signing batch's link is local.** -/
theorem signLinkedLocal : SignLinkedLocal := by
  intro p L sl H expandA gp n π r rid ω₁ x y hxy hS
  have hba : BatchAgree rid x.1 y.1 := ⟨fun k a b z => hxy (.slot (rid.run, .inl (rid.task, rid.nonces), k, a, b, z)) ⟨rfl, rfl⟩⟩
  have hsign : ∀ (z : Proc p p.κ), z.run = rid.run → z.task = rid.task → z.nonces = some rid.nonces →
      z.signAt expandA x.1 = z.signAt expandA y.1 := fun z h1 h2 h3 => by
    obtain ⟨rr, tt, nn⟩ := rid
    simp only at h1 h2 h3
    subst h1 h2
    exact BatchAgree.signAt_eq hba expandA h3
  have hout : ∀ b g, outAt expandA x.1 π rid b g = outAt expandA y.1 π rid b g := fun b g => by
    unfold outAt
    refine Option.bind_congr fun z hz => ?_
    have := hz
    simp only [State.member, Option.mem_def, Option.filter_eq_some_iff, decide_eq_true_eq] at this
    obtain ⟨-, -, h2, h3, h4⟩ := this
    rw [hsign z h3 h4 h2]
  obtain ⟨h1, h2, h3⟩ := hS
  refine ⟨fun s mv n' z hr hl hmv hz hz1 hz2 hz3 => ?_, fun s z hr hl hmem hz1 hz2 hz3 => ?_, fun g => ?_⟩
  · have := h1 s mv n' z hr hl hmv hz hz1 hz2 hz3
    obtain ⟨rr, tt, nn⟩ := rid
    simp only at hz1 hz2 hz3
    subst hz1 hz2
    have e := BatchAgree.procStep_eq (Q := Empty) (R := fun _ => Unit) hba expandA hz3 sl (fun _ _ _ _ v => v)
      (fun _ _ _ _ v => v) mv hz
    cases mv <;> simp only [Move.proc, Option.some.injEq, reduceCtorEq] at hmv <;> subst hmv <;>
      (simp only [answerWith] at this e ⊢; rwa [← e])
  · rw [← hsign z hz1 hz2 hz3]; exact h2 s z hr hl hmem hz1 hz2 hz3
  · obtain ⟨P, d1, d2, d3, d4, d5, d6, d7⟩ := h3 g
    refine ⟨P, d1, d2, d3, d4, d5, fun b hb o₁ o₂ ho₁ ho₂ => d6 b hb o₁ o₂ ho₁ (by rw [hout]; exact ho₂), ?_⟩
    intro k a hk hka har hag b z hb hz
    have hd : x.2.2.2.2 ⟨k, hk⟩ = y.2.2.2.2 ⟨k, hk⟩ :=
      hxy (.draw ⟨k, hk⟩) (by simp only [Place.Touch, handedOf, mem_filter, mem_range]; exact ⟨hk, a, hka, har⟩)
    have e := d7 k a hk hka har hag b z hb hz
    simp only [simLane, hout] at e ⊢
    rw [← hd]
    exact e
end GyreHelped.Engine
