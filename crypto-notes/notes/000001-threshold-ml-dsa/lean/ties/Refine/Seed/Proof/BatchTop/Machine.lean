import Refine.Seed.Proof.BatchTop.Machine.Code

/-! # BatchTop: CodeIsMachine -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Aeneas Aeneas.Std varve Classical Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop

namespace Machine
variable {st : setup.Setup} {G : Given st} (ok : Ok G) {z : CDraws G}

/-- A call that is no round of an open j leaves j's member and carry in the code. -/
theorem step_code (W : World G) (c : CCall G) (j : F)
    (h : (∀ b, c ≠ .round j b) ∨ Closed (keysOf G z.2.1) j W.ghost.σ) :
    (step z W c).code j = W.code j ∧ (step z W c).carry j = W.carry j := by
  unfold step
  dsimp only
  split
  · rename_i l b
    by_cases e : j = l
    · subst e
      rw [if_pos (h.resolve_left fun a => a b rfl)]
      exact ⟨rfl, rfl⟩
    · split
      · exact ⟨Function.update_of_ne e .., Function.update_of_ne e ..⟩
      · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

include ok
theorem world_tail {c cs} : ((worldOf z cs).ghost.met → (worldOf z (c :: cs)).ghost.met) ∧
    ((worldOf z cs).ghost.forged → (worldOf z (c :: cs)).ghost.forged) := by
  rw [ghost_eq ok, ghost_eq ok]
  exact ⟨met_later (List.suffix_cons ..), forged_later (List.suffix_cons ..)⟩
theorem world_round {cs j b} (h1 : ¬ (worldOf z (.round j b :: cs)).ghost.met)
    (h2 : ¬ (worldOf z (.round j b :: cs)).ghost.forged) (live : ¬ Closed (keysOf G z.2.1) j (worldOf z cs).ghost.σ)
    (k : Keeps z (worldOf z cs) j) :
    (run j z (worldOf z cs) b).map (·.1) = mReply z (worldOf z cs).ghost (.round j b) ∧
      Keeps z (worldOf z (.round j b :: cs)) j := by
  rw [ghost_eq ok] at h1 h2
  have e := ghost_eq ok z cs
  have live' : ¬ Closed (keysOf G z.2.1) j (gOn z cs).σ := e ▸ live
  obtain ⟨n1, n2⟩ := clean_round (g := gOn z cs) (cert := fun _ _ => True) h1 h2 live'
  have g := good_after ok cs (mt (met_later (List.suffix_cons ..)) h1) (mt (forged_later (List.suffix_cons ..)) h2) j
  have u := unexposed live'
  change Good _ _ _ _ ((gOn z cs).σ.mem j) ((gOn z cs).trail j) at g
  change j ∉ (gOn z cs).σ.exposed at u
  rw [← e] at n1 n2 g u
  have f : (setting z (worldOf z cs) j b).Fine :=
    ⟨ok, g, Log.Proof.nats_lt _, ⟨b, rfl⟩, live, k.1.start_batch, k.1.left, k.1.keys⟩
  exact code_round f (Setting.calm_of f n1 u n2) k

theorem keeps (cs) (h1 : ¬ (worldOf z cs).ghost.met) (h2 : ¬ (worldOf z cs).ghost.forged) (j : F) :
    Keeps z (worldOf z cs) j := by
  induction cs with
  | nil => exact ⟨carried_start ok _ j, fun _ => rfl, nofun⟩
  | cons c cs ih =>
    have e := ghost_eq ok z cs
    have e' := ghost_eq ok z (c :: cs)
    have k := ih (mt (world_tail ok).1 h1) (mt (world_tail ok).2 h2)
    by_cases a : (∀ b, c ≠ .round j b) ∨ Closed (keysOf G z.2.1) j (worldOf z cs).ghost.σ
    · obtain ⟨c1, c2⟩ := step_code (worldOf z cs) c j a
      have m : (gOn z (c :: cs)).σ.mem j = (gOn z cs).σ.mem j ∧ (gOn z (c :: cs)).trail j = (gOn z cs).trail j := by
        by_cases r : ∀ b, c ≠ .round j b
        · exact moved_other (g := gOn z cs) r
        · obtain ⟨b, rfl⟩ : ∃ b, c = .round j b := by simpa using r
          have cl : Closed (keysOf G z.2.1) j (gOn z cs).σ := e ▸ a.resolve_left r
          have : gOn z (.round j b :: cs) = gOn z cs := by
            rw [gOn, gAfter_cons, mNext]
            simp only [moved, outcome, if_pos cl]
          rw [this]; exact ⟨rfl, rfl⟩
      unfold Keeps at k ⊢
      rw [e', m.1, m.2, ← e]
      exact (show (worldOf z (c :: cs)).code j = _ from c1) ▸ (show (worldOf z (c :: cs)).carry j = _ from c2) ▸ k
    · rw [not_or] at a
      obtain ⟨b, rfl⟩ : ∃ b, c = .round j b := by simpa using a.1
      exact (world_round ok h1 h2 a.2 k).2
end Machine

open Machine in
theorem code_is_machine : CodeIsMachine := by
  intro st G ok z cs
  refine ⟨fun c h1 h2 => ?_, fun h1 h2 j _ => ?_, certified_eq ok z⟩
  · cases c <;> first | rfl | skip
    rename_i j b
    rw [machine_eq]
    unfold BatchTop.reply
    dsimp only
    split
    · rename_i cl
      simp only [mReply, answer, outcome, if_pos cl]
    · exact (world_round ok h1 h2 ‹_› (keeps ok cs (mt (world_tail ok).1 h1) (mt (world_tail ok).2 h2) j)).1
  · obtain ⟨k, k1, k2⟩ := keeps ok cs h1 h2 j
    have e := ghost_eq ok z cs
    have g : Good _ _ _ _ ((gOn z cs).σ.mem j) ((gOn z cs).trail j) :=
      good_after ok cs (fun a => h1 (e.symm ▸ (a : (gOn z cs).met))) (fun a => h2 (e.symm ▸ (a : (gOn z cs).forged))) j
    rw [← e] at g
    dsimp only
    rw [down_known]
    refine ⟨fun r hr => (k2 r hr).2, fun a => ⟨?_, k.fits⟩⟩
    have b1 := k.start_batch
    have b2 : (start st ((worldOf z cs).carry j)).out = _ := k.left
    generalize (worldOf z cs).carry j = c at b1 b2
    rw [show start st c = { batch := (start st c).batch, out := (start st c).out } from rfl, b1, b2, (g.fresh (k1 a)).1]
    rfl

end Refine.Seed.BatchTop.Proof
