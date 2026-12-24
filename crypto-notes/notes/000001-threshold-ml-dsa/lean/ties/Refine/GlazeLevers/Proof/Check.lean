import Refine.GlazeLevers.Proof.Check.Test
import Refine.GlazeLasting.Proof.Check.Meaning
import Refine.Glaze.Proof.Base
/-! # Check computes its text, spends its group and marks a prover that fails -/
namespace Refine.GlazeLevers.Check
open Classical
open GlazeLasting (need_then need_neg)
open GlazeLasting.Check (go_exc go_some marks_set)

theorem computes : Computes := fun w _ _ _ _ _ _ _ _ =>
  have big : 2 ^ 61 ≤ Aeneas.Std.Usize.max := by rw [w.max]; norm_num
  ⟨⟨bytes_size⟩, ⟨fun g x _ vw => run_spec big g x vw, read_spec, test_spec, accept_of, ended_of⟩⟩
theorem passed_ok {σ L t} (h : accept σ L t = .ok ()) : σ.admitted L = .ok () ∧ ¬ t.failed := by
  unfold accept Sess.passed at h
  split at h
  · cases h
  · next c =>
    cases e : σ.admitted L with
    | error _ => rw [e] at h; cases h
    | ok _ => exact ⟨rfl, fun f => c ⟨f, .inl e⟩⟩
theorem after_gate {α} {t : Except glaze_lasting.error.Abort Unit} {g : Unit → Except glaze_lasting.error.Abort α} {y} (h : t >>= g = .ok y) : t = .ok () ∧ g () = .ok y := by
  cases t with
  | error _ => cases h
  | ok _ => exact ⟨rfl, h⟩
theorem once : Once := by
  refine ⟨fun σ L g x vw y σ' h j => ?_, fun σ L g x vw h => ?_, fun σ L r more y h => ?_, fun σ L h => ?_, fun σ L t f h => (passed_ok h).2 f⟩
  · obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, -, h⟩ := go_some _ _ h
    cases h
    show (σ.spent ||| 2 ^ g).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := g)]
  · unfold run; rw [need_neg fun c => c.2.2 h]; rfl
  · obtain ⟨-, h⟩ := after_gate h
    obtain ⟨len, h⟩ := after_gate h
    have len := GlazeLasting.need_ok.1 len
    cases h
    have at' (k) (hk : k < σ.partners.length) :
        (more.mapIdx fun k x => x || decide (Fails σ L r k))[k]'(by simp; omega) = true ↔ more[k]! = true ∨ Fails σ L r k := by
      simp [show k < more.length by omega]
    refine ⟨rfl, rfl, decide_eq_true_iff.trans ⟨fun c => ?_, fun ⟨k, hk, c⟩ => ?_⟩, fun k hk c => marks_set _ _ _ (.inr ?_)⟩
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem c
      have hk' : k < σ.partners.length := by simpa [len] using hk
      exact ⟨k, hk', (at' k hk').1 e⟩
    · rw [← (at' k hk).2 c]; exact List.getElem_mem _
    · rw [← (at' k hk).2 c, getElem!_pos σ.partners k hk, ← List.getElem_zip (h := by simp; omega)]
      exact List.getElem_mem _
  · have no : σ.admitted L ≠ .ok () := fun e => by
      obtain ⟨-, a, b⟩ := GlazeSamples.Load.admits_ok.1 e
      rcases h with h | ⟨j, m, h⟩
      exacts [a h, (b j m).2 h]
    refine ⟨fun g x vw y h => ?_, fun c x y h => no (after_gate h).1, fun r more y h => no (after_gate h).1, fun t h => no (passed_ok h).1⟩
    obtain ⟨_, -, h⟩ := go_exc _ _ h
    obtain ⟨_, e, -⟩ := go_exc _ _ h
    exact no e

end Refine.GlazeLevers.Check
