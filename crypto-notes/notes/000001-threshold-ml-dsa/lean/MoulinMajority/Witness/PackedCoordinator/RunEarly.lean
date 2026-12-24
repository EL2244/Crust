import MoulinMajority.Witness.PackedCoordinator.RunHub
import MoulinMajority.Witness.PackedCoordinator.RunTests
import MoulinMajority.Witness.Runs.MoreJudgeAll
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def quietAct (key : KeyInfo) : CorruptReply G := More.saying key fun _ => .quiet

def firstAudits (t : Task G) : Finset (Fin 64) := univ.filter (·.val < t.audits)

def fieldAt (g : Oracles) (t : Task G) (key : KeyInfo) (c : Party G → ℕ) (h : RoundLog G) (b : Party G → Message G) : ℕ → Broadcast G
  | 0 => { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  | 1 => {}
  | 2 => { audited := (firstAudits t).image (·.val), rows := fun _ _ => false }
  | 6 => { word := h.word t (g (Ora.a key.rho)) }
  | n => { word := if n = 10 then h.clear t b else 0 }

theorem firstAudits_image {t : Task G} (ha : t.audits ≤ 64) : (firstAudits t).image (·.val) = range t.audits := by
  ext x
  simp only [firstAudits, mem_image, mem_filter, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩

theorem fieldAt_ok {g : Oracles} {t : Task G} {key : KeyInfo} {c : Party G → ℕ} {h : RoundLog G} {b : Party G → Message G}
    (ha : t.audits ≤ 64) (hc : t.audits ≤ t.candidates) (n : ℕ) : FieldP t key g h b c (fieldAt g t key c h b n) n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · refine ⟨firstAudits t, ⟨?_, fun x hx => ?_⟩, fun _ _ => false, rfl⟩
    · rw [← card_image_of_injective _ Fin.val_injective, firstAudits_image ha, card_range]
    · simp only [firstAudits, mem_filter] at hx; omega
  all_goals rfl

variable {g : Oracles} {t : Task G} {key : KeyInfo} {L : ℕ} {T : Table G} {δ : Row → ℕ → Pair}

theorem field_eq (ht : Ok t) (ha : t.audits ≤ 64) {n : ℕ} (hn : n + 1 ≤ 17)
    (hg : Goes t (γH t (fieldsH t L T δ (g (Ora.a key.rho))) T δ) 17) {h : RoundLog G} {v : View G}
    (h6 : n = 6 → Stage t (fieldsH t L T δ (g (Ora.a key.rho))) T δ 6 h v)
    (h10 : n = 10 → Stage t (fieldsH t L T δ (g (Ora.a key.rho))) T δ 10 h v) :
    fieldAt g t key (More.slot t L) h (sd t (fieldsH t L T δ (g (Ora.a key.rho))) T δ (n + 1)) n =
      { fieldsH t L T δ (g (Ora.a key.rho)) (n + 1) with
        word := (γH t (fieldsH t L T δ (g (Ora.a key.rho))) T δ (n + 1)).word } := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · rw [γH_word (by omega) (by omega)]; rfl
  · rw [γH_word (by omega) (by omega)]; rfl
  · rw [γH_word (by omega) (by omega)]
    simp only [fieldAt, fieldsH, worded, fields0, update_apply, firstAudits_image ha]
    rfl
  · rw [γH_word (by omega) (by omega)]; rfl
  · rw [γH_word (by omega) (by omega)]; rfl
  · rw [γH_word (by omega) (by omega)]; rfl
  · rw [γH_word (by omega) (by omega)]
    simp only [fieldAt, word_ok (h6 rfl), pastAt_fieldsH t L T δ _ le_rfl]
    rfl
  · by_cases h10' : n + 7 = 10
    · obtain rfl : n = 3 := by omega
      simp only [fieldAt, clear_ok ht hg (h10 rfl)]
      rfl
    · rw [γH_word (by omega) (by omega)]
      simp only [fieldAt, if_neg h10']
      simp only [fieldsH, worded, fields0, update_apply, show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≠ 7 by omega,
        show ¬ (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≤ 1) by omega, show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ≠ 3 by omega, if_false]
end MoulinMajority.Packed.CoordinatorWitness.Run
