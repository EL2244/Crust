import MoulinMajority.Witness.PackedCoordinator.RunViews
import MoulinMajority.Witness.PackedCoordinator.RunWord
import MoulinMajority.Witness.Runs.MoreJudgeRound
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority MoulinMajority.Packed MoulinMajority.Packed.Wit Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (L : ℕ) (T : Table G) (δ : Row → ℕ → Pair) (A : Mat)

def fields0 : ℕ → Broadcast G := fun n =>
  if n ≤ 1 then { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (More.slot t L j) else .inr 0 }
  else if n = 3 then { audited := range t.audits } else {}
def word7 : Vals := (pastAt t (fields0 t L) T δ 6).word t A
def fieldsH : ℕ → Broadcast G := worded (fields0 t L) (word7 t L T δ A)

theorem fieldsH_ok : HubOk (fieldsH t L T δ A) := ⟨rfl, rfl, rfl, rfl⟩

theorem fieldsH_three : #((fieldsH t L T δ A) 3).audited = t.audits ∧ ((fieldsH t L T δ A) 3).audited ⊆ range t.candidates := by
  refine ⟨by simp [fieldsH, worded, fields0], fun x hx => ?_⟩
  simp only [fieldsH, worded, fields0, update_apply, show (3 : ℕ) ≠ 7 by decide, if_false, show ¬ (3 ≤ 1) by decide,
    if_true, mem_range] at hx ⊢
  unfold Task.candidates; omega

theorem build_fieldsH (n : ℕ) : (build t (fieldsH t L T δ A) T (dithOf t δ) n).2 = (build t (fields0 t L) T (dithOf t δ) n).2 ∧
    (build t (fieldsH t L T δ A) T (dithOf t δ) n).1 = worded (build t (fields0 t L) T (dithOf t δ) n).1 (word7 t L T δ A) :=
  build_worded t _ T _ _ n

theorem oH_fieldsH : oH t (fieldsH t L T δ A) T δ = oH t (fields0 t L) T δ := (build_fieldsH t L T δ A 17).1
theorem γH_fieldsH : γH t (fieldsH t L T δ A) T δ = worded (γH t (fields0 t L) T δ) (word7 t L T δ A) := (build_fieldsH t L T δ A 17).2

theorem sd_fieldsH : sd t (fieldsH t L T δ A) T δ = sd t (fields0 t L) T δ := by
  funext n; simp only [sd, oH_fieldsH, γH_fieldsH, said_worded]

theorem pastAt_fieldsH {n : ℕ} (hn : n ≤ 6) : pastAt t (fieldsH t L T δ A) T δ n = pastAt t (fields0 t L) T δ n := by
  unfold pastAt
  rw [sd_fieldsH]
  have e : ∀ m ∈ List.range n, (sd t (fields0 t L) T δ (m + 1), ({ broadcast := γH t (fieldsH t L T δ A) T δ (m + 1) } : View G)) =
      (sd t (fields0 t L) T δ (m + 1), ({ broadcast := γH t (fields0 t L) T δ (m + 1) } : View G)) := fun m hm => by
    have h7 : m + 1 ≠ 7 := by have := List.mem_range.1 hm; omega
    rw [γH_fieldsH, worded, update_of_ne h7]
  rw [List.map_congr_left e]

variable {t} {rH : ℕ → Broadcast G} {T δ}

theorem formed_r (ht : Ok t) {n : ℕ} (hn : n + 1 ≤ 17) (hg : Goes t (γH t rH T δ) 17) (hold : t.parties = univ) (a : CorruptReply G)
    (r : Broadcast G) (hr : r = { rH (n + 1) with word := (γH t rH T δ (n + 1)).word }) :
    (formReply t false a (sd t rH T δ (n + 1)) r).broadcast = γH t rH T δ (n + 1) := by
  have hfin : γH t rH T δ (n + 1) = replyOf t rH (build t rH T (dithOf t δ) n).1 (build t rH T (dithOf t δ) n).2 (n + 1) := by
    rw [γH, γOf, build_fst_le t rH T _ le_rfl hn, build_fst_new]
  have hs : sd t rH T δ (n + 1) = said t (build t rH T (dithOf t δ) n).1 (build t rH T (dithOf t δ) n).2 (n + 1) :=
    funext fun j => said_stage ht causal (by omega) (by omega) (by omega) (hg.mono (by omega)) j
  subst hr
  rw [hfin]
  simp only [formReply, replyOf, hs, hold, if_neg ht.packed, mem_univ, true_and, Bool.false_eq_true, not_false_eq_true, if_true]
end MoulinMajority.Packed.CoordinatorWitness.Run
