import MoulinHelped.Proof.Packed.FlowSteps
import MoulinHelped.Witness.PackedControls.GameFitFrame
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
open MoulinHelped.Packed.Frame (locking fly_bind elim_bind ite_bind keptOf keptOf_eq require_bind prog_succ listed_eq heardTo heardTo_succ gots_eq sent_stop)
variable {G : Setup} {t : Task G} {i : Party G} {γ : ℕ → Broadcast G}

theorem sentAtG_ne (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) {n : ℕ} (h : n ≠ 17) : sentAtG t γ i n = sentAt t γ i n :=
  if_neg h

theorem stepsG_show {m : ℕ} (h3 : 3 ≤ m) (h : m < 10) (hs : ∃ k, prog t (m - 3) = .step (claimsAt t (m + 1)) k) : StepsG t i γ m := by
  obtain ⟨k, hk⟩ := hs
  rw [StepsG, sentAtG_ne t γ i (show m + 1 ≠ 17 by omega), tailG_show t i γ h3 (by omega), hk, openings, if_pos (by omega),
    sentAt_show (by omega) (by omega),
    if_pos (test_other (by omega)), tailG_show t i γ (by omega) (by omega)]
  have e : showsAt t (γ 3) (m + 1) = less t (γ 3) (m + 1) fun j => plainValue t (start t (m + 1) + j) := by
    rw [showsAt, if_neg (by omega), if_pos (by omega)]
  have e' : checkedAt t γ (m + 1) = less t (γ 3) (m + 1) (out t (m + 1)) := by rw [checkedAt, if_neg (by omega), if_pos (by omega)]
  refine ⟨_, by rw [e]; rfl, ?_⟩
  rw [show m + 1 - 3 = m - 3 + 1 by omega, prog_succ hk, show m - 3 + 4 = m + 1 by omega, show m + 1 - 2 = m - 2 + 1 by omega,
    List.range'_concat, List.flatMap_append, List.flatMap_singleton, show 3 + 1 * (m - 2) = m + 1 by omega, e']
  have u : (if m + 1 = 7 then (γ (m + 1)).sum else if 7 ≤ m then (γ 7).sum else 0) = if 7 ≤ m + 1 then (γ 7).sum else 0 := by
    by_cases h7 : m + 1 = 7
    · rw [if_pos h7, h7, if_pos le_rfl]
    · rw [if_neg h7]; exact if_congr (by omega) rfl rfl
  rw [← u]; rfl
theorem stepsG_ten (hs : ∃ k, prog t 7 = .step (claimsAt t 11) k) : StepsG t i γ 10 := by
  obtain ⟨k, hk⟩ := hs
  rw [StepsG, sentAtG_ne t γ i (show 10 + 1 ≠ 17 by omega), tailG_show t i γ (by omega) (by omega), show 10 - 3 = 7 from rfl, hk,
    openings, if_neg (by omega), sentAt_eleven]
  refine ⟨_, rfl, ?_⟩
  have e (f : ℕ → Option Coins) (hf : ∀ s x, f s = some x ↔ k ((List.range (claimsAt t 11).length).map (got t γ s)) = .done x) :
      f = ends t γ := by
    funext s
    refine Option.ext fun x => (hf s x).trans ?_
    rw [ends, hk]
    dsimp only
    cases k ((List.range (claimsAt t 11).length).map (got t γ s)) <;> simp
  have c : checked t γ = (List.range' 3 8).flatMap (checkedAt t γ) ++ checkedAt t γ 11 := by
    rw [checked, List.range'_concat, List.flatMap_append, List.flatMap_singleton]
  have z : tailG t i γ 11 = closingG t i (γ 3) (ends t γ, checked t γ, (γ 7).sum) := by
    show _ = (checkG t i false (course t γ).l (course t γ).l' >>= fun _ => locking t i (keptOf t (γ 3) (ends t γ) (γ 7).sum))
    rw [checkG_eq, keptOf_eq]; rfl
  rw [z, c]
  refine (ite_bind _ _ _).trans ?_
  generalize hf : (fun s : ℕ => (_ : Option Coins)) = f
  rw [e f fun s x => ?_]
  · exact if_congr test_eleven.symm rfl rfl
  subst hf
  dsimp only
  split
  · next y h => rw [show k ((List.range (claimsAt t 11).length).map (got t γ s)) = .done y from h]; simp
  · next h => exact ⟨nofun, fun e => (h x e).elim⟩
theorem stepsG_all (hs : Test t γ 3 → ∀ n < 8, ∃ k, prog t n = .step (claimsAt t (n + 4)) k) {m : ℕ} (hm : m < 18)
    (go : Goes t γ m) : StepsG t i γ m := by
  by_cases h : 3 ≤ m ∧ m < 10
  · refine stepsG_show h.1 h.2 ?_
    have := hs (go 3 h.1) (m - 3) (by omega)
    rwa [show m - 3 + 4 = m + 1 by omega] at this
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 := by omega
  · exact ⟨_, rfl, (if_pos (test_other (by omega))).symm⟩
  · exact ⟨_, engineG_eq t i, (if_pos (test_other (by omega))).symm⟩
  · refine ⟨_, rfl, (require_bind (q := Test t γ 3) test_three.symm _).trans (if_congr Iff.rfl ?_ rfl)⟩
    rw [tailG_show t i γ le_rfl (by omega), show List.range' 3 (2 + 1 - 2) = [3] from rfl, List.flatMap_singleton]; rfl
  · exact stepsG_ten (hs (go 3 (by omega)) 7 (by omega))
  · refine ⟨_, rfl, ?_⟩
    rcases e : fit G.point t.dealers.toFinset t.f (γ 12).list with _ | c
    · rw [if_neg (by rw [test_twelve, e]; simp)]; rfl
    · refine (require_bind (q := Test t γ 12) (by rw [test_twelve, e, ← listed_eq e]; simp [course]) _).trans ?_
      rw [← listed_eq e]; rfl
  · exact ⟨_, rfl, (if_pos (test_other (by omega))).symm⟩
  · refine ⟨_, rfl, ?_⟩
    rcases e : fit G.point t.dealers.toFinset t.f (γ 14).list with _ | c
    · rw [if_neg (by rw [test_fourteen, e]; simp)]; rfl
    · rw [if_pos (by rw [test_fourteen, e]; rfl), Option.elim_some, ← listed_eq e]; rfl
  · exact ⟨_, rfl, (if_pos (test_other (by omega))).symm⟩
  · refine ⟨_, rfl, ?_⟩
    rcases e : fit G.point t.dealers.toFinset t.f (γ 16).list with _ | c
    · rw [if_neg (by rw [test_sixteen, e]; simp)]; rfl
    · refine (require_bind (q := Test t γ 16) (by rw [test_sixteen, e, ← listed_eq e]; simp [course]) _).trans ?_
      rw [← listed_eq e]; rfl
  · refine ⟨_, rfl, ?_⟩
    rcases e : fit G.point t.parties (deg t) fun j => cut (24, 0) ((γ 17).list j) with _ | p
    · rw [if_neg (by rw [test_seventeen, e]; simp)]; rfl
    rcases e' : fit G.point t.holders t.f fun j => skip (24, 0) ((γ 17).list j) with _ | w
    · rw [if_neg (by rw [test_seventeen, e']; simp)]; rfl
    · exact require_bind (q := Test t γ 17) (by rw [test_seventeen, e, e']; simp) _
  · refine ⟨_, rfl, ?_⟩
    rw [if_pos (test_other (by omega)), tailG_high t i γ le_rfl]
    exact require_bind Iff.rfl _

variable (hk : t.slots ≠ 0) (hs : Test t γ 3 → ∀ n < 8, ∃ k, prog t n = .step (claimsAt t (n + 4)) k) (P : Plan)
include hk hs
theorem afterG_goes {m : ℕ} (go : Goes t γ m) : (noPlain P t i).after (heardTo γ m) = tailG t i γ m ∧
    (noPlain P t i).sent (heardTo γ m) = (List.range' 1 (min (m + 1) 18)).map (sentAtG t γ i) := by
  induction m with
  | zero =>
    have e : noPlain P t i = tailG t i γ 0 := by simp only [memberG, st_flight_bind, if_pos hk]; rfl
    rw [e]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (go.mono (Nat.le_succ m))
    rw [heardTo_succ]
    by_cases hm : m < 18
    · obtain ⟨k, e1, e2⟩ := stepsG_all (i := i) hs hm (go.mono (Nat.le_succ m))
      rw [if_pos (go _ le_rfl)] at e2
      rw [PartySteps.after_append, h1, e1, PartySteps.after_fly_cons, PartySteps.after_nil, PartySteps.sent_append (h1.trans e1), h2, e2]
      refine ⟨rfl, ?_⟩
      by_cases h17 : m + 1 < 18
      · obtain ⟨k', e', -⟩ := stepsG_all (i := i) hs h17 go
        rw [e', min_eq_left (by omega), min_eq_left (by omega), List.range'_concat (n := m + 1), List.map_append, one_mul,
          add_comm 1 (m + 1)]
        rfl
      · rw [tailG_high t i γ (by omega), min_eq_right (by omega), min_eq_right (by omega)]
        split <;> exact List.append_nil _
    · rw [tailG_high t i γ (by omega)] at h1
      rw [PartySteps.after_append, h1, tailG_high t i γ (by omega), sent_stop (fun s k e => by rw [h1] at e; split at e <;> cases e),
        h2, min_eq_right (by omega), min_eq_right (by omega)]
      exact ⟨by split <;> rfl, rfl⟩
theorem afterG_fails {m : ℕ} (go : ¬ Goes t γ m) : (noPlain P t i).after (heardTo γ m) = .fail := by
  induction m with
  | zero => exact absurd (fun e he => test_other (by omega)) go
  | succ m ih =>
    rw [heardTo_succ, PartySteps.after_append]
    by_cases g : Goes t γ m
    · have hm : m < 17 := by
        by_contra h; exact go (goes_high (g.mono (by omega)))
      obtain ⟨k, e1, e2⟩ := stepsG_all (i := i) hs (by omega) g
      rw [(afterG_goes hk hs P g).1, e1, PartySteps.after_fly_cons, PartySteps.after_nil, e2, if_neg]
      exact fun h => go fun e he => (Nat.lt_or_eq_of_le he).elim (fun l => g e (by omega)) fun l => l ▸ h
    · rw [ih g, PartySteps.after_fail]
omit hk hs
theorem stagesG_of (shapes : Shapes) : StagesG := by
  intro G t ok P i d hd
  have hs (h : Test t d.reply 3) := (shapes G t ok d.reply h).steps
  dsimp only
  rw [gots_eq]
  refine ⟨fun h go => ?_, fun h go => ?_, fun go => afterG_fails ok.packed hs P fun g => go (g.mono (min_le_left _ _))⟩
  · obtain ⟨h1, h2⟩ := afterG_goes (i := i) ok.packed hs P go
    obtain ⟨k, e, -⟩ := stepsG_all (i := i) hs h go
    exact ⟨⟨k, h1.trans e⟩, by rw [h2, min_eq_left (by omega)]⟩
  · obtain ⟨h1, h2⟩ := afterG_goes (i := i) ok.packed hs P (goes_high go)
    exact ⟨by rw [h1, tailG_high t i _ h], by rw [h2, min_eq_right (by omega)]⟩
end MoulinHelped.Packed.Ablation.Game.Fit
