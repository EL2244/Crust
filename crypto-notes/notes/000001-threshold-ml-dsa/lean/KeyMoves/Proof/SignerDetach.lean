import KeyMoves.Proof.SignerPlan
import MoulinTables.Proof.Detach

/-! # Many working keys: the signer on fresh values is the vaults side by side -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Function Classical MoulinTables
open Common.Ladder (joint)
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll gameMany bareAll forgerAll)
open scoped ENNReal
variable {ι : Type} {s : ι → Crew} {N : Counts} {ball : Seed → Out} {key : Key}

theorem one_step {p : Profile} (ok : p.Ok) (good : GoodKey key) (x : Ask p) (t : Option (Seen₃ p × Vault p)) (n : ℕ) (hn : n + 16 ≤ 16 * N.calls) :
    (detached (ruled p N) N.caps ball key x (t, n)).map (fun r => (r.1, r.2.1)) = vaultWith N ball key.1.2 (plainAnswer key) x t ∧
      ∀ r ∈ (detached (ruled p N) N.caps ball key x (t, n)).support, r.2.2 ≤ n + 16 := by
  have still (y : x.Reply) (t : Option (Seen₃ p × Vault p)) :
      ∀ r ∈ (PMF.pure ((y, []), t, n) : PMF (x.Shown × Option (Seen₃ p × Vault p) × ℕ)).support, r.2.2 ≤ n + 16 :=
    fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact Nat.le_add_right ..
  obtain _ | t := t
  · have e : detached (ruled p N) N.caps ball key x (none, n) = .pure ((x.refuse, []), none, n) := by
      cases x <;> exact PMF.pure_map ..
    rw [e]
    exact ⟨PMF.pure_map .., still _ _⟩
  simp only [detached, vaultWith, guarded]
  rcases Fresh.complete_or x with ⟨l, rfl⟩ | hx
  · rw [Fresh.ruled_complete]
    by_cases al : t.1.Allows N (.complete l)
    · rw [if_pos ⟨good, al⟩, if_pos (show t.1.Allows N (Ask.complete l).use from al), vaultAnswer]
      split_ifs with gs
      · simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, still _ _⟩
      · have len : l.positions.length ≤ 16 := al.1.2.2.1
        rw [lawWith_map, Detach.law_open ok.ranks good.2.1 ball l _ n [] (by omega)]
        simp only [PMF.map_comp]
        refine ⟨rfl, fun r hr => ?_⟩
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact Nat.add_le_add_left len n
    · rw [if_neg fun h => al h.2, if_neg (show ¬ t.1.Allows N (Ask.complete l).use from al)]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, still _ _⟩
  · rw [Fresh.ruled_other _ hx]
    by_cases al : t.1.Allows N x.use
    · have va : vaultAnswer ball key.1.2 (plainAnswer key) x t = (fun r => ((r.1, []), some r.2)) <$> plainAnswer key x t := by
        cases x with
        | complete l => exact absurd rfl (hx l)
        | _ => rfl
      rw [if_pos ⟨good, al⟩, if_pos al, va, lawWith_map, lawWith_sample]
      simp only [PMF.map_comp]
      refine ⟨rfl, fun r hr => ?_⟩
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact Nat.le_add_right ..
    · rw [if_neg fun h => al h.2, if_neg al]
      simp only [lawWith_pure, PMF.pure_map]; exact ⟨rfl, still _ _⟩

theorem detached_all (x : VaultCalls s) (z : Kept s × ℕ × ℕ) (n : ℕ) : detached (ruledAll s N) N.caps ball key x (z, n) =
    if (commits s x).toNat ≤ z.2.1 ∧ 1 ≤ z.2.2 then (detached (ruled (s x.1).p N) N.caps ball key x.2 (z.1 x.1, n)).map fun r =>
      (r.1, (update z.1 x.1 r.2.1, z.2.1 - (commits s x).toNat, z.2.2 - 1), r.2.2)
    else .pure ((x.2.refuse, []), (update z.1 x.1 none, z.2), n) := by
  show (lawWith _ (stepAll s N key x z) _).map _ = _
  unfold stepAll; split_ifs
  · rw [lawWith_map, detached, PMF.map_comp, PMF.map_comp]; rfl
  · exact PMF.pure_map ..
/-- A call changes its own working key alone, which is lost under a bad key and stays lost. -/
theorem detached_mem (x : VaultCalls s) (u : (Kept s × ℕ × ℕ) × ℕ) : ∀ r ∈ (detached (ruledAll s N) N.caps ball key x u).support,
    ∃ t, r.2.1.1 = update u.1.1 x.1 t ∧ (¬ GoodKey key ∨ u.1.1 x.1 = none → t = none) := by
  intro r hr
  rw [detached_all] at hr
  split_ifs at hr
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨_, rfl, fun h => ?_⟩
    have e : ruledStep N key x.2 (u.1.1 x.1) = pure (x.2.refuse, none) := by
      generalize u.1.1 x.1 = t at h
      generalize x.2 = y
      rcases t with _ | t
      · cases y <;> rfl
      · have bad := h.resolve_right nofun
        rcases Fresh.complete_or y with ⟨l, rfl⟩ | hx
        · exact (Fresh.ruled_complete ..).trans (if_neg fun h => bad h.1)
        · exact (Fresh.ruled_other _ hx _).trans (if_neg fun h => bad h.1)
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [show (ruled _ N).step key x.2 (u.1.1 x.1) = ruledStep N key x.2 (u.1.1 x.1) from rfl, e, lawWith_pure, PMF.mem_support_pure_iff] at hw
    rw [hw]
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨none, rfl, fun _ => rfl⟩
theorem detached_bad (bad : ¬ GoodKey key) (D : Viewer s) :
    worth (detached (ruledAll s N) N.caps ball key) (fun u => (ruledAll s N).valid u.1) D ((ruledAll s N).start, 0) = 0 := by
  refine (mean_ind_eq_zero ..).2 fun r hr w => lawWith_inv (Inv := fun u : (Kept s × ℕ × ℕ) × ℕ => ¬ (ruledAll s N).valid u.1) (fun x u _ r hr v => ?_) D ?_ r hr w.2
  · obtain ⟨t, e, h⟩ := detached_mem x u r hr
    exact v.1 x.1 (by rw [e, update_self, h (.inl bad)])
  · rintro ⟨-, i, t, ⟨⟩, h⟩; exact h
theorem detached_le {rank} (ok : ∀ i, (s i).Ok rank) (good : GoodKey key) (D : Viewer s) (z : Kept s × ℕ × ℕ) (n : ℕ) (hn : n + 16 * z.2.2 ≤ 16 * N.calls) :
    worth (detached (ruledAll s N) N.caps ball key) (fun u => ∀ i, u.1.1 i ≠ none) D (z, n) ≤
      worth (joint fun i => vaultWith (p := (s i).p) N ball key.1.2 (plainAnswer key)) (fun z => ∀ i, z i ≠ none) (cut (commits s) D z.2) z.1 := by
  induction D generalizing z n with
  | ret a => rw [cut, worth_ret, worth_ret]
  | draw p k ih => rw [cut, worth_draw, worth_draw]; exact mean_mono _ fun b _ => ih b z n hn
  | ask x k ih =>
    rw [cut, worth_ask, detached_all]
    split_ifs with c
    · obtain ⟨a, b⟩ := one_step (N := N) (ball := ball) (ok x.1).1 good x.2 (z.1 x.1) n (by omega)
      rw [worth_ask, joint, ← a, mean_map, Common.mean_map', mean_map]
      exact mean_mono _ fun r hr => ih _ (_, _, _) _ (by have := b r hr; dsimp only; omega)
    · rw [mean_pure]
      refine le_trans (le_of_eq ((mean_ind_eq_zero ..).2 fun r hr w => ?_)) zero_le
      refine w.2 x.1 (lawWith_inv (Inv := fun u : (Kept s × ℕ × ℕ) × ℕ => u.1.1 x.1 = none) (fun y u h r hr => ?_) _ (by simp only [update_self]) r hr)
      obtain ⟨t, e, h'⟩ := detached_mem y u r hr
      rw [e]
      by_cases n : x.1 = y.1
      · obtain ⟨i, x⟩ := x; obtain ⟨j, y⟩ := y
        obtain rfl : i = j := n
        rw [update_self, h' (.inr h)]
      · rwa [update_of_ne n]

end ManyBooks
