import LowerBounds.Aggregate.Proof.Count
/-! # The three forms of the size bound -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

theorem must_call_holds : MustCall := by
  intro K P Y W C S M D F _ _ _ _ _ _ _ _ N G A pick L T Q QV len δ ε κ ν m β hm hS hD hE j
  have h1 := (A.Pr_miss G pick T Q QV len j).trans (hS.unframed j)
  have h2 := A.Pr_heavy G (F := F) (L := L) hE j
  have h3 := A.Pr_guessed G (F := F) (L := L) Q hm j
  have h4 := A.Pr_stale G pick (L := L) Q hD j
  have h5 := A.Pr_clash (Y := Y) (L := L) pick hD
  refine (Pr_mono fun z hz => ?_).trans (((Pr_or _ _).trans (add_le_add h1 ((Pr_or _ _).trans (add_le_add h5
    ((Pr_or _ _).trans (add_le_add h2 ((Pr_or _ _).trans (add_le_add h3 h4)))))))).trans (le_of_eq (by ring)))
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨a, b, c, d, e⟩ := hn
  exact a ⟨hz.1, not_not.1 b, fun i g => d ⟨i, not_lt.1 fun l => c ⟨i, l⟩, g⟩, e, hz.2⟩

theorem size_of_rate : Size := by
  intro K P Y W C S M D F _ _ _ _ _ _ _ _ N G A pick L T Q QV len δ ε κ ν m β α β' hN hm hα hS hD hE hP p hp
  rw [← one_div_div]
  refine long_of_count hN (div_pos hm hα) hp (A.core G pick hN hm.le (div_pos hm hα).le hS hD hE
    (fun k g x => α ≤ G.rate k g ∧ G.mass k x ≤ m) (fun k g V => ?_) fun j => ?_)
  · by_cases hr : α ≤ G.rate k g
    · rw [← mul_div_assoc]
      exact (Pr_mono fun ys ⟨s, h1, h2, h3⟩ => ⟨s, h1, h2, h3.2⟩).trans (G.Pr_return_rate k g V m α hm.le hα hr L)
    · refine (Pr_mono (F := fun _ => False) fun ys ⟨s, _, _, h3⟩ => hr h3.1).trans ?_
      rw [Pr_false]; positivity
  · refine (Pr_mono fun z ⟨hl, s, hs, hf⟩ => ?_).trans
      ((A.Pr_row (F := F) (L := L) (Y := Y) (fun k g => G.rate k g < α) j).le.trans (hP j))
    obtain ⟨i, -, hp, -⟩ := G.sign_some hs
    exact not_le.1 fun e => hf ⟨e, hp ▸ hl i⟩

theorem size_of_cap : SizeCapped := by
  intro K P Y W C S M D F _ _ _ _ _ _ _ _ N G A pick L T Q QV len δ ε κ ν m β hN hm hS hD hE p hp
  have key := A.core G pick (β' := 0) (b := L * m) hN hm.le (by positivity) hS hD hE (fun k _ x => G.mass k x ≤ m)
    (fun k g V => (G.Pr_return_cap k g V hm.le).trans (le_of_eq (by ring))) fun j => by
      refine (Pr_mono (F := fun _ => False) fun z ⟨hl, s, hs, hf⟩ => ?_).trans Pr_false.le
      obtain ⟨i, -, hp, -⟩ := G.sign_some hs
      exact hf (hp ▸ hl i)
  rw [add_zero] at key
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exfalso
    have : (if T ≤ QV then ((0 : ℕ) * m * (QV / T : ℝ)) ^ T else 0) = 0 := by simp [hN.ne']
    rw [this, mul_zero] at key
    exact absurd key (not_le.2 hp)
  · exact long_of_count hN (by positivity) hp key

/-- The world, the oracle under a fixed digest, and the nonces of one signer. -/
def Coins.worldRowNonces {Ω D W C R Y F : Type} {N L : ℕ} (d : D) (j : Fin N) :
    Lens (Coins Ω (D × W) C R Y F N L) ((Ω × (W → C)) × (Fin L → Y)) where
  get z := ((Coins.worldRow d).get z, z.ys j)
  set z p := { (Coins.worldRow d).set z p.1 with ys := update z.ys j p.2 }
  get_set z p := by simp [Coins.worldRow]
  set_get z := by rw [(Coins.worldRow d).set_get]; simp
  set_set z b b' := by
    have := (Coins.worldRow (Ω := Ω) (R := R) (F := F) d).set_set z b.1 b'.1
    simp only [Coins.worldRow, Coins.mk.injEq, true_and, and_true] at this ⊢
    exact ⟨this, by simp⟩

theorem size_of_returns : SizeReturned := by
  intro K P Y W C S M D F _ _ _ _ _ _ _ _ N G A pick L T Q QV len δ ε κ ν m β b β' hN hm hb hS hD hE hR p hp
  refine long_of_count hN hb hp (A.core G pick hN hm hb.le hS hD hE
    (fun k g x => G.returns L k g x ≤ b) (fun k g V => ?_) fun j => ?_)
  · calc _ ≤ Pr fun ys : Fin L → Y => ∃ x ∈ V.filter (fun x => G.returns L k g x ≤ b),
          ∃ s, G.sign k g ys = some s ∧ G.point (G.pub k) s = x :=
          Pr_mono fun ys ⟨s, h1, h2, h3⟩ => ⟨_, mem_filter.2 ⟨h2, h3⟩, s, h1, rfl⟩
      _ ≤ _ := Pr_exists _ _
      _ ≤ ∑ _x ∈ V.filter (fun x => G.returns L k g x ≤ b), b := sum_le_sum fun x hx => (mem_filter.1 hx).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hb.le
  · let d : D := A.mu (Classical.arbitrary _) j
    let Φ : Coins A.Ω (D × W) C A.R Y F N L → Coins A.Ω (D × W) C A.R Y F N L := fun z =>
      { z with H := fun q => z.H (Equiv.swap d (A.mu z.ω j) q.1, q.2) }
    have hΦ : Involutive Φ := fun z => by simp [Φ]
    refine le_trans ?_ (hR j)
    rw [← (Coins.worldRowNonces d j : Lens (Coins A.Ω (D × W) C A.R Y F N L) _).Pr_get]
    refine Pr_le_of_inj hΦ.injective fun z ⟨_, s, hs, hf⟩ => ⟨s, ?_, ?_⟩
    · simpa [Φ, Coins.worldRowNonces, Coins.worldRow, Scheme.sigs, Scheme.sigOn] using hs
    · simpa [Φ, Coins.worldRowNonces, Coins.worldRow] using hf
end LowerBounds.Aggregate
