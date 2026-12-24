import LowerBounds.Rounds.Witness.SameHop
import LowerBounds.Rounds.Proof.SameHopLast
/-! # The echo protocol meets the hypotheses of `SameHopLast`

In the echo protocol of `Witness/SameHop` the assembler's certificate holds the echoes that arrive with its last step,
so a party that is silent from tick 2 leaves a gap and no certificate forms: the key needs a message that each owner
sends at tick 2, and `ε = 0`. With 100 parties of whom 6 fall silent from tick 2 the bound of `SameHopLast` is then
below one. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable {n : ℕ} {M W Y : Type} [Inhabited W]

/-- A party silent from tick 2 blocks every certificate of the echo protocol. -/
theorem echo_blocks (μ : M) (R : W → Y) (B₁ : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (hb : b ∈ B₁) (hab : b ≠ a)
    (f : ℕ) (w : W) : ¬(echo n M W Y).Forms (fun _ _ => univ) f μ ∅ B₁ () R a w := by
  rintro ⟨-, ha1, ⟨z, hout, hc⟩, -⟩
  set N := echo n M W Y
  set A : ℕ → Fin (n + 1) → Prop := fun r h => Speaks ∅ B₁ r h ∧ (r ≤ 2 ∨ h = a)
  have t : ∀ r h, A r h → N.wakes (N.cfg μ R A (N.init ()) r) h → N.turn μ R A (N.init ()) r h =
      (some (R default, update (N.inbox (N.cfg μ R A (N.init ()) r) h) h (some (R default))), fun _ => some (R default)) :=
    fun r h h1 h2 => by rw [Network.turn, if_pos ⟨h1, h2⟩]; rfl
  have w0 : N.wakes (N.cfg μ R A (N.init ()) 0) 0 := Or.inl rfl
  have w1 : ∀ h, N.wakes (N.cfg μ R A (N.init ()) 1) h := fun h => by
    rw [Network.cfg_succ]
    by_cases e : h = 0
    · exact Or.inl (e ▸ w0)
    · refine Or.inr ⟨0, ?_⟩
      simp only [Network.inbox, t 0 0 (by simp [A, Speaks]) w0]
      simp [N, echo, Ne.symm e]
  have w2 : ∀ h, N.wakes (N.cfg μ R A (N.init ()) 2) h := fun h => by rw [Network.cfg_succ]; exact Or.inl (w1 h)
  have w3 : N.wakes (N.cfg μ R A (N.init ()) 3) a := by rw [Network.cfg_succ]; exact Or.inl (w2 a)
  have silent : N.turn μ R A (N.init ()) 2 b = ((N.cfg μ R A (N.init ()) 2).st b, fun _ => none) := by
    rw [Network.turn, if_neg fun h => h.1.1.2 ⟨hb, le_rfl⟩]
  rw [Network.hop, Tree.run_map] at hout
  change (N.cfg μ R A (N.init ()) 4).st a = _ at hout
  rw [Network.cfg_succ] at hout
  simp only [t 3 a (by simp [A, Speaks, ha1]) w3, Option.some.injEq, Prod.mk.injEq] at hout
  have hz : z b = none := by
    rw [← hout.2, update_of_ne hab, Network.inbox, Network.cfg_succ]
    simp [silent]
  have : ∀ h, z h = some (R w) := by
    by_contra hn
    simp [N, echo, hn] at hc
  simp [this b] at hz

variable [Fintype W] [Fintype Y] [Inhabited Y]
/-- **The bound is not empty.** With 100 parties, of whom 6 fall silent from tick 2, the chance of a certificate is at
most $3 / 700$ plus $100^2 \cdot 401$ over the number of hash values. -/
theorem echo_last_falls (μ : M) :
    (∑ B₁ ∈ powersetCard 6 (univ : Finset (Fin 100)),
        pr fun x : Unit × (W → Y) => ∃ a w, (echo 99 M W Y).Forms (fun _ _ => univ) 33 μ ∅ B₁ x.1 x.2 a w) /
      Nat.choose 100 6 ≤ 3 * (1 / 700) + 100 ^ 2 * (401 / Fintype.card Y) := by
  have := same_hop_last_proof 100 _ _ _ _ _ _ _ _ _ (echo 99 M W Y) (fun _ _ => univ) 33 6 3 400 μ
    (401 / Fintype.card Y) 0 (by norm_num) (by norm_num) (fun _ R _ h => (echo_tr μ R _ _ h 3).1)
    (fun _ R _ _ _ => by rw [Network.hop, Tree.tr_map]; exact (echo_tr μ R _ _ 0 4).2) (by positivity)
    (fun B₀ B₁ a h hne => (echo_bypass μ 400 B₀ B₁ a h hne).trans (by norm_num))
    (fun B₁ hB => by
      rw [pr_eq]
      refine avg_le fun x => (ind_neg ?_).le
      rintro ⟨a, w, hF, -⟩
      obtain ⟨b, hb⟩ := card_pos.1 (by rw [(mem_powersetCard.1 hB).2]; norm_num : 0 < B₁.card)
      exact echo_blocks μ x.2 B₁ a b hb (fun e => hF.2.1 (e ▸ hb)) 33 w (by simpa using hF))
  refine this.trans ?_
  have r : lastRate 100 33 6 ≤ 1 / 700 := by
    unfold lastRate
    rw [show Nat.choose 33 6 = 1107568 by decide +kernel, show Nat.choose 100 6 = 1192052400 by decide +kernel]
    norm_num
  nlinarith

end LowerBounds.Rounds.Witness
