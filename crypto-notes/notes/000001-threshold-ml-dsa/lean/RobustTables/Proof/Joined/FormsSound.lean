import RobustTables.Proof.Joined.FormsRounds
import RobustTools.Proof.FormsNamed
/-! Joined accounts: the error of the first claim, plain statements as a case, and soundness under hashed coins. -/
noncomputable section
namespace RobustTables
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound)
open SeedEngine.Proof.Chain (sq_le)
open scoped ENNReal

namespace Groups.Form
section OneRing
variable {η K : Type} [CommRing K] (x : Claim η K)
theorem start_lone (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) : (lone x).start ω v x₀ = x.start ω v x₀ := by
  rw [Grouped.start, own_lone]; rfl
theorem count_lone : (lone x).count = x.products.length := by rw [Grouped.count, own_lone]; exact zero_add _
theorem ok_lone (cap : ℕ) : (lone x).Ok cap ↔ x.Ok cap := by rw [Grouped.Ok, spread_lone, count_lone]; rfl
end OneRing
variable {G : Checks} (S : G.Statement) (t : G.Talk)
theorem spread_lones : spread (fun c => lone (S c)) = S := (firstPart G).2 S
theorem valid_lone : Valid (G := G) (fun c => lone (S c)) ↔ Checks.Valid S := forall_congr' fun c => ok_lone (S c) _
theorem folded_lone (c : G.Rg) (h : G.Held c) (n : ℕ) : folded (fun c => lone (S c)) t c h n = Checks.folded S t c h n := by
  induction n with
  | zero => rw [folded, Checks.folded, spread_lones, start_lone]
  | succ n ih => rw [folded, Checks.folded, spread_lones, ih]
theorem delta_lone : delta (fun c => lone (S c)) t = Checks.delta S t := by
  funext c h
  simp only [delta, Checks.delta, spread_lones, folded_lone]
theorem part_lone : part (fun c => lone (S c)) t = Checks.part S t := by
  funext h c m
  simp only [part, Checks.part, spread_lones, folded_lone]
end Groups.Form
open Groups Groups.Form

theorem joinedError : JoinedError := fun _ _ _ x ω v x₀ _ _ h h' =>
  ⟨start_error x ω v x₀ h, (start_error x ω v x₀ h).trans (RobustTools.Proof.Form.start_error x.spread ω v x₀ h').symm⟩

theorem joinedAlone : JoinedAlone := fun _ S t => ⟨spread_lones S, valid_lone S, part_lone S t, delta_lone S t, fun h => by
  simp only [Fooled, Checks.Fooled, valid_lone, spread_lones, delta_lone]⟩

theorem joinedSound : JoinedSound := by
  intro G Name Dg _ _ claim ok A Q game hQ
  have step (x : Name) (v : Dg → G.Hand) (g : Dg) (t : G.Talk) (e : G.Part) (c : Valid (claim x) → Caught (claim x) t (v g)) :
      mean (unif G.Coins) (fun a => ind (¬ (Valid (claim x) → Caught (claim x) (t ++ [(e, a)]) (v g)))) ≤ G.perCall := by
    by_cases valid : Valid (claim x)
    · simpa only [valid, true_implies] using (joinedRounds G _ t _ ok valid (c valid)).2 e
    · exact mean_le _ fun a _ => (ind_neg fun n => n fun k => absurd k valid).le.trans zero_le
  have := RobustTools.Proof.named_le (Caught := fun x (v : Dg → G.Hand) g t => Valid (claim x) → Caught (claim x) t (v g))
    (Wins := fun x v g t => Fooled (claim x) t (v g)) (fun _ _ _ _ => .inl rfl) step
    (fun x v g t c w => (joinedRounds G _ t _ ok w.1 (c w.1)).1 w) A Q hQ
  exact this.trans (add_le_add_right (sq_le _ _) _)

end RobustTables
