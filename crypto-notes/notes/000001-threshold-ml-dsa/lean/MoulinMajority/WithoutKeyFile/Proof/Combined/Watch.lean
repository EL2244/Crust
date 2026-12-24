import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchFlag
import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchLe
open MoulinMajority.WithoutKeyFile.Approvals
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.Approvals
open Common (Layer Game Nothing Gains onSide)
open Common.Hop (Seen raise tools)
open Shared.Gauss.Tool
variable {G : Setup} (k : Kit G)

theorem search_under (v : Gains) {a b : ℕ} (h : 2 * a ≤ b) : (v.under id a).search 2 (b - 2 * a) = v.search 2 b :=
  congrArg (v.search 2) (Nat.sub_add_cancel h)

theorem watched : Watched := by
  intro G k level n M A v ok hv hM
  obtain ⟨s1, g1, -⟩ := met_holds G k n M A ok hM
  have ε : (0 : ℝ) ≤ 1 / 2 ^ 310 := by positivity
  have split : (whole k level).chance (met k n A) ≤ _ := OnBytes.logged_le (flagOr k level) Approvals.isOra (watch k level) (met k n A)
    (P := fun a => match a with | ⟨.inr z, y⟩ => Odd k level z y | _ => False) (by
      rintro ⟨e | (e | e | z) | z, y⟩ c
      iterate 3 exact e.elim
      · cases z <;> first | rfl | exact c.elim
      · rfl)
  have first : ((flagOr k level).logged Approvals.isOra (watch k level) fun _ _ l => ∃ a ∈ l, a.2 ∈ oddIn k level a.1).chance (met k n A) ≤
      max 0 (v.search 2 (calls (2 ^ 10 * (M + 2))) (1 / 2 ^ 310)) := by
    obtain ⟨Inv, st⟩ := flagOr_steps k ok level
    have O := tools.owns _ _ _ _ _ _ _ _ (flagOr k level) Approvals.isOra (onSide (watch k level)) _ _ s1
    have := ((tools.collides _ _ _ _ (flagOr k level) Approvals.isOra (watch k level) (met k n A)).2 _ 2
      (calls (2 ^ 10 * (M + 2)) - 2 * (2 ^ 22 * (M + 2))) (flagOr_profile k level) (g1 v hv)).2 (oddIn k level) _ ε
      (fun | .inl e, _ => e.elim | .inr z, _ => odd_rare k level z) (O.2.2 _ _ (by unfold calls; omega) (O.1 _ _ st))
    rwa [search_under v (by unfold calls; omega)] at this
  have second : (flagged k).chance (met k n A) ≤ max 0 (v.search 2 (calls (2 ^ 10 * (M + 2))) (1 / 2 ^ 310)) := by
    obtain ⟨Inv, st⟩ := flagged_steps k ok n
    have O := tools.owns _ _ _ _ _ _ _ _ ((meeting k (coordinator n) Aim).comp (flagged k)) Play.isOra sides _ _ hM
    exact (flagged_le k n A).trans (((tools.collides _ _ _ _ ((meeting k (coordinator n) Aim).comp (flagged k)) Play.isOra (fun _ => true) A).2
      v 2 _ (flagged_profile k n) hv).2 (oddAt k) _ ε
      (fun | .inl e, _ => e.elim | .inr (.inl e), _ => e.elim | .inr (.inr z), _ => odd_rare k 0 z)
      (O.2.2 _ _ (by unfold calls; omega) (O.1 _ _ st)))
  have same : (fun (_ : Bool) (_ : (flagOr k level).σ) (l : Seen (flagOr k level).V) =>
      ∃ a ∈ l, (match a with | ⟨.inr z, y⟩ => Odd k level z y | _ => False : Prop)) = fun _ _ l => ∃ a ∈ l, a.2 ∈ oddIn k level a.1 := by
    funext _ _ l
    refine congrArg _ (funext fun a => congrArg _ ?_)
    rcases a with ⟨e | z, y⟩
    exacts [e.elim, rfl]
  refine split.trans ((add_le_add (flagOr_le k level _) ((congrArg (fun f => ((flagOr k level).logged _ _ f).chance _) same).trans_le first)).trans ?_)
  unfold front
  linarith
end MoulinMajority.WithoutKeyFile.OnBytes
