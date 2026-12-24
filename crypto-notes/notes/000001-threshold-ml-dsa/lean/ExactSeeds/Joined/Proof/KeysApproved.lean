import ExactSeeds.Joined.Statement.KeyClaims
import ExactSeeds.Joined.Proof.Approved
/-! A signed message was approved, also on stored points. -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open Shares.Proof.Approval (Fair)
open ExactSeeds.Proof (leaves_all leaves_then leaves_map leaves_serve exists_honest)

theorem Keys.leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} (g : (x : Q') → Prog Q R (R' x))
    {p : Prog Q' R' α} (hp : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_then (k := fun r : R' x => (k r).via g) fun r => ih r (hp r)

theorem approvedOn : ApprovedOn := by
  intro H Γ G J C pk Q R lift read α B V hC
  refine ExactSeeds.Proof.leaves_mono (leaves_serve (I := AllFair) (fun y st h => ?_) B fun _ _ hx => absurd hx List.not_mem_nil) ?_
  · have K (i) : Shares.Proof.Approval.Keeps (Fair i) (sideOn lift H C pk y.1 read st i) :=
      ⟨fun x _ f => Keys.leaves_via _ (fair_rules i _ x f), fun _ _ _ _ f => leaves_then fun _ => f,
        fun _ _ _ _ _ f => leaves_then fun _ => f, fun _ _ _ _ _ f => leaves_then fun _ => f,
        fun _ _ _ _ _ f => leaves_then fun _ => f⟩
    obtain ⟨key, x⟩ := y
    rcases x with x | x
    · exact Keys.leaves_via _ (fair_host _ st h)
    cases x
    case run i r =>
      simp only [hostOn]
      cases own _ r
      exacts [h, leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f]
    case approved i n z => exact leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f
    case reply i n e z => exact leaves_map ((K i).front _ _ _ _ _ _ (h i)) fun _ f => h.put f
    all_goals exact Keys.leaves_via _ (fair_host _ st h)
  · rintro y f m ⟨r, rfl, sub, card, ran, -⟩
    refine ⟨r.S, card, fun j hj hc => ?_, exists_honest hC (by have := V.approvers; omega)⟩
    obtain ⟨x, ⟨u, hu, rfl⟩, rfl⟩ := ran j (mem_sdiff.2 ⟨by split_ifs; exacts [hj, sub hj], hc⟩)
    exact (f j u hu).2 hj
end ExactSeeds.Joined.Proof
