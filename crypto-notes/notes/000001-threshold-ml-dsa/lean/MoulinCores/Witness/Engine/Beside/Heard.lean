import MoulinCores.Witness.Engine.Beside.Plan
import MoulinCores.Statement.Engine.Heard
import MoulinCores.Proof.Engine.Runs.Ports

/-! # The same run under the hosts of `Engine/Joined` and `Engine/Heard` -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- `signing` under the host of `playHeard`: a sampler, the opened values and questions. With no question it is the host of `playShown`. -/
def signingHeard (P : Opened → F.MailHearer C C' (Option Sig)) (msg : Bytes) : Prog (F.setting C C').Call (Call.Ans _) Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
    let (σ, s) ← (P w).serve (σ := F.Home C C') (fun
      | .inl (.inl z), s => (·, s) <$> hashed z | .inl (.inr x), s => turnWith ν N (F.mailPorts C C') key x s
      | .inr y, s => (fun o => (o ≠ none, s)) <$> port ((F.mailPorts C C').result y.1 y.2)) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False
/-- With exact noise, a coordinator that reads no opened value and asks nothing signs as often as in `signing`. -/
theorem heard_signs (X : F.Rules C C') (P : F.MailPlayer C C' (Option Sig)) (msg : Bytes) :
    (real X.profile).Pr (signingHeard (p.noise · 0) N (fun _ => deaf P) msg) = (real X.profile).Pr (signing N P msg) := by
  refine Prog.Same.pr (Swap.same_aside _ (Swap.same_aside _ (.right _ fun key => .trans (.sample_const _ _) (.of_eq ?_)))) _
  congr 1
  rw [deaf, serve_via]; congr 1; funext c s
  rcases c with z | x
  exacts [serve_call .., (serve_call ..).trans (Swap.turn_eq ..).symm]

end MoulinCores.Run.Mixed
