import Refine.Serac.Statement.Terms
import Refine.Serac.Statement.Noise
import Refine.NunatakCores.Statement.Model
import MoulinCores.Witness.Engine.PrintedFirst
/-! # The rows of the code meet the premises of the bound on messages

Terms leaves the deviations, the lift and the coins of the model's profile open. Here they come from the code's own chain for blocks and chains for noise, and the
bound of MoulinCores on messages is read at the rings, weights, keepers, windows and openers of the code. This ties numbers and no runs: the game is that of
the model, with ideal key generation, batches, pads, keys and labels, and no claim says that the code plays it. Statement/Groups says on which rows
the coins fall into the groups of the code. These claims lie outside Claim. -/
noncomputable section
namespace Refine.Serac
open Aeneas.Std Rust serac Refine.SeedEngine Finset
open serac.profile (Profile)
open Refine.NunatakCores (block chain groups slotOf ReadsAs)
open Common (Bytes Sig Pr)
open _root_.MoulinCores (Engine Counts End Opened bits endBound forger feigning roundings)
open _root_.MoulinCores.Run (Printed.printed Printed.twenty PrintedFirst.printed PrintedFirst.onNine)
open Terms (Models Crew Tools rings elevens atRoots)

/-- The engine e has the chain, the digits and the middle digits of p, and each place reads the line that the code gives it. -/
structure Cuts (p : Profile) (e : Engine) : Prop where
  chain : ReadsAs e (chain p.cores)
  sizes : e.f = f p ∧ e.b = p.cores.block_digits.val ∧ e.cuts.sum = p.cores.middle.val
  line : ∀ i, (e.seat i).2.val = i.val % block p.cores / groups p.cores (block p.cores)

/-- **Each row is an instance.** Its chain meets the premises of Lemma 3 on cores and serves a profile of the model, whose lift under the engine's rule lies in the windows of the
code and whose deviations are those of the code's chains. The groups are left open, and at three rows they cannot be the code's (Crossed).
In the proof each place has a group of dealt values and a block of its own. -/
def Instances : Prop := ∀ p x, Row p → IsNoise x p → ∃ e π, Cuts p e ∧ e.Ok π.r π.r₂ ∧ e.Serves π ∧ Models p (e.onto π) ∧ π.dev = (chains x).dev

/-- **The bound on messages at the numbers of the code,** for each row, at both ends. -/
def Bounded : Prop := ∀ p x π (M : Tools p π) (C C' : Finset π.Party) (N : Counts) (h h' m : ℕ) (E : End), Row p → IsNoise x p → Models p π →
  π.dev = (chains x).dev → C ⊆ C' → #C' = π.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → E.Ok →
  (p.kind = .Second → ∀ A : Opened → MoulinCores.Wire.Player (rings M elevens) (Bytes × Sig), (∀ w, (A w).Calls h h' m) →
    Pr (MoulinCores.Wire.gameShown (chains x).draw C C' N A) ≤ endBound N ((h' + m) * bits 252) (h + 132 * m + 64)
      (E.advantage (forger N C (MoulinCores.Wire.translate C C' N (MoulinCores.Wire.moving roundings (feigning A)))))) ∧
  (p.kind = .First → ∀ A : Opened → MoulinCores.Wire.First.Player (rings M atRoots) (Bytes × Sig), (∀ w, (A w).Calls h h' m) →
    Pr (MoulinCores.Wire.First.gameShown (fun _ => univ) (chains x).draw C C' N A) ≤ endBound N ((h' + 4 * m) * bits 252) (h + 68 * m + 64)
      (E.advantage (forger N C (MoulinCores.Wire.First.translate (fun _ => univ) C C' N (MoulinCores.Wire.First.moving roundings (feigning A))))))

/-- **The two witnesses on the engine have the numbers of the code,** at 17 of 25 and 5 of 9 in two stages: profile, chain, chains of the noise and the order of dealers, at 17 of 25
also the slot of each place, and at 5 of 9 the group of each place. -/
def OnPrinted : Prop := ∀ p x, Row p → IsNoise x p → stages p = 2 →
  (T p = 17 → Models p Printed.printed ∧ Cuts p Printed.twenty ∧ chains x = MoulinCores.Run.Witness.chains ∧
    (∀ a i, (MoulinCores.Run.Printed.frame.groupSlot a (Printed.twenty.seat i).1).val = slotOf p.cores 768 (i.val % 768)) ∧
    ∀ c S τ, Crew p (π := Printed.printed) c S → (List.ofFn fun d => (MoulinCores.Run.Printed.order' c τ d).val) = order p S τ.val) ∧
  (N p = 9 → Models p PrintedFirst.printed ∧ Cuts p PrintedFirst.onNine ∧ chains x = MoulinCores.Run.PrintedFirst.chains ∧
    (∀ i, (PrintedFirst.onNine.seat i).1.val = i.val / 768 * 256 + i.val % 768 % groups p.cores 768) ∧
    ∀ c S τ, Crew p (π := PrintedFirst.printed) c S → (List.ofFn fun d => (MoulinCores.Run.PrintedFirst.order' c τ d).val) = order p S τ.val)

end Refine.Serac
