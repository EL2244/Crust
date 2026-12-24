import RobustTables.Statement.Coded.Sworn.Game
import RobustTables.Statement.Requests

/-! # Robust Frazil with accounts on finite data: the calls of the forger, counted by requests -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables Coded Coded.Sworn Firm

/-- **Accounts, answers and signatures add no call of the hash.** The forger of `CodedLattices` calls it at most `h + 1,088 r` times, for `r` requests for Commit, List or a later message. -/
def CodedRequests : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (μ : PMF Shift)
  (A : KeyShown → Player Y C (Bytes × Sig)) (h r : ℕ), (∀ w, Law.Calls Sum.isLeft (A w) h) →
  (∀ w, Law.Calls (fun | .inr (.move x _) => x.Requests | _ => false) (A w) r) →
  ∀ k, Law.Calls (fun _ => true) (forger C C' Q (reduce C C' Q ν μ fun w => unsworn C' (A w)) k) (h + 1088 * r)

end RobustTables
