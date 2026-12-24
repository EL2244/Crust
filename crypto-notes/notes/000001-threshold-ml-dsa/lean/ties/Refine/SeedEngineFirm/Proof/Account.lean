import Refine.SeedEngineFirm.Proof.Account.Prover
import Refine.SeedEngineFirm.Proof.Account.Total
import Refine.SeedEngineFirm.Proof.Account.Decide
import Refine.SeedEngineFirm.Proof.Certificate
import Refine.SeedEngineFirm.Proof.Probe
import Refine.SeedEngineFirm.Proof.Sheet
import Refine.SeedEngineFirm.Proof.Prove.Book
import Refine.SeedEngineFirm.Proof.Prove.Piles
/-! # The claims of Statement.Account -/
namespace Refine.SeedEngineFirm.Proof

theorem proves_holds : Proves := Account.proves_of piled_holds books_holds masks_holds signers_holds
theorem summaries_holds : Summaries := fun W _ _ kid case x hr =>
  ⟨fun _ _ _ ha room hj hy => Account.summarize_spec W rosters_holds hr kid case x piled_holds books_holds ha room hj hy,
    Account.signed_spec W rosters_holds hr kid case x, Account.marks_spec W x certifies_holds,
    fun X _ hX _ _ _ _ ha on hj hy => Account.answer_spec W piled_holds rosters_holds books_holds masks_holds hr kid case x X hX ha on hj hy⟩
theorem total_holds : Total := Account.total
theorem decides_holds : Decides := Decide.decides

end Refine.SeedEngineFirm.Proof
