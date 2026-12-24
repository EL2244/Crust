import OutsideTables.Main
import OutsideTables.Work.Proof.Whole
import OutsideTables.Work.Proof.Requests
import OutsideTables.Work.Proof.Published
import MoulinTables.Proof.Published

/-! # Frazil for outside signers, in one count of work: the theorems -/
namespace OutsideTables.Work.Main

theorem requestCalls : RequestCalls := Work.requestCalls
theorem inWork : InWork := Work.inWork OutsideTables.Main.deploys OutsideTables.Main.toLattices
theorem toPublished : ToPublished := Work.toPublished OutsideTables.Main.deploys OutsideTables.Main.joinedOnEngine requestCalls MoulinTables.toPublished

end OutsideTables.Work.Main
