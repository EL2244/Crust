import SeedEngine.Specified.Proof.CipherJoin
import SeedEngine.Specified.Proof.CipherSwitch
import SeedEngine.Specified.Proof.CipherHybrid
import SeedEngine.Specified.Proof.CipherNames
import SeedEngine.Specified.Proof.CipherHeeds
import SeedEngine.Specified.Proof.JoinClosed
/-! The price of a cipher by the blocks that are read, with no hypothesis left. -/
namespace SeedEngine.Specified.Proof

theorem inBlocksRead : InBlocksRead := inBlocksRead_of switch

theorem byBlocks : ByBlocks := fun _ _ _ _ _ T X I L N _ _ p _ _ opens Z C A _ _ _ h =>
  blocks_near T X I L N opens Z C A inBlocksRead p.rare (table_heeds T X I opens Z C p h.2.2) (fun _ => table_few T X I opens Z C p h)
    (table_none T X I opens Z C A)

theorem wholeBlocks : WholeBlocks := wholeBlocks_of onStep byBlocks Setup.fromFresh dealtFresh

end SeedEngine.Specified.Proof
