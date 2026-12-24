import SeedEngine.Specified.Proof.CipherSizedJoin
import SeedEngine.Specified.Proof.CipherSizedNames
import SeedEngine.Specified.Proof.CipherSizedHeeds
import SeedEngine.Specified.Proof.CipherClosed
/-! The price of a cipher by the size of each batch, with no hypothesis left. -/
namespace SeedEngine.Specified.Proof

theorem bySize : BySize := fun _ _ _ _ _ T X I L N _ _ p _ _ opens Z C A _ _ _ _ _ h hh =>
  sizes_near X L T I N opens Z C A fun U hU =>
    let ⟨a, b, c⟩ := sized_few T X I opens Z C p h hU
    marked_blocks X L inBlocksRead N p.rare (sized_heeds T X I opens Z C p h.2.2.2 _) a b c (hh U hU)

theorem wholeSize : WholeSize := wholeSize_of onStep bySize Setup.fromFresh dealtFresh

end SeedEngine.Specified.Proof
