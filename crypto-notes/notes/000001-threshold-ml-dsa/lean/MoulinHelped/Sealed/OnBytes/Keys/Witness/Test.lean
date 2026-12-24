import MoulinHelped.Sealed.OnBytes.Keys.Witness.TestProof
/-! # The control on the tag test -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
theorem needs_test : NeedsTest := Seen.needsTest
end MoulinHelped.Sealed.OnBytes.Keys.Making
