import MoulinUnaided.Tries.Proof.One
/-! # The theorems on many tries of key generation -/
namespace MoulinUnaided.Tries
theorem one : Active.Tries.One := Active.Tries.one
theorem to_scheme : Active.Tries.ToScheme := Active.Tries.toScheme
theorem counts : Active.Tries.Counted := Active.Tries.counted
theorem secure : Active.Tries.Secure := Active.Tries.secure
theorem figure : Active.Tries.Figure := Active.Tries.figure
theorem lattices : Active.Tries.Lattices := Active.Tries.lattices_le
theorem passes : Active.Tries.Passes := Active.Tries.passes
theorem room : Active.Tries.Room := Active.Tries.room
end MoulinUnaided.Tries
