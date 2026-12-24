import MoulinMajority.Strong.Marks.Counts.Proof
/-! # The theorems -/
namespace MoulinMajority.Strong.Marks
theorem joint : Joint := fun _ A ok => beyond_le ok A
theorem implies_count : ImpliesCount := counts
theorem joint_on_bytes : JointOnBytes := on_bytes
theorem one_pick : OnePick := fun _ A ok => twice_le ok A
end MoulinMajority.Strong.Marks
