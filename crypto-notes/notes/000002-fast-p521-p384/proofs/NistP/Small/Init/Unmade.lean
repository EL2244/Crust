import NistP.Small.Init.Sound
import NistP.Small.Text.Mulx384Plain
import NistP.Small.Text.Neon384Plain
import NistP.Kernel.For.Chain
/-! # fastp_init with bits that name no curve -/
namespace NistP.Small.Init
open NistP.Small.Text
set_option maxRecDepth 20000

def cases : List (ℤ × ℕ) := [(0, 0), (256, 3), (383, 2), (385, 4), (520, 34), (522, 0), (-1, 4095), (2147483647, 1)]

/-- STATUS: for these values of bits fastp_init fails whatever the storage held, all functions refuse what it leaves, and keys and peers get the stamp 0 (x86-64 and AArch64, with assembly). -/
theorem unmade_refused : ∀ c ∈ cases, Fails (written_on% cases (fun c => Text.Mulx384.plain (unmade c.1 c.2)) c) unmadeSum refusals ∧ Fails (written_on% cases (fun c => Text.Neon384.plain (unmade c.1 c.2)) c) unmadeSum refusals := fun c h =>
  ⟨fails_walks ((show ∀ c ∈ cases, Walks (written_on% cases (fun c => Text.Mulx384.plain (unmade c.1 c.2)) c) rules [] unmadeSum (keeps refusals) by each_way [[[]]] (fun _ => Plot.outsRope)) c h),
   fails_walks ((show ∀ c ∈ cases, Walks (written_on% cases (fun c => Text.Neon384.plain (unmade c.1 c.2)) c) rules [] unmadeSum (keeps refusals) by each_way [[[]]] (fun _ => Plot.outsRope)) c h)⟩

end NistP.Small.Init
