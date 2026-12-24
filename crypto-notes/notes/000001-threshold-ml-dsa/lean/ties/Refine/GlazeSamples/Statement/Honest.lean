import Refine.GlazeSamples.Statement.Tags
import Refine.GlazeSamples.Statement.Bytes
/-! # An honest column (section 3 of specs/glaze-lasting-samples.md) -/
namespace Refine.GlazeSamples.Tags

/-- **Key = tag + digit × value on what Commit gives**, under the counter of the chunk, for d of size 1,024 at most, at each place where [lk] = d [os] - [lt] and d er - dt lies within wd.
The noise and the dither at the other places are free. -/
def Honest : Prop := ∀ k, k = onP ∨ k = onQ → ∀ n (os er lt dt lk : ℕ → ℤ) (w : ℕ → ZMod k.p) (d : ℤ), |d| ≤ 1024 → ∀ v < n,
  lk v ≡ d * os v - lt v [ZMOD Q2] → |d * er v - dt v| ≤ 47 * 10 ^ 9 → let c v := Packed.committed k (os v) (w v) (er v)
  let t := counter k n (fun v => lt v + dt v) (fun v => (c v).2) (v / 28)
  key k d (c v).1 (lk v) t = tag k (lt v + dt v) t + d * w v

end Refine.GlazeSamples.Tags
