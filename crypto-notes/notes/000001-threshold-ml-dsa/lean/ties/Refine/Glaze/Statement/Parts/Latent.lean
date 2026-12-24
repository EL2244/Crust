import Refine.Glaze.Statement.Parts.Normal
import Refine.Glaze.Statement.Parts.Rotation
import Refine.GlazeProof.Statement.Sound
/-! # The direction, the shell and the latent, as integer programs (section 6 of specs/glaze.md) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives read intProduct par)

namespace Sample
/-- The direction of normal values z, with 80 bits after the point: the norm at 112 bits, its inverse at 120 bits, and each
product rounded once. The inverse is 2^232 over the norm unless |z| is below 2^-7 + 2^-112. -/
def direction (z : List ℤ) : List ℤ :=
  let inverse := (longDiv (2 ^ 104) 0 (Nat.sqrt ((sq z).toNat * 2 ^ 64)) : ℤ).bmod (2 ^ 128)
  z.map fun x => rounded (x * inverse) 120
/-- Before the toss: a direction from 257 normal values, its rounding to 12 bits, and two indices from 8 bytes each. -/
def fix (f : Flow) (i : ℕ) : Option (Fixed × ℕ) := (draws (Normal.standard f) 257 i).map fun (z, j) =>
  (⟨direction z, (direction z).map (roundedUp · 68), number (read f j 8) % 32, number (read f (j + 8) 8) % 32⟩, j + 16)
/-- The shell that the indices name after their shifts. -/
def shell (j j' : ℕ) (s : ℕ × ℕ) : ℕ := if (j + s.1) % 32 < 31 then (j + s.1) % 32 else 31 + (j' + s.2) % 32
/-- After the toss: the radius in its shell, and g = rho O a^ for the direction a^, with each product rounded once. -/
def latent (x : Fixed) (s : ℕ × ℕ) (r : Rot) (f : Flow) (i : ℕ) : Latent × ℕ :=
  let rho := Normal.radius (shell x.j x.j' s) f i
  (⟨shell x.j x.j' s, rho, (Rotation.apply r x.direction).map fun v => rounded (rho * v) 64⟩, i + 16)
end Sample

/-- **latent::fix** computes fix on each stream, and never panics. Its values lie in the range, and it reads at least 24 bytes
for each normal value. -/
def Fixes : Prop :=
  (∀ d f i, Gives d f i → Runs (latent.fix d) (Sample.fix f i) fun r y => fixedOf r.1 = y.1 ∧ Gives r.2 f y.2) ∧
  ∀ f i, ∀ y ∈ Sample.fix f i, ranges.fixed y.1 ∧ i + 257 * 24 + 16 ≤ y.2
/-- **The direction is z / |z|** within 2^-81 + 2^-114 in each entry, if |z| is at least 6 and no entry passes 16. -/
def Directs : Prop := ∀ z : List ℤ, z.length = 257 → (∀ x ∈ z, |x| < 2 ^ 84) → (6 * 2 ^ 80) ^ 2 ≤ sq z →
  ∀ i < 257, |((Sample.direction z)[i]! : ℤ) / 2 ^ 80 - (z[i]! : ℤ) / √(sq z)| ≤ 1 / 2 ^ 81 + 1 / 2 ^ 114
/-- **latent::shell** gives the shell that the argument's relation reads, which is below 63. -/
def Shells : Prop :=
  (∀ (x : latent.Fixed) (s : latent.Toss), x.j.val < 32 → x.j2.val < 32 → s.shift.val < 32 → s.shift2.val < 32 →
    latent.shell x s ⦃ r => r.val = Sample.shell x.j.val x.j2.val (s.shift.val, s.shift2.val) ∧ r.val < 63 ⦄) ∧
  ∀ s w, Argument.shellOf s w =
    Sample.shell (w (Argument.tail 0)).val (w (Argument.tail 1)).val (s.shifts.getD 0 0, s.shifts.getD 1 0)
/-- **latent::draw** returns the latent for all values in range, and the latent lies in its range. Each entry of g is rho
times the entry of the rotated direction within 2^-81. -/
def DrawsLatent : Prop :=
  (∀ d f i x (s : latent.Toss) r, Gives d f i → ranges.fixed (fixedOf x) → ranges.rotation (rotOf r) → s.shift.val < 32 →
    s.shift2.val < 32 → latent.draw d x s r ⦃ y d' =>
      (latentOf y, i + 16) = Sample.latent (fixedOf x) (s.shift.val, s.shift2.val) (rotOf r) f i ∧ Gives d' f (i + 16) ⦄) ∧
  ∀ x s r f i, ranges.fixed x → ranges.rotation r → let y := (Sample.latent x s r f i).1
    ranges.latent y ∧ ∀ t < 257,
      |(y.g[t]! : ℤ) / 2 ^ 80 - y.rho / 2 ^ 64 * (((Rotation.apply r x.direction)[t]! : ℤ) / 2 ^ 80 : ℝ)| ≤ 1 / 2 ^ 81

end Refine.Glaze
