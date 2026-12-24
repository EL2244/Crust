import Cost.Statement.Machine
import MoulinMajority.Model.Bytes.ManyKeys
/-! # Majority Moulin: codes of the values that the adversary sends and names

Each value is coded as a tuple of numbers and byte strings, with a number in front that names its kind. The codes are
one to one and compute nothing. -/
open Common Cost MoulinMajority.ManyKeys
noncomputable section
namespace MoulinMajority.Counted.Programs
open Shared.Games Moulin.Proof MoulinMajority
open Cost.Data (code)
variable {G : Setup}
instance : Data Moulin.Proof.Class := ⟨fun | .c32 => .num 0 | .c128 => .num 1⟩
instance : Data Sig := ⟨fun σ => code (σ.ct, σ.z, σ.h)⟩
instance : Data Win := ⟨fun
  | .forged n m σ => code (0, n, m, σ) | .key n s => code (1, n, s) | .shareModP n x => code (2, n, x) | .shareModQ n y => code (3, n, y)⟩
instance : Data Box.Ora := ⟨fun | .h y => code (0, y) | .a rho => code (1, rho) | .tie sid ω => code (2, sid, ω)⟩
instance : Data Fun := ⟨fun | .hash y => code (0, y) | .g w y => code (1, w, y) | .prf key w y => code (2, key, w, y)⟩
instance : Data (ByteMove G) := ⟨fun
  | .ora z => code (0, z) | .fn f => code (1, f) | .committee ρ y => code (2, ρ, y)
  | .outside h ct y i j low high => code (3, h, ct, y, i, j, low, high) | .start j y => code (4, j, y)
  | .reply c y y' => code (5, c, y, y') | .abort c => code (6, c) | .sign c y => code (7, c, y) | .hedge y n => code (8, y, n)
  | .refused c o => code (14, c, o)⟩
instance : Data Empty := ⟨(·.elim)⟩
variable (k : Kit G)
instance : Data (Hosts k → Bytes) := ⟨fun y => code fun h => if e : k.host h = h then y ⟨h, e⟩ else []⟩
instance : Data (ManyKeys.Ask (Hosts k)) := ⟨fun | .enc i => code (0, i.1) | .dec i ct => code (1, i.1, ct)⟩
instance : ∀ z : ManyKeys.Ask (Hosts k), Data z.Reply := fun z => by cases z <;> infer_instance
end MoulinMajority.Counted.Programs
