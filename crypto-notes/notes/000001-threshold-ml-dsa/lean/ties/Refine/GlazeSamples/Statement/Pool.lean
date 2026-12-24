import Refine.GlazeSamples.Statement.Steps
import Refine.GlazeSamples.Statement.Prover
import Refine.GlazeLasting.Statement.Coin
import Refine.GlazeLasting.Statement.Group
import Refine.GlazeLasting.Statement.Channel
import Rust.GlazeSamplesMember.Funs
import Refine.GlazeLasting.Statement.Pool
/-! # The member, the numbers of a row and the node of a block (sections 4 and 8 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples GlazeLasting Classical
open Common (Bytes)
open Mldsa (read)
open Glaze (cshake stream)
open GlazeJoined (Setting setting)

/-- The numbers of the row that the proof reads. -/
def rowOf (Γ : Setting) : Score.Numbers := ⟨Γ.row.m0, Γ.row.m1, Γ.row.b, Γ.row.C, Γ.row.slack, Γ.S.P.tau⟩
/-- The node of a block, on its name and the root over its leaves. -/
def nodeOf (ctx root : Bytes) : Bytes := read (stream cshake "glaze-samples/node" [ctx, root]) 0 48
/-- **Member::of** gives the member of the text on a built group in the plain form, and refuses each group in another form where the call serves returns. -/
def Members [Ext] : Prop :=
  (∀ g A Φ (K : glaze_joined.keys.Key) ν, Built g A Φ → g.row.form = glaze_joined.form.Form.PLAIN →
    member.of g K ⦃ r => Alike IsMember r (Member.of (setting g A Φ) (GlazeJoined.keyWith K ν)) ⦄) ∧
  ∀ g (K : glaze_joined.keys.Key) b, K.serves g = .ok b → g.row.form ≠ glaze_joined.form.Form.PLAIN → member.of g K = .ok (.Err .Task)

end Refine.GlazeSamples.Pool
