import Sylvanite.Proof.Math.Passwords.HardenStrayLogic
/-! A lemma on `settle` for a session whose request the functionality has already answered. -/
namespace Sylvanite.Pw.Harden.Stray
open Final Final.Uc Final.Model Sylvanite.Comp

variable (f : Bytes → Block) (F : ℕ → Bytes → Bytes → Bytes) (hard : Stretch → Bytes → Bytes → Bytes)

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {Leak α : Type} {M : Model Bytes H} (S : Scheme Bytes H Leak)
  (X : Uc.Simulator M (ef.world ob blank) Leak) (ver : Bool) (π : Par) (ω : Fns O fun _ : Empty => Unit)

omit [Fintype O] [Nonempty O] in
theorem settle_served (pre ver) {f : Uc.Fn} {z : Session} {r i v} (ho : f.keys.idxOf? (some z.ref) = some i)
    (ha : ((i, z.tag, z.req), r) ∈ f.answers) :
    f.settle pre ver z r v = some (z.inputs.map fun _ => .own i, f) := by
  have hv : f.served pre i z.tag (pre z.req) := List.any_eq_true.2 ⟨_, ha, by simp⟩
  simp [Uc.Fn.settle, Uc.Fn.owner, Uc.Fn.index, ho, ha, hv, guard]

end Sylvanite.Pw.Harden.Stray
