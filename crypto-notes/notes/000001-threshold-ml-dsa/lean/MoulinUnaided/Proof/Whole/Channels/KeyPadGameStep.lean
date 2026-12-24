import MoulinUnaided.Proof.Whole.Channels.KeyPlan
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
variable {G : Moulin.Engine.Setup} {T : Kinds} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}

variable (g) in
structure Rise (z z' : B.sight.St) : Prop where
  root : ∀ d w, g.root z d = some w → g.root z' d = some w
  logged : ∀ i n d x, B.sight.logged z i n d x → B.sight.logged z' i n d x
  sealed : ∀ i d x j, B.sight.logged z i (.inl .one) d x → B.sight.sealed z'.2 d i j = B.sight.sealed z.2 d i j
theorem Ghost.Grows.rise {z z' : B.sight.St} (h : g.Grows z z') : Rise g z z' := ⟨h.root, h.logged, h.sealed⟩

end MoulinUnaided.Whole.Pairwise
