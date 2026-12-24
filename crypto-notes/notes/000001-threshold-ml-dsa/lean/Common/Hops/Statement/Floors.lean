import Common.Hops.Statement.Reduction
/-! # What the numbers of a reduction count

Designs state `Reduction` as a conclusion, so a looser count in it breaks no proof. This control reads the counts back for classical programs. -/
noncomputable section
namespace Common.Hop
/-- An answer to an oracle call makes at most `k` calls. Around a program with `N` messages, the layer makes at most `w (N + 2)` calls of its own. -/
def Floors : Prop := ∀ (I Q α I' Q' α' T : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' F (data : L.σ → T) fits ans kinds k w c,
  Reduction L o o' F data fits ans kinds k w c → let m := Sum.elim o' fun _ : L.Z => true
  (∀ x s, o x → Law.Calls m (L.host x s) k) ∧ ∀ p h N, (∀ i, Law.Calls o (p i) h) → Sends o p N → L.Own o m p (w * (N + 2))
end Common.Hop
