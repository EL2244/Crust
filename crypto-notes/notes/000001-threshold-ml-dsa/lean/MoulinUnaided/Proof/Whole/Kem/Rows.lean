import MoulinUnaided.Proof.Whole.Kem.RowsCount
import MoulinUnaided.Whole.Pairwise.Kem
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset Function
open Common (Layer)
open Common.Hop (Weigh lower)
open Common.Hop (calls_each calls_via calls_add)
variable {α β γ ι D I Q Q₀ Q' : Type} {R : Q → Type} {R' : Q' → Type}
  {k n c : ℕ}

theorem weigh_map {Z : Type} {V : Z → Type} {o' : Q' → Bool} (g : β → γ) {p : Prog (Q' ⊕ Z) (Two R' V) β}
    (h : Weigh o' k p n) : Weigh o' k (g <$> p) n := Hop.Pass.weigh_bind (m' := 0) h fun _ => trivial
theorem spends_lower {Z : Type} {V : Z → Type} {m : Z → Bool} {P : β → ℕ → Prop} {p : Prog Z V β} (h : Law.Spends m p n P) :
    Law.Spends (Sum.elim (fun _ => false) m) (lower p) n P := by
  induction p generalizing n with
  | ret => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem calls_all [Fintype ι] {m : Q → Bool} {p : ι → Prog Q R β} (h : ∀ i, Law.Calls m (p i) n) :
    Law.Calls m (all p) (Fintype.card ι * n) := Law.calls_map.2 (calls_each fun _ => h _)
theorem calls_code {m : Q → Bool} {h : (s : Site) → Prog Q R (Val s)} (hh : ∀ s, Law.Calls m (h s) k) {p : Code β}
    (hp : Law.Calls (fun _ => true) p n) : Law.Calls m (p.via h) (k * n) := calls_via hp fun s => (mul_one k).symm ▸ hh s
variable {K : Kem} (hc : K.Costs c)
include hc
theorem calls_dec (hB : K.Blank) (y z) : Law.Calls (fun _ => true) (K.dec y z) (c * full z) := by
  unfold full
  split_ifs with h
  exacts [h ▸ hB.2 y, (mul_one c).symm ▸ hc.2.2 y z]

end MoulinUnaided.Whole.Pairwise.KemCode
