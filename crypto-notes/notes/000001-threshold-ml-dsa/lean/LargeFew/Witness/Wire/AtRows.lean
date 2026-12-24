import LargeFew.Witness.Wire.Signs
import LargeFew.Witness.Wire.Rings
import MoulinTables.Witness.Steady

/-! # Both runs on messages at the printed rows -/
noncomputable section
namespace LargeFew.Witness
open Common Common.KeyOnly Finset Function Classical LargeFew.Wire
open MoulinCores (Valid)

/-- For some rings, stock key, hash, request on all holders and message, under all functions for the tables: the honest coordinator signs at some end, and beside T corrupt
signers and f corrupt helpers the script forges at some end. -/
def Played (p : Profile) : Prop := ∃ (R : Rings p) (C : Finset p.Helper) (key : Key) (H : Bytes → Out) (x : p.Req) (ν : Named R) (g o : Fin p.most) (s : Slot R) (msg : Bytes) (Q : ℕ),
  R.Ok ∧ #C = p.f ∧ key.2 ∈ Stock.key.support ∧ x.helpers = univ ∧ ∀ G,
    (∃ r ∈ (played H G ∅ C ∅ Q key (coordinate x ν g o s msg) {}).support, ∃ σ ∈ r.1, Valid H key.pub.pk msg σ) ∧
    ∃ r ∈ (played H G C C x.signers Q key (theft C x ν s msg) {}).support, (∃ σ ∈ r.1, Valid H key.pub.pk msg σ) ∧ r.2.book.key ≠ none ∧ msg ∉ r.2.book.signed
theorem played_of {p : Profile} {w s ℓ κ : ℕ} (h : MetOnMessages p w s ℓ κ) (hT : p.T ≤ p.N') : Played p := by
  obtain ⟨⟨ok, -, rank, -, fit⟩, R, -, rings, C, Cs, -, fine, -⟩ := h
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset p.Signer)) (by simpa using hT)
  obtain ⟨x, fits, -, all, -, ⟨g, o⟩, pair⟩ := fit S hS
  obtain ⟨H, key, m, -, -, c, a, b, h1, h2, -, st, -⟩ := MoulinTables.Witness.steady_met
  obtain ⟨k₁, k₂⟩ := rings.slots _ _ fits.1.2
  have few : #(∅ : Finset p.Signer) < p.T := (Nat.zero_le _).trans_lt fine.few
  let y : p.Req := { x with salt := fun _ => 1 }
  exact ⟨R, C, key, H, y, ⟨fun _ => {}, fun _ => {}, fun _ => ⟨0, 0, 0, 0, 0, 0⟩⟩, g, o, ⟨0, k₁.trans k₂⟩, m, _, rings, fine.card, a, all, fun G =>
    ⟨signsOnMessages ⟨ok, rings, empty_subset _, fine.card, few⟩ rank (x := y) fits le_rfl (fun _ _ => rfl) _ pair (by exact k₁) b h1 h2 (st.2 0 ▸ st.1),
      theft_wins ⟨ok, rings, subset_rfl, fine.card, few⟩ (x := y) fits le_rfl subset_rfl _ (by exact k₁) b h1 h2 m⟩⟩
/-- **At 9 of 25, 17 of 50, 34 of 100 and 67 of 200 inside,** in both forms of lists. -/
theorem played_inside : ∀ y ∈ ringed, ∀ chain : Bool, ∃ p : Profile, p.N = y.1.N ∧ p.f = y.1.f ∧ p.N' = y.1.N ∧ p.T = y.1.f + 1 ∧ p.chain = chain ∧ Played p := by
  intro y hy chain
  obtain ⟨p, a, b, c, d, -, -, -, e, -, m⟩ := inside_wire y hy 256 1 chain le_rfl le_rfl
  obtain ⟨⟨k, u, -⟩, -⟩ := ringed_ok y hy
  exact ⟨p, a, b, c, d, e, played_of m (by omega)⟩

end LargeFew.Witness
