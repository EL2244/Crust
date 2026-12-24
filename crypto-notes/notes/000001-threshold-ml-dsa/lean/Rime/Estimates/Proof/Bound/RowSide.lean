import Rime.Estimates.Proof.Bound.Route
import Rime.Estimates.Proof.Bound.RowBase
noncomputable section
namespace Rime.Estimates.Bound
open Classical Function Shared.Games Common
section
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
theorem sends_on (tl : Tools) {L : Layer I R α I' R' α'} {o o' Inv m c ans} {data : L.σ → T} (r : L.Reads o o' data ans c)
    (s : L.Steps o (onBelow (!o' ·)) Inv m) {A N} (h : Sends o A N) : Sends o' (L.run A) (m * (N + 2)) :=
  (tl.passes _ _ _ _ _ _ _ _ L o o' c (tl.solves _ _ _ _ _ _ _ _ _ L o o' data ans c r).1).2.1 A _
    ((tl.owns _ _ _ _ _ _ _ _ L o _ A N h).1 Inv m s)
theorem Made.reads {L : Layer I R α I' R' α'} {o o' fits c w j adds ok} {data : L.σ → T} (h : Made L o o' data fits c w j adds ok) :
    ∃ ans, L.Reads o o' data ans c := let ⟨a, _, r, _⟩ := h; ⟨a, r⟩
end
theorem signer_steps (L : Scheme) {ι : Type} [Fintype ι] (i : ι) :
    (toSigner L i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  simp only [toSigner]; split
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem pair_steps (K : Kem) {ι : Type} [Fintype ι] (c n : ℕ) (i : ι) :
    (toPair K c n i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  obtain ⟨y, z, l, u, b⟩ := s
  cases x <;> simp only [toPair]
  · trivial
  · split_ifs <;> first | trivial | exact fun _ _ => trivial
  · split_ifs <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
theorem key_steps (F : Prf) {ι : Type} [Fintype ι] (i : ι) :
    (toKey F i).Steps (fun _ => false) (onBelow (!(fun _ => false) ·)) (fun _ => True) 1 := by
  refine ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩
  simp only [toKey]; split_ifs
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩, trivial]
theorem flat_rest (ρ : Row) (W : World ρ.n) : Flat (Rest.Masked.signer ρ W).law := fun u => by cases u <;> exact even fun _ => rfl
end Rime.Estimates.Bound
