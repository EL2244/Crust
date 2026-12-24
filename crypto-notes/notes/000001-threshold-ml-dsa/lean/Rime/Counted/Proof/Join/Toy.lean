import Rime.Counted.Proof.Chain.All
noncomputable section
namespace Rime.Counted.Join
open Rime
def toy (ρ : Row) (h : 0 < ρ.n ∧ ρ.t - 1 ≤ ρ.n) : Caps where
  ρ := ρ
  W₀ := Encoding.strings ρ.n h.1 0 0
  k := ⟨fun _ => (0, 0), fun _ => true, fun _ _ => (0, 0), fun _ _ => 0⟩
  suite := 0
  S := ⟨fun _ => pure 0, fun _ _ _ _ => pure none, fun _ _ _ _ => pure false⟩
  U := let e := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simpa using h.2)
   ⟨e.choose, e.choose_spec.2⟩
  dl := ⟨0, h.1⟩
  weak := true
  N := 0
  B := 0
  b := 0
  lam := 0
  tries := 0
  q := 0
  ε := 0
def onRow (n : Caps → Nums) (ρ : Row) : Nums :=
  if h : 0 < ρ.n ∧ ρ.t - 1 ≤ ρ.n then n (toy ρ h) else n (toy ⟨1, 1, .uniform, 0, 0, 0, 0, 0, 0, 0, 0⟩ (by decide))
theorem parts_at {c : Row → ℕ → ℕ → ℕ} (n : Caps → Nums) (same : ∀ (x : Caps) h, n (toy x.ρ h) = n x)
    (P : ∀ x D, Hyps x D → Proved x (n x)) (C : ∀ ρ ∈ Rime.rows, Checked (c ρ) (onRow n ρ)) : Parts c :=
  parts_of (onRow n) (fun x D H => by
    have h : 0 < x.ρ.n ∧ x.ρ.t - 1 ≤ x.ρ.n := (by decide : ∀ ρ ∈ Rime.rows, 0 < ρ.n ∧ ρ.t - 1 ≤ ρ.n) _ H.row
    rw [onRow, dif_pos h, same]; exact P x D H) C
end Rime.Counted.Join
