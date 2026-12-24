import Refine.Rime.Proof.Bound
import Refine.Rime.Statement.Bodies
import Refine.Rime.Witness.Outside
import Fips204.Main
/-! # The premises of the bounds, but for GivesUp, hold with the bodies of F and ML-DSA-87 -/
noncomputable section
namespace Rime.Tie.Witness
open Classical Function Common Fips204 Refine.Mldsa
/-- The premise sound holds at ML-DSA-87 as the crate bounds it. -/
theorem stock_sound (φ : Fns) (y : Key) (c m : Bytes) (r : Key) (s : B 4627) (h : φ.stock.sign y c m r = some s) :
    φ.stock.verify (φ.stock.pub y) c m s = true := by
  simp only [Fns.stock] at h ⊢
  cases e : keyGen ml87 real used y.bytes with
  | none => rw [e] at h; cases h
  | some x =>
    obtain ⟨pk, sk⟩ := x
    rw [e] at h
    have C := Fips204.Main.correct ml87 (.inr (.inr rfl)) real used pk sk
    obtain ⟨lp, ls, pr⟩ := C.1 _ e
    simp only [Option.bind_some, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.join_eq_some_iff] at h
    obtain ⟨fit, z, hz, rfl⟩ := h
    have v := ((C.2 ls pr m r.bytes c [] z).2.2.1) hz
    have lz : z.length = 4627 := by
      by_contra n
      have l87 : ml87.sigLen = 4627 := congrArg (·.2.2) Fips204.Main.lengths.2.2
      unfold Fips204.verify Fips204.verifyInternal Fips204.verifyMu at v
      split at v
      · cases v
      · rw [if_pos (.inr (by rw [l87]; exact n))] at v; cases v
    have lp' : pk.length = 2592 := lp.trans (congrArg (·.1) Fips204.Main.lengths.2.2)
    simp only [Option.elim, B.bytes, Rust.ofFn_fix _ _ lz, Rust.ofFn_fix _ _ lp', decide_eq_true_eq]
    exact ⟨fit, v⟩
variable [Form]
/-- In each mode, at each row of 3 of 5, of which there is one at least, with two corrupt parties and 2^64 sessions, the premises of Bounded, but for GivesUp, hold with the
translated bodies of KMACXOF256 and ML-DSA-87. -/
def Stocked : Prop := (∃ ρ ∈ served, ρ.t = 3 ∧ ρ.n = 5) ∧ ∀ φ : Fns, ∀ ρ ∈ served, ρ.t = 3 → ρ.n = 5 →
  ∃ (κ : Caps ρ.n) (X : Tables φ.stock κ → rime.Ext), ∃ U i,
  κ.C.card = 2 ∧ (∀ g, Computes (X := keyed (X g)) φ.stock g.oracles) ∧
  Premises (W := φ.stock.world κ) U i (wire φ.stock κ) ⟨0, 3, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64⟩ ∧ Capped (φ.stock.world κ)
theorem bodies_at (hB : Bodies) (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (O : Oracles φ.stock κ) : ∃ X, Computes (X := keyed X) φ.stock O := by
  obtain ⟨a, b⟩ := O
  exact ⟨_, (hB _ φ κ ⟨a, b⟩ (outside_computes φ ⟨a, b⟩)).1⟩
set_option maxRecDepth 20000 in
theorem stocked (hB : Bodies) : Stocked := by
  obtain ⟨ρ, hρ, e⟩ : ∃ ρ ∈ listed, ρ.t = 3 ∧ ρ.n = 5 := by unfold listed; split <;> decide
  refine ⟨⟨ρ, listed_served hρ, e⟩, fun φ ⟨t, n, a, b, c, d, e, f, g, h, i⟩ _ ht hn => ?_⟩
  obtain rfl : t = 3 := ht
  obtain rfl : n = 5 := hn
  let κ : Caps (Row.n ⟨3, 5, a, b, c, d, e, f, g, h, i⟩) := ⟨({0, 1} : Finset (Fin 5)), (2 : Fin 5), 1, 3, 2 ^ 70, 2 ^ 68, 2 ^ 64⟩
  choose X hX using fun g : Tables φ.stock κ => bodies_at hB φ κ g.oracles
  have p := premises φ.stock κ ⟨({0, 1} : Finset (Fin 5)), rfl⟩ (2 : Fin 5) ⟨0, 3, 1, 2 ^ 69 - 1, 2 ^ 68, 2 ^ 64⟩
    (show (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)) by decide) (Finset.Subset.refl _)
    (by show (List.finRange 5).find? (· ∉ ({0, 1} : Finset (Fin 5))) = some 2; decide) (stock_sound φ) (by simp [κ]) (by simp [κ])
  exact ⟨κ, X, _, _, rfl, hX, p, by constructor <;> simp [κ]⟩
end Rime.Tie.Witness
