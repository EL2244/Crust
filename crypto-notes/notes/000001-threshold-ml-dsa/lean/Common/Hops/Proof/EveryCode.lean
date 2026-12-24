import Common.Hops.Proof.Reduction
/-! # The general circuit keeps its counts on all codes -/
noncomputable section
namespace Common.Hop.EveryCode
open Common Common.Hop Classical Function Quantum Quantum.Lifting
variable {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type}
theorem caps_cut {S : Regs} {t : Tree S Q R α} {ok q d} (c : Q → Bool) (a : α) (n : ℕ) (u : t.Caps (fun _ => false) ok q d 0) :
    (t.cut c a n).Caps c ok q d n := by
  induction t generalizing q d n with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b n (u b hb)
  | ask x k ih =>
    unfold Tree.cut
    cases hc : c x
    · exact ⟨by simp [hc], fun r => by simpa [hc] using ih r n (u.2 r)⟩
    · by_cases h0 : n = 0
      · simp only [h0, if_true]; trivial
      · simp only [h0, if_true, if_false]
        exact ⟨by simp [hc]; omega, fun r => by simpa [hc] using ih r (n - 1) (u.2 r)⟩
  | act m op k ih => exact ⟨u.1, fun i => ih i n (u.2 i)⟩
  | layer l f k ih => exact ⟨u.1, u.2.1, u.2.2.1, ih n u.2.2.2⟩
/-- The core keeps the counts at each n, for each pointwise layer. -/
theorem core_any (L : Layer I R α I' R' α') {o o' k} (A : Quantum.Attacker I Q R α) {q d h}
    (hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) k L.host) (hA : A.Caps o 1 q d h) (b : α') (n : ℕ) :
    (core L o' A b n).Meets (Sum.elim o' fun _ => true) (Law.Plain (Sum.elim o' fun _ => true) · k) q d n :=
  ⟨hA.1, fun j => caps_cut _ b n (caps_after_none fun y => caps_serve L.last (hA.2 y.1)
    (fun g t u => (Quantum.plain_served hp u t).mono (one_mul _).le) y.2)⟩
/-- On each finite group and one-to-one codes, the circuit keeps the counts 2 k q, 2 k d and n, and acts as the core. -/
theorem general_any (L : Layer I R α I' R' α') {o o' k} (A : Quantum.Attacker I Q R α) {q d h}
    (hp : Law.Pointwise o (Sum.elim o' fun _ : L.Z => true) k L.host) (hA : A.Caps o 1 q d h) (b : α') (n : ℕ)
    (V : Type) [Fintype V] [AddCommGroup V] (code : (γ : Type) → γ → V) (side : (z : L.Z) → L.V z → V)
    (hc : Codes o' R' code) (hs : ∀ z, Injective (side z)) :
    let C := general L o' A b n k (codes (fun y => code (R' y)) side)
    C.Usual (Sum.elim o' fun _ => true) (codes (fun y => code (R' y)) side) (2 * k * q) (2 * k * d) n ∧
      ∀ i, SameOnTables o' (aside L.ν ((core L o' A b n).shadow i)) (aside L.ν (C.shadow i)) := by
  have v := unrolls _ _ V _ _ _ (Sum.elim o' fun _ => true) _ (codes (fun y => code (R' y)) side) _ q d _
    (fun | .inl y, hy => hc y hy | .inr z, _ => hs z) (core_any L A hp hA b n)
  exact ⟨v.1, fun i => same_aside _ (v.2 i)⟩
end Common.Hop.EveryCode
