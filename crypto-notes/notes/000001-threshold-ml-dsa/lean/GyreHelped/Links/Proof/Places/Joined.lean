import GyreHelped.Links.Proof.Places.Follows
import GyreHelped.Links.Proof.Lazy.Top
/-! # The bounds on real links, for the solvers on fine tables -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine

theorem linked_of (hK : SameKem) (hF : Follows) {p : Setup} {L : Layer.LockField} (sl : Key.Slots L) {κ : Capsule Key} (cap : Cap p) (H E)
    (𝒜 : Adversary p L κ) {count n Q Nn Qc QG Qb Rk : ℕ} (ok : p.Ok) (hl : L.ℓ * sl.d ≤ 3124)
    (hc : Counted cap H E sl (lift 𝒜) Q Nn Qc QG Qb Rk) :
    Kem.chance (net p L).host false (Net.onKem cap.runs (Links.ends H E sl cap.n (HeldWins H E sl count n) (lift 𝒜))) ≤
      (Layer.W H E).Pr (Engine.game H E sl count n (simulator cap H E sl 𝒜)) +
        terms (onKem cap H E sl (Lazy.wins H E sl count n) 𝒜) Q Nn := by
  have t : terms (onKem cap H E sl (Lazy.wins H E sl count n) 𝒜) Q Nn =
      terms (Lazy.onKem cap.runs (Links.ends H E sl cap.n (Lazy.wins H E sl count n) (lift 𝒜))) Q Nn := by
    unfold terms
    simp only [Lazy.cca_eq (net p L).host (hK p L sl κ cap H E 𝒜 count n ok hl)]
  rw [t, (hF p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hl hc).1, Lazy.terms_eq, Lazy.simulator_eq, Lazy.wins_eq]
  exact heldLinked p L sl κ cap H E (lift 𝒜) count n Q Nn Qc QG Qb Rk ok hc
theorem unforgeable_of (hK : SameKem) (hF : Follows) (e : Engine.Lazy.Unforgeable) : Unforgeable :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp =>
  (linked_of hK hF sl cap H E 𝒜 ok hl hc).trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl
    (hF p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hl hc).2 hp) le_rfl)
theorem unforgeable65_of (hK : SameKem) (hF : Follows) (e : Engine.Lazy.Unforgeable65) : Unforgeable65 :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp =>
  (linked_of hK hF sl cap H E 𝒜 ok hl hc).trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl
    (hF p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hl hc).2 hp) le_rfl)
theorem oneKey_of (hK : SameKem) : OneKey := fun p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk hp hs hc => by
  have e : HeldWins (p := p) H E sl 0 0 = fun _ s => s.Strays E sl := by
    funext y s
    refine propext ⟨fun h => h.elim (fun ⟨⟨pk, h1, _⟩, _, h0, _⟩ => ?_) id, .inr⟩
    have hb : s.born = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h0)
    have hn : ¬ s.Counts E y.1 pk := fun c => by have := c.1; rw [hb] at this; cases this
    exact .inl ⟨y.1, pk, h1.resolve_left hn, hn⟩
  have t : terms (onKem cap H E sl (Lazy.wins H E sl 0 0) 𝒜) Q Nn =
      terms (Lazy.onKem cap.runs (Links.ends H E sl cap.n (Lazy.wins H E sl 0 0) (lift 𝒜))) Q Nn := by
    unfold terms
    simp only [Lazy.cca_eq (net p L).host (hK p L sl κ cap H E 𝒜 0 0 hp hs)]
  rw [t, Lazy.terms_eq, Lazy.wins_eq, e]
  exact oneKey p L sl κ cap H E (lift 𝒜) Q Nn Qc QG Qb Rk hp hc
theorem entries : Entries := fun p L sl hs hN => by
  have hF : Nat.card L.F = q ^ sl.d := by
    rw [Nat.card_congr sl.basis.equivFun.toEquiv, Nat.card_fun]; simp [Fq]
  have hq : Nat.card Fq = q := by simp [Fq]
  have h1 : 1 ≤ q := by norm_num [q]
  have hd : sl.d ≤ p.N * sl.d := Nat.le_mul_of_pos_left _ hN
  refine ⟨fun lab g => ?_, fun y hy => ?_⟩
  · show Nat.card (Layer.Share L p.N) = _
    simp only [Layer.Share, Vec, Nat.card_prod, Nat.card_fun, hF, hq, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
    ring
  · cases y <;> first | (simp [ofValue] at hy; done) | skip
    all_goals
      simp only [Value.Out, Layer.Share, Layer.Third, Vec, Engine.Ext, Nat.card_prod, Nat.card_fun, hF, hq,
        Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right h1
      nlinarith [Nat.zero_le (p.N * sl.d), Nat.zero_le sl.d]
end GyreHelped.Links.Places
