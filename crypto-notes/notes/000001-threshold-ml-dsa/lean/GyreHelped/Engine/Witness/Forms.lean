import GyreHelped.Engine.Witness.Sealed
import GyreHelped.Engine.Proof.Key.Form
import GyreHelped.Engine.Proof.Check.Combination
/-! # Controls for the test of form

Key generation's dealings are tested by one random combination of all dealt values and the blinds' sum, which must be well
formed: the share's points on a polynomial `P` of degree at most `h`, and each level's on a polynomial `Q` of degree at most
`κ' + h - 1` that takes the value `P(0)` at the level's lanes. Two rules make it sound.

* **The dealings are taken before the coin.** Once the coin `δ` is known, a dealer that is not yet bound makes any value pass:
  a malformed value `x₀` with the mask `-δ x₀` gives the combination `0`, which is well formed (`after_coin`). The twin is
  `Key.formSound`: with the dealings fixed before the coin, a malformed value passes for at most one coin in `q^16`
  (`before_coin`).
* **The lane clause.** Without the clause that ties a level to the share, a dealing whose share is `0` and whose level is
  `1` fits both degrees (`lane_clause`), and a corrupt holder's handed-off shares at that level then carry a key other than the
  one that its lock sums; with the clause the dealing is not well formed. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial

variable {M : ℕ}

/-- Values of the test of form: the share's points and each level's points. -/
abbrev FormVal (M : ℕ) := (Fin M → Fq) × (ℕ → Fin M → Fq)

theorem formed_zero (h : ℕ) (levels : List ℕ) (J : Finset (Fin M)) : Key.Formed h levels J (0 : FormVal M) :=
  ⟨0, by simp, by simp, fun _ _ => ⟨0, by simp, by simp, by simp⟩⟩

/-- A value whose share has the point `1` at the last helper and `0` at all others is not well formed when more than `h + 1`
helpers hold it. -/
theorem malformed (hM : M ≤ 1024) (h : ℕ) (levels : List ℕ) (hhM : h + 2 ≤ M) :
    ¬ Key.Formed h levels univ ((Pi.single (⟨M - 1, by omega⟩ : Fin M) (1 : Fq), 0) : FormVal M) := by
  rintro ⟨P, hP, hfit, -⟩
  set last : Fin M := ⟨M - 1, by omega⟩
  have hJ : h < #(univ.erase last) := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  have h0 : P = 0 := sealed_unique hM (univ.erase last) (h := h) hJ (P := 0) (Q := P) (by simp) hP fun b hb => by
    rw [hfit b (mem_univ b)]
    simp [Pi.single_eq_of_ne (ne_of_mem_erase hb)]
  have := hfit last (mem_univ _)
  rw [h0] at this
  simp [Pi.single_eq_same] at this

/-- **Control for the order of the dealings and the coin.** For any coin `δ`, a malformed value with the mask `-δ x₀` makes
every coordinate of the combination well formed. -/
theorem after_coin (hM : M ≤ 1024) (h : ℕ) (levels : List ℕ) (hhM : h + 2 ≤ M) (δ : Ext Fq) :
    ∃ (x₀ : FormVal M) (mask : Ext (FormVal M)), ¬ Key.Formed h levels univ x₀ ∧
      ∀ k, Key.Formed h levels univ (combine mask (fun _ => x₀) 1 δ k) := by
  refine ⟨_, fun k => -((δ.pow 1).scale (Pi.single (⟨M - 1, by omega⟩ : Fin M) (1 : Fq), 0) k), malformed hM h levels hhM,
    fun k => ?_⟩
  have : combine (fun k => -((δ.pow 1).scale ((Pi.single (⟨M - 1, by omega⟩ : Fin M) (1 : Fq), 0) : FormVal M) k))
      (fun _ => ((Pi.single (⟨M - 1, by omega⟩ : Fin M) (1 : Fq), 0) : FormVal M)) 1 δ k = 0 := by
    simp [combine]
  rw [this]; exact formed_zero h levels univ

/-- **Twin.** With the dealings fixed before the coin, a malformed value passes for at most one coin. -/
theorem before_coin (h : ℕ) (levels : List ℕ) (J : Finset (Fin M)) (x₀ : FormVal M) (hx : ¬ Key.Formed h levels J x₀)
    (mask : Ext (FormVal M)) : #{δ : Ext Fq | ∀ k, Key.Formed h levels J (combine mask (fun _ => x₀) 1 δ k)} ≤ 1 :=
  Key.formSound Check.combination M h levels J (fun _ => x₀) mask 1 (.inl ⟨0, by omega, hx⟩)

/-- The test of form without its lane clause: both degrees alone. -/
def FormedDegrees (h : ℕ) (levels : List ℕ) (J : Finset (Fin M)) (x : FormVal M) : Prop :=
  ∃ P : Fq[X], P.natDegree ≤ h ∧ (∀ j ∈ J, P.eval (helperPt j) = x.1 j) ∧
    ∀ l ∈ levels, ∃ Q : Fq[X], Q.natDegree ≤ l + h - 1 ∧ ∀ j ∈ J, Q.eval (helperPt j) = x.2 l j

/-- **Control for the lane clause.** A dealing whose share is `0` and whose level `l` is `1` fits both degrees, and is not well
formed, when more than `l + h` helpers hold it. -/
theorem lane_clause (hM : M ≤ 1024) (h l : ℕ) (hl : 1 ≤ l) (hlM : l + h < M) :
    FormedDegrees h [l] univ ((0, fun _ _ => 1) : FormVal M) ∧ ¬ Key.Formed h [l] univ ((0, fun _ _ => 1) : FormVal M) := by
  refine ⟨⟨0, by simp, by simp, fun l' _ => ⟨C 1, by simp, by simp⟩⟩, ?_⟩
  rintro ⟨P, hP, hfit, hlev⟩
  obtain ⟨Q, hQ, hQfit, hlane⟩ := hlev l (List.mem_singleton_self l)
  have hJ1 : h < #(univ : Finset (Fin M)) := by rw [card_univ, Fintype.card_fin]; omega
  have hJ2 : l + h - 1 < #(univ : Finset (Fin M)) := by rw [card_univ, Fintype.card_fin]; omega
  have hP0 : P = 0 := sealed_unique hM univ (h := h) hJ1 (P := 0) (Q := P) (by simp) hP
    fun b _ => by rw [hfit b (mem_univ b)]; simp
  have hQ1 : Q = C 1 := sealed_unique hM univ (h := l + h - 1) hJ2 (P := C 1) (Q := Q) (by simp) hQ
    fun b _ => by rw [hQfit b (mem_univ b)]; simp
  have := hlane 0 (by omega)
  rw [hP0, hQ1] at this
  simp at this
end GyreHelped.Engine.Witness
