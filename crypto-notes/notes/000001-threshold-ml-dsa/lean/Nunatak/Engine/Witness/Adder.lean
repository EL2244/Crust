import Nunatak.Engine.Proof.Adder.Sim
/-! # Witnesses for the adder against a corrupt party

The premises of the claims can be met at the design's sizes, and the relations see a lie: a corrupt second signer that
flips its last bit makes the first signer output a false bit, and its own relations then fail, while the dealer's and the
first signer's hold. The claims on hiding compare two indices with one output, and such indices exist that differ. -/
noncomputable section
namespace Nunatak.Engine.Adder
open Classical Common Finset Nunatak.Adder

/-- The sizes of the design meet the premises of the claims: a first digit of three places within the low places, and a
binary step before the top places. -/
theorem design_premises : Shape.Ok ⟨19, 16, 3⟩ ∧ (3 : ℕ) < 16 ∧ Shape.Ok ⟨18, 14, 3⟩ ∧ (3 : ℕ) < 14 :=
  ⟨⟨Or.inr rfl, by norm_num, by norm_num⟩, by norm_num, ⟨Or.inr rfl, by norm_num, by norm_num⟩, by norm_num⟩

/-- Two indices of the first piece that differ but give one output, at the sizes of the nonce: the premise of the claims
on hiding is met by indices that differ. -/
theorem equal_outputs_differ : (0 : ℕ) ≠ 1 ∧ ∀ p, 16 ≤ p → p < 19 → bit (0 + 0 + 0 + 1) p = bit (1 + 0 + 0 + 1) p := by
  refine ⟨by norm_num, fun p hp _ => ?_⟩
  simp only [bit]
  rw [Nat.div_eq_of_lt (by calc 0 + 0 + 0 + 1 < 2 ^ 16 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp),
    Nat.div_eq_of_lt (by calc 1 + 0 + 0 + 1 < 2 ^ 16 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp)]

section Lie
variable (S : Shape) (iA iB iC : ℕ) (sA sB : Seed S.n)

/-- The share at place `q` reads the other signer's bits below `q` alone. -/
theorem shareAt_congr (L : Local S.n) (r t t' : ℕ → Bit) : ∀ q, (∀ j < q, t j = t' j) →
    shareAt S L r t q = shareAt S L r t' q := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro h
    simp only [shareAt]
    split_ifs
    · rfl
    · rw [ih fun j hj => h j (by omega), h q (by omega)]

theorem honest_run (p : ℕ) (hp : p < S.n) :
    (honest S (bit (iC + 1)) (local₁ iA sA) (local₂ iB sB (dealt S iA iB sA sB)) p).1 = (run S iA iB iC sA sB).fromE₁ ⟨p, hp⟩ ∧
    (honest S (bit (iC + 1)) (local₁ iA sA) (local₂ iB sB (dealt S iA iB sA sB)) p).2 = (run S iA iB iC sA sB).fromE₂ ⟨p, hp⟩ := by
  rw [run_fromE₁, run_fromE₂, L₂Of_eq]; exact ⟨rfl, rfl⟩

/-- A lie at the last place: the second signer flips its last bit, after the first signer's last bit. -/
theorem lie_seen (hS : S.Ok) (hwb : S.w < S.b) (hbn : S.b < S.n) :
    let L₁ := local₁ iA sA
    let L₂ := local₂ iB sB (dealt S iA iB sA sB)
    let r := bit (iC + 1)
    let t₁ := fun p => (honest S r L₁ L₂ p).1
    let t₂ := fun p => (honest S r L₁ L₂ p).2 + if p = S.n - 1 then 1 else 0
    t₁ (S.n - 1) + t₂ (S.n - 1) ≠ bit (iA + iB + iC + 1) (S.n - 1) ∧
    List.Forall₂ Holds (dealerRel₁ S L₁) (dealerRel₂ S L₂) ∧
    List.Forall₂ Holds (signerRel₁ S 0 L₁) (signerRel₂ S 0 r (fun p => t₁ p + t₂ p) t₁) ∧
    ¬ List.Forall₂ Holds (signerRel₁ S 1 L₂) (signerRel₂ S 1 r (fun p => t₁ p + t₂ p) t₂) := by
  intro L₁ L₂ r t₁ t₂
  have hall := honestHolds S iA iB iC sA sB hS hwb
  have hpn : S.n - 1 < S.n := by omega
  have hwl : S.w ≤ S.n - 1 := by omega
  have ht₂ : ∀ q, q < S.n - 1 → t₂ q = (honest S r L₁ L₂ q).2 := fun q hq => by
    simp only [t₂, if_neg (show q ≠ S.n - 1 by omega), add_zero]
  have hpair := shareAt_pair S r L₁ L₂ (fun p => (honest S r L₁ L₂ p).1) (fun p => (honest S r L₁ L₂ p).2)
  have flip : ∀ x : Bit, x + 1 ≠ x := by decide
  refine ⟨?_, hall.1, ?_, ?_⟩
  · simp only [t₁, t₂, if_pos rfl]
    have e := correct S iA iB iC sA sB hS ⟨S.n - 1, hpn⟩ (by simp; omega)
    rw [Run.out, ← (honest_run S iA iB iC sA sB _ hpn).1, ← (honest_run S iA iB iC sA sB _ hpn).2] at e
    rw [← add_assoc, e]; exact flip _
  · refine (signer_iff S 0 L₁ r _ _ hS hwb rfl).2 fun q hwq hqn => ?_
    simp only [e_add, sent]
    rw [shareAt_congr S L₁ r t₂ (fun p => (honest S r L₁ L₂ p).2) q fun j hj => ht₂ j (by omega),
      (hpair q hwq fun _ _ _ => ⟨rfl, rfl⟩).1]; rfl
  · intro h
    have e := (signer_iff S 1 L₂ r _ _ hS hwb rfl).1 h (S.n - 1) hwl hpn
    simp only [e_add', sent] at e
    rw [(hpair (S.n - 1) hwl fun _ _ _ => ⟨rfl, rfl⟩).2] at e
    simp only [t₂, if_pos rfl] at e
    exact flip _ e
end Lie
end Nunatak.Engine.Adder
