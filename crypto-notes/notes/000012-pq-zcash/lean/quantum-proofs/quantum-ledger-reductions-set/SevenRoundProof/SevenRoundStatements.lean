import SevenRoundProof.SevenRoundInstance
/-! The statements of the seven-round theorem and of its decoding lemma. -/
open Finset BigOperators Classical Polynomial
namespace FlatLedger.PaymentProof.Seven
open TapeTheorems
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] [Fintype B] {P : Par k B K F Inst}
variable (S : Sev P)
/-- The generator step: except with chance S.ε 0, any A columns that fit some g have common fractions. -/
theorem genstep (X : Inst) (f : ℕ → P.Col) : (Law.uniform S.Chal).P (fun ρ => ∃ g : F[X], g.degree < (P.kk + S.m : ℕ) ∧ ∃ T ⊆ range P.ℓ,
    P.A ≤ #T ∧ (∀ p ∈ T, S.FitG ρ.1 g p (f p)) ∧ ¬ ∃ s, S.Rep (fun p => (f p).1) T s) ≤
    ((S.dd + 1) / Fintype.card F) ^ (S.m + 1) * P.ℓ.choose (P.kk + 2 * S.m + 1) / (P.A - (S.m + 1)).choose (P.kk + S.m) :=
  S.first_bad_bound X f
/-- Column knowledge of the seven-round IOP Sev.iop. -/
theorem seven_round_soundness : ∃ Bd : Inst → (ℕ → P.Col) → List S.Step → S.Chal → Prop,
    (∀ X f c, c.length < 6 → (Law.uniform S.Chal).P (Bd X f c) ≤ S.ε c.length) ∧
    ∀ X f c, c.length = 6 → Good (Bd X f) c → ∀ G ⊆ range P.ℓ,
      S.ε 6 < (Law.uniform S.Chal).P (fun ρ => P.pos ρ.2.2 ⊆ G ∧ S.V X c ρ f) →
      P.Rel X (S.Dec c fun p => if p ∈ G then some (f p) else none) :=
  ⟨_, S.iop.B_small, S.iop.CK⟩
/-- The decoder's output does not depend on a choice: it is the rows of any fractions on the known columns that fit, or 0. -/
theorem decoder_fixed (e1 e2 e3 e4 e5 e6 : S.Step) (f : ℕ → Option P.Col) :
    (∀ s, P.A ≤ #(S.known e1 e3 e4 e5 e6 f) → S.Rep (fun p => (f p).elim 0 (·.1)) (S.known e1 e3 e4 e5 e6 f) s →
      S.Dec [e6, e5, e4, e3, e2, e1] f = s.wit) ∧
    (#(S.known e1 e3 e4 e5 e6 f) < P.A ∨ (¬ ∃ s, S.Rep (fun p => (f p).elim 0 (·.1)) (S.known e1 e3 e4 e5 e6 f) s) →
      S.Dec [e6, e5, e4, e3, e2, e1] f = 0) := by
  refine ⟨fun s a r => (if_pos a).trans (funext fun x => congrFun ((Sev.sol_rep ⟨_, r⟩).same r (filter_subset _ _) a).2 _), fun h => ?_⟩
  simp only [Sev.Dec]
  split_ifs with a
  · rw [Sev.sol, dif_neg (h.resolve_left (not_lt.2 a))]
    funext x; simp [Sev.Sol.wit, Sev.Sol.tab, Par.co_zero]
  · rfl
theorem errors : S.ε 1 = P.dl / Fintype.card K ∧ (∀ i : Fin 3, S.ε (i + 2) = P.d i / (Fintype.card K - #(P.D i))) ∧
    S.ε 5 = (P.k0 + P.dB * S.m - 1 : ℕ) / Fintype.card P.Th + 1 / Fintype.card K ∧ S.ε 6 = ((P.A - 1 : ℕ) / P.ℓ) ^ P.t :=
  ⟨rfl, fun i => by fin_cases i <;> rfl, rfl, rfl⟩
/-- Completeness, and for all challenges the view is uniform on the accepted views. -/
theorem seven_round_zero_knowledge (H : P.Hid) {X : Inst} {wt : P.Wit} (rel : P.Rel X wt) (χ : S.First) (a : P.I → B) (ρ : P.Coins) :
    (∀ ω, S.Hon H wt ω → S.Accept X χ a ρ (S.view X χ a ρ ω)) ∧
    (Finite {ω // S.Hon H wt ω} ∧ Nonempty {ω // S.Hon H wt ω}) ∧
    (Finite {V // S.Accept X χ a ρ V} ∧ Nonempty {V // S.Accept X χ a ρ V}) ∧
    ∀ [Fintype {ω // S.Hon H wt ω}] [Nonempty {ω // S.Hon H wt ω}] [Fintype {V // S.Accept X χ a ρ V}]
      [Nonempty {V // S.Accept X χ a ρ V}] (g : P.View → ℝ), (Law.uniform {ω // S.Hon H wt ω}).E (fun ω => g (S.view X χ a ρ ω))
        = (Law.uniform {V // S.Accept X χ a ρ V}).E fun V => g V :=
  ⟨fun _ => S.complete χ a ρ rel, S.hon_ok rel, S.acc_ok χ a ρ H rel, fun g => S.uniform_view_mean χ a ρ rel g⟩
/-- Accept is the verifier. -/
alias accept_iff := Sev.V_iff
/-- For any B-linear L on fractions: on a good transcript the decoder outputs the rows of the fractions φ
that columns, α and g fix, and the symbol is ⟨a, L φ⟩ plus a term free of a. -/
theorem fraction_symbol_identity (L : RatFunc B →ₗ[B] B) (X f e1 e2 e3 e4 e5 e6) (hg : Good (S.Bset X f) [e6, e5, e4, e3, e2, e1])
    (G : Finset ℕ) (hA : G ⊆ range P.ℓ)
    (h : S.ε 6 < (Law.uniform S.Chal).P fun ρ => P.pos ρ.2.2 ⊆ G ∧ S.V X [e6, e5, e4, e3, e2, e1] ρ f) :
    let φ := fun i => Sev.fr ((S.φ f e1).N i) / Sev.fr (S.φ f e1).D
    let R := fun i => Sev.fr (P.mult (Sev.rr e3 e4 e5) e6.1.2.2.θ e6.1.2.2.ξ i)
    S.Dec [e6, e5, e4, e3, e2, e1] (fun p => if p ∈ G then some (f p) else none) = (S.φ f e1).wit ∧
      L (Sev.fr e6.2.z / R none) = ∑ i ∈ S.J, e6.1.2.1 i * L (φ (some i)) + L ((∑ i, R i * φ i) / R none) :=
  have g := S.good X f e1 e2 e3 e4 e5 e6 hg G hA h
  ⟨g.2.1, S.symbol _ L g.2.2.1.D0 _ _ _ g.2.2.2⟩
/-- At these sizes all hypotheses hold, for any rows, monomials e, basis by degree and set J; the errors in numbers. -/
theorem at_size {Inst : Type} (R : Rows Inst) : Nonempty R.par7.Hid ∧
    ((Fintype.card R.Ic ≤ 2 ^ 11 - 22 → ∃ e : Mons (Option R.par7.I), e.nw = 3) ∧
      (Fintype.card R.Ic ≤ 2 ^ 13 - 22 → ∃ e : Mons (Option R.par7.I), e.nw = 4) ∧
      (Fintype.card R.Ic ≤ 2 ^ 15 - 22 → ∃ e : Mons (Option R.par7.I), e.nw = 5)) ∧ ∀ e Xb J, let S := R.sev e Xb J
    S.J = J ∧ S.m = 1679 ∧ S.dd = 37 ∧ S.ε 0 ≤ 73 / 100 / 2 ^ 119 ∧ S.ε 1 = 8 / 2 ^ 128 ∧ S.ε 2 = 315 / (2 ^ 128 - 64) ∧
    S.ε 3 = 155 / (2 ^ 128 - 32) ∧ ((#(R.D 2) ≤ 128 → S.ε 4 ≤ 635 / (2 ^ 128 - 128)) ∧ S.ε 4 ≤ 7850 / (2 ^ 128 - 1571)) ∧
    S.ε 5 ≤ 28527 / (2 ^ 128 - 2 ^ 64) + 1 / 2 ^ 128 ∧ S.ε 6 ≤ 52 / 100 / 2 ^ 110 :=
  ⟨⟨R.hid7⟩, R.mon_exist, fun _ _ _ => ⟨rfl, rfl, rfl, R.errors7 _ _ _⟩⟩
end FlatLedger.PaymentProof.Seven
#print axioms FlatLedger.PaymentProof.Seven.genstep
#print axioms FlatLedger.PaymentProof.Seven.seven_round_soundness
#print axioms FlatLedger.PaymentProof.Seven.decoder_fixed
#print axioms FlatLedger.PaymentProof.Seven.errors
#print axioms FlatLedger.PaymentProof.Seven.seven_round_zero_knowledge
#print axioms FlatLedger.PaymentProof.Seven.accept_iff
#print axioms FlatLedger.PaymentProof.Seven.fraction_symbol_identity
#print axioms FlatLedger.PaymentProof.Seven.at_size
#print axioms FlatLedger.PaymentProof.Sev.iop
