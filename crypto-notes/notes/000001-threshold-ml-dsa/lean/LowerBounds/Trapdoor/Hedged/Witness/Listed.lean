import LowerBounds.Trapdoor.Hedged.Main
import LowerBounds.Trapdoor.Inside.Witness.Toys
/-! # The premises of the transfer can be met

The toy signer takes its nonce from ten of thirty fresh bits. The plain list of signatures then meets all premises of
`TransferClaim` against every test, attacker and decoder, with one request and `a = 2^-30`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged.Witness.Listed
open Classical Function Common LowerBounds.Trapdoor.Witness
open scoped ENNReal
variable {u : ℕ}

section Same
variable {Γ : Scheme} {N D K Rnd α : Type} [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd] {ν : Nonced Γ N D}
  {F : K → Rnd × D → N} (h : ∀ sk κ m, distr ((hedged ν F).sign (sk, κ) m) = distr (Γ.sign sk m))
include h
theorem runs_same (sk κ) (p : Asks Γ α) (l : Log Γ) : runs (Γ := hedged ν F) (sk, κ) p l = runs sk p l := by
  induction p generalizing l with
  | ret a => exact (runs_ret (Γ := hedged ν F) _ a l).trans (runs_ret sk a l).symm
  | draw q k ih =>
    exact (runs_draw (Γ := hedged ν F) _ q k l).trans ((congrArg q.bind (funext fun b => ih b l)).trans (runs_draw sk q k l).symm)
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · refine (runs_ask (Γ := hedged ν F) _ m k l).trans (Eq.trans ?_ (runs_ask sk m k l).symm)
      rw [h]; exact congrArg _ (funext fun s => ih s _)
/-- If a hedged call has the distribution of a call on uniform nonces, no game sees the change. -/
theorem hidden_eq (G : Game Γ) : G.hidden ν F = G.uniform :=
  congrArg (fun p : PMF Prop => (p True).toReal) ((congrArg _ (funext fun κ => congrArg G.first.bind (funext fun z =>
    congrArg (PMF.bind · (G.judge z)) (runs_same h (G.key z) κ (G.play z) [])))).trans (PMF.bind_const _ _))
end Same

def nonced : Nonced toy (Fin 1024) Unit := ⟨fun _ _ => (), fun _ _ a => some (some a)⟩
abbrev Rnd := Fin 1024 × Fin 1048576
/-- The nonce is the first part of the fresh value. -/
def F (_ : Bool) (x : Rnd × Unit) : Fin 1024 := x.1.1
theorem exact : nonced.Exact := fun _ _ => by rw [distr_draw]; simp only [distr_ret]; rfl
theorem ex_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (G : A → ℝ≥0∞) :
    (ex (unif (A × B)) fun r => G r.1) = ex (unif A) G := by
  simp only [ex, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.mul_inv (by simp) (by simp), mul_comm (Fintype.card A : ℝ≥0∞)⁻¹, mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
theorem same (sk κ m) : distr ((hedged nonced F).sign (sk, κ) m) = distr (toy.sign sk m) := ext_ex' fun G => by
  refine (congrArg (ex · G) (distr_draw (unif Rnd) fun r => .ret (some (some r.1)))).trans ?_
  rw [distr_draw, ex_bind, ex_bind]; simp only [distr_ret, ex_pure]
  exact ex_fst fun a => G (some (some a))
theorem small (G : Game toy) (h : ∀ z, (G.play z).Calls Sum.isRight 1) : |G.advantage nonced F| ≤ 1 / 2 ^ 30 := by
  have := swap G nonced F 1 exact h
  rw [hidden_eq same, sub_self, zero_sub, abs_neg] at this
  refine this.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num

abbrev E (j : Fin u) : Extractor (lift (list u).merge nonced F) j :=
  ⟨Unit, fun _ _ => .ret ((list u).plant j, ()), fun x => x.elim, fun _ o => .ret (o.elim none ((list u).dec j))⟩
def all (u : ℕ) : Efficient (list u).merge where
  test _ := True
  attacker _ := True
  extractor {j} X := X = plain (E j)
  forger B := ∃ j : Fin u, B = (plain (E j)).quiet ∨ B = (plain (E j)).forger
  decoder _ _ := True
theorem first_eq (j : Fin u) (k) : (plain (E j)).first k = ((list u).ext j).first k :=
  (runs_draw (Γ := toy) _ (each u fun _ => unif Bool) (fun _ => .ret ((list u).plant j, ())) []).trans (PMF.bind_const _ _)
theorem calls_serve {α β σ : Type} (h : (x : Empty) → σ → Asks toy (Unit × σ)) (p : Prog Empty (fun _ => Unit) α) (s : σ)
    (f : α × σ → β) (n : ℕ) : ((p.serve h s).bind fun r => (.ret (f r) : Asks toy β)).Calls Sum.isRight n := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x => exact x.elim

/-- **Witness.** All premises of `TransferClaim` hold at `q = 1`, `δ = δ' = φ = 0` and `a = 2^-30`. -/
theorem list_meets : nonced.Exact ∧ (all u).Closed ∧ (∀ j, (all u).extractor (plain (E j))) ∧
    1 - 0 ≤ (list u).merge.accept (list u).merge.honest ∧
    (∀ j B, (all u).attacker B → (lift (list u).merge nonced F).accept (blind B) - 0 ≤ (E j).extract (blind B)) ∧
    (∀ B, (all u).forger B → (hedged nonced F).suf Env.closed B ≤ 0) ∧
    (∀ j B, (all u).attacker B → (∀ z, ((extraction (E j) B).play z).Calls Sum.isRight 1) ∧
      |(extraction (E j) B).advantage nonced F| ≤ 1 / 2 ^ 30) ∧
    ∀ B, (all u).forger B → (∀ pk, (B pk).Calls Sum.isRight 1) ∧ |(forgery B).advantage nonced F| ≤ 1 / 2 ^ 30 := by
  have c1 : ∀ j (B : (list u).merge.Attacker) z, ((extraction (E j) B).play z).Calls Sum.isRight 1 := fun j B z =>
    calls_serve (E j).answer (B (z.1, (list u).plant j)) () (fun o => o.1.elim none ((list u).dec j)) 1
  have c2 : ∀ B, (all u).forger B → ∀ pk, (B pk).Calls Sum.isRight 1 := by
    rintro _ ⟨j, rfl | rfl⟩ pk k κ
    · trivial
    · intro σ₀
      simp only [bind, pure, Prog.bind]
      split_ifs
      · refine ⟨by simp, fun s => ?_⟩
        simp only [Function.comp_apply, Prog.bind]
        split
        exacts [fun t => by rcases t with _ | t <;> trivial, trivial]
      · split
        exacts [fun t => by rcases t with _ | t <;> trivial, trivial]
  refine ⟨exact, ⟨trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun {j} _ h => ⟨j, .inl (by rw [h])⟩,
    fun {j} _ h => ⟨j, .inr (by rw [h])⟩⟩, fun _ => rfl, (list u).premises.complete, fun j B _ => ?_, fun B hB => ?_,
    fun j B _ => ⟨c1 j B, small _ (c1 j B)⟩, fun B hB => ⟨c2 B hB, small (forgery B) fun z => c2 B hB z.1⟩⟩
  · rw [accept_blind, lift_extract, hidden_eq same, ← plain_extract, Merge.accept_eq, Pass.accept_eq, Extractor.extract_eq, sub_zero]
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_one _ fun _ => ex_le_one _ fun _ =>
      ex_le_one _ (Extractor.winE_le_one _))) (((list u).le_extract j B).trans (le_of_eq ?_))
    exact congrArg (ex _) (funext fun k => congrArg (ex · _) (first_eq j k).symm)
  · rw [← forgery_hidden, hidden_eq same, forgery_uniform]
    obtain ⟨j, rfl | rfl⟩ := hB
    · rw [suf_eq]
      refine (congrArg ENNReal.toReal (Inside.Witness.ex_zero _ fun c _ => ?_)).le
      have : (plain (E j)).quiet c.1 = .draw (keys toy u) fun _ => .draw (each u fun _ => unif Bool) fun _ => .ret ([], none) := rfl
      rw [this]
      simp only [runs_draw, ex_bind, runs_ret, ex_pure, winF, Pass.valid_eq]; simp [ex_const]
    · refine Inside.Witness.forger_zero _ fun k r _ l σ h => ?_
      unfold Merge.step
      rcases e : allSome σ with _ | s
      · refine (ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ none l)).trans ((ex_pure _ _).trans ?_))
        simp [winF, Pass.valid_eq]
      · refine (ex_map _ _ _).trans ((ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ (s j) l)).trans ((ex_pure _ _).trans ?_)))
        exact if_neg (not_not.2 (h s e).1)

end LowerBounds.Trapdoor.Hedged.Witness.Listed
