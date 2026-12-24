import LowerBounds.Trapdoor.Hedged.Main
import LowerBounds.Trapdoor.Mldsa.Witness.List
/-! # A witness for the hedged signer at ML-DSA-65

The list of signatures meets all premises of `Mldsa65Claim` with one request, for every function `F`, a constant one too.
The only forgers of its class are the two written ones, so in such a class the term `a` need not constrain `F`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged.Witness.Stock
open Classical Function Common
open scoped ENNReal

theorem ex_eq_zero {α : Type} (p : PMF α) (G : α → ℝ≥0∞) : ex p G = 0 ↔ ∀ a ∈ p.support, G a = 0 := by
  simp only [ex, ENNReal.tsum_eq_zero, mul_eq_zero, PMF.mem_support_iff]
  exact forall_congr' fun a => by tauto

section Gen
variable {Γ : Scheme} {N D K Rnd α : Type} [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd]
  {ν : Nonced Γ N D} {F : K → Rnd × D → N}
theorem supp (h : ν.Exact) (sk κ m) (s) (hs : s ∈ (distr ((hedged ν F).sign (sk, κ) m)).support) :
    s ∈ (distr (Γ.sign sk m)).support := by
  rw [h sk m, PMF.support_map]
  have e : distr ((hedged ν F).sign (sk, κ) m) = (unif Rnd).bind fun r => distr (.ret (ν.answer sk m (F κ (r, ν.digest sk m)))) :=
    distr_draw _ _
  rw [e, PMF.mem_support_bind_iff] at hs
  obtain ⟨r, -, hr⟩ := hs
  rw [distr_ret, PMF.mem_support_pure_iff] at hr
  exact ⟨_, by simp, hr.symm⟩
theorem runs_zero (h : ν.Exact) (sk κ) (p : Asks Γ α) (l : Log Γ) (G : α × Log Γ → ℝ≥0∞) (z : ex (runs sk p l) G = 0) :
    ex (runs (Γ := hedged ν F) (sk, κ) p l) G = 0 := by
  induction p generalizing l with
  | ret a => exact (congrArg (ex · G) ((runs_ret (Γ := hedged ν F) _ a l).trans (runs_ret sk a l).symm)).trans z
  | draw q k ih =>
    rw [runs_draw, ex_bind, ex_eq_zero] at z
    refine (congrArg (ex · G) (runs_draw (Γ := hedged ν F) _ q k l)).trans ((ex_bind _ _ _).trans ?_)
    exact (ex_eq_zero _ _).2 fun b hb => ih b l (z b hb)
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · rw [runs_ask, ex_bind, ex_eq_zero] at z
      refine (congrArg (ex · G) (runs_ask (Γ := hedged ν F) _ m k l)).trans ((ex_bind _ _ _).trans ?_)
      exact (ex_eq_zero _ _).2 fun s hs => ih s _ (z s (supp h sk κ m s hs))
theorem suf_zero (h : ν.Exact) (B : Γ.Forger (Bytes × Γ.Sig)) (z : Γ.suf Env.closed B ≤ 0) :
    (hedged ν F).suf Env.closed B ≤ 0 := by
  rw [suf_eq] at z
  have z' : sufE B = 0 := by
    have t : sufE B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (sufE_le_one B)
    exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm z ENNReal.toReal_nonneg)).resolve_right t
  rw [suf_eq (Γ := hedged ν F)]
  refine le_of_eq ((ENNReal.toReal_eq_zero_iff _).2 (.inl ?_))
  rw [sufE, distr_keygen, ex_bind]
  rw [sufE, ex_eq_zero] at z'
  refine (ex_eq_zero _ _).2 fun k hk => (ex_map _ _ _).trans ((ex_eq_zero _ _).2 fun κ _ => ?_)
  exact runs_zero h k.2 κ (B k.1) [] _ (z' k hk)
theorem hidden_silent (G : Game Γ) (h : ∀ z, (G.play z).Calls Sum.isRight 0) : G.hidden ν F = G.uniform :=
  congrArg (fun p : PMF Prop => (p True).toReal) ((congrArg _ (funext fun κ => congrArg G.first.bind (funext fun z =>
    congrArg (PMF.bind · (G.judge z)) (runs_silent ν F (G.key z) (G.key z, κ) (G.play z) (h z) [])))).trans (PMF.bind_const _ _))
theorem calls_mono {Q : Type} {R : Q → Type} (o : Q → Bool) (p : Prog Q R α) : ∀ n, p.Calls o n → p.Calls o (n + 1) := by
  induction p with
  | ret a => intro _ _; trivial
  | draw q k ih => intro n h b; exact ih b n (h b)
  | ask x k ih =>
    intro n h
    refine ⟨h.1.trans (Nat.le_succ n), fun r => ?_⟩
    have := ih r _ (h.2 r)
    rwa [show n - (o x).toNat + 1 = n + 1 - (o x).toNat by have := h.1; omega] at this
theorem calls_serve {β σ : Type} (h : (x : Empty) → σ → Asks Γ (Unit × σ)) (p : Prog Empty (fun _ => Unit) α) (s : σ)
    (f : α × σ → β) (n : ℕ) : ((p.serve h s).bind fun r => (.ret (f r) : Asks Γ β)).Calls Sum.isRight n := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x => exact x.elim
end Gen

open Mldsa Mldsa.Witness
variable (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (L : ℕ) {u : ℕ} (msg : Fin u → Bytes)
  {K : Type} [Fintype K] [Nonempty K] (F : K → (Fin 32 → Fin 256) × Bytes → Fin L → Retrieval.Block)
/-- The extractor that reads the signature from the inner proof. -/
abbrev E (j : Fin u) : Extractor (lift (list H expandA full L msg) (stock H expandA full L) F) j :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ o => .ret (o.elim blank fun y => spelled (y j))⟩
/-- The efficient programs: the extractors and their two forgers. -/
def C : Efficient (list H expandA full L msg) where
  test _ := True
  attacker _ := True
  extractor {j} X := X = plain (E H expandA full L msg F j)
  forger B := ∃ j, B = (plain (E H expandA full L msg F j)).quiet ∨ B = (plain (E H expandA full L msg F j)).forger
  decoder _ _ := True
theorem first_eq' (j : Fin u) (k) : (plain (E H expandA full L msg F j)).first k = PMF.pure (((), ()), []) :=
  (runs_draw (Γ := mldsa H expandA full L) _ (each u fun _ => unif K) (fun _ => .ret ((), ())) []).trans
    ((PMF.bind_const _ _).trans (runs_ret ..))
theorem uniform_zero (B) (hB : (C H expandA full L msg F).forger B) : (mldsa H expandA full L).suf Env.closed B ≤ 0 := by
  obtain ⟨j, rfl | rfl⟩ := hB
  · rw [suf_eq]
    refine (congrArg ENNReal.toReal (Inside.Witness.ex_zero _ fun c _ => ?_)).le
    have : (plain (E H expandA full L msg F j)).quiet c.1 =
      .draw (keys _ u) fun _ => .draw (each u fun _ => unif K) fun _ => .ret (msg j, blank) := rfl
    rw [this]
    simp only [runs_draw, ex_bind, runs_ret, ex_pure]
    refine Inside.Witness.ex_zero _ fun _ _ => Inside.Witness.ex_zero _ fun _ _ => ?_
    exact (if_pos (by simp)).trans (blank_invalid ..)
  · refine Inside.Witness.forger_zero _ fun k r _ l σ h => ?_
    unfold Merge.step
    rcases e : allSome σ with _ | s
    · refine (ex_pure _ _).trans ((congrArg (ex · _) (runs_ret _ blank l)).trans ((ex_pure _ _).trans ?_))
      unfold winF; split_ifs
      exacts [rfl, blank_invalid ..]
    · refine (ex_map _ _ _).trans ((ex_pure _ _).trans ?_)
      refine (congrArg (ex · _) (runs_rest H expandA full L msg j (k j).2 (.ret (some fun i => bytes (s i))) l)).trans
        ((ex_map _ _ _).trans ((congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans ?_)))
      dsimp only [Option.elim]
      rw [spelled_bytes H expandA full L (h s e).2]
      exact if_neg (not_not.2 (h s e).1)

/-- **Witness.** For every `F` all premises of `Mldsa65Claim` hold for the list, with one request and `a = 2^-256`. -/
theorem list_meets_hedged {η : ℝ} (g : GivesUp H expandA L η) :
    (C H expandA full L msg F).Closed ∧ (∀ j, (C H expandA full L msg F).extractor (plain (E H expandA full L msg F j))) ∧
    1 - u * η ≤ (list H expandA full L msg).accept (list H expandA full L msg).honest ∧
    (∀ j B, (C H expandA full L msg F).attacker B →
      (lift (list H expandA full L msg) (stock H expandA full L) F).accept (blind (ν := stock H expandA full L) (F := F) B) - 0 ≤
      (E H expandA full L msg F j).extract (blind (ν := stock H expandA full L) (F := F) B)) ∧
    (∀ B, (C H expandA full L msg F).forger B → (hedged (stock H expandA full L) F).suf Env.closed B ≤ 0) ∧
    (∀ j B, (C H expandA full L msg F).attacker B → (∀ z, ((extraction (E H expandA full L msg F j) B).play z).Calls Sum.isRight 1) ∧
      |(extraction (E H expandA full L msg F j) B).advantage (stock H expandA full L) F| ≤ 1 / 2 ^ 256) ∧
    (∀ B, (C H expandA full L msg F).forger B → (∀ pk, (B pk).Calls Sum.isRight 1) ∧
      |(forgery B).advantage (stock H expandA full L) F| ≤ 1 / 2 ^ 256) ∧
    (∀ j pks sks, ((E H expandA full L msg F j).start pks sks).Calls Sum.isRight 0) ∧ Hides (E H expandA full L msg F) 0 := by
  have ex' := exact H expandA full L
  have c : (Fintype.card (Fin 32 → Fin 256) : ℝ) = 2 ^ 256 := by simp; norm_num
  have c0 : ∀ n j (B : (list H expandA full L msg).Attacker) z, ((extraction (E H expandA full L msg F j) B).play z).Calls Sum.isRight n :=
    fun n j B z => calls_serve (E H expandA full L msg F j).answer (B (z.1, ())) () (fun o => o.1.elim blank fun y => spelled (y j)) n
  have c2 : ∀ B, (C H expandA full L msg F).forger B → ∀ pk, (B pk).Calls Sum.isRight 1 := by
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
  refine ⟨⟨trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun {j} _ h => ⟨j, .inl (by rw [h])⟩,
    fun {j} _ h => ⟨j, .inr (by rw [h])⟩⟩, fun _ => rfl, complete H expandA full L msg g, fun j B _ => ?_,
    fun B hB => suf_zero ex' B (uniform_zero H expandA full L msg F B hB), fun j B _ => ⟨c0 1 j B, ?_⟩,
    fun B hB => ⟨c2 B hB, ?_⟩, fun _ _ _ => trivial, fun j j' => ?_⟩
  · rw [accept_blind, lift_extract, hidden_silent _ (c0 0 j B), ← plain_extract]
    refine ((premises H expandA full L msg g).extracts j B trivial).trans (le_of_eq ?_)
    rw [Extractor.extract_eq, Extractor.extract_eq]
    exact congrArg _ (congrArg (ex _) (funext fun k => congrArg (ex · _)
      ((first_eq H expandA full L msg j k).trans (first_eq' H expandA full L msg F j k).symm)))
  · have s := swap (extraction (E H expandA full L msg F j) B) _ F 1 ex' (c0 1 j B)
    rw [hidden_silent _ (c0 0 j B), sub_self, zero_sub, abs_neg, c] at s
    simpa using s
  · have s := swap (forgery B) _ F 1 ex' fun z => c2 B hB z.1
    have u0 := uniform_zero H expandA full L msg F B hB
    have h0 := suf_zero (F := F) ex' B u0
    have n1 : 0 ≤ (mldsa H expandA full L).suf Env.closed B := ENNReal.toReal_nonneg
    have n2 : 0 ≤ (hedged (stock H expandA full L) F).suf Env.closed B := ENNReal.toReal_nonneg
    rw [forgery_uniform, forgery_hidden, le_antisymm u0 n1, le_antisymm h0 n2, sub_self, zero_sub, abs_neg, c] at s
    simpa using s
  · have f : ∀ i k, (E H expandA full L msg F i).first k = PMF.pure (((), ()), []) := fun i k => runs_ret ..
    have : (E H expandA full L msg F j).view = (E H expandA full L msg F j').view := by
      ext w; rw [apply_eq_ex, apply_eq_ex, Extractor.ex_view, Extractor.ex_view]; simp only [f]
    rw [this, statDist_self]

/-- The claim applied to the witness under the zero matrix, for up to `2^40` signers. -/
theorem list_65_hedged {K : Type} [Fintype K] [Nonempty K] (F : K → (Fin 32 → Fin 256) × Bytes → Fin 1024 → Retrieval.Block) (hu : u ≤ 2 ^ 40) :
    25589.95 * u ≤ Real.logb 2 (Fintype.card (list H (fun _ => 0) full 1024 msg).Y) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := list_meets_hedged H (fun _ => 0) full 1024 msg F (givesUp_1024 H)
  have : (u : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hu
  refine mldsa65 H (fun _ => 0) full 1024 F _ _ _ 1 _ 0 0 _ 0 le_rfl a1 a2 a3 a4 a5 a6 a7 a8 a9 ?_
  have b : (u : ℝ) * (1 / 2 ^ 60) ≤ 1 / 2 ^ 20 := by nlinarith
  have c : (2 : ℝ) * (1 / 2 ^ 256 + ((1 : ℕ) : ℝ) ^ 2 / 2 ^ 256) ≤ 1 / 2 ^ 20 := by norm_num
  linarith
end LowerBounds.Trapdoor.Hedged.Witness.Stock
