import Consensus.Proof.Safety
import Consensus.Statement.Cost
/-! Counts of calls, a guess of the key and averages. -/
noncomputable section
namespace Consensus
open Common Classical
open scoped ENNReal

section Calls
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_mono {p : Prog Q R α} {a b : ℕ} (h : p.Calls o a) (hab : a ≤ b) : p.Calls o b := by
  induction p generalizing a b with
  | ret _ => trivial
  | draw p k ih => exact fun x => ih x (h x) hab
  | ask x k ih => exact ⟨h.1.trans hab, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (h : p.Calls o a) (hf : ∀ x, (f x).Calls o b) :
    (p.bind f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact calls_mono (hf x) (by omega)
  | draw p k ih => exact fun x => ih x (h x)
  | ask x k ih =>
    have := h.1
    exact ⟨by omega, fun r => calls_mono (ih r (h.2 r)) (by omega)⟩
theorem calls_map {p : Prog Q R α} {a : ℕ} (h : p.Calls o a) (f : α → β) : (f <$> p).Calls o a :=
  calls_bind (b := 0) h fun _ => trivial
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, (h x s).Calls o' (o x).toNat)
    {p : Prog Q R α} {m : ℕ} (hp : p.Calls o m) (s : σ) : (p.serve h s).Calls o' m := by
  induction p generalizing m s with
  | ret _ => trivial
  | draw p k ih => exact fun x => ih x (hp x) s
  | ask x k ih =>
    have := hp.1
    exact calls_mono (calls_bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2) (by omega)
end Calls

def KeyCall.signs : KeyCall → Bool
  | .sign .. => true
  | _ => false
theorem planted_calls (S : Suite) (n i : ℕ) (pk : Bytes) (c : KeyCall) (t : Planted) :
    (planted S n i pk c t).Calls Sum.isRight c.signs.toNat := by
  obtain ⟨ks, asked, found⟩ := t
  cases c with
  | draw =>
    simp only [planted]
    split
    · split
      · trivial
      · exact fun _ => trivial
    · trivial
  | sign j m =>
    simp only [planted]
    split
    · split
      · exact fun _ => trivial
      · split
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
    · trivial
  | leak j => trivial
  | shown pk m sig => trivial
theorem forger_calls (S : Suite) (n i : ℕ) {α : Type} {p : Keyed α} {m : ℕ} (hp : p.Calls KeyCall.signs m) (pk : Bytes) :
    (forger S n i p pk).Calls Sum.isRight m :=
  calls_map (calls_serve (planted_calls S n i pk) hp _) _
theorem shows_calls (l : List KeyCall) (hl : ∀ k ∈ l, ∃ pk m sig, k = .shown pk m sig) :
    (l.forM fun k => (fun _ => ()) <$> (call k : Keyed _)).Calls KeyCall.signs 0 := by
  induction l with
  | nil => trivial
  | cons k l ih =>
    obtain ⟨pk, m, sig, rfl⟩ := hl k List.mem_cons_self
    exact ⟨le_rfl, fun _ => ih fun k hk => hl k (List.mem_cons_of_mem _ hk)⟩
theorem answer_calls (G : Setting) (c : Call) (log : Log) : (answer G c log).Calls KeyCall.signs c.signs.toNat := by
  unfold answer
  split
  · refine calls_mono (calls_bind (shows_calls _ ((front G).shown c)) fun _ =>
      calls_bind (a := c.signs.toNat) (b := 0) ?_ fun _ => trivial) (by omega)
    cases c <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
theorem few_queries : FewQueries := fun G n i _ _ pk hA =>
  forger_calls _ n i (calls_map (calls_serve (answer_calls G) hA _) _) pk

theorem wins_draw (S : Suite) {γ : Type} (p : PMF γ) (B : γ → S.Forger) :
    wins S (fun pk => .draw p fun b => B b pk) = ∑' b, p b * wins S (B b) := by
  let F (k : Bytes × Bytes) (r : (Bytes × Bytes) × Asked) : ℝ≥0∞ := ind (S.verify k.1 r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.map Prod.fst)
  have h : ∀ k : Bytes × Bytes, ex ((Prog.draw p fun b => B b k.1).serve (signer S k.2) []) (F k) =
      ∑' b, p b * ex ((B b k.1).serve (signer S k.2) []) (F k) := fun k => rfl
  show ∑' k, S.keygen k * ex ((Prog.draw p fun b => B b k.1).serve (signer S k.2) []) (F k) =
    ∑' b, p b * ∑' k, S.keygen k * ex ((B b k.1).serve (signer S k.2) []) (F k)
  simp only [h, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun k => by ring
theorem sum_eq_guess (S : Suite) (n : ℕ) {α : Type} (p : Keyed α) :
    ∑ i ∈ Finset.range (n + 1), S.euf (forger S (n + 1) i p) = (n + 1) * S.euf (guesser S n p) := by
  have e : S.euf (guesser S n p) =
      (wins S fun pk => .draw (unif (Fin (n + 1))) fun i => forger S (n + 1) i p pk).toReal := euf_eq S _
  rw [e, wins_draw S (unif (Fin (n + 1))) fun i : Fin (n + 1) => forger S (n + 1) i p, tsum_fintype,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (wins_ne_top _ _), Finset.mul_sum,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_mul, ← mul_assoc, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_succ, mul_inv_cancel₀ (by positivity), one_mul]
  exact euf_eq S _
theorem guess_of_safety (h : Safety) : SafetyByGuess := fun G n A hL => by
  rw [← sum_eq_guess]
  exact h G (n + 1) A hL

theorem chance_nonneg (p : Closed Prop) : 0 ≤ chance p := ENNReal.toReal_nonneg
theorem chance_le_one (p : Closed Prop) : chance p ≤ 1 := by
  rw [chance_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ex_le_const ind_le_one)
theorem chance_draw {γ : Type} (μ : PMF γ) (k : γ → Closed Prop) :
    chance (.draw μ k) = ∑' x, (μ x).toReal * chance (k x) := by
  rw [chance_eq, ex_draw, ENNReal.tsum_toReal_eq fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ex_ind_ne_top _ fun P => P)]
  simp only [ENNReal.toReal_mul, chance_eq]
theorem summable_mean {γ : Type} (μ : PMF γ) {f : γ → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Summable fun x => (μ x).toReal * f x :=
  (ENNReal.summable_toReal μ.tsum_coe_ne_top).of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (h0 x))
    fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 x)
theorem average_of_safety (h : Safety) : SafetyOnAverage := fun ι μ G n A hG => by
  have e1 := fun i => summable_mean μ (f := fun x => (S (G x)).euf (forger (S (G x)) n i (run (G x) (A x))))
    (fun _ => chance_nonneg _) fun _ => chance_le_one _
  have e2 := summable_mean μ (f := fun x => (S (G x)).coll (finder (G x) n (A x)))
    (fun _ => chance_nonneg _) fun _ => chance_le_one _
  have e3 := summable_sum (s := Finset.range n) fun i _ => e1 i
  rw [← Summable.tsum_finsetSum fun i _ => e1 i, ← e3.tsum_add e2]
  refine (chance_draw μ _).trans_le (Summable.tsum_le_tsum (fun x => ?_)
    (summable_mean μ (fun _ => chance_nonneg _) fun _ => chance_le_one _) (e3.add e2))
  rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h (G x) n (A x) (hG x)) ENNReal.toReal_nonneg

end Consensus
