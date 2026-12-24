import ExactSeeds.Joined.Proof.LongRun
import SeedEngine.Keyed.Main
/-! Long streams in the whole game. -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Suite Long
open SeedEngine.Keyed (Distinct toLabel prg prp expanding)
open SeedEngine.Setup.Setting (setSolver setTerms hiddenSets revealed wiredSimulator Wire)
open SeedEngine.Setup.Proof.Sets (solver_distinct sum_sets)
open scoped BigOperators

theorem Long.distinct_none {O L α : Type} {RO : O → Type} {Y : L → Type} {l : L → Prop} {D : Prog (O ⊕ L) (Two RO Y) α}
    (h : D.Calls (Sum.elim (fun _ => false) fun x => l x) 0) : Distinct l 0 D ∅ := by
  induction D with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with y | x
    · exact fun r => ih r (by simpa using h.2 r)
    · have e : ¬ l x := by simpa using h.1
      exact ⟨by simp [e], fun r => by simpa [e] using ih r (by simpa using h.2 r)⟩
theorem Long.distinct_less {O L α : Type} {RO : O → Type} {Y : L → Type} {l l' : L → Prop} (e : ∀ x, l x → l' x) {n : ℕ}
    {D : Prog (O ⊕ L) (Two RO Y) α} (h : Distinct l' n D ∅) : Distinct l n D ∅ := by
  have z : Distinct (fun _ : L => False) 0 D ∅ := distinct_none ((Prog.Calls.none D 0).of_le fun x => by cases x <;> simp)
  exact distinct_or (n₂ := 0) (fun x k => .inl (e x k)) h z (by simp) (by simp) (by simp)

theorem longLabels : LongLabels := by
  intro H Γ G S Y P T F W C cap s₀ s₁ size strong B h a D
  have hB : B.Calls (Acts.mark (onKeys begins)) s₁ := h.batches.of_le fun c k => by
    rcases c with c | z | c <;> try cases k
    cases c <;> try cases k
    rename_i kid y
    rcases y with y | y <;> try cases k
    cases y <;> first | rfl | cases k
  refine ⟨distinct_or (fun z k => k.imp_right ?_) (solver_distinct T S.X F _ _ _ a (WholeCounts.calls_top ?_ h.keys cap strong))
    (one_mul s₁ ▸ solver_other T S.X F _ _ _ a Long.OfBatch (sparse_batches a hB cap strong)) (by simp) (by simp) (by simp),
    distinct_less ?_ (solver_other T S.X F _ _ _ a Long.OfRun (sparse_runs (Y := Y) h.size a hB cap strong))⟩
  · constructor <;> simp [SeedEngine.Setting.Call.starts]
  · exact fun z ⟨_, kid, x, V, e⟩ => ⟨_, _, e, kid, x, V, rfl⟩
  · exact fun ⟨_, kid, rid, V, e⟩ => ⟨_, _, e, kid, rid, V, rfl⟩

theorem wholeLong : WholeLong := by
  intro H Γ G S Y P T W C cap s₀ s₁ size c strong B L h A
  have split (a) (n₁ n₂) (d₁ : Distinct Y.OfBatch n₁ (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A) ∅)
      (d₂ : Distinct Y.OfRun n₂ (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A) ∅) :
      SeedEngine.Keyed.prf S.E.oracle (fun k (z : P.Dg × Y.keying.Label) => L.F z.1 k z.2)
        (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A) =
      SeedEngine.Keyed.prf S.E.oracle L.F₀ ((L.inner T W A a).via (expanding L.first)) +
        (∑ m ∈ range (c * n₁), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A a)) +
        ∑ m ∈ range (c * n₂), prg L.second S.E.oracle (toLabel L.second L.run m (L.outer T W A a))) := by
    have parts {n} := fun long long' => (SeedEngine.Keyed.partCalls _ _ _ _ L.π
      (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} a A) c n).2.2 long long'
    refine (SeedEngine.Keyed.inParts _ _ _ _ _ L.π S.E.oracle _ _).trans ?_
    refine (SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle (fun k b => L.first b (L.F₀ k b)) L.second L.run _ _
      (fun b => (L.plain b).2) (parts _ _ (fun z i => (L.parts z i).2) (fun z k => L.count z (.inr k)) d₂)).trans ?_
    rw [← add_assoc]
    congr 1
    exact SeedEngine.Keyed.Proof.longStreams _ _ _ _ _ _ S.E.oracle L.F₀ L.first L.batch _ _ (fun b => (L.plain b).1)
      (distinct_expanding _ (parts _ _ (fun z i => (L.parts z i).1) (fun z k => L.count z (.inl k)) d₁))
  rw [add_assoc, setTerms, Keyring.Long.terms, ← sum_singleton (fun U : S.E.Sets =>
    ∑ m ∈ range (c * (s₀ + s₁)), prg L.first S.E.oracle (toLabel L.first L.batch m (L.inner T W A (.inl U))) +
      ∑ m ∈ range (c * (size * s₁)), prg L.second S.E.oracle (toLabel L.second L.run m (L.outer T W A (.inl U)))) S.E.plus,
    ← sum_sets, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases a with U | p
  · have := longLabels H Γ G S Y P T L.F W C cap s₀ s₁ size strong B h (.inl U)
    exact split _ _ _ this.1 this.2
  · have kc := (SeedEngine.Keyed.Proof.keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × Y.keying.Label) => L.F z.1 k z.2)
      (fun z => Y.keying.keyOf z.2) ∅ (hiddenSets {S.E.plus}) (.inr p) (revealed T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} A) 0).1
    have zero {long : P.Dg × Y.keying.Label → Prop} (k : ∀ z, long z → Y.keying.keyOf z.2 ≠ .inr p) :
        Distinct long 0 (setSolver T S.X L.F Wire.opens (wiredSimulator W) {S.E.plus} (.inr p) A) ∅ :=
      distinct_none (kc.of_le fun x => by
        rcases x with y | z
        · simp
        · simpa using k z)
    refine (split _ 0 0 (zero ?_) (zero ?_)).trans (by simp)
    · rintro ⟨n, l⟩ (⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) <;> exact nofun
    · rintro ⟨n, l⟩ ⟨_, _, _, _, rfl⟩; exact nofun

theorem wholeCipher : WholeCipher := by
  intro H Γ G S Y P T W C cap s₀ s₁ size c strong B L h Blk κ _ _ _ _ enc C₁ C₂ b₁ b₂ l₁ l₂ g₁ g₂ A gap
  have one {n : ℕ} {f g : ℕ → ℝ} {e : ℝ} (k : ∀ m, |f m - g m| ≤ e) : |∑ m ∈ range n, f m - ∑ m ∈ range n, g m| ≤ n * e := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ => k m).trans (by rw [nsmul_eq_mul, card_range]))
  have main : gap ≤ c * (s₀ + s₁) * (b₁ * (b₁ - 1) / 2 / Fintype.card Blk) +
      c * (size * s₁) * (b₂ * (b₂ - 1) / 2 / Fintype.card Blk) := by
    have a₁ := one (n := c * (s₀ + s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₀ L.first L.batch (L.inner T W A (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.batch C₁ L.Y₀ L.first b₁ l₁ g₁ _ k.2.1 k.2.2.1).1
    have a₂ := one (n := c * (size * s₁)) fun m =>
      have k := SeedEngine.Keyed.longCalls _ _ _ _ L.Y₁ L.second L.run (L.outer T W A (.inl S.E.plus)) m 0
      (SeedEngine.Keyed.inCounterMode _ _ _ _ _ _ S.E.oracle enc L.run C₂ L.Y₁ L.second b₂ l₂ g₂ _ k.2.1 k.2.2.1).1
    simp only [gap, A]
    rw [wholeLong H Γ G S Y P T W C cap s₀ s₁ size c strong B L h]
    push_cast at a₁ a₂
    rw [abs_le] at a₁ a₂ ⊢
    constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]
  refine ⟨main, fun card hc hs hz h₁ h₂ => main.trans_lt ?_⟩
  have sq {b : ℕ} {e : ℝ} (k : (b : ℝ) ≤ e) : (b * (b - 1) / 2 / Fintype.card Blk : ℝ) ≤ e * e / 2 / 2 ^ 128 := by
    rw [card, Nat.cast_pow, Nat.cast_ofNat]
    have : (0 : ℝ) ≤ b := b.cast_nonneg
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith) (by norm_num)) (by positivity)
  have pos (b : ℕ) : (0 : ℝ) ≤ b * (b - 1) / 2 / Fintype.card Blk := by
    rcases b with _ | b
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  have c' : (c : ℝ) ≤ 3 := by exact_mod_cast hc
  have s' : (s₀ + s₁ : ℝ) ≤ 2 ^ 66 := by exact_mod_cast hs
  have s'' : (s₁ : ℝ) ≤ 2 ^ 66 := by exact_mod_cast (Nat.le_add_left _ _).trans hs
  have z' : (size : ℝ) ≤ 32 := by exact_mod_cast hz
  calc _ ≤ (3 : ℝ) * 2 ^ 66 * (3 * 2 ^ 19 * (3 * 2 ^ 19) / 2 / 2 ^ 128) + 3 * (32 * 2 ^ 66) * (2 ^ 13 * 2 ^ 13 / 2 / 2 ^ 128) := by
        refine add_le_add (mul_le_mul (by gcongr) (sq (by exact_mod_cast h₁)) (pos _) (by positivity))
          (mul_le_mul (by gcongr) (sq (by exact_mod_cast h₂)) (pos _) (by positivity))
    _ < _ := by norm_num
end ExactSeeds.Joined.Proof
