import LowerBounds.Aggregate.Whole.Statement
import LowerBounds.Aggregate.Proof.World
/-! # The count for whole signatures -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

/-- A fixed string fixes what the decoder returns, and each signer returns that signature with probability at most `u`. -/
theorem Scheme.Pr_decoded {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N)
    [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F] (T len : ℕ)
    (dec : A.Ω → (D × W → C) → List Bool → Fin N → Option S) (Fine : K → (W → C) → Prop) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : ∀ k g s, Fine k g → (Pr fun ys : Fin L → Y => G.sign k g ys = some s) ≤ u) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => (A.out z (A.sigs G z)).length ≤ len ∧
      T ≤ (A.named (A.st z) (A.out z (A.sigs G z))).card ∧ ∀ j ∈ A.named (A.st z) (A.out z (A.sigs G z)),
        ((A.sigs G z j).isSome ∧ dec z.ω z.H (A.out z (A.sigs G z)) j = A.sigs G z j) ∧
        Fine (A.key z.ω j) fun w => z.H (A.mu z.ω j, w)) ≤ (strings len).card * u ^ T := by
  refine Coins.nonces.Pr_le fun z => ?_
  let E : List Bool → Fin N → (Fin L → Y) → Prop := fun a j ys =>
    (∃ s, dec z.ω z.H a j = some s ∧ G.sign (A.key z.ω j) (fun w => z.H (A.mu z.ω j, w)) ys = some s) ∧
      Fine (A.key z.ω j) fun w => z.H (A.mu z.ω j, w)
  have one : ∀ a j, Pr (E a j) ≤ u := fun a j => by
    by_cases hf : Fine (A.key z.ω j) fun w => z.H (A.mu z.ω j, w)
    swap
    · exact (Pr_mono (F := fun _ => False) fun ys hy => hf hy.2).trans (Pr_false.trans_le hu0)
    cases e : dec z.ω z.H a j with
    | none =>
      exact (Pr_mono (F := fun _ => False) fun ys ⟨⟨s, h, _⟩, _⟩ => by simp [e] at h).trans (Pr_false.trans_le hu0)
    | some s => exact (Pr_mono fun ys ⟨⟨s', h, h'⟩, _⟩ => h'.trans (h.symm.trans e)).trans (hu _ _ s hf)
  calc _ ≤ Pr fun ys : Fin N → Fin L → Y => ∃ a ∈ strings len, T ≤ (A.named (A.st z) a).card ∧
          ∀ j ∈ A.named (A.st z) a, E a j (ys j) := by
        refine Pr_mono fun ys hy => ⟨_, mem_strings hy.1, hy.2.1, fun j hj => ?_⟩
        obtain ⟨⟨h1, h2⟩, h3⟩ := hy.2.2 j hj
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h1
        exact ⟨⟨s, h2.trans hs, hs⟩, h3⟩
    _ ≤ ∑ a ∈ strings len, Pr fun ys : Fin N → Fin L → Y => T ≤ (A.named (A.st z) a).card ∧
          ∀ j ∈ A.named (A.st z) a, E a j (ys j) := Pr_exists _ _
    _ ≤ ∑ _a ∈ strings len, u ^ T := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : T ≤ (A.named (A.st z) a).card
        swap
        · exact (Pr_mono (F := fun _ => False) fun ys hy => ha hy.1).trans (Pr_false.trans_le (by positivity))
        obtain ⟨U, hU, hc⟩ := exists_subset_card_eq ha
        let f : Fin T → Fin N := U.orderEmbOfFin hc
        have e : (Pr fun ys : Fin T → Fin L → Y => ∀ i, E a (f i) (ys i)) = ∏ i, Pr (E a (f i)) := by
          convert Pr_pi fun i => E a (f i)
        refine (Pr_mono fun ys hy i => hy.2 (f i) (hU (U.orderEmbOfFin_mem hc i))).trans
          (((Lens.sub (U.orderEmbOfFin hc).injective).Pr_get fun ys : Fin T → Fin L → Y =>
            ∀ i, E a (f i) (ys i)).trans_le (e.trans_le ?_))
        exact (prod_le_prod₀ (fun i _ => Pr_nonneg _) fun i _ => one a (f i)).trans (by simp)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L) (dec : A.Decoder)

/-- The calls to the two further oracles in the honest run with the decoder. -/
def decReads (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) : List (Ks × Rn × D ⊕ B × Fin L) :=
  let st := (A.setup z.ω.1).eval z.H z.ω.2
  (A.setup z.ω.1).reads z.H z.ω.2 ++ (A.agg (A.shown st) z.r (A.scheme.sigs G z)).reads z.H z.ω.2 ++
    (dec st ((A.agg (A.shown st) z.r (A.scheme.sigs G z)).eval z.H z.ω.2) z.H).reads z.H z.ω.2

theorem recovers_congr {n len : ℕ} (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (T)
    (h : Alg3.Agree (A.decReads G dec z) z.ω.2 T) (hs : A.Recovers G dec n len (A.withT z T z.ys)) :
    A.Recovers G dec n len z := by
  have a1 : Alg3.Agree ((A.setup z.ω.1).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [decReads, hu]), fun v hv => h.2 v (by simp [decReads, hv])⟩
  have a2 : Alg3.Agree ((A.agg (A.shown ((A.setup z.ω.1).eval z.H z.ω.2)) z.r (A.scheme.sigs G z)).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [decReads, hu]), fun v hv => h.2 v (by simp [decReads, hv])⟩
  have a3 : Alg3.Agree ((dec ((A.setup z.ω.1).eval z.H z.ω.2) ((A.agg (A.shown ((A.setup z.ω.1).eval z.H z.ω.2)) z.r
      (A.scheme.sigs G z)).eval z.H z.ω.2) z.H).reads z.H z.ω.2) z.ω.2 T :=
    ⟨fun u hu => h.1 u (by simp [decReads, hu]), fun v hv => h.2 v (by simp [decReads, hv])⟩
  have e : A.scheme.sigs G (A.withT z T z.ys) = A.scheme.sigs G z := rfl
  unfold Recovers Scheme.out Scheme.st at hs ⊢
  rw [e] at hs
  generalize A.scheme.sigs G z = σ at *
  simp only [scheme, withT, Alg3.run_fix, id] at hs ⊢
  rwa [Alg3.eval_congr _ _ a1, Alg3.eval_congr _ _ a2, Alg3.eval_congr _ _ a3] at hs
end Hedged

namespace MLDSA
open Common
set_option exponentiation.threshold 26000

/-- Key and signature fix the nonce. -/
theorem nonce_fixed {k : Key} {y y' : Nonce} {c c' : Seed} {s : Signature} (h : respond k y c = some s)
    (h' : respond k y' c' = some s) : y = y' := by
  simp only [respond, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
  have e := h.2.trans h'.2.symm
  simp only [Signature.mk.injEq] at e
  obtain ⟨rfl, e, -⟩ := e
  exact val_injective (add_right_cancel e)

theorem card_Nonce : Fintype.card Nonce = 2 ^ 25600 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 1048576 = 2 ^ 20 by norm_num, ← pow_mul]

theorem whole_le {k : Key} {h : W1 → Seed} (g : Good k h) (L : ℕ) (s : Signature) :
    (Pr fun ys : Fin L → Nonce => signer.sign k h ys = some s) ≤ 1 / 2 ^ 25593 := by
  have one : (Pr fun y => ∃ s', signer.attempt k h y = some s' ∧ s' = s) ≤ 1 / Fintype.card Nonce :=
    Pr_le_inv fun a b ⟨_, ha, e⟩ ⟨_, hb, e'⟩ => by
      subst e e'
      unfold Signer.attempt at ha hb
      rw [signer_respond] at ha hb
      exact nonce_fixed ha hb
  refine (Pr_mono fun ys hy => ⟨s, hy, rfl⟩).trans
    ((signer.Pr_sign k h (· = s) (by norm_num) (rate_ge_82 g) one L).trans ?_)
  rw [card_Nonce, Nat.cast_pow, Nat.cast_ofNat, show 25600 = 25593 + 7 from rfl, pow_add]
  have : (0 : ℝ) < 2 ^ 25593 := by positivity
  generalize (2 : ℝ) ^ 25593 = x at *
  rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) this]
  linarith

theorem whole65_holds : Whole65 := by
  intro M Ω₀ _ N L A e dec T R len δ hS hR hc p hp
  have t := A.transfer (F := Unit) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (fun z => ¬ A.Recovers signer dec T len z)
    (A.decReads signer dec) (fun z => hR ..) fun z T hT hz hz' => hz (A.recovers_congr signer dec z T hT hz')
  rw [Pr_not, Pr_not, card_Rho, card_Dig] at t
  have bad : (Pr fun z : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Unit N L =>
      ∃ j, ¬ Good (A.scheme.key z.ω j) fun w => z.H (A.scheme.mu z.ω j, w)) ≤ N / 2 ^ 54 :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (A.scheme.Pr_row (fun k g => ¬ Good k g) j).trans_le
      (Pr_mono_inst ((((world A e).comp (World.parts j)).beside.Pr_get fun p : Parts × (W1 → Seed) =>
        ¬ Good (toKey p.1) p.2).trans_le (Pr_bad.trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 54)))
        fun p hp g => hp (by rw [key_eq A e hS]; exact g))).trans (by simp [div_eq_mul_inv]))
  have cnt := A.scheme.Pr_decoded signer (F := Unit) (L := L) T len
    (fun ω H a => (dec ((A.scheme.setup ω).run H).1 a H).eval H ω.2) Good (u := 1 / 2 ^ 25593) (by positivity)
    fun k g s hg => whole_le hg L s
  have key := (Pr_mono (E := A.Recovers signer dec T len) fun z hz => ?_).trans ((Pr_or _ _).trans (add_le_add cnt bad))
  swap
  · by_cases hb : ∃ j, ¬ Good (A.scheme.key z.ω j) fun w => z.H (A.scheme.mu z.ω j, w)
    · exact .inr hb
    · exact .inl ⟨hz.1, hz.2.1, fun j hj => ⟨hz.2.2 j hj, not_not.1 fun g => hb ⟨j, g⟩⟩⟩
  have a3 : (N : ℝ) * (N + R) * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ N * (N + R) / 2 ^ 255 :=
    (mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 ≤ 1 / 2 ^ 255) (by positivity)).trans_eq
      (mul_one_div _ _)
  have h2 : p ≤ 2 ^ (len + 1) * (1 / 2 ^ 25593) ^ T := by
    have : ((strings len).card : ℝ) * (1 / 2 ^ 25593) ^ T ≤ 2 ^ (len + 1) * (1 / 2 ^ 25593) ^ T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (card_strings len).le) (by positivity)
    generalize ((1 : ℝ) / 2 ^ 25593) ^ T = x at *
    simp only [p]
    linarith
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, one_div, Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h3
  rw [one_div, Real.logb_inv]
  push_cast at h3
  linarith
end MLDSA
end LowerBounds.Aggregate
