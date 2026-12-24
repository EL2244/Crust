import MoulinCores.Statement.Quantum
import MoulinCores.Proof.Join
import Common.KeyOnly.Proof.Wrap
import Common.Hops.Proof.Mono

/-! # The bound for any gains -/
noncomputable section
namespace MoulinCores.Gained
open Common Common.KeyOnly Finset Function Classical Join
open scoped ENNReal
variable {p : Profile} (C : Finset p.Party) (N : Counts)

theorem spends_of_costs {Q α : Type} {R : Q → Type} {o : Q → Bool} {x : Prog Q R α} {n : ℕ}
    (h : Costs (fun y => (o y).toNat) x n) : Law.Spends o x n fun _ _ => True :=
  Law.spends_of_calls (costs_iff.1 h) le_rfl fun _ _ _ => trivial

/-- The host of `around`. -/
def signers : (x : Bytes ⊕ Call p) → Book p → Code p (Two (fun _ => Out) Call.Reply x × Book p)
  | .inl x, B => (·, B) <$> hash x
  | .inr x, B => Book.step C N x B
theorem around_eq {α : Type} (A : Adversary p α) : around C N A = A.serve (signers C N) {} := by
  unfold around
  congr 1
theorem result_eq (A : Adversary p (Bytes × Sig)) :
    Prod.fst <$> around C N A = wrapped (pure {}) (signers C N) (fun a _ => pure a) A := by
  rw [around_eq]; rfl
theorem forwards : KeyOnly.Forwards (signers C N) Sum.isLeft Sum.isLeft := by
  rintro (x | c) s h
  · exact ⟨.inl x, id, rfl, rfl⟩
  · cases h
theorem step_asks (x : Call p) (B : Book p) : Costs (fun y => (!Sum.isLeft y).toNat) (Book.step C N x B) 3 :=
  costs_step C N (j := 0) (fun _ => le_rfl) (by omega) (fun _ => by simp) (fun _ _ _ _ => le_rfl) x B

variable {A : Adversary p (Bytes × Sig)} {m : ℕ} {v : Gains}
theorem result_bounds (sends : Sends Sum.isLeft (fun _ : Unit => A) m) (h : v.Bounds Sum.isLeft fun _ : Unit => A) :
    (v.under (fun k => k) (4 * m + 0)).Bounds Sum.isLeft fun _ : Unit => Prod.fst <$> around C N A := by
  rw [result_eq]
  have : Nonempty (Book p) := ⟨{}⟩
  refine bounds_wrapped (p := pure {}) (e := 0) (last := fun (a : Bytes × Sig) _ => pure a) trivial (forwards C N) sends ?_ (fun _ _ => trivial) h
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (step_hashes C N x B)
theorem result_sends (sends : Sends Sum.isLeft (fun _ : Unit => A) m) :
    Sends Sum.isLeft (fun _ : Unit => Prod.fst <$> around C N A) (3 * m + 0) := by
  rw [result_eq]
  refine sends_wrapped (p := pure {}) (e := 0) (last := fun (a : Bytes × Sig) _ => pure a) trivial (forwards C N) sends ?_ fun _ _ => trivial
  rintro (x | x) B hx
  · exact absurd rfl hx
  · exact spends_of_costs (step_asks C N x B)

/-- The gains, read at `n` own calls or more. -/
def atLeast (v : Gains) (n : ℕ) : Gains where
  hideX k l := v.hideX k (max l n)
  hideE k l := v.hideE k (max l n)
  search k l := v.search k (max l n)
  collide k l := v.collide k (max l n)
  freshX k l := v.freshX k (max l n)
  freshE k l := v.freshE k (max l n)
  factor k l := v.factor k (max l n)
theorem atLeast_bounds {I Q α : Type} {R : Q → Type} {o : Q → Bool} {B : I → Prog Q R α} (h : v.Bounds o B) (n : ℕ) :
    (atLeast v n).Bounds o B :=
  Hop.bounds_mono h (fun k _ => k) (fun _ l => max l n) (fun _ _ => le_rfl) (fun _ _ => le_max_left ..)
    (fun _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩) fun _ _ _ _ => le_rfl

/-- The late signer's game, for any gains. -/
theorem late_le (close : StepClose) (ok : p.Ok) (h : v.Bounds Sum.isLeft fun _ : Unit => A)
    (sends : Sends Sum.isLeft (fun _ : Unit => A) m) {y : ℝ} (hy : 0 < y)
    (le : World.rom.nma65 true (forger N C A) + v.collide 1 (64 * (m + 1)) (bits 512) + bits 512 ≤ y) :
    Pr (gameAll (late p N) (lateCaps N) (Prod.fst <$> around C N A)) ≤ lifted (smoothFactor ^ N.tries * y)
      (v.freshX 1 (64 * (m + 1)) N.tries (bits 3072)) (v.freshE 1 (64 * (m + 1)) N.tries (bits 3072)) := by
  obtain ⟨cl, fresh, light⟩ := close p N ok
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have none : KeyOnly.spoilt (late p N) (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts (late p N) (lateCaps N) _ (Prod.fst <$> around C N A) fresh).1
  have near := forgery_to_key_only (late p N) (lateCaps N) Stock.key (fun _ => True) [⟨smoothFactor ^ N.tries, 1, 0⟩] 1 y
    (Prod.fst <$> around C N A) ((atLeast v (64 * (m + 1))).under (fun k => k) (4 * m + 0)) (3 * m + 0) 2
    (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩) cl zero_le_one
    (fun x => by rw [ENNReal.ofReal_one, one_mul]) (bits_pos _).le light (result_sends C N sends)
    (result_bounds C N sends (atLeast_bounds h _)) hy (by
      rw [one_mul, toNma_late]
      simp only [Gains.under, atLeast]
      rw [max_eq_right (by omega), ← bits_ofNat 512]
      exact le)
  rw [none] at near u
  simp only [Near, chain, Real.rpow_one, add_zero, lateCaps, Gains.under, atLeast] at near
  rw [max_eq_right (by omega)] at near
  refine (u.trans_eq (add_zero _)).trans ?_
  have z : 0 ≤ Pr (KeyOnly.game (late p N) (lateCaps N) (Prod.fst <$> around C N A)) := ENNReal.toReal_nonneg
  rw [← Real.sq_sqrt z]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) near 2

end MoulinCores.Gained

namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Join

theorem anyGains (h₁ : Shows) (h₂ : StepBeside) (h₃ : StepRuled) (h₄ : StepHash) (h₅ : StepClose) : AnyGains := by
  intro p C N A v m α y ok hC hQ h2 h1024 bounds sends hy n le
  have a0 : 0 < 1 / α := by positivity
  have a1 : 1 / α < 1 := by rw [div_lt_one (by linarith)]; linarith
  have b := Join.bits_pos 167
  have E := Real.exp_pos (N.tests * loss p.k α)
  have e1 := h₃ p N C A ok hC
  have e2 := mean_good_le (ideal Stock.key) GoodKey (f := fun key => Pr (beside N C A key.pub.pk (ruled N key) ({}, {})))
    (g := fun key => Pr (beside N C A key.pub.pk (blind N key.pub) ({}, 0))) (a := 2 * N.tests * bits 167)
    (c := smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k α)) (θ := 1 - 1 / α) (by positivity)
    (by have := Join.one_le_smoothFactor; positivity) (by linarith) (by linarith) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ..))
    fun key hk => h₂ p N C A key.pub.pk _ _ _ _ _ _ _ (h₁ p N key α ok hQ h2 h1024 hk.1 hk.2.1 hk.2.2.1 hk.2.2.2)
  have e3 := (h₄ p N C A ok hC).trans (Gained.late_le C N h₅ ok bounds sends hy le)
  have e4 := Real.rpow_le_rpow ENNReal.toReal_nonneg e3 (show 0 ≤ 1 - 1 / α by linarith)
  have t : 2 * N.tests * bits 167 = N.tests * bits 166 := by rw [bits_ofNat 167, bits_ofNat 166]; ring
  refine e1.trans ?_
  rw [boundAt, add_assoc, ← t]
  exact add_le_add_right (e2.trans (add_le_add_right (mul_le_mul_of_nonneg_left e4
    (by have := Join.one_le_smoothFactor; positivity)) _)) _

end MoulinCores
