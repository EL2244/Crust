import Rime.Counted.Proof.Answers.Check
import Rime.Counted.Proof.Answers.TypedRun
import Rime.Counted.Proof.Answers.Xof
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
namespace Rime.Counted.Answers
open Classical Cost.Val Common Rime.Keygen Cost.Flat Cost.Circuit.Lazy
open Cost.Circuit
open Rime
open Common (Bytes Out Prog call)
open Rime.Shake (Hash Ans moveString)
open Cost.Data (code)
variable {x : Caps} {Q' : Type} [_root_.Cost.Data Q'] {R' : Q' → Type} [∀ z, _root_.Cost.Data (R' z)] {D : Val → PMF ℤ} {π : Prices} {i : ℕ} {θ : Ghost x} {v : Val}

abbrev kindC : Code := .comp .fst (.comp .snd .fst)
abbrev ansC (k₀ k₁ : Code) : Code := .ite kindC k₁ k₀
theorem pz_yes {L a g b c c' P Q w m Φ} (B : Gp L a g b P (Is 1) m) (H : Pz L a g c P Q w Φ) : Pz L a g (.ite b c c') P Q w fun n => Φ n + m + 1 := by
  obtain ⟨F, N, h1, h2⟩ := H
  refine ⟨fun d => F d + m + 1, N, fun t p => ?_, fun d n l => ⟨by have := (h2 d n l).1; beta_reduce; omega, lev_top ..⟩⟩
  obtain ⟨z, e1, e2, e3⟩ := B t p; obtain ⟨y, k1, k2, k3⟩ := h1 t p
  rw [lay_then e1 (by rw [show z.out = _ from e2]; nofun) (by rw [show z.out = _ from e2]; nofun) k1]
  have : _ ≤ m := (e3 _ _ (none_le .none)).1
  exact fine_laid k2 (fun D => by have := (k3 _ _ (none_le D)).1; omega) fun d D e _ _ => ⟨by have := (k3 _ _ e).1; omega, (k3 _ _ e).2⟩
def Within (x : Caps) (i j W ρ : ℕ) (c : Code) (t : Shape) (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ a g w, ∃ Q k Φ, k ≤ W + 1 ∧
  Pz (lends x i) a g c (In j w (· = t)) Q k Φ ∧ ∀ n p, n ≤ ρ * p + 3 → (min n W + ρ - 2) / ρ ≤ p → Φ n + 6 ≤ B a g w p
theorem answers_of {c : ℕ → ℕ} {ans : (z : Hash) → Low x R' (Ans x.L z)} {k₀ k₁ : Code} {φ : Shape} {n₀ n₁ : ℕ → ℕ}
    (r₀ : ∀ y : Bytes, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 0) (code y))) v) (ans (.inl y)) (sized (2 ^ 23)) k₀ (n₀ (code y).size))
    (r₁ : ∀ y : Bytes, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 1) (code y))) v) (ans (.inr (moveString x.C θ.τ y))) (sized (2 ^ 23)) k₁
      (n₁ (code y).size)) (s₀ : ∀ ℓ, n₀ ℓ + ℓ + 10 ≤ steps π c 0 (ℓ + 4)) (s₁ : ∀ ℓ, n₁ ℓ + ℓ + 11 ≤ steps π c 1 (ℓ + 5))
    (l₀ : Within x i 0 10753 1344 k₀ (φ.fill v) fun a g w p => units c a g 0 w p) (l₁ : Within x i 1 (8 * x.L + 1) 1088 k₁ (φ.fill v) fun a g w p => units c a g 1 w p) :
    Answers x (library x D π i) π i c θ ans (ansC k₀ k₁) φ v := by
  refine ⟨fun | .inl y => ?_ | .inr y => ?_, fun j hj a g w => ?_⟩
  · have e : (code (Sum.inl (.inl y) : Call x)).size = (code y).size + 4 := by change 1 + (1 + (code y).size + 1) + 1 = _; omega
    rw [e]
    exact (ex_else (To.now (c := kindC) (j := 5) rfl) (r₀ y)).out.mono fun _ _ _ q => ⟨q.1, by have := q.2; have := s₀ (code y).size; change _ ≤ steps π c 0 _; omega⟩
  · have e : (code (Sum.inl (.inr y) : Call x)).size = (code y).size + 5 := by change 1 + (2 + (code y).size + 1) + 1 = _; omega
    rw [e]
    exact (ex_if (To.now (c := kindC) (j := 5) rfl) one_ne_zero (r₁ y)).out.mono fun _ _ _ q => ⟨q.1, by have := q.2; have := s₁ (code y).size; change _ ≤ steps π c 1 _; omega⟩
  have test : Gp (lends x i) a g kindC (In j w (· = φ.fill v)) (Is j) 5 := (gp_fst.then gp_snd).then gp_fst
  have m : In j w (· = φ.fill v) (.node (site j w) (φ.fill v)) := ⟨trivial, ⟨trivial, rfl, trivial, rfl, rfl⟩, rfl⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · obtain ⟨Q, k, Φ, h1, h2, h3⟩ := l₀ a g w
    obtain ⟨u, e1, e2⟩ := Pz.ends (ρ := 1344) (rz_no (c := k₁) ((test.into (Q' := Num 0 0) fun _ e => e ▸ num_zero).pz (w := 0)) h2) m h1 (by decide)
    exact ⟨u, e1, fun d => let ⟨n, a1, a2, a3⟩ := e2 d; a3.trans (_root_.le_trans (by omega) (h3 n _ a1 a2))⟩
  · obtain ⟨Q, k, Φ, h1, h2, h3⟩ := l₁ a g w
    obtain ⟨u, e1, e2⟩ := Pz.ends (ρ := 1088) (pz_yes (c' := k₀) test h2) m h1 (by decide)
    exact ⟨u, e1, fun d => let ⟨n, a1, a2, a3⟩ := e2 d; a3.trans (h3 n _ a1 a2)⟩
theorem long_le : x.L ≤ longOf x.ρ ∧ whole x ≤ wholeOf x.ρ := by
  have l : x.L = 100 + 4416 * (pieceSets x.G).length + 32 * (x.ρ.n + (pieceSets x.G).length) + 192 * bits x.ρ.t * (x.ρ.K + 4) := rfl
  have : (pieceSets x.G).length ≤ x.ρ.n.choose (x.ρ.t - 1) := Costs.parts_length x.G
  have : x.L ≤ longOf x.ρ := by unfold longOf; omega
  exact ⟨this, Nat.div_le_div_right (by omega)⟩
variable {c : ℕ → ℕ} {k : ℕ} {st h₀ h₁ : List ℕ} {T₀ T₁ : List (ℕ × Tier)} {t : Shape}
theorem own_within (h : Prints c (nums k st [2, 0, 1, 0] h₁ [(0, ownTier')] T₁)) : Within x i 0 10753 1344 ownC t fun a g w p => units c a g 0 w p := fun a g w =>
  let ⟨Φ, h1, h2⟩ := own_lay; ⟨_, _, Φ, by decide, h1, fun n p a1 a2 => by
    have := h2 n p a1 a2
    beta_reduce; rw [units_eq h (by decide) (by simp)]; simp [upto_cons, upto, at_zero, Tier.at, ownTier, ownTier', Tier.add, Tier.zero] at this ⊢; omega⟩
theorem patch_within {rho P} (K : Kept rho P v) (h : Prints c (nums k st [3, 0, 1, 0] h₁ [(0, patchTier')] T₁)) :
    Within x i 0 10753 1344 patchC ((latForm x).fill v) fun a g w p => units c a g 0 w p := fun a g w =>
  let ⟨Φ, h1, h2⟩ := patch_lay K; ⟨_, _, Φ, by decide, h1, fun n p a1 a2 => by
    have := h2 n p a1 a2
    beta_reduce; rw [units_eq h (by decide) (by simp)]; simp [upto_cons, upto, at_zero, Tier.at, patchTier, patchTier', Tier.add, Tier.zero] at this ⊢; omega⟩
def testOf (x : Caps) (sis : Bool) : Code := if sis then typedC x else .num 0
variable {up sis : Bool} {s : Seen x} (r : x.ρ ∈ Rime.rows) (V : View up s.d s.gid s.set v) (hs : sis → up) (hn : progN (prog x.ρ.n up sis (pars x)) ≤ k)
include r V hs hn
theorem sha_within {k'} (hi : sis → i = 4) (h : Prints c (nums k' st h₀ [3 + 5 * sis.toNat, sis.toNat, 1 + sis.toNat, 0] T₀ (table x.ρ up sis k))) :
    Within x i 1 (8 * x.L + 1) 1088 (shaC x.ρ.n up sis (pars x) (testOf x sis)) ((form x up).fill v) fun a g w p => units c a g 1 w p := fun a g w => by
  obtain ⟨Y, y1, y2, y3⟩ := table_ge (k := k) (pars_ok r).row hs w
  have T : Gp (lends x i) a g (testOf x sis) (In 1 w (· = (form x up).fill v)) (Num 1 1)
      (if sis then 57200 + 3 * w + w * w.size + if w < pubBits x.ρ then 0 else 2250000 else 1) := by
    cases sis; exacts [gp_num.into fun _ e => e ▸ num_zero, typed_lay r]
  obtain ⟨Φ, h1, h2⟩ := pz_sha r V hi y1 y2 T hn
  refine ⟨_, _, Φ, le_rfl, h1, fun n p a1 a2 => ?_⟩
  have := h2 n p a1 a2; have := y3 a g (p - 1)
  beta_reduce; rw [units_eq (j := 1) h (by decide) table_len]
  cases sis <;> simp only [List.getD_cons_zero, List.getD_cons_succ, if_true, Bool.false_eq_true, if_false, Bool.toNat_true, Bool.toNat_false, one_ne_zero,
    Nat.add_zero, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.mul_one] at * <;> omega
theorem sha_run (C : up → CellView s v) {below : Bytes → Low x R' Out}
    (hB : sis → ∀ y, _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (code y) (pb <$> below y) (numOf 2049) .ask ((code y).size + 100 + π.g * ((code y).size / 1088 + 2))) (y : Bytes) :
    _root_.Cost.Ex (library x D π i) 0 (port x R' D π i θ) (pair (pair (num 0) (pair (num 1) (code y))) v) (thinOf up sis s below (moveString x.C θ.τ y)) (sized (2 ^ 23))
                  (shaC x.ρ.n up sis (pars x) (testOf x sis)) (600001 + 517000 * sis.toNat + (104 + 16 * k) * longOf x.ρ + 3020 * k + (4 + 81 * sis.toNat) * (code y).size +
                    π.g * (5 + k + (2 + k) * wholeOf x.ρ + (1 + sis.toNat) * ((code y).size / 1088))) := by
  have c := covered_at (pars_ok r).row hs
  simp only [covered, Bool.and_eq_true, List.all_eq_true] at c
  have G : good x.ρ.n up sis 6657 := (c.2 (6657, 6657) (by cases sis <;> simp [spans, marks])).1.1
  have T : To (library x D π i) (pair (pair (num 0) (pair (num 1) (code y))) v) (testOf x sis) (num (if sis ∧ typed x y then 1 else 0)) (1 + sis.toNat * (517000 + 80 * (code y).size)) := by
    cases sis
    · rw [if_neg (by simp)]; exact (To.lit 0).le (by simp)
    · simp only [true_and]; exact (typed_run r y).le (by simp)
  refine (ex_sha r V C G c.1.1 y hn T fun u => hB u y).mono (fun _ _ => id) ?_
  have := Nat.mul_le_mul_left (104 + 16 * k) (long_le (x := x)).1
  have := Nat.mul_le_mul_left π.g (Nat.mul_le_mul_left (2 + k) (long_le (x := x)).2)
  ring_nf at *; omega
omit r V hs hn in
theorem sha_steps {k' ρ} {s₀ s₁ s₂ s₃} (h : Prints c (nums k' ([s₀, s₁, s₂, s₃] ++ shaSteps ρ sis k) h₀ h₁ T₀ T₁)) (ℓ : ℕ) :
    600001 + 517000 * sis.toNat + (104 + 16 * k) * longOf ρ + 3020 * k + (4 + 81 * sis.toNat) * ℓ +
      π.g * (5 + k + (2 + k) * wholeOf ρ + (1 + sis.toNat) * (ℓ / 1088)) + ℓ + 11 ≤ steps π c 1 (ℓ + 5) := by
  have := Nat.mul_le_mul_left (π.g * (1 + sis.toNat)) (show ℓ / 1088 ≤ (ℓ + 5) / 1088 by omega)
  rw [steps_eq h (by decide)]; simp only [shaSteps, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ]
  ring_nf at *; omega
omit r V hs hn in
theorem xof_steps {k' s₀ s₁ l} (h : Prints c (nums k' (s₀ :: s₁ :: 8 :: 1 :: l) h₀ h₁ T₀ T₁)) {a b} (ha : a + 10 ≤ s₀) (hb : b + 1 = s₁) (ℓ : ℕ) :
    a + b * ℓ + π.g * ((ℓ - 1) / 1088 + 8) + ℓ + 10 ≤ steps π c 0 (ℓ + 4) := by
  have := Nat.mul_le_mul_left π.g (show (ℓ - 1) / 1088 ≤ (ℓ + 4) / 1088 by omega)
  subst hb; rw [steps_eq h (by decide)]; simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ]
  ring_nf at *; omega
end Rime.Counted.Answers
