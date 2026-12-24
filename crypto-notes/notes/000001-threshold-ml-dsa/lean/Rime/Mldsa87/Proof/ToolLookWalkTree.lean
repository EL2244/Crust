import Quantum.Proof.RangeDepthWalkTree
import Rime.Mldsa87.Proof.ToolLookWalkNode
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Quantum.Deep.Walk
variable {C Y U A A' α : Type} [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A] [Fintype A'] {S : Regs}

theorem len_real {B : Type} [Fintype B] (L : Finset C) (Ψ : Joint B C Y U A) : len (real L Ψ) = √(∑ w, ∑ b, ‖Ψ b w‖ ^ 2) := by
  rw [real, Rot.len_rot (genR_skew _), len_emb]
variable (a : C → Y → A) (a' : C → Y → A') (E : α → Prop) (s₀ s₁ : ℕ) (b g τ : ℝ)
def Holds (t : Tree S C (fun _ => Y × U) α) (q d N : ℕ) : Prop := ∀ (m m₀ : ℕ) (L : Finset C) Ψ Ψ' ω, m + q + N ≤ s₀ + s₁ →
  m₀ + q ≤ s₀ → #L + N ≤ s₁ → Thin m ω → On (Few (fun _ => ∅) L m₀) (real L Ψ) → On (Few (fun _ => ∅) L m₀) (real L Ψ') →
  √(Walk.P a E t Ψ) ≤ √(Walk.P a' E t Ψ') + owed a L (N * b) (g * √(d * q)) (N * τ) (real L Ψ) ω +
    owed a' L (N * b) (g * √(d * q)) (N * τ) (real L Ψ') ω
variable {a a' E s₀ s₁ b g τ} {q d N : ℕ} (ha : Addr a) (ha' : Addr a') (b0 : 0 ≤ b) (g0 : 0 ≤ g) (τ0 : 0 ≤ τ)
  {ok : Prog C (fun _ => Y × U) S.V → Prop}
include ha ha' b0 g0 τ0
theorem holds_ret (x : α) : Holds (S := S) (U := U) a a' E s₀ s₁ b g τ (.ret x) q d N := by
  intro m m₀ L Ψ Ψ' ω _ _ _ hω _ _
  have n₁ : 0 ≤ N * b := by positivity
  have n₂ : 0 ≤ g * √(d * q) := by positivity
  have n₃ : 0 ≤ N * τ := by positivity
  by_cases e : E x
  · have l1 := (leaf_near (L := L) (ψ := real L Ψ) ha hω n₁ n₂ n₃).1
    have l2 := (leaf_near (L := L) (ψ := real L Ψ') ha' hω n₁ n₂ n₃).2
    have u := len_real L Ψ; have u' := len_real L Ψ'
    simp only [Walk.P, Tree.real, if_pos e, mass]
    linarith
  · simp only [Walk.P, Tree.real, if_neg e, sum_const_zero, Real.sqrt_zero, zero_add]
    exact add_nonneg (owed_nonneg n₂ n₃) (owed_nonneg n₂ n₃)
theorem holds_draw {β : Type} (p : PMF β) (k : β → Tree S C (fun _ => Y × U) α)
    (c : ∀ o ∈ p.support, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o ∈ p.support, Holds a a' E s₀ s₁ b g τ (k o) q d N) :
    Holds a a' E s₀ s₁ b g τ (.draw p k) q d N := by
  intro m m₀ L Ψ Ψ' ω hs h₀ h₁ hω few few'
  have n₂ : 0 ≤ g * √(d * q) := by positivity
  have n₃ : 0 ≤ N * τ := by positivity
  rw [P_draw a E p k c, P_draw a' E p k c, add_assoc]
  exact draws p _ _ (add_nonneg (owed_nonneg n₂ n₃) (owed_nonneg n₂ n₃)) (fun o ho => P_mem a E (c o ho) Ψ)
    (fun o ho => P_mem a' E (c o ho) Ψ') fun o ho => (ih o ho m m₀ L Ψ Ψ' ω hs h₀ h₁ hω few few').trans_eq (add_assoc ..)
theorem holds_quiet (hQ : Quiet) {O : Type} [Fintype O] (k : O → Tree S C (fun _ => Y × U) α)
    (c : ∀ o, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o, Holds a a' E s₀ s₁ b g τ (k o) q d N) {m m₀ : ℕ} {L : Finset C}
    {κ : O → DB C (Y × U) → Matrix S.Basis S.Basis ℂ} (loc : Local (fun _ => L) κ) (Ψ Ψ' ω) (hs : m + q + N ≤ s₀ + s₁)
    (h₀ : m₀ + q ≤ s₀) (h₁ : #L + N ≤ s₁) (hω : Thin m ω) (few : On (Few (fun _ => ∅) L m₀) (real L Ψ))
    (few' : On (Few (fun _ => ∅) L m₀) (real L Ψ')) :
    √(∑ o, Walk.P a E (k o) (actF a (κ o) Ψ)) ≤ √(∑ o, Walk.P a' E (k o) (actF a' (κ o) Ψ')) +
      owed a L (N * b) (g * √(d * q)) (N * τ) (real L Ψ) ω + owed a' L (N * b) (g * √(d * q)) (N * τ) (real L Ψ') ω := by
  have n₁ : 0 ≤ N * b := by positivity
  have n₂ : 0 ≤ g * √(d * q) := by positivity
  have n₃ : 0 ≤ N * τ := by positivity
  have u := quiet_step (a := a) (ω := ω) hQ loc n₁ n₂ n₃ Ψ few
  have u' := quiet_step (a := a') (ω := ω) hQ loc n₁ n₂ n₃ Ψ' few'
  have thin (r) := (hQ _ C Y U A _ a L _ loc).2.2.1 m r ω hω
  exact outcomes_two _ _ _ _ (fun r => (P_mem a' E (c r) _).1) (fun _ => owed_nonneg n₂ n₃) (fun _ => owed_nonneg n₂ n₃)
    (fun r => ih r m m₀ L _ _ _ hs h₀ h₁ (thin r) (u.1 r) (u'.1 r)) u.2 u'.2
theorem holds_act (hQ : Quiet) {n : ℕ} (op) (k : Fin (n + 1) → Tree S C (fun _ => Y × U) α) (h : ∑ i, (op i)ᴴ * op i = 1)
    (c : ∀ o, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o, Holds a a' E s₀ s₁ b g τ (k o) q d N) :
    Holds a a' E s₀ s₁ b g τ (.act n op k) q d N := by
  intro m m₀ L Ψ Ψ' ω hs h₀ h₁ hω few few'
  rw [P_act, P_act]
  exact holds_quiet ha ha' b0 g0 τ0 hQ k c ih (κ := fun o _ => op o)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, (local_act (C := C) (Y := Y) (U := U) h).norm⟩ Ψ Ψ' ω hs h₀ h₁ hω few few'
theorem holds_ask (hQ : Quiet) (hT : Turn) (hE : Error) (hC : Clashes) (hb : b = (12 * s₀ + 4 * s₁) / Fintype.card Y)
    (hτ : τ = (√(Fintype.card Y))⁻¹) (x : C) (k : Y × U → Tree S C (fun _ => Y × U) α)
    (c : ∀ o, (k o).Caps (fun _ => true) ok q d N) (ih : ∀ o, Holds a a' E s₀ s₁ b g τ (k o) q d N) :
    Holds a a' E s₀ s₁ b g τ (.ask x k) q d (N + 1) := by
  intro m m₀ L Ψ Ψ' ω hs h₀ h₁ hω few few'
  have e₀ : test (S := S) (Y := Y) (U := U) x = probe x := by
    funext r D; unfold Walk.test probe; convert rfl
  have e₁ : ((N + 1 : ℕ) : ℝ) * b = N * b + b := by push_cast; ring
  have e₂ : ((N + 1 : ℕ) : ℝ) * τ = N * τ + τ := by push_cast; ring
  rw [P_ask, P_ask, e₀, e₁, e₂]
  by_cases hx : x ∈ L
  · refine (holds_quiet ha ha' b0 g0 τ0 hQ k c ih (local_probe hx) Ψ Ψ' ω (by omega) h₀ (by omega) hω few few').trans ?_
    exact add_le_add (add_le_add le_rfl (owed_mono (le_add_of_nonneg_right b0) (le_add_of_nonneg_right τ0)))
      (owed_mono (le_add_of_nonneg_right b0) (le_add_of_nonneg_right τ0))
  · have n₁ : 0 ≤ N * b := by positivity
    have n₂ : 0 ≤ g * √(d * q) := by positivity
    have n₃ : 0 ≤ N * τ := by positivity
    have room : (12 * m₀ + 4 * #L : ℝ) / Fintype.card Y ≤ b := by
      have : (m₀ : ℝ) ≤ s₀ := by exact_mod_cast (by omega : m₀ ≤ s₀)
      have : (#L : ℝ) ≤ s₁ := by exact_mod_cast (by omega : #L ≤ s₁)
      rw [hb]; gcongr
    have u := call_step hQ hT hE hC ha hx n₁ n₂ n₃ Ψ hω few room
    have u' := call_step hQ hT hE hC ha' hx n₁ n₂ n₃ Ψ' hω few' room
    rw [← hτ] at u u'
    have thin (r) := (hQ _ C Y U A _ a _ _ (local_probe (B := S.Basis) (mem_insert_self x L))).2.2.1 (m + 1) r _
      (hE _ C Y U x m ω hω).1
    have card := card_insert_le x L
    exact outcomes_two _ _ _ _ (fun r => (P_mem a' E (c r) _).1) (fun _ => owed_nonneg n₂ n₃) (fun _ => owed_nonneg n₂ n₃)
      (fun r => ih r (m + 1) m₀ (insert x L) _ _ _ (by omega) h₀ (by omega) (thin r) (u.1 r) (u'.1 r)) u.2 u'.2
theorem holds_layer (hL : Layer) (hg : g = Real.pi * √((s₀ + s₁ : ℕ) / Fintype.card Y)) (l : Finset (Fin S.K)) (pt : S.X → C)
    (enc : C → Y × U → S.V) (f) (hf : ∀ x, f x = .ask (pt x) fun r => .ret (enc (pt x) r)) (k : Tree S C (fun _ => Y × U) α)
    (hq : l.card ≤ q) (hd : 1 ≤ d) (ih : Holds a a' E s₀ s₁ b g τ k (q - l.card) (d - 1) N) :
    Holds a a' E s₀ s₁ b g τ (.layer l f k) q d N := by
  intro m m₀ L Ψ Ψ' ω hs h₀ h₁ hω few few'
  obtain ⟨ω', thin, lω, step⟩ := hL S.Basis C Y U _ L (move l pt enc) l.card m (s₀ + s₁) ω (local_move l pt enc)
    (fun _ => card_image_le) (by omega) hω
  have one {D : Type} [Fintype D] {e : C → Y → D} (he : Addr e) (Φ : Joint S.Basis C Y U D)
      (h : On (Few (fun _ => ∅) L m₀) (real L Φ)) :
      On (Few (fun _ => ∅) L (m₀ + l.card)) (real L (actF e (move l pt enc) Φ)) ∧
      owed e L (N * b) (g * √((d - 1 : ℕ) * (q - l.card : ℕ))) (N * τ) (real L (actF e (move l pt enc) Φ)) ω' ≤
        owed e L (N * b) (g * √(d * q)) (N * τ) (real L Φ) ω := by
    obtain ⟨v1, v2, v3⟩ := step D e Φ m₀ (N * b) he (by omega) (by positivity) h
    refine ⟨v1, ?_⟩
    have r : Real.pi * √(l.card * (s₀ + s₁ : ℕ) / Fintype.card Y) = g * √l.card := by
      rw [hg, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    rw [r] at v3
    generalize real L (actF e (move l pt enc) Φ) = ψ' at *
    generalize real L Φ = ψ at *
    have p0 := Rot.len_nonneg ψ; have l0 := Rot.len_nonneg ω
    have w1 : √3 * len ω' + 4 * len ψ' ≤ √3 * len ω + 4 * len ψ := by gcongr
    have w2 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ g * √((d - 1 : ℕ) * (q - l.card : ℕ)) by positivity)
    have w3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (roots hq hd) g0)
      (show 0 ≤ √3 * len ω + 4 * len ψ by positivity)
    have w4 := mul_le_mul_of_nonneg_left lω (show 0 ≤ N * τ by positivity)
    rw [mul_add g, add_mul] at w3
    unfold owed
    linarith
  have u := one ha Ψ few; have u' := one ha' Ψ' few'
  rw [P_layer a E l pt enc f hf, P_layer a' E l pt enc f hf, Fintype.sum_unique, Fintype.sum_unique]
  exact (ih (m + l.card) (m₀ + l.card) L _ _ ω' (by omega) (by omega) h₁ thin u.1 u'.1).trans
    (add_le_add (add_le_add le_rfl u.2) u'.2)
theorem walk (hQ : Quiet) (hT : Turn) (hE : Error) (hC : Clashes) (hL : Layer) (hb : b = (12 * s₀ + 4 * s₁) / Fintype.card Y)
    (hg : g = Real.pi * √((s₀ + s₁ : ℕ) / Fintype.card Y)) (hτ : τ = (√(Fintype.card Y))⁻¹) (enc : C → Y × U → S.V)
    (t : Tree S C (fun _ => Y × U) α) (c : t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N) :
    Holds a a' E s₀ s₁ b g τ t q d N := by
  induction t generalizing q d N with
  | ret x => exact holds_ret ha ha' b0 g0 τ0 x
  | draw p k ih => exact holds_draw ha ha' b0 g0 τ0 p k c fun o ho => ih o (c o ho)
  | ask x k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.sub_add_cancel c.1).symm⟩
    exact holds_ask ha ha' b0 g0 τ0 hQ hT hE hC hb hτ x k c.2 fun o => ih o (c.2 o)
  | act n op k ih => exact holds_act ha ha' b0 g0 τ0 hQ op k c.1 c.2 fun o => ih o (c.2 o)
  | layer l f k ih =>
    choose pt _ hf using c.1
    exact holds_layer ha ha' b0 g0 τ0 hL hg l pt enc f hf k c.2.1 c.2.2.1 (ih c.2.2.2)
end Quantum.Deep.Looks
