import Model.Batch.PackedFull
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι] {A D O : Type}

def cadd (c δ : Prog.Coins E) : Prog.Coins E := (((c.1.1.1 + δ.1.1.1, c.1.1.2 + δ.1.1.2), c.1.2 + δ.1.2), c.2 + δ.2)
def csub (c δ : Prog.Coins E) : Prog.Coins E := (((c.1.1.1 - δ.1.1.1, c.1.1.2 - δ.1.1.2), c.1.2 - δ.1.2), c.2 - δ.2)

theorem csub_cadd (c δ : Prog.Coins E) : csub (cadd c δ) c = δ := by
  obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := δ
  simp only [csub, cadd, Prod.mk.injEq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> grind

def PrOn {Ω : Type} [FinT Ω] (A p : Ω → Prop) (a b : Nat) : Prop := cnt (fun ω => A ω ∧ p ω) * b ≤ a * cnt A

theorem PrOn.mono {Ω : Type} [FinT Ω] {A p q : Ω → Prop} {a b : Nat} (h : PrOn A q a b) (hpq : ∀ ω, p ω → q ω) : PrOn A p a b :=
  Nat.le_trans (Nat.mul_le_mul_right b (cnt_mono fun ω e => ⟨e.1, hpq ω e.2⟩)) h

theorem PrOn.weaken {Ω : Type} [FinT Ω] {A p : Ω → Prop} {a b a' b' : Nat} (h : PrOn A p a b) (hb : 0 < b)
    (hab : a * b' ≤ a' * b) : PrOn A p a' b' := by
  unfold PrOn at *
  refine Nat.le_of_mul_le_mul_right (c := b) ?_ hb
  have h1 := Nat.mul_le_mul_right b' h
  have h2 := Nat.mul_le_mul_right (cnt A) hab
  rw [Nat.mul_right_comm, Nat.mul_right_comm a' (cnt A)]
  rw [Nat.mul_right_comm a] at h1
  omega

theorem PrOn.or {Ω : Type} [FinT Ω] {A p q : Ω → Prop} {a a' b : Nat} (h : PrOn A p a b) (h' : PrOn A q a' b) :
    PrOn A (fun ω => p ω ∨ q ω) (a + a') b := by
  unfold PrOn at *
  have := Nat.mul_le_mul_right b (Nat.le_trans (cnt_mono (q := fun ω => (A ω ∧ p ω) ∨ (A ω ∧ q ω))
    fun ω (e : A ω ∧ (p ω ∨ q ω)) => e.2.imp (⟨e.1, ·⟩) (⟨e.1, ·⟩)) (cnt_or_le _ _))
  rw [Nat.add_mul] at this ⊢
  exact Nat.le_trans this (Nat.add_le_add h h')

theorem check_sound_moves [FinT E] {Ω : Type} [FinT Ω] {P : Ω → Prog E} {Φ : Fold E} (h : ∀ ω, (P ω).Ok Φ) {pt : ι → E}
    {H HW : List ι} (hH : Distinct pt H) (hW : Distinct pt HW) {fb f : Nat} (lH : fb + 1 ≤ H.length) (lW : f + 1 ≤ HW.length)
    (hk : ∀ ω, (P ω).κ ≤ fb + 1) (act : Prog.Coins E → Ω → Ω) (inj : ∀ δ ω ω', act δ ω = act δ ω' → ω = ω')
    (a b bc : Ω → Nat → E → E) (blS blW : Ω → E → E) (s1 s2 : Ω → Nat → E) (coin : Ω → Prog.Coins E)
    (ea : ∀ δ ω, P (act δ ω) = P ω ∧ a (act δ ω) = a ω ∧ b (act δ ω) = b ω ∧ blS (act δ ω) = blS ω ∧ blW (act δ ω) = blW ω)
    (ec : ∀ δ ω, coin (act δ ω) = cadd (coin ω) δ)
    (e1 : ∀ δ δ' ω, δ.1.1 = δ'.1.1 → s1 (act δ ω) = s1 (act δ' ω))
    (e2 : ∀ δ δ' ω, δ.1 = δ'.1 → s2 (act δ ω) = s2 (act δ' ω))
    (hbc : ∀ ω k, k < (P ω).nW → Cons pt f HW fun j => bc ω k (pt j) - b ω k (pt j)) {N : Nat}
    (hn : ∀ ω, (P ω).nS ≤ N ∧ (P ω).nW ≤ N ∧ (P ω).κ + ((P ω).n1 + (P ω).n2) + (2 * Φ.M1 - 2) + 2 * Φ.M2 ≤ N)
    (Av : Ω → Prop) (hA : ∀ δ ω, Av (act δ ω) ↔ Av ω) :
    PrOn Av (fun ω => (P ω).False' pt H HW fb f (a ω) (b ω) ∧
      Prog.Accept (P ω) Φ pt H HW fb f (a ω) (b ω) (bc ω) (blS ω) (blW ω) (s1 ω) (s2 ω) (coin ω)) N (card E) := by
  have hp : 0 < card E := card_pos
  have hc : card (Prog.Coins E) = card E * card E * card E * card E := by rw [card_prod, card_prod, card_prod]
  refine PrOn.weaken (averaging_on _ Av act inj hA (N * (card E * card E * card E)) fun ω _ => ?_) card_pos
    (by rw [hc, Nat.mul_assoc N]; exact Nat.le_refl _)
  by_cases hf : (P ω).False' pt H HW fb f (a ω) (b ω)
  · have s := Prog.check_sound (h ω) hH hW lH lW (hk ω) (a ω) (b ω) (fun c => bc (act (csub c (coin ω)) ω))
      (fun c k hk => by
        have := hbc (act (csub c (coin ω)) ω) k (by rw [(ea _ ω).1]; exact hk)
        rwa [(ea _ ω).2.2.1] at this) (blS ω) (blW ω)
      (fun x => s1 (act (csub ((x, 0), 0) (coin ω)) ω)) (fun x => s2 (act (csub (x, 0) (coin ω)) ω)) hf
      (hn ω).1 (hn ω).2.1 (hn ω).2.2
    unfold PrLe at s
    rw [← cnt_comp_inj _ (cadd (coin ω)) fun x y e => by rw [← csub_cadd (coin ω) x, e, csub_cadd], hc,
      ← Nat.mul_assoc] at s
    refine Nat.le_trans (cnt_mono fun δ hδ => ?_) (Nat.le_of_mul_le_mul_right s hp)
    have := hδ.2
    rw [(ea δ ω).1, (ea δ ω).2.1, (ea δ ω).2.2.1, (ea δ ω).2.2.2.1, (ea δ ω).2.2.2.2, ec] at this
    rw [csub_cadd, e1 (csub (((cadd (coin ω) δ).1.1, 0), 0) (coin ω)) δ ω (congrArg (·.1.1) (csub_cadd (coin ω) δ)),
      e2 (csub ((cadd (coin ω) δ).1, 0) (coin ω)) δ ω (congrArg (·.1) (csub_cadd (coin ω) δ))]
    exact this
  · rw [cnt_eq_zero fun δ hδ => hf (by have := hδ.1; rwa [(ea δ ω).1, (ea δ ω).2.1, (ea δ ω).2.2.1] at this)]; omega

end MM.Packed
