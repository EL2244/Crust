-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyCheck`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckLast
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheckWeigh
open Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {c₁ c₂ c₃ c₄ : Code} {m₁ m₂ m₃ m₄ : ℕ}
variable {x : Ctx G} {β : ℕ}

abbrev mask2 (P : Plan) (a : Affine → Fp) (m : ℕ) : Kp := P.quad a (24 + 8 * m)
abbrev mask4 (P : Plan) (a : Affine → Fp) (m : ℕ) : Kp := P.quad a (16 * P.k1 + 24 + 8 * m)
def third (P : Plan) (a : Affine → Fp) (C : Pairing) (τ : Sums) (r : Kp) : Pairing :=
  (P.second.folded C (mask2 P a) τ r).cons (P.quad a (16 * P.k1 + 8)) (P.quad a (16 * P.k1 + 16))
theorem use5 {α₀ α₁ α₂ α₃ α₄ : Type} {x₀ : α₀} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {e : γ} {r r₀ r₁ r₂ r₃ r₄} (h₀ : Ev E v x₀ r₀ c m)
    (h₁ : Ev E v x₁ r₁ c₁ m₁) (h₂ : Ev E v x₂ r₂ c₂ m₂) (h₃ : Ev E v x₃ r₃ c₃ m₃) (h₄ : Ev E v x₄ r₄ c₄ m₄)
    (H : ∀ u₀ u₁ u₂ u₃ u₄, r₀ x₀ u₀ → r₁ x₁ u₁ → r₂ x₂ u₂ → r₃ x₃ u₃ → r₄ x₄ u₄ → Ev E (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) e r g k) :
    Ev E v e r (.comp g (.pair (.pair (.pair (.pair c c₁) c₂) c₃) c₄)) (m + m₁ + 1 + m₂ + m₃ + m₄ + k + 4) :=
  use4 (h₀.two h₁) h₂ h₃ h₄ fun _ _ _ _ ⟨_, _, e, p, p'⟩ p₂ p₃ p₄ => e ▸ H _ _ _ _ _ p p' p₂ p₃ p₄
theorem use6 {α₀ α₁ α₂ α₃ α₄ α₅ : Type} {x₀ : α₀} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {x₅ : α₅} {e : γ} {r r₀ r₁ r₂ r₃ r₄ r₅} (h₀ : Ev E v x₀ r₀ c m)
    (h₁ : Ev E v x₁ r₁ c₁ m₁) (h₂ : Ev E v x₂ r₂ c₂ m₂) (h₃ : Ev E v x₃ r₃ c₃ m₃) (h₄ : Ev E v x₄ r₄ c₄ m₄) (h₅ : Ev E v x₅ r₅ c' m')
    (H : ∀ u₀ u₁ u₂ u₃ u₄ u₅, r₀ x₀ u₀ → r₁ x₁ u₁ → r₂ x₂ u₂ → r₃ x₃ u₃ → r₄ x₄ u₄ → r₅ x₅ u₅ →
      Ev E (pair (pair (pair (pair (pair u₀ u₁) u₂) u₃) u₄) u₅) e r g k) :
    Ev E v e r (.comp g (.pair (.pair (.pair (.pair (.pair c c₁) c₂) c₃) c₄) c')) (m + m₁ + 1 + m₂ + 1 + m₃ + m₄ + m' + k + 4) :=
  use5 (h₀.two h₁) h₂ h₃ h₄ h₅ fun _ _ _ _ _ ⟨_, _, e, p, p'⟩ p₂ p₃ p₄ p₅ => e ▸ H _ _ _ _ _ _ p p' p₂ p₃ p₄ p₅
theorem products_le {t : Task G} (h : t.Ok) : t.plan.products ≤ 2314528 := by
  cases t with
  | batch S key K => have := h.2.2.2.2.1; show 72329 * K.attempts ≤ _; omega
  | keygen ρ => show 44305 ≤ _; norm_num
  | reshare S key ρ => show 44305 ≤ _; norm_num
theorem places_le {t : Task G} (h : view t w) : t.plan.k1 * t.plan.k2 ≤ 2316576 := by
  have := Nat.mul_div_le (t.plan.products + t.plan.k1 - 1) t.plan.k1; have := products_le h.ok; have := h.k1.2
  unfold Plan.k2 ceilDiv; omega
theorem stops_all (R : Fold) (C : Pairing) : Stops R C (R.len * R.size) := fun _ l l' => absurd l' (not_lt.2 l)
theorem third_made : Made 36000 fun g => ∀ (G : Setup) E (x : Ctx G) (C : Pairing) (τ : Sums) (r : Kp) u₁ u₂ u₃ u₄, Has ctx x u₁ →
    Has pairing C u₂ → Has sums τ u₃ → Has four r u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (third x.t.plan x.at C τ r) pairing g (43 * 2 ^ 36) := by
  apply Exists.intro; refine ⟨fun G E x C τ r u₁ u₂ u₃ u₄ p _ _ _ => ?_, ?_⟩
  · have h1 := use6 (seek E (pair (pair (pair u₁ u₂) u₃) u₄) x.t.plan.second) (seek E _ C) (ev_masks (seek E _ x) (seekUp E _ 24 _))
      (seek E _ τ) (seek E _ r) ((seek E _ (x.t.plan.k1 * x.t.plan.k2)).upto ((places_le p.out.1.1).trans (by decide))) fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ =>
        folded_made.spec E 2316576 _ _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩ (places_le p.out.1.1) (stops_all x.t.plan.second _)
    have h2 := seek E (pair (pair (pair u₁ u₂) u₃) u₄) (x.t.plan.quad x.at (16 * x.t.plan.k1 + 8), x.t.plan.quad x.at (16 * x.t.plan.k1 + 16))
    have hk : x.t.plan.k2 ≤ 2048 := p.out.1.1.k2.2
    exact (use2 h1 h2 fun _ _ p₁ p₂ => cons_made.spec E _ (_, _) _ _ ⟨p₁⟩ ⟨p₂⟩ fun n l => by
      rw [folded_xy]; exact if_neg (not_lt.2 (hk.trans l))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

section
variable (t : Task G) (i : Party G) (r₀ : Kp × Kq) (C : PartyState G → Pairing) (n : ℕ)
def fifth (τ : Sums) : PreCommit G Unit := (openCoin t i fun o => narrow (t.plan.quad (t.plan.eval t i o) 16, 0)).bind fun y =>
  (require (∀ e ∈ Icc 1 t.plan.k2, y.1 ≠ (e : Kp))).bind fun _ =>
  closing t i fun o => lastEntry t i o r₀ (t.plan.fourth.folded (C o) (mask4 t.plan (t.plan.eval t i o)) τ y.1)
def fourthStep : PreCommit G Unit :=
  (foldRound t i (n + 3) t.plan.fourth fun o => t.plan.fourth.masked (C o) (mask4 t.plan (t.plan.eval t i o))).bind (fifth t i r₀ C)
def thirdStep (τ : Sums) : PreCommit G Unit := (openCoin t i fun o => narrow (t.plan.quad (t.plan.eval t i o) 8, 0)).bind fun y =>
  fourthStep t i r₀ (fun o => third t.plan (t.plan.eval t i o) (C o) τ y.1) n
def secondStep : PreCommit G Unit :=
  (foldRound t i (n + 1) t.plan.second fun o => t.plan.second.masked (C o) (mask2 t.plan (t.plan.eval t i o))).bind (thirdStep t i r₀ C n)
theorem check_eq (l : List OpenedRelation) : t.plan.check t i l n =
    (openCoin t i fun o => narrow (t.plan.quad (t.plan.eval t i o) 0, (wide (t.plan.points t i o false)).2)).bind fun r =>
      secondStep t i r (fun o => combined (t.plan.eval t i o) r.1 l) n := rfl
end
theorem fifth_made : Made 110000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Kp × Kq) (C : PartyState G → Pairing) (τ : Sums) u₁ u₂ u₃ u₄,
    Has ctx x u₁ → Has broad r u₂ → Has pairing (C x.o) u₃ → Has sums τ u₄ →
    PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄) (fifth x.t x.i r C τ) any g (1697 * 2 ^ 36) := by
  apply Exists.intro; refine ⟨fun G E β x r C τ u₁ u₂ u₃ u₄ p _ _ _ => ?_, ?_⟩
  · have h1 := plays_coin (β := β) (y := fun o => narrow (x.t.plan.quad (x.t.plan.eval x.t x.i o) 16, 0))
      (seekAs E (pair (pair (pair u₁ u₂) u₃) u₄) x ctx0) (seekAs E _ (narrow (x.t.plan.quad x.at 16, 0)) vals)
    have h2 := fun z : Held broad => seekAs E (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) (∀ e ∈ Icc 1 x.t.plan.k2, z.a.1 ≠ (e : Kp)) (sized 2)
    have h3 := fun z : Held broad => use6 (seek E (pair (pair (pair (pair u₁ u₂) u₃) u₄) z.w) x.t.plan.fourth) (seek E _ (C x.o))
      (ev_masks (seek E _ x) (seekUp E _ (16 * x.t.plan.k1 + 24) _)) (seek E _ τ) (seek E _ z.a.1) (seekUp E _ (x.t.plan.k2 + 1) _)
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => folded_made.spec E 2049 _ _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩
        (Nat.succ_le_succ p.out.1.1.k2.2) fun _ l l' => absurd (l'.trans_eq (Nat.mul_one _)) (not_lt.2 l)
    have h4 := fun z : Held broad => use3 (seek E _ x) (seek E _ r) (h3 z) fun _ _ _ p₁ p₂ p₃ => lastEntry_made.spec G E x r _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩
    have h5 := fun z : Held broad => Plays.on ((seekAs E _ x ctx0).two (h4 z)) fun _ ⟨_, _, e, p₁, p₂⟩ => e ▸ closing_made.spec G E β x
      (fun o => lastEntry x.t x.i o r (x.t.plan.fourth.folded (C o) (mask4 x.t.plan (x.t.plan.eval x.t x.i o)) τ z.a.1)) _ _ ⟨p₁⟩ ⟨p₂⟩
    have h6 := fun z : Held broad => Plays.guard (f := fun _ => closing x.t x.i fun o =>
      lastEntry x.t x.i o r (x.t.plan.fourth.folded (C o) (mask4 x.t.plan (x.t.plan.eval x.t x.i o)) τ z.a.1)) (h2 z) fun _ => h5 z
    have h7 := h1.bind (f := fun y : Kp × Kq => (require (∀ e ∈ Icc 1 x.t.plan.k2, y.1 ≠ (e : Kp))).bind fun _ => closing x.t x.i fun o =>
      lastEntry x.t x.i o r (x.t.plan.fourth.folded (C o) (mask4 x.t.plan (x.t.plan.eval x.t x.i o)) τ y.1)) h6
    exact h7.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem on4 {δ ε ζ : Type} {y₁ : α} {y₂ : δ} {y₃ : ε} {y₄ : ζ} {r₁ r₂ r₃ r₄} {p : PreCommit G γ} {r : _root_.Cost.Rep γ} (h₁ : Ev E v y₁ r₁ c₁ m₁)
    (h₂ : Ev E v y₂ r₂ c₂ m₂) (h₃ : Ev E v y₃ r₃ c₃ m₃) (h₄ : Ev E v y₄ r₄ c₄ m₄) (H : ∀ u₁ u₂ u₃ u₄, r₁ y₁ u₁ → r₂ y₂ u₂ → r₃ y₃ u₃ → r₄ y₄ u₄ →
      PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄) p r g k) : PlaysEarly β E x.t x.o v p r
      (.comp g (.pair (.comp (.pair (.pair (.pair c₁ c₂) c₃) c₄) .fst) .snd)) (m₁ + m₂ + 1 + m₃ + 1 + m₄ + 1 + k + 5) :=
  Plays.on (((h₁.two h₂).two h₃).two h₄) fun _ ⟨_, _, e, ⟨_, _, e', ⟨_, _, e'', p₁, p₂⟩, p₃⟩, p₄⟩ => e ▸ e' ▸ e'' ▸ H _ _ _ _ p₁ p₂ p₃ p₄
theorem fourthStep_made : Made 144000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Kp × Kq) (C : PartyState G → Pairing) (n : ℕ) u₁ u₂ u₃ u₄,
    Has ctx x u₁ → Has broad r u₂ → Has pairing (C x.o) u₃ → Has (upto 30) n u₄ →
    PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄) (fourthStep x.t x.i r C n) any g (1698 * 2 ^ 36) := by
  apply Exists.intro; refine ⟨fun G E β x r C n u₁ u₂ u₃ u₄ p _ _ _ => ?_, ?_⟩
  · have h1 := use6 (seekAs E (pair (pair (pair u₁ u₂) u₃) u₄) x ctx0) (seek E _ x.t.plan.fourth) (seek E _ (C x.o))
      (ev_masks (seek E _ x) (seekUp E _ (16 * x.t.plan.k1 + 24) _)) (seekUp E _ (n + 3) 63) (seekUp E _ (x.t.plan.k2 + 1) _)
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => field_made.spec G E 2049 1 x _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩
        (Nat.succ_le_succ p.out.1.1.k2.2) le_rfl fun _ l l' => absurd (l'.trans_eq (Nat.mul_one _)) (not_lt.2 l)
    have h2 := fun w (z : Held sums) => on4 (seek E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) w) z.w) x) (seek E _ r) (seek E _ (C x.o))
      (seek E _ z.a) fun _ _ _ _ p₁ p₂ p₃ p₄ => fifth_made.spec G E β x r C z.a _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h3 := plays_summing (y := fun o => x.t.plan.fourth.masked (C o) (mask4 x.t.plan (x.t.plan.eval x.t x.i o))) (f := fifth x.t x.i r C) h1 h2
    exact h3.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem secondStep_made : Made 238000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Kp × Kq) (C : PartyState G → Pairing) (n : ℕ) u₁ u₂ u₃ u₄,
    Has ctx x u₁ → Has broad r u₂ → Has pairing (C x.o) u₃ → Has (upto 30) n u₄ →
    PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄) (secondStep x.t x.i r C n) any g (97 * 2 ^ 41) := by
  apply Exists.intro; refine ⟨fun G E β x r C n u₁ u₂ u₃ u₄ p _ _ _ => ?_, ?_⟩
  · have h1 := use6 (seekAs E (pair (pair (pair u₁ u₂) u₃) u₄) x ctx0) (seek E _ x.t.plan.second) (seek E _ (C x.o))
      (ev_masks (seek E _ x) (seekUp E _ 24 _)) (seekUp E _ (n + 1) 63)
      ((seek E _ (x.t.plan.k1 * x.t.plan.k2)).upto ((places_le p.out.1.1).trans (by decide)))
      fun _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ p₅ => field_made.spec G E 2316576 2048 x _ _ _ _ _ _ _ _ _ _ _ ⟨p₀⟩ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩ ⟨p₅⟩
        (places_le p.out.1.1) p.out.1.1.k2.2 (stops_all x.t.plan.second _)
    have h2 := fun w (z : Held sums) => plays_coin (β := β) (y := fun o => narrow (x.t.plan.quad (x.t.plan.eval x.t x.i o) 8, 0))
      (seekAs E (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) w) z.w) x ctx0) (seekAs E _ (narrow (x.t.plan.quad x.at 8, 0)) vals)
    have h3 := fun w (z : Held sums) (y : Held broad) => use4 (seek E (pair (pair (pair (pair (pair (pair u₁ u₂) u₃) u₄) w) z.w) y.w) x)
      (seek E _ (C x.o)) (seek E _ z.a) (seek E _ y.a.1) fun _ _ _ _ p₁ p₂ p₃ p₄ => third_made.spec G E x _ _ _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h4 := fun w (z : Held sums) (y : Held broad) => on4 (seek E _ x) (seek E _ r) (h3 w z y) (seekUp E _ n 30) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      fourthStep_made.spec G E β x r (fun o => third x.t.plan (x.t.plan.eval x.t x.i o) (C o) z.a y.a.1) n _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h5 := fun w (z : Held sums) => (h2 w z).bind
      (f := fun y : Kp × Kq => fourthStep x.t x.i r (fun o => third x.t.plan (x.t.plan.eval x.t x.i o) (C o) z.a y.1) n) (h4 w z)
    have h6 := plays_summing (y := fun o => x.t.plan.second.masked (C o) (mask2 x.t.plan (x.t.plan.eval x.t x.i o)))
      (f := thirdStep x.t x.i r C n) h1 h5
    exact h6.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem check_made : Made (2 ^ 19) fun g => ∀ (G : Setup) E β (x : Ctx G) (l : List OpenedRelation) (n : ℕ) u₁ u₂ u₃,
    Has ctx x u₁ → Has (seenAt x) l u₂ → Has (upto 30) n u₃ → x.t.receivers = ∅ →
    PlaysEarly β E x.t x.o (pair (pair u₁ u₂) u₃) (x.t.plan.check x.t x.i l n) any g (124 * 2 ^ 41) := by
  apply Exists.intro; refine ⟨fun G E β x l n u₁ u₂ u₃ p _ _ _ => ?_, ?_⟩
  · have h1 := plays_coin (β := β) (y := fun o => narrow (x.t.plan.quad (x.t.plan.eval x.t x.i o) 0, (wide (x.t.plan.points x.t x.i o false)).2))
      (seekAs E (pair (pair u₁ u₂) u₃) x ctx0) (seekAs E _ (narrow (x.t.plan.quad x.at 0, (wide (x.t.plan.points x.t x.i x.o false)).2)) vals)
    have h2 := fun z : Held broad => use2 (seek E (pair (pair (pair u₁ u₂) u₃) z.w) z.a.1) (seek E _ l) fun _ _ p₁ p₂ =>
      weighed_made.spec G E x _ l _ _ p₁ p₂ ((products_le p.out.1.1.ok).trans (by decide))
    have h3 := fun z : Held broad => on4 (seek E _ x) (seek E _ z.a) (h2 z) (seekUp E _ n 30) fun _ _ _ _ p₁ p₂ p₃ p₄ =>
      secondStep_made.spec G E β x z.a (fun o => combined (x.t.plan.eval x.t x.i o) z.a.1 l) n _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    have h4 := h1.bind (f := fun r : Kp × Kq => secondStep x.t x.i r (fun o => combined (x.t.plan.eval x.t x.i o) r.1 l) n) h3
    rw [check_eq]; exact h4.le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Early
