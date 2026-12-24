import MoulinHelped.Adaptive.Counted.Proof.DeltaBoth
import MoulinHelped.Adaptive.Counted.Proof.Plan
/-! # The move of the kept values of a packed batch that come before the check's own values -/
open Common Cost Moulin MoulinMajority.Check
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Delta
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums weightAt)
open MoulinHelped.Adaptive.Code.Early MoulinHelped.Adaptive.Code.PkDeal MoulinHelped.Adaptive.Code.Engine MoulinHelped.Adaptive.Packed MoulinHelped.Adaptive.Packed.Solve
variable {G : Setup}

/-- The move at kept place n, which is tied to slot s of cover x, from the moves N of the nonces by candidate, Z of the noise and C of the cross
terms by attempt, and M of the key mask. -/
def outAt (t : Task G) (N Z C : ℕ → Vals) (M : Vals) (n x s : ℕ) : Twin :=
  (if n < rest t true then
      (if x < 11 * polysPerUnit t * t.candidates then (if polysPerUnit t * s + x % polysPerUnit t < 256 then
          (N ((256 * (x / polysPerUnit t) + (polysPerUnit t * s + x % polysPerUnit t)) / 2816)
            ((256 * (x / polysPerUnit t) + (polysPerUnit t * s + x % polysPerUnit t)) % 2816)).1 else 0)
        else (Z (t.slots * ((x - 11 * polysPerUnit t * t.candidates) / 242) + s) ((x - 11 * polysPerUnit t * t.candidates) % 121)).1)
    else if n < rest t true + 2816 then (M (n - rest t true)).1
    else if n < rest t true + 2816 + 256 * t.attempts then (C ((n - (rest t true + 2816)) / 256) ((n - (rest t true + 2816)) % 256)).1 else 0,
  if n < 2816 * t.candidates then (N (n / 2816) (n % 2816)).2 else 0)
theorem outMove_eq {t : Task G} (h : t.attempts ≤ 32) (γ : ℕ → Broadcast G) (total : OutputShares) (n : ℕ) :
    cut (top t true, 2816 * t.candidates) (outMove t γ total) n = outAt t (nonces (lives t (γ 3)) total) (fun τ => total (.noise τ)) (fun τ => if τ < 32 then total (.cross τ) else 0) (total .keyMask) n
      (tieOf t n).1 (tieOf t n).2 := by
  have e (k) : nonceMove t γ total k = nonces (lives t (γ 3)) total (k / 2816) (k % 2816) := by unfold nonceMove nonces; dsimp only; split_ifs <;> rfl
  simp only [cut, outMove, outAt, e, top, if_true]
  congr 1 <;> split_ifs <;> first | rfl | omega
abbrev parts : Cost.Rep ((ℕ → Vals) × (ℕ → Vals) × (ℕ → Vals) × Vals) := Cost.both (table vals) (Cost.both (table vals) (Cost.both (table vals) vals))
theorem outAt_made : Made 6000 fun g => ∀ (G : Setup) E (x : Ctx G) z (n : ℕ) (y : ℕ × ℕ) u₁ u₂ u₃ u₄, Has pk x u₁ → Has parts z u₂ → Has (sized 20) n u₃ →
    Has (Cost.both (sized 32) (sized 32)) y u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (outAt x.t z.1 z.2.1 z.2.2.1 z.2.2.2 n y.1 y.2) twin g (2 ^ 14) :=
  ⟨_, fun G E x z n y _ _ _ _ _ _ _ _ => by unfold outAt; exact (seekAs E _ _ twin).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem outMove_made : Made 20000 fun g => ∀ (G : Setup) E β (x : Ctx G) (γ : ℕ → Broadcast G) total u₁ u₂ u₃, pk x u₁ → common β (γ 3) u₂ →
    keep total u₃ → (lives x.t (γ 3)).length ≤ 32 → Quiet total →
    Ev E (pair (pair u₁ u₂) u₃) (cut (top x.t true, 2816 * x.t.candidates) (outMove x.t γ total)) (short (2 ^ 18)) g (2 ^ 33) := by
  apply Exists.intro; refine ⟨fun G E β x γ total u₁ u₂ u₃ h₁ h₂ h₃ e q => ?_, ?_⟩
  · have F := h₁.ok.facts
    have : Has pk x u₁ := ⟨h₁⟩
    have : Has keep total u₃ := ⟨h₃⟩
    let V := pair (pair u₁ u₂) u₃
    have h1 := use3 (Ev.want (E := E) (v := V) (e := x.t) (r := view)) (ev_at' (.comp .snd .fst) 3 h₂) (ev_snd h₃) fun _ _ _ p₁ p₂ p₃ =>
      nonces_made.spec G E β _ _ total _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ e
    have h2 := ev_table (E := E) (v := V) (f := fun τ => total (.noise τ)) (N := 32) (ev_upto (by decide))
      (fun i l => have : IsTry i.a := ⟨l⟩; seek E _ (total (.noise i.a))) fun τ l => (q τ l).symm ▸ Blank.out
    have h3 := ev_table (E := E) (v := V) (f := fun τ => if τ < 32 then total (.cross τ) else 0) (N := 32) (ev_upto (by decide))
      (fun i l => have : IsTry i.a := ⟨l⟩; (seek E _ (total (.cross i.a))).as fun _ p => by rwa [if_pos l]) fun τ l => by
        rw [if_neg (not_lt.2 l)]; exact Blank.out
    have h4 := fun (z : Held parts) (i : Held (upto (2 ^ 18))) => use4 (seek E (pair (pair V z.w) i.w) x) (seek E _ z.a) (seekAs E _ i.a (sized 20))
      ((seek E _ (Packed.width x.t * (i.a / Packed.width x.t / x.t.slots) + i.a % Packed.width x.t, i.a / Packed.width x.t % x.t.slots)).as
        fun _ p => ⟨sized_le (by decide +kernel) p.1, sized_le (by decide +kernel) p.2⟩) fun _ _ _ _ p₁ p₂ p₃ p₄ => outAt_made.spec G E x z.a i.a _ _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ ⟨p₄⟩
    refine ((ev_pair h1 (ev_pair h2 (ev_pair h3 (seek E V (total .keyMask))))).keep fun u p => ev_short (ev_upto (by decide)) (by decide)
      (fun i _ => (outMove_eq F.K32 γ total i.a).symm ▸ h4 ⟨_, u, p⟩ i) fun n l => ?_).le (by decide +kernel)
    have := rest_le F; have := F.K32; have := F.cands_le
    exact cut_zero (by simp only [top, if_true]; omega) (by dsimp only; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Delta
