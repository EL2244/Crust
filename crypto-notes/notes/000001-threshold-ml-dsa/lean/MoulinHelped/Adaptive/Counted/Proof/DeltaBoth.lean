import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyStub
import MoulinHelped.Adaptive.Model.Solver
/-! # Codes that the moves of plain and packed deals share -/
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
open MoulinHelped.Adaptive.Code.Early
variable {G : Setup}

/-- The weight of point a among the points below n, at r. -/
def weightOf (n a : ℕ) (r : Kp) : Kp := weightAt (range n) (Nat.cast : ℕ → Fp) a r
theorem weightOf_made : Made 5000 fun g => ∀ E (n a : ℕ) (r : Kp) u₁ u₂ u₃, Has (upto 4099) n u₁ → Has (upto 4099) a u₂ → Has four r u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (weightOf n a r) four g (2 ^ 34) :=
  ⟨_, fun E n a r u₁ u₂ u₃ _ _ _ => by
    rw [weightOf, weightAt, prod_erase_range]
    exact (ev_prod (r := four) (seek E _ n) fun i _ => seekAs E _ _ four).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- A point of the last fold, of length k + 1, whose mask has a nonzero weight at r. -/
def spotAt (k : ℕ) (r : Kp) : ℕ := ((List.range' (k + 1) k).find? fun p : ℕ => r = (p : Kp)).getD 0
theorem spotAt_made : Made 2000 fun g => ∀ E (k : ℕ) (r : Kp) u₁ u₂, Has (upto 2048) k u₁ → Has four r u₂ →
    Ev E (pair u₁ u₂) (spotAt k r) (upto 4099) g (2 ^ 27) :=
  ⟨_, fun E k r u₁ u₂ h _ => by
    have e : spotAt k r ≤ 4099 := by
      have := h.out.2
      unfold spotAt; cases q : (List.range' (k + 1) k).find? fun p : ℕ => r = (p : Kp)
      · simp
      · have := List.mem_of_find?_eq_some q; simp at this ⊢; omega
    rw [spotAt, List.range'_eq_map_range] at e ⊢
    exact (Ev.wantCode.upto e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The move of the check's random values that undoes the rise z of the last three values. The first factor is value a. -/
def closing (k a : ℕ) (r : Kp) (z : Kp × Kp × Kp) (i : ℕ) : Kp :=
  if i = a then -z.1 / weightOf (k + 1) 0 r else if i = a + 1 then -z.2.1 / weightOf (k + 1) 0 r
  else if i = a + 2 + (spotAt k r - 1) then -z.2.2 / weightOf (2 * k + 1) (spotAt k r) r else 0
abbrev three : Cost.Rep (Kp × Kp × Kp) := Cost.both four (Cost.both four four)
theorem closing_made : Made 30000 fun g => ∀ E (k a : ℕ) (r : Kp) z u₁ u₂ u₃ u₄, Has (upto 2048) k u₁ → Has (upto 4100) a u₂ → Has four r u₃ →
    Has three z u₄ → Ev E (pair (pair (pair u₁ u₂) u₃) u₄) (ofP (flatten (closing k a r z))) (short (2 ^ 17)) g (2 ^ 36) := by
  apply Exists.intro; refine ⟨fun E k a r z u₁ u₂ u₃ u₄ hk ha _ _ => ?_, ?_⟩
  · let V := pair (pair (pair u₁ u₂) u₃) u₄
    have h0 := use2 (seek E V k) (seek E V r) fun _ _ p p' => spotAt_made.spec E k r _ _ ⟨p⟩ ⟨p'⟩
    have h1 := call1 (Engine.inv4_made.spec E) (use3 (seekUp E V (k + 1) 4099) (seekUp E V 0 4099) (seek E V r) fun _ _ _ p₁ p₂ p₃ =>
      weightOf_made.spec E _ _ r _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩)
    have h2 := call1 (Engine.inv4_made.spec E) (use3 (seekUp E V (2 * k + 1) 4099) h0 (seek E V r) fun _ _ _ p₁ p₂ p₃ =>
      weightOf_made.spec E _ _ r _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩)
    have h3 := hold (fun y : ℕ × Kp × Kp => (y.1, -z.1 * y.2.1, -z.2.1 * y.2.1, -z.2.2 * y.2.2)) (ev_pair h0 (ev_pair h1 h2)) fun y =>
      seekAs E _ _ (Cost.both (upto 4099) three)
    have h4 := fun (y : Held (Cost.both (upto 4099) three)) (i : Held (upto (2 ^ 17))) =>
      hold (fun q : Kp => (Check.coords q (.ofNat 8 i.a), (0 : Fq))) (seekAs E (pair (pair V y.w) i.w) (if i.a / 8 = a then y.a.2.1 else
        if i.a / 8 = a + 1 then y.a.2.2.1 else if i.a / 8 = a + 2 + (y.a.1 - 1) then y.a.2.2.2 else 0) four) fun q =>
        have : Ev E (pair (pair (pair V y.w) i.w) q.w) (Fin.ofNat 8 i.a) _ _ _ := (Ev.wantCode (e := i.a % lit 8)).fin rfl
        seekAs E _ _ twin
    refine (h3.keep fun u p => ev_short (ev_upto (by decide)) (by decide) (fun i _ => h4 ⟨_, u, p⟩ i) fun i l => ?_).le (by decide +kernel)
    have := hk.out.2; have := ha.out.2; have := h0.most
    simp only [ofP, flatten, closing]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero]; rfl
  · exact Sized.out.trans (by decide +kernel)
theorem blinded_made : Made 12000 fun g => ∀ E (n : ℕ × ℕ) (r : Kp × Kq) (δ : Vals) u₁ u₂ u₃,
    Has (Cost.both (upto (3 * 2 ^ 20)) (upto (2 ^ 18))) n u₁ → Has broad r u₂ → Has cellsT δ u₃ →
    Ev E (pair (pair u₁ u₂) u₃) (blinded n r δ) vals g (2 ^ 42) :=
  ⟨_, fun E n r δ _ _ _ _ _ _ => by unfold blinded; exact (seekAs E _ _ vals).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem blinded_cut (n : ℕ × ℕ) (r : Kp × Kq) (δ : Vals) : blinded n r (cut n δ) = blinded n r δ := by
  rw [blinded, blinded, show cut n (cut n δ) = cut n δ from funext fun i => by simp only [cut]; split_ifs <;> rfl]
  funext i; simp only [cat, cut]; split_ifs <;> rfl
/-- The move of the rounding mask of candidate c, where live lists the candidates in use. -/
def nonces (live : List ℕ) (total : OutputShares) (c : ℕ) : Vals := if c ∈ live then total (.nonce (live.idxOf c)) else 0
theorem nonces_made : Made 3000 fun g => ∀ (G : Setup) E β (t : Task G) (r : Broadcast G) total u₁ u₂ u₃, Has view t u₁ → Has (common β) r u₂ →
    Has keep total u₃ → (lives t r).length ≤ 32 → Ev E (pair (pair u₁ u₂) u₃) (nonces (lives t r) total) (table vals) g (2 ^ 22) := by
  apply Exists.intro; refine ⟨fun G E β t r total u₁ u₂ u₃ h _ _ e => ?_, ?_⟩
  · let V := pair (pair u₁ u₂) u₃
    have h1 := seekAs E V ((List.range t.candidates).filter (· ∉ r.audited)) (many (sized 8) 64)
    have h2 := fun (z : Held (many (sized 8 : Cost.Rep ℕ) 64)) (l : z.a.length ≤ 32) (i : Held (upto 64)) =>
      (seek E (pair (pair V z.w) i.w) (i.a ∈ z.a)).branch (e := nonces z.a total i.a) (fun _ => test_zero) (fun q =>
        have : IsTry (z.a.idxOf i.a) := ⟨(List.idxOf_lt_length_of_mem q).trans_le l⟩
        have : Ev E (pair (pair V z.w) i.w) (z.a.idxOf i.a) (upto 64) _ _ := seek E _ (z.a.findIdx fun x => x == i.a)
        (seek E _ (total (.nonce (z.a.idxOf i.a)))).as fun _ p => by rwa [nonces, if_pos q]) fun q => Ev.blank.as fun _ (p : vals 0 _) => by rwa [nonces, if_neg q]
    exact (h1.keep fun u p => ev_table (N := 64) (ev_upto (by decide)) (fun i _ => h2 ⟨_, u, p⟩ e i) fun i l => by
      have := h.out.cands.2
      rw [nonces, if_neg (by simp [lives]; omega)]; exact Blank.out).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Delta
