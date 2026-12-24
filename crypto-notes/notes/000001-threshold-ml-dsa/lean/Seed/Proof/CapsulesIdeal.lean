import Seed.Proof.CapsulesPath
/-! # Both worlds with real capsules follow one ideal game

The ideal game of Seed.Proof.HiddenIdeal runs on the translated path, with each capsule's secret inside the committee
set to the KEM's shared key. Its answers to secrets of capsules are the KEM's keys, and to ciphertexts and key seeds the
KEM's own. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
variable {F S U V P K Y Sd Cn EK DK C : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)
variable (t : Seeds F S P Sd Cn)

/-- The secrets with each capsule's inside the committee the KEM's shared key. -/
def liftSec (z : More p K Y) : Name F S P → K
  | .own a => z.ω.secret (.own a)
  | .capsule s j h => if Inside p s j h then (cap p kem t s j h).2 else z.ω.secret (.capsule s j h)
def lift (z : More p K Y) : More p K Y := { z with ω := { z.ω with secret := liftSec kem t z } }
/-- w with the secrets of z. -/
def keep (z w : More p K Y) : More p K Y := { w with ω := { w.ω with secret := z.ω.secret } }
/-- What the game with real capsules shows as a secret: own ones from the draws, capsules' from the KEM. -/
def fullSec (z : More p K Y) : Name F S P → K
  | .own a => z.ω.secret (.own a)
  | .capsule s j h => (cap p kem t s j h).2

/-- The call holds a secret that is not yet known or a second key not yet open, or it is a vote that reads a forged
capsule whose key is a secret not yet known. -/
def EarlyV (w : More p K Y) (σ : p.State K) : p.Call K → Prop
  | .hashKey s _ j h κ => ¬ Known σ (p.name s j h) ∧ κ = w.ω.secret (p.name s j h)
  | .hashPad s v j h k => ¬ Open σ s v j h ∧ k = w.key s v j h
  | .vote s v j => (s, v, j) ∈ σ.votes ∧ ∃ X ∈ σ.fix s, ∃ h ∈ X.listed, h ≠ 0 ∧ h ∈ X.forged ∧
      ¬ Known σ (p.name s j h) ∧ X.capsule j h = some (w.ω.secret (p.name s j h))
  | _ => False
def NoEarlyB (w : More p K Y) (bs : List (p.Call K)) : Prop := ∀ y ys, y :: ys <:+ bs → ¬ EarlyV w (after (y :: ys)) y

theorem rep_swapV (b : Bool) (w : More p K Y) {bs : List (p.Call K)} {y : p.Call K}
    (h : ¬ EarlyV w (after (y :: bs)) y) : rep b (swap w).ω bs y = ideal b w bs y := by
  cases y with
  | hashKey s v j k κ =>
    show (patch w).key s v j k κ = if _ then (patch w).key s v j k κ else w.ω.key s v j k κ
    split_ifs with hk
    · rfl
    · exact if_neg fun e => h ⟨hk, e⟩
  | hashPad s v j k kk =>
    show (patch w).pad s v j k kk = if _ then (patch w).pad s v j k kk else w.ω.pad s v j k kk
    split_ifs with hk
    · rfl
    · exact if_neg fun e => h ⟨hk, e⟩
  | vote s v j =>
    funext k
    simp only [rep, ideal, reply, answer]
    refine Option.bind_congr fun D _ => Option.bind_congr fun X hX => ?_
    split_ifs with hv
    · congr 1
      unfold derived shown
      cases hc : (if k ≠ 0 ∧ k ∈ X.forged then X.capsule j k else none) with
      | none => exact trueKey_patch w s v j k
      | some κ =>
        show (patch w).key s v j k κ = if _ then (patch w).key s v j k κ else w.ω.key s v j k κ
        split_ifs at hc with hf
        split_ifs with hk
        · rfl
        · refine if_neg fun e => h ⟨hv.1, X, hX, k, ?_, hf.1, hf.2, hk, by rw [hc, e]⟩
          have := hv.2
          unfold places at this
          split_ifs at this
          · exact absurd (mem_singleton.1 this) hf.1
          · exact this
    · rfl
  | _ => rfl

theorem secret_swap (w : More p K Y) : (swap w).ω.secret = w.ω.secret := rfl
theorem secret_trade (σ : p.State K) (w : More p K Y) : (trade σ w).ω.secret = w.ω.secret := rfl
theorem key_trade (σ : p.State K) (w : More p K Y) : (trade σ w).key = w.key := rfl
theorem earlyV_trade (σ σ' : p.State K) (w : More p K Y) (y : p.Call K) : EarlyV (trade σ' w) σ y ↔ EarlyV w σ y := by
  cases y <;> rfl

/-! ## Draws that agree on what plain answers read -/
theorem near_of (h0 : ∀ s, 0 ∉ p.committee s) {ω : p.Draws K Y} {sec : Name F S P → K}
    (ho : ∀ a, sec (.own a) = ω.secret (.own a))
    (hi : ∀ s j h, Inside p s j h → sec (.capsule s j h) = ω.secret (.capsule s j h)) :
    Near ω { ω with secret := sec } := by
  refine ⟨fun s v i => ?_, fun s v j h hin => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp [truePad, trueKey, Setup.name, ho]
  · have : h ≠ 0 := fun e => h0 s (e ▸ hin.2)
    simp only [truePad, trueKey, Setup.name, if_neg this, hi s j h hin]

/-- Answers that do not read the record of files as a whole agree on a state and its lowering. -/
theorem reply_lower {σ : p.RState K C} (hp : Paired σ) (b : Bool) (ω : p.Draws K Y) {y : p.Call K} (hy : Quiet y) :
    reply σ.1 b ω y = reply (lower kem t σ) b ω y := by
  cases y with
  | fix s X =>
    simp only [reply]
    refine Option.bind_congr fun D _ => ?_
    have : (lower kem t σ).fix s = (σ.2 s).map (trFix kem t s) := rfl
    rw [this, hp s]
    cases σ.2 s <;> rfl
  | _ => first | exact hy.elim | rfl

theorem reply_fix_arg (σ : p.State K) (b : Bool) (ω : p.Draws K Y) (s : S) (X X' : p.Fix K) :
    reply σ b ω (.fix s X) = reply σ b ω (.fix s X') := rfl

variable (p) in
/-- No capsule inside the committee fails to decapsulate. -/
def NoFail (t : Seeds F S P Sd Cn) : Prop := ∀ s j h, Inside p s j h →
  dec kem t (p.party s j) (cap p kem t s j h).1 = (cap p kem t s j h).2

/-- With no failure, a vote reads each honest capsule by its encapsulated key. -/
theorem vote_faithful (r : p.RDraws K Y Sd Cn) (hf : NoFail p kem r.2) {σ : p.RState K C}
    (hi : Inv (lower kem r.2 σ)) (s : S) (v : V) (j : F) :
    rVote (realize p kem r) (decOf (kem := kem) r s j) σ s v j = vote0 (realize p kem r) (dec kem r.2) σ s v j := by
  funext k
  simp only [rVote, vote0]
  refine Option.bind_congr fun D _ => Option.bind_congr fun X hX => ?_
  split_ifs with hv
  swap
  · rfl
  congr 1
  unfold rDerived derived0
  by_cases k0 : k = 0
  · simp [k0]
  have hin : Inside p s j k := by
    refine ⟨hi.votes s v j hv.1, hi.fix s (trFix kem r.2 s X) (by show (σ.2 s).map _ = _; rw [hX]; rfl) ?_⟩
    have := hv.2; unfold places at this; split_ifs at this
    · exact absurd (mem_singleton.1 this) k0
    · exact this
  simp only [k0, if_false, ne_eq, not_false_eq_true, true_and]
  cases (if k ∈ X.forged then X.capsule j k else none) with
  | none =>
    have : decOf (kem := kem) r s j k none = (realize p kem r).secret (p.name s j k) := by
      simp only [Setup.name, if_neg k0]; exact hf s j k hin
    rw [this]; rfl
  | some ct => rfl

theorem vote_real (h0 : ∀ s, 0 ∉ p.committee s) (hf : NoFail p kem t) (b : Bool) {σ : p.RState K C}
    (hi : Inv (lower kem t σ)) (w : More p K Y) (z : More p K Y) (hw : w.ω.secret = liftSec kem t z) (s : S) (v : V)
    (j : F) : vote0 (realize p kem ((keep z w).ω, t)) (dec kem t) σ s v j =
      reply (lower kem t σ) b w.ω (.vote s v j) := by
  funext k
  simp only [vote0, reply]
  refine Option.bind_congr fun D _ => ?_
  have e : (lower kem t σ).fix s = (σ.2 s).map (trFix kem t s) := rfl
  rw [e]
  cases hX : σ.2 s with
  | none => rfl
  | some X =>
    simp only [Option.map_some, Option.bind_some]
    have hpl : places D (shape (K := K) X) j = places D (trFix kem t s X) j := rfl
    have hvo : (lower kem t σ).votes = σ.1.votes := rfl
    rw [hpl, hvo]
    by_cases hv : (s, v, j) ∈ σ.1.votes ∧ k ∈ places D (trFix kem t s X) j
    · rw [if_pos hv, if_pos hv]
      congr 1
      have hj : j ∈ p.committee s := hi.votes s v j hv.1
      have hk : k = 0 ∨ Inside p s j k := by
        by_cases k0 : k = 0
        · exact .inl k0
        · refine .inr ⟨hj, hi.fix s (trFix kem t s X) (by rw [e, hX]; rfl) ?_⟩
          have := hv.2; unfold places at this; split_ifs at this
          · exact absurd (mem_singleton.1 this) k0
          · exact this
      have sk : (realize p kem ((keep z w).ω, t)).secret (p.name s j k) = w.ω.secret (p.name s j k) := by
        rw [hw]
        rcases hk with rfl | hin
        · simp [Setup.name, realize, keep, liftSec]
        · have : k ≠ 0 := fun e => h0 s (e ▸ hin.2)
          simp [Setup.name, if_neg this, realize, capsuleOf, liftSec, hin, cap]
      have tk : trueKey (realize p kem ((keep z w).ω, t)) s v j k = trueKey w.ω s v j k := by
        unfold trueKey; rw [sk]; rfl
      unfold derived0 derived
      by_cases hc : k ≠ 0 ∧ k ∈ X.forged
      · have hc' : k ≠ 0 ∧ k ∈ (trFix kem t s X).forged := hc
        rw [if_pos hc, if_pos hc']
        show _ = match trCap p kem t s j k (X.capsule j k) with | some κ => w.ω.key s v j k κ | none => trueKey w.ω s v j k
        cases hct : X.capsule j k with
        | none => exact tk
        | some ct =>
          have hin : Inside p s j k := hk.resolve_left hc.1
          simp only [trCap, Option.bind_some]
          split_ifs with he
          · rw [← tk]
            unfold trueKey
            have : dec kem t (p.party s j) ct =
                (realize p kem ((keep z w).ω, t)).secret (p.name s j k) := by
              rw [he]; simp only [Setup.name, if_neg hc.1]; exact hf s j k hin
            rw [this]
          · rfl
      · have hc' : ¬ (k ≠ 0 ∧ k ∈ (trFix kem t s X).forged) := hc
        rw [if_neg hc, if_neg hc']; exact tk
    · rw [if_neg hv, if_neg hv]
end Seed.Setup.Caps
