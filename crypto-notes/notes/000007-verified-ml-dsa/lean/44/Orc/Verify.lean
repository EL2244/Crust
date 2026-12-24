import Orc.Env
import Orc.VerifyA
/-! The verifier on streams against verifyProg. -/
namespace MlDsa.Orc
open Skel Skel.Prog Skel.Dist Classical
open Problems (Y Env Key envLaw bytesOf rhoBytes tab verifyProg)
open FinSum (univ)
open Sig.Encode (sigC sigH sigZ w1Encode)
attribute [local irreducible] wOf Problems.Key.pk hats tab bytesOf

theorem noCoin_mapM {Q A α β : Type} {f : α → Prog Q A β} (h : ∀ a, NoCoin (f a)) (l : List α) : NoCoin (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [mapM_cons']; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem rej_noCoin (x : Bytes) : NoCoin (Fips.rejNTTPoly x) := (Lang.hash_noCoin ..).bind fun _ => trivial
theorem expandA_noCoin (ρ : Bytes) : NoCoin (Fips.expandA ρ) := noCoin_mapM (fun _ => rej_noCoin _) _
theorem sampleInBall_noCoin (c : Bytes) : NoCoin (Fips.sampleInBall c) := (Lang.hash_noCoin ..).bind fun _ => trivial
theorem expandA_budget (ρ : Bytes) : Budget (fun _ => 1) (Fips.expandA ρ) 256 :=
  budget_mapM (k := 16) (fun _ => budget_map (budget_hash _ _ 1008) _) (List.range 16)
theorem sampleInBall_budget (c : Bytes) : Budget (fun _ => 1) (Fips.sampleInBall c) 4 := budget_map (budget_hash _ _ 256) _

theorem budget_one (x : Bytes) {n : Nat} (h : n ≤ 64) : Budget (fun _ => 1) (hash .shake256 x n) 1 :=
  (budget_hash _ _ n).mono (by omega)
attribute [local irreducible] MlDsa.hash Fips.expandA Fips.sampleInBall

theorem verify_noCoin (pk M σ : Bytes) : NoCoin (Fips.verify pk M σ) := by
  rw [verify_eq]
  split
  · trivial
  · split
    · trivial
    · refine (expandA_noCoin _).bind fun A => (Lang.hash_noCoin ..).bind fun tr => (Lang.hash_noCoin ..).bind fun μ =>
        (sampleInBall_noCoin _).bind fun c => ?_
      split
      · trivial
      · exact (Lang.hash_noCoin ..).bind fun _ => trivial
/-- The value of verifyProg under a function. -/
theorem verifyProg_gives (H : Bytes → Y) (E : Env) (k : Key) (M σ : Bytes) (b : Bool) : Gives H (verifyProg E k M σ) b ↔
    b = match Problems.sigW1 E k σ with
      | none => false
      | some w => decide (sigC σ = (bytesOf (H (bytesOf (H (bytesOf (H k.pk) ++ M)) ++ w1Encode w))).take 32) := by
  unfold verifyProg
  cases Problems.sigW1 E k σ <;> rfl
theorem exists_cut (y : Y) : ∃ c : Fin 32 → Fin 256, (bytesOf y).take 32 = bytesOf c := ⟨fun i => y ⟨i.val, by omega⟩, by
  apply List.ext_getElem
  · rw [List.length_take, Problems.PF.bytesOf_length, Problems.PF.bytesOf_length]; rfl
  · intro i h1 h2
    unfold bytesOf at *
    rw [List.getElem_take, List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_finRange]; rfl⟩

theorem exists_cut' {x : Bytes} {y : Y} (h : x = (bytesOf y).take 32) : ∃ c : Fin 32 → Fin 256, x = bytesOf c := h ▸ exists_cut y
theorem gives_ret {Q A α : Type} {O : Q → A} {a b : α} (h : Gives O (.ret a) b) : b = a := h
theorem gives_64 (O : XQ → Y) (x : Bytes) : Gives O (hash .shake256 x 64) (bytesOf (O (.shake256, x, 0))) := by
  rw [hash_64]; exact rfl
theorem gives_cut (O : XQ → Y) (x : Bytes) : Gives O (hash .shake256 x 32) ((bytesOf (O (.shake256, x, 0))).take 32) := by
  rw [hash_short _ _ (by decide) (by decide)]; exact rfl

/-- Under an oracle whose streams give the matrix and the challenges of E, the verifier accepts only if verifyProg does. -/
theorem verify_gives (O : XQ → Y) (E : Env) (k : Key) (hA : Gives O (Fips.expandA (rhoBytes k.ρ)) (tab 16 (hats (E.xa k.ρ))))
    (hc : ∀ c : Fin 32 → Fin 256, Gives O (Fips.challenge (bytesOf c)) (E.sib (bytesOf c))) (M σ : Bytes)
    (h : Gives O (Fips.verify k.pk M σ) (some true)) : Gives (fun x => O (.shake256, x, 0)) (verifyProg E k M σ) true := by
  rw [verify_eq] at h
  by_cases hl : k.pk.length ≠ 1312 ∨ σ.length ≠ 2420
  · rw [if_pos hl] at h; exact absurd (gives_ret h) (by decide)
  rw [if_neg hl] at h
  cases e : sigH σ with
  | none => rw [e] at h; exact absurd (gives_ret h) (by decide)
  | some hh =>
    rw [e] at h
    dsimp only at h
    rw [pk_rho k, gives_then hA, gives_then (gives_64 O _), gives_then (gives_64 O _)] at h
    obtain ⟨c, h1, h⟩ := Gives.bind_iff.1 h
    by_cases ho : (∃ a ∈ tab 16 (hats (E.xa k.ρ)), a.length < 256) ∨ c.2 < 256
    · rw [if_pos ho] at h; exact absurd (gives_ret h) (by decide)
    rw [if_neg ho, gives_then (gives_cut O _)] at h
    obtain ⟨hs, ht⟩ := of_decide_eq_true (Option.some.inj (gives_ret h)).symm
    have ec : E.sib (sigC σ) = .ofCoeffs c.1 := by
      obtain ⟨c₀, e₀⟩ := exists_cut' ht
      have g : Gives O (Fips.challenge (sigC σ)) (.ofCoeffs c.1) := h1.map _
      rw [e₀] at g ⊢
      exact (hc c₀).unique g
    rw [verifyProg_gives, Problems.sigW1, if_pos ⟨Classical.not_not.1 fun x => hl (.inr x), hs⟩, e, Option.map_some]
    refine (decide_eq_true ?_).symm
    rw [ec, ← Sig.Encode.w1Encode_congr fun i j hi hj => wOf_eq k σ hh (E.xa k.ρ) c.1 hi hj]
    exact ht
theorem gives_of_tr {X X' A α : Type} (O : X' → A) {f : X → A ⊕ X'} {T : Prog X A α} {a : α} (h : tr f T = .ret a) :
    Gives (fun x => (f x).elim id O) T a := gives_tr.1 (h ▸ rfl)
end MlDsa.Orc
