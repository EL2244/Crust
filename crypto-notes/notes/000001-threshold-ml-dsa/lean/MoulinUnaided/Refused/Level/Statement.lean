import MoulinUnaided.Refused.Active.Statement
/-! # The figure on an active network at the work at which the level is read

`Active.Figure` stops at `2^180` calls of the oracles, and `Active.Bounded` at `2^180` calls of the hash of commitments. The level of
ML-DSA-65 in gates is about `2^186` calls. Here both caps are `2^190`, and the cap on the engine's `G` is `2^200` calls for one part, which are more than `2^190` blocks of cSHAKE256.
Calls of `G` for a whole value stay capped at `2^72`. The win is that of `Refused/Active`, with the same constants. The
term for the engine's LWE problems gets a number, and the premises on members, caps and layout are met at 17 of 25 with 16 corrupt
parties. The game, the solvers and all limits are those of `Refused/Active`, and `Refused/Wide` counts the calls of the reduction and of the solvers for the KEM, the PRF and the hash at these caps. -/
noncomputable section
namespace MoulinUnaided.Active.Level
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools AtCaps isWhole isSmall)
open EngineWire (Limits naming compileParts)
open JoinedWhole (Want)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots}

/-- The counts of `Active.Bounded`, with `2^190` calls of the hash of commitments. -/
structure Wide (A : Player Q T L n κ σ X α) (k s m w p : ℕ) : Prop where
  oracles : ∀ x, (A x).Calls (Sum.elim Move.isOracle fun _ => false) k
  steps : ∀ x, (A x).Calls (· matches .inl (.step ..)) s
  hashes : ∀ x, (A x).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 190)
  messages : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false Want.isMessage) fun _ => false) m
  whole : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isWhole) fun _ => false) w
  parts : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false isSmall) fun _ => false) p
  caps : s ≤ 2 ^ 72 ∧ m ≤ R
/-- An adversary within the counts of `Active` is within these. -/
def Widens : Prop := Always fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A k s m w p _ => Wide A k s m w p
/-- **The figure at `2^190` calls.** -/
def Figure : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ
  (A : Player Q T L n κ σ X (Forgery τ)) k s m w p ε ε', Wide A k s m w p → Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 →
  σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' →
  Crossed.Hard party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) ε ε' →
  let D := reduction Q C (reduce party F₀ A)
  let rest := 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68
  Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
open Moulin.Engine (learning Q0) in
open Engine.Shared in
/-- **The engine's terms in one number.** If each solver against the engine's LWE problems gains `δ` at most, they cost `1.0003 · 2^93 δ`. -/
def Lattices : Prop := ∀ Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀
  (A : Player Q T L n κ σ X (Forgery τ)) (δ : ℝ), L.tries ≤ 2 ^ 22 → n ≤ 2 ^ 62 + 2 ^ 55 →
  let ν := naming L (Z.setup C R); let ρ := rules n; let K := Refused.drawn Q Z C R; let B := compileParts L (plainly party F₀ A)
  (∀ r, learning 16 Q0 6 6 ((forTrapdoor ν ρ K r).run B) ≤ δ) →
  (∀ i back, learning 1 Engine.Q 1 3 ((solving ν ρ K i back (forCk ν)).run B) ≤ δ ∧
    (∀ x, learning 16 Q0 6 38 ((solving ν ρ K i back (forRk ν x)).run B) ≤ δ) ∧
    learning 1 Engine.Q 1 1 ((solving ν ρ K i back (forUk ν)).run B) ≤ δ ∧ learning 1 Engine.Q 1 177 ((solving ν ρ K i back (forSk ν)).run B) ≤ δ) →
  Refused.lattices party F₀ A ≤ 1.0003 * 2 ^ 93 * δ
/-- **The terms beside the power, at `2^204` gates or `2^186` calls**, on prices that are estimates and rounded against the scheme: `2^262` gates for
ML-KEM-1024, a search on keys of 32 bytes, `2^345` gates for the engine's problems and the birthday bound on 64 bytes. The KEM leads. -/
def Beside : Prop := let x : ℝ := 2 ^ 38 * (2 ^ 204 / 2 ^ 262 + 3 * (2 ^ 186 / 2 ^ 256)) + 1.0003 * 2 ^ 93 * (2 ^ 204 / 2 ^ 345) +
    2 ^ 186 * 2 ^ 186 / 2 ^ 512 + 1 / 2 ^ 68
  1 / 2 ^ 20 < x ∧ x < 1.001 / 2 ^ 20

/-! ## The premises at the size of the tables -/
/-- Two committees of 25 at `T = 17`, and 16 corrupt parties in each. -/
def seats : Members := ⟨50, fun j => j / 25, fun j => j, fun _ => 17⟩
def taken : Finset ℕ := Finset.Icc 9 40
/-- A host for each of the 18 honest memberships, and `2^28` slots to each. -/
def hosts (u : Fin 18) : Fin 50 := if u.val < 9 then u.castLE (by decide) else ⟨u + 32, by omega⟩
def slots : Slots := ⟨18, 18 * 2 ^ 28, Fin.divNat, Fin.rev, Fin.rev_rev, fun s e => by have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega⟩
/-- **The premises on members, caps and layout hold together, and the caps leave room for a full schedule**: one key generation, `2^22 - 1` resharings between the two committees, `2^55` batches and `2^60` attempts of 17
signers, with 20 messages to a run of the engine, 8 later steps to such a run, 6 to an attempt and 49 encapsulations to a host in a
resharing. The model admits moves back to an earlier committee and the specification does not, so `Wide.Line` lays out `2^22` committees. These counts are assumed. At 57 accepted attempts in 100, a rate that no claim here proves, the attempts give `2^59` signatures. No premise on the KEM is read. -/
def Met : Prop := let Q : Caps := ⟨2 ^ 22, 2 ^ 55, 2 ^ 60, 1⟩; let runs := 25 + 17 * 2 ^ 55 + 50 * (2 ^ 22 - 1)
  seats.Ok taken ∧ (∀ ρ < 2, (seats.com ρ).parties.card = 25 ∧ ((seats.com ρ).parties.filter (· ∈ taken)).card = 16) ∧
  Injective hosts ∧ (∀ j : Fin 50, j.val ∉ taken ↔ j ∈ Set.range hosts) ∧
  AtCaps Q seats ⟨0, 2 ^ 22⟩ (2 ^ 62 + 2 ^ 55) 0 (2 ^ 72) (2 ^ 72) 0 ∧ IdealSigner.Range Q.signer 4096 ∧ slots.n ≤ 2 ^ 38 ∧
  runs ≤ 2 ^ 62 + 2 ^ 55 ∧ 20 * runs ≤ 2 ^ 72 ∧ 8 * runs + 6 * 17 * 2 ^ 60 ≤ 2 ^ 72 ∧ 49 * 2 ^ 22 ≤ 2 ^ 28 ∧ 100 * 2 ^ 59 ≤ 57 * 2 ^ 60
end MoulinUnaided.Active.Level
