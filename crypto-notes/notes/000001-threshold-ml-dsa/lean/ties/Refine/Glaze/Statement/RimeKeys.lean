import Refine.Glaze.Statement.Parts.Listed
import Refine.Glaze.Statement.Parts.Wide
import Glaze.Game.Statement.RimeKeysRuns
/-! # The key check in integers under Rime's key generation

Corollary 2 (a) of proofs/glaze.md asks that all processes run one program for the key check. KeyCheck of specs/glaze-centred.md is such a
program. Here each process runs it on the piece, at the scale 1, at one of the rows 112 to 115 and at any further numbered rows.

No key of the crate has this setting. The crate has no key generation, these rows sign only under a list, a list holds a centred row, and
signing at a centred row lies outside the game. The corollary stops at 16 parties. Row 115 has 20, and proofs/glaze-keygen-all.md changes the steps so that they
serve it. No claim bounds the chance p
that a piece passes, so Closed gives no number. With no further row, 500,000 samples at each row gave p = 0.9988, 0.9995, 0.9994 and 0.9994, each within 0.0001
(code/glaze/core/examples/key_check.rs). At row 112 beside each of the rows 9, 10, 15, 16, 108 and 111, none of 2,000 samples passed. Listed.Computes ties the
check to the crate at the further rows. Closed keeps all that Statement/RimeKeys and
RimeKeysClaims of the game keep ideal or leave out, and its draws are exact where key::shape works in fixed point (GameShape). -/
noncomputable section
namespace Refine.Glaze.RimeKeys
open Rust glaze Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP
open Common (Pair)
open Fips204 (R)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
open _root_.Glaze.Game.RimeKeys
open _root_.Glaze.Game.Generated (Checks solver' guessed)

/-- The numbered row r has the numbers of the row ρ of the game. -/
def Prints (r : params.Row) (ρ : Row) : Prop := ∃ number : ℤ, Wide.shown r =
  (Wide.c65, [number, ρ.T, ρ.N, ρ.T, 10, ρ.dev₁, ρ.dev₂, 0, 10 * ρ.bt, 10 * ρ.level, ρ.chain, ρ.K, 0])
/-- A piece as eleven polynomials. -/
def polys (x : Pair) : List R := .ofFn fun p : Fin 11 => .ofFn fun k =>
  if h : p.val < 5 then x.1 (finProdFinEquiv (⟨p, h⟩, k)) else x.2 (finProdFinEquiv (⟨p - 5, by omega⟩, k))
/-- The verdict of the check on a piece. -/
def verdict (d : params.Derived) (x : Pair) := Listed.check (Listed.rowOf d) (polys x) 1
/-- The piece passes at the row d. -/
def passes (d : params.Derived) (x : Pair) : Prop := ∃ y, verdict d x = .ok y
/-- The piece passes at the row d and at each of the rows ds. -/
def passesAll (d : params.Derived) (ds : List params.Derived) (x : Pair) : Prop := passes d x ∧ ∀ d' ∈ ds, passes d' x
/-- The numbers of numbered rows for ML-DSA-65. -/
def Further (ds : List params.Derived) : Prop := ∀ d ∈ ds, ∃ r, IsListed r ∧ Derives r d ∧ r.format = .MlDsa65
/-- A rest is the piece, and kappa is that of the check. The claims read no dealer's check. -/
def rules (ρ : Row) (d : params.Derived) (L : Finset (Party ρ) → Prop) : Dealer ρ where
  cut _ _ _ := 0
  shape x t := match verdict d x with | .ok y => y.1[t.val]! | .error _ => 0
  pass _ := True
  listed := L
/-- A claim for each row of the game with T = N and its numbered row. -/
def AtRows (claim : Row → params.Derived → Prop) : Prop :=
  ∀ ρ ∈ rows, ρ.T = ρ.N → ∀ r d, IsListed r → Derives r d → Prints r ρ → claim ρ d

/-- Witness: each of the four rows has its numbered row. -/
def Numbered : Prop := ∀ ρ ∈ rows, ρ.T = ρ.N → ∃ r d, IsListed r ∧ Derives r d ∧ Prints r ρ
/-- **check::fit gives this verdict** on a rest that spells the piece. -/
def Computes : Prop := AtRows fun _ d => ∀ [glaze.Ext] (rest : key.Rest) x, rest.x.val.map ip = polys x → rest.scale.val = 1 →
  check.fit d rest ⦃ o => Listed.told o = verdict d x ⦄
/-- **A pass implies the check of the proof**, and a piece passes with a positive chance. -/
def Serves : Prop := AtRows fun ρ d => ∀ ds, Further ds → (∀ L, Checks (rules ρ d L) (passesAll d ds)) ∧ 0 < passRate (passesAll d ds)
/-- **Corollary 2 (a) with this check**, which each process runs. Here p is the chance that one sample passes. -/
def Closed : Prop := AtRows fun ρ d => ∀ ds, Further ds → ∀ L Qa Qs q qM,
  let Γ : Glaze.Game.Setting := { ρ.written L with Δ := rules ρ d L }
  let n := { Numbers.proved Qa Qs q qM with R := 1 }; let test := passesAll d ds
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n).total ≤ 2 ^ 180 →
  ∀ (C : Finset (Party ρ)) j Qr runs [NeZero (runs j)] (U : PieceSet ρ) A, C ⊆ U.1 → j ∉ U.1 → Counted₇ n A →
  let B o := solver' (Γ := Γ) C (guessed n) Qr U j (picking test C j n Qr (planting test C j n Qr (fun _ => test) runs A) o)
  generated (Γ := Γ) C n Qr (fun _ => test) runs A ≤
    generationLoss n (∑ i, runs i) + runs j / passRate test * (guessed n).inPrint Qr (lattices j (redrawn test ρ) B) ∧
  ∀ o e a key, Common.Law.Calls (fun _ => true) (B o e a key) ((guessed n).total + 2 ^ 22 * Qa)

end Refine.Glaze.RimeKeys
