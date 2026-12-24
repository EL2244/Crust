import Glaze.Committees.Statement
/-! # The premises are met, the game can be played and won, and controls

The honest run has a positive chance and no more, and the proof plays it with toy draws, on zero pieces and nonces and on the zero matrix,
where the verifier reads only the size of z, so this run does not test the released value, and Released speaks of it on narrow laws. No run has the samplers of a row or another key. -/
noncomputable section
namespace Glaze.Committees.Witness
open Classical Function Common Real Ogive
open Finset hiding image
open scoped ENNReal
open Ogive.Three (Kind hiddenSet)
open AllLive (wt shift)

/-- **The premises are met.** Each row has a setting at its N with 2^70 attempts, on the function that rounds the exact value, and the pieces zero pass all key checks there. -/
def Met : Prop := ∀ r ∈ rows, ∃ Γ, At Γ r ∧ Γ.N = r.N ∧ Γ.Qa = 2 ^ 70 ∧ Fit Γ.ρ r.test ∧ Near Γ r.test errors ∧ Three.Checked (0 : Γ.Party → Pair)
/-- **Attempts pass and miss.** On each row, with three hidden groups on the shares zero and the number of the circuit, both outcomes have a positive chance. -/
def Both : Prop := ∀ r ∈ rows, ∀ A c, let law := realAttempt r.ρ r.test 0 (numberLaw r.ρ r.test) A c fun _ : Fin 3 => 0
  (∃ w v y, some (w, v, some y) ∈ law.support) ∧ ∃ w v, some (w, v, none) ∈ law.support
/-- The core, where a win is a signature whose μ is that of a completed attempt. The tests on the draw of the piece and on the key stay. -/
def signing {Γ : Setting} (τ : Test) (Λ : Laws) : Game (Rho × Mat) (Call.Reply (Γ := Γ)) (Bytes × Sig) :=
  .on (fun _ : Bytes => unif Out)
    (do let a ← sample (unif (Rho × Mat)); let s ← sample Λ.piece; pure (a, a, s, (⟨none, [], []⟩ : Core.State (model Γ τ))))
    (fun c (a, s, σ) => (fun r => (r.1, a, s, r.2)) <$> answer τ Λ a.2 (s.getD 0) c σ)
    fun o (a, s, σ) => s.elim (pure false) fun s => σ.key.elim (pure false) fun r => do
      let pk := PK.of a (Core.vector (M := model Γ τ) a.2 s r)
      pure (decide ((← accepts call 55 pk o.1 o.2) ∧ (← digest call pk o.1) ∈ σ.placed ∧ (model Γ τ).check r s))
/-- An honest caller on the empty message, with all known pieces zero and the corrupt party outside the set k. It tosses and completes two attempts. It gives up unless the first misses
and releases nothing and the second passes, and then it adds the offset to the response and runs Combine. -/
def signer {Γ : Setting} (τ : Test) (k : Kind Γ) : Caller Γ := fun a => do
  let t := (← call (Call.deal 0)).getD 0
  let mu ← digest (fun y => call (Call.hash y)) (.of a t) []
  let _ ← call (Call.toss k); let x ← call (Call.toss k)
  let miss ← call (Call.complete 0 0 mu); let z₀ ← call (Call.release 0)
  let hit ← call (Call.complete 1 0 mu); let z ← call (Call.release 1)
  pure ([], Option.getD (do
    let (_, _, v₀) ← miss; let (w, p, v) ← hit; let p ← p; let z ← z
    let C := Rime.cells a.2 Γ.ρ.hid ((model Γ τ).sum a.2 k (← x) 0 w)
    if ¬ τ.Passes (← v₀) ∧ z₀ = none ∧ τ.Passes (← v) then
      (List.finRange 8).findSome? fun j => Rime.combine a.2 t (C.w1 j) p.ctilde p.c (modq z + Rime.shiftOf C.shift)
    else none) ⟨[], 0, fun _ => false⟩)
/-- A caller that deals the pieces zero and forges on the key zero. -/
def forger (Γ : Setting) : Caller Γ := fun a => do
  let hash (y : Bytes) : Prog (Call Γ) Call.Reply Out := call (Call.hash y)
  let _ ← call (Call.deal 0)
  pure ([], ⟨take 48 (← hash ((← digest hash (.of a 0) []) ++ w1Encode 0)), 0, fun _ => false⟩)
/-- **The game can be won:** if the piece is always zero and passes the key check, the forger wins each run. -/
def Won : Prop := ∀ (Γ : Setting) τ, Γ.D.piece = pure (some 0) → Γ.ρ.Passes 0 → (game τ (sampled Γ)).chance (forger Γ) = 1

/-- The row 3 of 5 on stock pieces. -/
def five : Line := rows.getD 1 ⟨0, ⟨.uniform, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- **The game can be played.** On this row and for some draws, the honest caller gets a signature that the stock verifier accepts. So the core is won once the test on μ is dropped. -/
def Played : Prop := ∃ (Γ : Setting) (k : Kind Γ), Γ.ρ = five.ρ ∧ Γ.N = 5 ∧ (∀ p, k.1 p ≠ Γ.u) ∧ 0 < (signing five.test (sampled Γ)).chance (signer five.test k)
/-- **The released value.** On each table of the hash, a response that is released right after the completion of an attempt belongs to a pick and a residue that passes. It is the sum of the first parts of nonces
in the support of their law with the shown images, one for each hidden group of the attempt, plus c times the first part of the hidden piece. The nonces are found and not named, so the claim bites on narrow laws. -/
def Released : Prop := ∀ (Γ : Setting) τ Λ A s j off mu σ (g : Bytes → Out), ∀ r ∈ (fixed g (answer (Γ := Γ) τ Λ A s (.complete j off mu) σ)).support, r.1.isSome →
  ∀ z, answer τ Λ A s (.release j) r.2 = pure (some z, r.2) → ∃ (k : Kind Γ) (x : _) (y : Fin 3 → Pair) (w : _) (p : Pick) (v : _), σ.attempts[j]? = some (k, x, .tossed) ∧
    r.1 = some (w, some p, some v) ∧ τ.Passes v ∧ (∀ i, if i ∈ hiddenSet k.1 then y i ∈ (Λ.nonce A).support ∧ w i = Γ.ρ.value (image A (y i)) else y i = 0 ∧ w i = 0) ∧
    z = (∑ i, y i).1 + scale p.c s.1

/-! ## Controls -/
/-- With a window that is one wider, the top of the range meets E = 32 n_c, whose mass is twice the geometric one. With a range that starts at -66, a residue passes
whose integer lies above the window. -/
def WindowNeeds : Prop := ({ five.test with W := 241 } : Test).Inside ((416 : ℕ) - five.high) ∧ 2 ^ five.ρ.g * five.chain = 416 ∧
  five.test.Passes (ρ := five.ρ) ((447 - (-66) : ℤ) : five.ρ.Circle) ∧ ¬ five.test.Inside (447 - (-66)) ∧ 447 < 2 ^ five.ρ.g * (five.chain + 1)
/-- With no dither the mean of Lemma 1 fails at t = 1/2, and above the bound B the mean of ϱ to a count exceeds e^(θ - Λ/3). Some share has such a challenge. -/
def DitherNeeds : Prop := (∀ ρ : Row, ρ.ϱ ^ ⌊(1 / 2 : ℝ)⌋ ≠ ρ.ϱ ^ (1 / 2 : ℝ)) ∧
  (∀ (ρ : Row) y c X, let ν₂ : ℝ := wt (shift c X) (shift c X) / (288 * ρ.V); let θ : ℝ := -(wt y (shift c X) / (96 * ρ.V)) - ν₂ / 2
    ρ.B ^ 2 < ν₂ → .ofReal (exp (θ - ρ.Λ / 3)) < mean (ρ.exactCount y c X) fun n => .ofReal (ρ.ϱ ^ n)) ∧
  ∃ c X, five.ρ.B ^ 2 < (wt (shift c X) (shift c X) / (288 * five.ρ.V) : ℝ)
/-- With no hidden mask e is not uniform, and with no common mask two contents with one decoded vector give other messages. -/
def MasksNeed : Prop := masked (C := ZMod 2) ∅ 0 0 0 ≠ drawn ∅ 0 0 0 0 ∧
  ∃ I II I' II' : Fin 3 → ZMod 2, ∑ g, I g = ∑ g, I' g ∧ ∑ g, II g = ∑ g, II' g ∧ Form.three.part id I II ≠ Form.three.part id I' II'
/-- If the rest of the sum is named after the images show, one string of high bits is a candidate at all images. No control speaks of the place of μ. -/
def OrderNeeds : Prop := ∀ (Γ : Setting) τ A (k : Kind Γ) x, ∃ w1, ∀ w, ∃ off j, (Rime.cells A Γ.ρ.hid ((model Γ τ).sum A k x off w)).w1 j = w1
/-- The figures are tight: ε_E is not 2^-76.4, and on each row a range that is one narrower at either end leaves a tail above 2^-200. -/
def Tight : Prop := (∀ ρ τ, ρ.g = 5 → ¬ RatioLe (.ofReal (1 + 2 ^ (-76.4 : ℝ))) (numberLaw ρ τ) (ideal ρ τ)) ∧
  ∀ r ∈ rows, 1 / 2 ^ 200 < chance (r.ρ.normalCount 3) (· < r.low + 1) ∧ 1 / 2 ^ 200 < chance (r.ρ.normalCount 3) (r.high - 1 < ·)
end Glaze.Committees.Witness
