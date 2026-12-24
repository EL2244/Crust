import RimeCapped.Witness.Any.Crew
/-! # Any T of N, witnesses: the game can be played, and both wins can occur

No claim here says how often a run on a secure row signs. The setting in which a run always signs is not a secure one. -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
open RimeCapped.Wit (nothing smallChoice)
variable {G : Sharing} {α : Type} (D : Draws G)

/-! ## An honest run -/
/-- The session of the signer at the place n, in the state s of the holders or in the state s' of the corrupt signers. -/
def held (s s' : State G) (S : Signers G) (first : ℕ) (n : Fin G.ρ.T) : Option (Party G × Session G) :=
  (if S.at n ∈ G.C.1 then s' else s).sessions[number S first n]?
/-- The response with no mask, y + c s modulo 2^20, of a session whose attempt j is flagged. -/
def clear (key : Key G) (j : Fin G.ρ.K) : Party G × Session G → Option Masked
  | (i, .flagged u ready) => (ready j).map fun r p => Int.cast ((r.1.y.1 + scale r.1.c (key.answering i u.S)) p)
  | _ => none
/-- The verifier with at most ω hints accepts a signature on msg at a released input. Only msg was approved, and each honest signer gave one response. -/
def Signed (ω : ℕ) (S : Signers G) (msg : Bytes) : View G Forgery → Code D Prop := Verified D fun v input =>
  weight v.out.2.h ≤ ω ∧ v.out.1 = msg ∧ (msg ∈ v.state.approved ∧ ∀ m ∈ v.state.approved, m = msg) ∧ Released v.state.flags input ∧
    ∀ i ∈ S.honest, (v.state.books i).res = 1
/-- **All compute one input, tags pass and masks cancel,** for each signer set. No two signers flag an attempt on different views, sets, inputs or
challenges. Once all have passed Reveal, no Sign fails. The responses sum to the sum of the responses with no mask. Each result is nothing or a signature at
a released input, so the honest run wins neither way. -/
def Agrees : Prop := ∀ G : Sharing, 1 ≤ G.ρ.T → ∀ (D : Draws G) ω gid (S : Signers G) msg pick,
  odds D (answer D) (run D gid S fun P => (gather D P msg pick).run) (fun v => pure (∃ n n' i i' u u' ready ready' j, ∃ r ∈ ready j, ∃ r' ∈ ready' j,
    held v.state v.out.2 S 0 n = some (i, .flagged u ready) ∧ held v.state v.out.2 S 0 n' = some (i', .flagged u' ready') ∧
    (u.vw, r.1.I, r.1.input, r.1.c, r.2) ≠ (u'.vw, r'.1.I, r'.1.input, r'.1.c, r'.2))) = 0 ∧
  odds D (answer D) (run D gid S fun P => (do signs D P ∅ (← reveals D P msg ∅) : OptionT (Crew D) _).run)
    (fun v => pure (∃ x ∈ v.out.1, ∃ n, x n = none)) = 0 ∧
  odds D (answer D) (run D gid S fun P => (gather D P msg pick).run) (fun v => pure (∃ x ∈ v.out.1, ¬ ∃ y : Fin G.ρ.T → Masked,
    (∀ n, (held v.state v.out.2 S 0 n).bind (clear v.key x.2.1) = some (y n)) ∧ ∑ n, x.2.2 n = ∑ n, y n)) = 0 ∧
  odds D (answer D) (honest D ω gid S msg) (fun v => do pure (v.out ≠ nothing ∧ ¬ (← Signed D ω S msg v))) = 0 ∧
  ∀ w, chance D w (honest D ω gid S msg) = 0
/-- No draw and no test fails, and the books of a party have room for n sessions. This contradicts the premise on draws (NearClaims). -/
structure Steady (n : ℕ) : Prop where
  draws : (∀ A v, (D.nonce A v).isSome) ∧ (∀ A y I v, (D.finer A y I v).isSome) ∧ D.short = pure false ∧ D.short' = pure false
  tests : (∀ θ v, D.accept θ v) ∧ (∀ I o, G.ρ.admits I (sampleInBall o) ∧ Peak G.ρ.P (sampleInBall o)) ∧ (∀ x s, G.check x s) ∧
    ∀ A x keys e, (places (ρ := G.ρ) A x keys e).isSome
  room : G.ρ.Ledgered ∧ 1 ≤ G.ρ.T ∧ 1 ≤ G.ρ.J ∧ 1 ≤ G.ρ.ns ∧ G.ρ.ns ≤ G.ρ.K ∧ n * G.ρ.K ≤ G.ρ.Qa ∧ n ≤ G.ρ.Q ∧
    (Books.empty : Books G.ρ).Holds (n * G.ρ.ns)
/-- Draws lie on the grids, and rounded pieces (η), nonces (γ₁, γ₂), refinements (γ) and offsets (β) are so short that the sum of the responses does not
wrap and no test of Combine can fail. -/
structure Short (η γ1 γ2 γ β : ℕ) : Prop where
  grids : (G.ρ.L * G.ρ.L' : ℕ) ∣ 523776 ∧ γ < q ∧ 2 * G.ρ.T * (γ / G.ρ.dB + 1) < G.ρ.L''
  piece : ∀ x ∈ (sure D.piece).support, size (nearest x).1 ≤ η ∧ size (nearest x).2 ≤ η
  draws : ∀ A v, ∀ y ∈ D.nonce A v, size y.1 ≤ γ1 ∧ (∀ p, OnGrid G.ρ.dA (image A y p)) ∧ ∀ I v', ∀ r ∈ D.finer A y I v',
    size r ≤ γ ∧ size (y.2 + r) ≤ γ2 ∧ ∀ p, if p ∈ I.1 then OnGrid G.ρ.dB (image A y p + r p) else r p = 0
  sizes : (∀ e, size (G.ρ.offset e) ≤ β) ∧ β + G.ρ.T * γ1 + 49 * (G.N.choose (G.ρ.T - 1) * η) < 524288 - 196 ∧
    G.ρ.T * (γ2 + 3) + 49 * (G.N.choose (G.ρ.T - 1) * η) + 200705 < 261888
/-- 2 of 3 on the toy row of the fixed set, with its samplers, a check that always passes, and estimates with no noise. -/
def toy (C : One) : Sharing := { grid 256 C with ρ := RimeCapped.Wit.toy 256, check := fun _ _ => True }
def toyDraws (C : One) : Draws (toy C) := { RimeCapped.Wit.toyDraws 256 with noise := fun _ => pure (some 0) }
/-- **The protocol signs,** for each signer set. If nothing can fail, the honest run surely gives a signature, up to the limit on hints. The toy meets
these conditions, and one of its signer sets holds two holders. At both small sharings, some samplers that meet the premise on draws give, with positive
chance, a good matrix, a key that passes all checks and a signature for the stock verifier. The run that shows this has the key, the nonces and the
refinements 0 and a constant hash, so the last part says only that all tests can pass in one session. -/
def Signs : Prop :=
  (∀ (G : Sharing) (D : Draws G) η γ1 γ2 γ β, Steady D 1 → Short D η γ1 γ2 γ β →
    ∀ gid S msg, odds D (answer D) (honest D 1536 gid S msg) (Signed D 1536 S msg) = 1) ∧
  (∀ C, Steady (toyDraws C) 2 ∧ Short (toyDraws C) 4 255 16368 16368 0 ∧ ∃ S : Signers (toy C), #S.honest = 2) ∧
  ∀ m, 1 ≤ m → m ≤ 256 → ∀ C, ∀ G ∈ [grid m C, stock m C], ∃ D : Draws G, D.Near smallChoice ∧ ∀ gid S msg,
    0 < odds D (answer D) (honest D 55 gid S msg) fun v => (Good G.ρ smallChoice v.a.2 ∧ v.key.Passes v.checks ∧ ·) <$> Signed D 55 S msg v

/-! ## Both wins can occur, and they differ -/
/-- The signature with z = 0 and no hint, under the key t = 0. Its challenge input has w₁ = 0. -/
def blank (a : Rho × Mat) (msg : Bytes) : Lead D Forgery := do
  pure (msg, ⟨(← challengeOf (hash D) (← digest (hash D) (.of a 0) msg) 0).1, 0, fun _ => false⟩)
/-- The caller guesses the hidden piece x, deals minus the image of its rounding, and signs under the key t = 0. -/
def guess (x : Pair) (msg : Bytes) : Adversary D := fun (a, _) => do
  discard (call (Move.deal (-image a.2 (nearest x)))); blank D a msg
/-- **A known hidden piece loses the game.** Both wins have at least the chance that the hidden piece is x and all checks pass. -/
def Wins : Prop := ∀ (G : Sharing) (D : Draws G) w x msg,
  (mean D.key fun k => mean D.checks fun s => ind (k.piece G.C = x ∧ k.Passes s)).toReal ≤ chance D w (guess D x msg) ∧
  (D.piece = pure (some x) → (∀ y s, G.check y s) → chance D w (guess D x msg) = 1)
/-- The same caller first takes msg through Reveal at all signers, and through Sign at those outside skip. -/
def approved (x : Pair) (gid : Dig) (S : Signers G) (msg : Bytes) (skip : Finset (Party G)) : Adversary D := fun (a, shown, _) => do
  let P : Plan G := ⟨a, shown, ← dealt D (-image a.2 (nearest x)) gid, gid, S, 0⟩
  discard (crewed D P (do signs D P skip (← reveals D P msg ∅) : OptionT (Crew D) _).run); blank D a msg
/-- **The two wins differ, and a release needs all honest signers.** If one holder gets no Sign, a forgery on the approved message is a released win and no
approval win. Let all nonces, refinements and offsets be 0, so that each flag is set at the input of this forgery. Then each other holder has flagged the
forged input, and the released win is gone once all get Sign. The toy with such samplers meets these premises. -/
def Apart : Prop := (∀ (G : Sharing) (D : Draws G) x gid (S : Signers G) msg, Steady D 1 → D.piece = pure (some x) →
    (∀ l ∈ S.honest, chance D .released (approved D x gid S msg {l}) = 1 ∧ chance D .approval (approved D x gid S msg {l}) = 0) ∧
    ((∀ A v, D.nonce A v = some 0) → (∀ A I v, D.finer A 0 I v = some 0) → G.ρ.offset = 0 →
      (∀ l, odds D (answer D) (approved D x gid S msg {l})
        (Verified D fun v input => ∀ i ∈ S.honest.erase l, ∃ f ∈ v.state.flags, f.1 = i ∧ f.2.2.2.2 = input) = 1) ∧
      chance D .released (approved D x gid S msg ∅) = 0)) ∧
  ∀ C x, ∃ D : Draws (toy C), Steady D 1 ∧ D.piece = pure (some x) ∧ (∀ A v, D.nonce A v = some 0) ∧ (∀ A I v, D.finer A 0 I v = some 0) ∧
    (toy C).ρ.offset = 0
end RimeCapped.Any.Wit
