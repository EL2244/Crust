import GyreHelped.Engine.Proof.Steps
/-! # The middle game

The middle game is the simulator `toBare` run against the bare layer, with two changes that leave its law alone
(`MiddleLaw`): the bare layer's pads and `G` are the private oracles of the game (`pad1` to `pad3` and `g`) in place of
tables of its own, and the simulator keeps no table of `G` from one move to the next. Its draws are made ahead: the simulator's
own table `ω`, the key's seed `ρ` and secret, the honest holders' keys `K₀` and the values of `n` hand-offs, each a uniform value
of a finite type (`Draws`). So the middle game makes the same calls of the private oracles as the game itself, in the same
order, which lets one run be carried to the other move by move. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open GyreHelped.Layer (LockField dot sigma pubPart Share KeyShare Third packE packMask highOfPacked point weight lockOf
  NonceRec)
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## The bare layer on the game's private oracles -/

section Parties
variable (H : Bytes → Out) (A : Mat) (s : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Bare.Draw)
/-- The bare layer's host (`Bare.parties` on the corrupt holders `Cs` and the zero set `Cs'`), with its pads and `G` asked of the
game's private oracles. -/
def partiesU : (x : Bare.Ask (Name p) L p.N) → Bare.State (Name p) L p.N →
    Act p L Empty (fun _ => Unit) (Bare.Ask.Reply x × Bare.State (Name p) L p.N)
  | .keys named, st =>
    match st.K with
    | some _ => pure ((), st)
    | none => pure ((), { st with K := some fun i => if i ∈ p.Cs then named i else K₀ i })
  | .handoff name d S named coord, st =>
    match st.K with
    | none => pure (false, st)
    | some K => if S.card ≠ p.T ∨ st.nonces name ≠ none then pure (false, st) else
      if hc : st.count < n then
        let (xi, u, e) := hs ⟨st.count, hc⟩
        let x := scaled A xi (image A e) u
        let E := packE (digits d (rounded d x u))
        let total : Share L p.N := (xi, x, E, packMask (modq e.1), fun i => dot L (K i) (L.pack (E, xi, x)))
        let r : NonceRec L p.N := ⟨d, S, Bare.handShares S p.Cs total named coord, fun _ => none, fun _ => none, fun _ => none⟩
        pure (true, { st with count := st.count + 1, nonces := update st.nonces name (some r) })
      else pure (false, st)
  | .round1 name j msg, st =>
    match st.nonces name with
    | some r => if j ∈ r.S ∧ j ∉ p.Cs ∧ r.msg1 j = none then do
        let pads ← ask (.pad1 (name, msg))
        pure (some ((r.share j).2.2.1 + pads j),
          { st with nonces := update st.nonces name (some { r with msg1 := update r.msg1 j (some msg) }) })
      else pure (none, st)
    | none => pure (none, st)
  | .round2 name j e, st =>
    match st.nonces name with
    | some r =>
      match r.msg1 j with
      | some msg => if r.e2 j = none then do
          let mu ← digest (fun x => (pure (H x) : Act p L Empty (fun _ => Unit) Out)) pk msg
          let c := Wrapped.chal H mu (highOfPacked r.d e)
          let w := weight r.S j • (Bare.keyOf L A s p.Cs' (st.K.getD 0) j).1
          let pads ← ask (.pad2 (name, msg, e))
          pure (some (((r.share j).1 + 8 • scale c w, (r.share j).2.1 + 16 • A.app (scale c w)) + pads j),
            { st with nonces := update st.nonces name (some { r with e2 := update r.e2 j (some e) }) })
        else pure (none, st)
      | none => pure (none, st)
    | none => pure (none, st)
  | .round3 name j psi psi', st =>
    match st.nonces name with
    | some r =>
      match r.msg1 j, r.e2 j with
      | some msg, some e => if r.v3 j = none then do
          let mu ← digest (fun x => (pure (H x) : Act p L Empty (fun _ => Unit) Out)) pk msg
          let w1 := highOfPacked r.d e
          let c := Wrapped.chal H mu w1
          let K := st.K.getD 0
          let st := { st with nonces := update st.nonces name (some { r with v3 := update r.v3 j (some (psi, psi')) }) }
          if Passes r.d (image A s) c (w1, psi, psi') then do
            let g ← sample (unif L.F)
            let mask ← ask (.g ((name, msg, e, psi, psi'), j, g))
            let pads ← ask (.pad3 (name, msg, e, psi, psi'))
            let lock := lockOf L r.S j (r.share j) (Bare.keyOf L A s p.Cs' K j) (K j) g c (image A s) (L.pack (e, psi, psi'))
            pure (some (((r.share j).2.2.2.1 + mask, lock) + pads j), st)
          else pure (none, st)
        else pure (none, st)
      | _, _ => pure (none, st)
    | none => pure (none, st)
  | .oracle d j g, st => (·, st) <$> ask (.g (d, j, g))
end Parties

/-! ## The middle host -/

section Host
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The simulator's calls, answered in the middle game: the bare layer's by `partiesU`, the private oracles by the game's. -/
def midCall (A : Mat) (s : Pair) (pk : PK) (K₀ : Fin p.N → Fin L.ℓ → L.F) {n : ℕ} (hs : Fin n → Bare.Draw) :
    (x : BareQ H expandA p L ⊕ Oracle p L) → Bare.State (Name p) L p.N →
      Act p L Empty (fun _ => Unit) (Two (BareR H expandA p L) Oracle.Reply x × Bare.State (Name p) L p.N)
  | .inl (.inl e), _ => nomatch e
  | .inl (.inr a), st => partiesU H A s pk K₀ hs a st
  | .inr o, st => (·, st) <$> ask o
/-- The state of the middle game: the simulator's, with an empty table of `G` between moves, and the bare layer's, with empty
tables of pads and of `G`. -/
abbrev MidState (p : Setup) (L : Layer.LockField) := SimState p L × Bare.State (Name p) L p.N
/-- The middle game's answer to a move: the simulator's answer, its calls of the bare layer served by `partiesU`, and its table of
`G` emptied after the move. -/
def midAnswer (g n : ℕ) (a : Rho × Mat) (s : Pair) (K₀ : Fin p.N → Fin L.ℓ → L.F) (hs : Fin n → Bare.Draw) (ω : Table p L)
    (mv : Move p L) (w : MidState p L) : Act p L Empty (fun _ => Unit) (mv.Reply × MidState p L) :=
  (fun y => (y.1.1, { y.1.2 with gcache := fun _ => none }, y.2)) <$>
    (simAnswer H expandA sl g n (a, image a.2 s) ω mv w.1).serve
      (midCall H expandA a.2 s (PK.of a (image a.2 s)) K₀ hs) w.2
/-- The start of the middle game. -/
def MidState.start : MidState p L := (⟨State.empty, false, 0, fun _ => none⟩, Bare.State.empty)
end Host

/-! ## The draws -/

/-- A uniform key secret: each coefficient of `s₁` and `s₂` shifted into `[0, 8]`. -/
abbrev KeyDraw := Vec 5 (Fin 9) × Vec 6 (Fin 9)
/-- The secret of a key draw. -/
def KeyDraw.secret (k : KeyDraw) : Pair := (fun i => -4 + ((k.1 i : ℕ) : ℤ), fun i => -4 + ((k.2 i : ℕ) : ℤ))
/-- A hand-off's values in the bare layer's order `(ξ, u, (m, -m'))`, from a draw of the circuit. -/
def toBareDraw (δ : Circuit.Draw) : Bare.Draw := (δ.hid.1, δ.hid.2.2, δ.hid.2.1)
/-- All that the middle game draws ahead: the simulator's table, the seed `ρ`, the key's secret, the honest holders' keys and the
values of `n` hand-offs. -/
abbrev Draws (p : Setup) (L : Layer.LockField) (n : ℕ) :=
  Table p L × Rho × KeyDraw × (Fin p.N → Fin L.ℓ → L.F) × (Fin n → Circuit.Draw)

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The middle game on its draws, with the private oracles aside. -/
def mid (g n : ℕ) (𝒜 : Adversary p L) (x : Draws p L n) :
    Prog Empty (fun _ => Unit) ((Run p × Bytes × Sig) × MidState p L) :=
  aside Oracle.law (𝒜.serve (midAnswer H expandA sl g n (x.2.1, expandA x.2.1) x.2.2.1.secret x.2.2.2.1
    (fun k => toBareDraw (x.2.2.2.2 k)) x.1) MidState.start)
/-- The stock verifier under a fixed hash, as a proposition. -/
def Verifies (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) (s : Sig) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of a t) m s) = 1
/-- The middle game is won: a signature that the stock verifier accepts under the planted key, on a message that the bare layer
has not signed. -/
def MidWon (n : ℕ) (x : Draws p L n) (y : (Run p × Bytes × Sig) × MidState p L) : Prop :=
  Verifies H (x.2.1, expandA x.2.1) (image (expandA x.2.1) x.2.2.1.secret) y.1.2.1 y.1.2.2 ∧ ¬ y.2.2.Signed p.Cs y.1.2.1
end Game
end GyreHelped.Engine
