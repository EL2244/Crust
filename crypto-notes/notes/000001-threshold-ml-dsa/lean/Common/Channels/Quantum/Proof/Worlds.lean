import Common.Channels.Quantum.Statement
import Common.Channels.Proof.Core
/-! # The last real world and the ideal world, as hosts of the channels

`realCoreD` is the parties' code on random streams where `G` is written at the opening of each honest commitment and is
else the fingerprint with the pad `g(c, j, f)`; an honest commitment is a fresh uniform pair plus its value. `idealCoreQ` is
the board with the simulator of `Statement`. The quantum hops end at `realCoreD`; `CoreQ` and `GlueIdealQ` join it to the
game over the board. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}

/-! ## The last real world -/
/-- Values written at honest openings, each honest commitment's pair until it is released, the fingerprints and pads drawn
so far, and the keys that the adversary named. -/
structure DNet (Γ : Suite ρ) where
  (written : ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com) (late : ρ.At → τ.Id → Option Γ.Com)
  (fp : ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Fp) (pad : ρ.Cx × τ.Id × Γ.Fp → Option Γ.W) (named : Γ.KN → τ.Id → τ.Id → Γ.K)
def DNet.init : DNet Γ := ⟨fun _ => none, fun _ _ => none, fun _ => none, fun _ => none, fun _ _ _ => default⟩
/-- `G` in this world. -/
def DNet.G (z : DNet Γ) (x : ρ.Cx × τ.Id × Γ.Rnd) : Draws (Γ.Com × DNet Γ) :=
  match z.written x with
  | some y => pure (y, z)
  | none => do
    let (f, T) ← lookup z.fp x
    let (g, U) ← lookup z.pad (x.1, x.2.1, f)
    pure ((f, g), { z with fp := T, pad := U })
variable (bad : τ.Id → Prop)
def dserve (c : Option τ.Id) : (x : Γ.Prim) → DNet Γ × Table Γ → Draws (x.Ans × DNet Γ × Table Γ)
  | .stream j x, z => match c with
    | some i => if bad i then pure ((0, 0, default), z) else
      if bad j then pure (Γ.F (z.1.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), z)
      else (fun r => (r.1, z.1, r.2)) <$> lookup z.2 (Γ.handle i j x, x)
    | none => pure ((0, 0, default), z)
  | .G a j r, z => (fun r => (r.1, r.2, z.2)) <$> z.1.G (a, j, r)
  | .key n i j k, z => pure ((), { z.1 with named := update z.1.named n (update (z.1.named n) i (update (z.1.named n i) j k)) }, z.2)
structure RealD (Γ : Suite ρ) where (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (net : DNet Γ) (tab : Table Γ)
def RealD.init : RealD Γ := ⟨fun _ => .init Γ, fun _ => none, .init, fun _ => none⟩
def RealD.run {β : Type} (s : RealD Γ) (c : Option τ.Id) (p : Γ.Code β) : Draws (β × RealD Γ) :=
  (fun r => (r.1, { s with net := r.2.1, tab := r.2.2 })) <$> p.serve (dserve bad c) (s.net, s.tab)
/-- An act of an honest party. A commitment takes a fresh uniform pair in place of `G` at its opening, and keeps no opening
yet. The release draws the opening and writes that pair into `G` there. Other acts run the parties' code. -/
def RealD.emit (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : RealD Γ) : Act ρ ρ.V ρ.D → Draws (Γ.Msg × RealD Γ)
  | .commit a δ => let l := s.loc i
    if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let (z, s) ← s.run bad i (zeroShare i (·.2.1) .check (a, l.hist n) a.2)
      let y ← sample (unif Γ.Com)
      let c := (y.1, y.2 + Γ.enc (δ + z))
      let (ts, s) ← s.run bad i (tagsTo i (.commitment c) (a, l.hist n) a.2)
      pure (.commitment c ts, { s with loc := update s.loc i (l.vow n a c default), net := { s.net with late := put s.net.late a i y } })
    else pure (.none, s)
  | .release a => match (s.loc i).own a with
    | some (h, c, _) => do
      let r ← sample (unif Γ.Rnd)
      let l := { s.loc i with own := update (s.loc i).own a (some (h, c, r)) }
      let ((m, l), s') ← s.run bad i (Suite.emit i n e l (.release a))
      let s' := { s' with loc := update s.loc i l }
      match s.net.late a i with
      | some y => pure (m, { s' with net := { s'.net with written := update s'.net.written (ρ.ctx a.1, i, r) (some y) } })
      | none => pure (m, s')
    | none => pure (.none, s)
  | x => (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$> s.run bad i (Suite.emit i n e (s.loc i) x)
def realCoreD : (x : Core Γ) → RealD Γ → Draws (x.Ans × RealD Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1, { r.2 with
      loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$> s.run bad i (Suite.hear i (s.loc i) e)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else s.emit bad i n ((s.cur i).getD .none) x
  | .prim c y, s => if ∀ i ∈ c, bad i then s.run bad c (.ask y .ret) else pure (y.idle, s)

/-! ## The ideal world -/
abbrev PrivTab (Γ : Suite ρ) := (z : Priv Γ) → Option z.Ans
def drawPriv (T : PrivTab Γ) (z : Priv Γ) : Draws (z.Ans × PrivTab Γ) :=
  match T z with
  | some v => pure (v, T)
  | none => (fun v => (v, update T z (some v))) <$> sample (Priv.law z)
/-- The simulator's programs, with the board and lazy private functions. -/
def onBoardQ {β : Type} (p : SimProg ρ Γ β) (u : Board ρ × PrivTab Γ) : Draws (β × Board ρ × PrivTab Γ) :=
  p.serve (fun x u => match x with
    | .inl x => pure ((u.1.look bad x).1, (u.1.look bad x).2, u.2)
    | .inr z => (fun r => (r.1, u.1, r.2)) <$> drawPriv u.2 z) u
structure IdealQ (Γ : Suite ρ) where (sim : QSim Γ) (cur : τ.Id → Option Γ.Proof) (board : Board ρ) (tab : PrivTab Γ)
def IdealQ.init : IdealQ Γ := ⟨.init bad, fun _ => none, .init ρ, fun _ => none⟩
def idealCoreQ : (x : Core Γ) → IdealQ Γ → Draws (x.Ans × IdealQ Γ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => let v := verdict bad r.2.1 e r.1.1
      (v, ⟨r.1.2, update s.cur i (if v then some e else none), r.2.1, r.2.2⟩)) <$> onBoardQ bad (s.sim.hear i e) (s.board, s.tab)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.sim.loc i) x then pure (.none, s) else
      (fun r => (r.1.1, { s with sim := r.1.2, board := r.2.1, tab := r.2.2 })) <$>
        onBoardQ bad (s.sim.emit i n ((s.cur i).getD .none) x.head) ((s.board.act bad i x).2, s.tab)
  | .prim c y, s => if ∀ i ∈ c, bad i then (fun r => (r.1.1, { s with sim := r.1.2, board := r.2.1, tab := r.2.2 })) <$>
      onBoardQ bad (s.sim.run c (.ask y .ret)) (s.board, s.tab) else pure (y.idle, s)

/-! ## The two steps to the board -/
/-- The core: in the last real world a corrupt commitment opens only to what `g` gives, so only guessed tags remain. -/
def CoreQ : Prop := ∀ (E : Env O RO) (bad : τ.Id → Prop) (Z : Around O RO Γ Prop) (n : ℕ), Z.Calls isHear n →
  chance E (realCoreD bad) .init Z ≤ chance E (idealCoreQ bad) (.init bad) Z + n * ρ.N / Fintype.card Γ.Tag
/-- The ideal host around the adversary is the game over the board on the simulator. -/
def GlueIdealQ : Prop := ∀ (P : Protocol τ O RO ρ) (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α)
  (A : Adversary (Real P Γ) α) (b : ℕ), (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) →
  chance E (idealCoreQ (· ∈ C)) (.init (· ∈ C)) (around M C win A) ≤ E.law (M.game C win.onBoard (simulator b A)) True
end Common.Channels.Quantum
