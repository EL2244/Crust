import Freshet.Dealing.Statement.Joined
/-! # Freshet: leaves and their showing (P3 and P5)

This game adds to the preparation's game (`Dealing.Statement.Game`) what the specification's hash trees let out. For each
receiver and lot, a dealer hashes the receiver's packed share to a *leaf*, under a salt of 32 bytes for that link and lot
(the specification's *grain*). The header holds a root over each receiver's leaves, and at the spares the coordinator may
have a party show all its leaves, those of kept lots too, with the salts and the shares of the spare lots.

Here the adversary gets more: all leaves of an honest dealer at all parties, once it has dealt (`leaves`), from which each
root follows; and, from a party that holds the deal, its salts and shares of all spare lots of honest dealers (`show`). It
calls the hash of leaves, and reads the salts of links with a corrupt end. Leaves of corrupt dealers need no move, since
the adversary has their salts and shares. Whether a dealer passes at the spares bears on progress alone, and is left out.

A forger in this game gives a forger in the first (`toBase`), which answers leaves at honest receivers with uniform values
and sets the hash to fit when a spare is shown. The two runs part only at a call of the hash that holds the salt of a
link between honest parties before it is shown. A call names its link and lot here, so it tests one salt.

**Differences from the specification.** Its leaf names the link and not the lot, so the same argument gives `Λ qh/2^256`
there, for `Λ` lots. At 25 parties and `2^128` calls that is `2^-119` with one key a session (`Λ = 433`) and `2^-115` with 16
keys (`Λ = 6,203`), as in Lemma 0 of `proofs/freshet.md`, against the `2^-128` proved here. Two bytes for the lot in the leaf would close this gap. Its
salts of one link come from one key of 32 bytes, which the link's ML-KEM secret gives, where they are independent here, and
neither a guess of that key nor ML-KEM is charged. No honest header digest covers the roots over leaves here, and no
receiver tests its root or complains about it, so the claim in the proof of that lemma that this ground for complaint never touches an honest
dealer has no counterpart. -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The salt of a leaf. -/
abbrev Salt := Fin 32 → Fin 256
/-- A session, a dealer, a receiver and a lot. -/
abbrev Place (G : Setting) := Fin G.U × Party G × Party G × Lot G
set_option maxRecDepth 4000 in
/-- The oracles of the first game, the salts of leaves, and the hash of leaves. -/
inductive Point (G : Setting) | base (z : Dealing.Point G) | salt (p : Place G) | leaf (p : Place G) (r : Salt) (x : Share G)
abbrev Point.Ans : Point G → Type | .base z => z.Ans | .salt _ => Salt | .leaf .. => Dig
def Point.law : (z : Point G) → PMF z.Ans | .base z => z.law | .salt _ => unif Salt | .leaf .. => unif Dig
abbrev Code (G : Setting) := Prog (Point G) Point.Ans
def read (z : Point G) : Code G z.Ans := call z
/-- Code of the first game, run here. -/
def up {α : Type} (p : O G α) : Code G α := p.via fun z => read (.base z)

set_option maxRecDepth 4000 in
/-- The moves of the first game, a read of a salt, a call of the hash of leaves, all leaves of dealer `i`, and the showing
of party `l`. -/
inductive Move (G : Setting)
  | base (x : Dealing.Move G) | salt (p : Place G) | leaf (p : Place G) (r : Salt) (x : Share G)
  | leaves (κ : Fin G.U) (i : Party G) | «show» (κ : Fin G.U) (l : Party G)
abbrev Move.Reply : Move G → Type
  | .base x => x.Reply | .salt _ => Option Salt | .leaf .. => Dig | .leaves .. => Option (Party G → Lot G → Dig)
  | .show .. => Option (Party G → Lot G → Option (Salt × Share G))
/-- The adversary's calls of oracles. -/
def Move.isHash : Move G → Bool | .base x => x.isHash | .salt _ | .leaf .. => true | _ => false
def host (a : Rho × Mat) (sk : Party G → G.Γ.SK) : (x : Move G) → State G → Code G (x.Reply × State G)
  | .base x, s => up ((Dealing.host a x s).via (below sk))
  | .salt p, s => if p.2.1 ∈ G.C ∨ p.2.2.1 ∈ G.C then (fun r => (some r, s)) <$> read (.salt p) else pure (none, s)
  | .leaf p r x, s => (·, s) <$> read (.leaf p r x)
  | .leaves κ i, s => if i ∉ G.C ∧ s.dealt κ i then do
      let c ← up (Dealing.read (.coins κ i))
      let h ← up (each G.N fun l => holding κ i c l)
      let v ← each G.N fun l => each G.Λ fun b => do
        let r ← read (.salt (κ, i, l, b)); read (.leaf (κ, i, l, b) r ((h l).packed b))
      pure (some v, s)
    else pure (none, s)
  | .show κ l, s => match (s.proc κ l).deal with
    | some d => if l ∉ G.C ∧ s.HoldsDeal κ l d then do
        let v ← each G.N fun i => each G.Λ fun b => if i ∉ G.C ∧ d.Spare i b then
            (fun r => some (r, (s.proc κ l).packed i b)) <$> read (.salt (κ, i, l, b))
          else pure none
        pure (some v, s)
      else pure (none, s)
    | none => pure (none, s)
abbrev Adversary (G : Setting) := (Rho × Mat) × Keys G → Prog (Move G) Move.Reply (Forgery G)
def game (𝒜 : Adversary G) : Code G (Ending G) := do
  let a ← sample (unif (Rho × Mat))
  let k ← up (each G.N fun _ => G.Γ.keygen.via fun x => Dealing.read (.h x)); let pub := fun i => (k i).1
  let r ← (𝒜 (a, pub)).serve (host a fun i => (k i).2) .empty
  pure ⟨a, pub, r.1, ← up (passes a pub r.1), r.2⟩
def chance (𝒜 : Adversary G) (E : Ending G → Prop) : ℝ := (lazy Point.law (E <$> game 𝒜) (fun _ => none) True).toReal

/-! ## The forger in the first game -/
/-- What it keeps: the corrupt parties' packed shares of each honest dealing, its salts, its table of the hash of leaves,
and the leaves that it gave at honest receivers. -/
structure Notes (G : Setting) where
  (held : Fin G.U → Party G → Option (G.C → Lot G → Share G)) (salt : Place G → Option Salt)
  (leaf : Place G × Salt × Share G → Option Dig) (given : Place G → Option Dig)
abbrev Lower (G : Setting) := StateT (Notes G) (Prog (Dealing.Move G) Dealing.Move.Reply)
/-- A salt, a value of the hash and a given leaf, each drawn once. -/
def saltAt (p : Place G) : Lower G Salt := fun n => match n.salt p with
  | some r => pure (r, n)
  | none => do let r ← sample (unif Salt); pure (r, { n with salt := update n.salt p (some r) })
def leafAt (z : Place G × Salt × Share G) : Lower G Dig := fun n => match n.leaf z with
  | some v => pure (v, n)
  | none => do let v ← sample (unif Dig); pure (v, { n with leaf := update n.leaf z (some v) })
def givenAt (p : Place G) : Lower G Dig := fun n => match n.given p with
  | some v => pure (v, n)
  | none => do let v ← sample (unif Dig); pure (v, { n with given := update n.given p (some v) })
/-- It notes the corrupt parties' packed shares in the reply to a deal. -/
def Notes.see (n : Notes G) : (x : Dealing.Move G) → x.Reply → Notes G
  | .ask κ l .deal, some o =>
    let sh : G.C → Lot G → Share G := fun c b => ((o.held c.1).map fun h => h.packed b).getD 0
    { n with held := update n.held κ (update (n.held κ) l (some sh)) }
  | _, _ => n
def move (x : Dealing.Move G) : Lower G x.Reply := fun n => (fun y => (y, n.see x y)) <$> call x
/-- A shown spare with short vector `x`: the receiver's share follows from `x` and the corrupt shares, and the hash is set
to give the leaf that was, or will be, given there. -/
def showOne (p : Place G) (x : Pair) : Lower G (Salt × Share G) := do
  let n ← get
  let sh := Views.shareOf (St := G.views) (modq x.1) (fun c => ((n.held p.1 p.2.1).map fun h => h c p.2.2.2).getD 0) p.2.2.1
  let r ← saltAt p
  let v ← givenAt p
  modify fun n => { n with leaf := update n.leaf (p, r, sh) (some v) }
  pure (r, sh)
def plays : (x : Move G) → Lower G x.Reply
  | .base x => move x
  | .salt p => if p.2.1 ∈ G.C ∨ p.2.2.1 ∈ G.C then some <$> saltAt p else pure none
  | .leaf p r x => leafAt (p, r, x)
  | .leaves κ i => do
    match (← get).held κ i with
    | some h => some <$> each G.N fun l => each G.Λ fun b =>
        if hl : l ∈ G.C then do let r ← saltAt (κ, i, l, b); leafAt ((κ, i, l, b), r, h ⟨l, hl⟩ b) else givenAt (κ, i, l, b)
    | none => pure none
  | .show κ l => do
    match ← move (.ask κ l .spares) with
    | some v => some <$> each G.N fun i => each G.Λ fun b => match v i b with
        | some y => some <$> showOne (κ, i, l, b) y.1
        | none => pure none
    | none => pure none
/-- **The reduction.** It passes the moves of the first game on, and asks for the spares at a showing. -/
def toBase (𝒜 : Adversary G) : Dealing.Adversary G := fun i =>
  Prod.fst <$> (𝒜 i).serve (fun x n => (plays x).run n) ⟨fun _ _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-! ## Claims -/
/-- **Leaves and their showing do not help.** The forger in the first game keeps the counts, and loses `qh/2^256` on each event at the
end of a run. -/
def Reduces : Prop := ∀ (G : Setting), G.Valid → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  (∀ E, chance 𝒜 E ≤ Dealing.chance (toBase 𝒜) E + qh / 2 ^ 256) ∧
    (∀ i, (toBase 𝒜 i).Calls Dealing.Move.isHash qh) ∧ ∀ i, (toBase 𝒜 i).Calls (fun x => !Dealing.Move.isHash x) qm
/-- **The forgery theorem with leaves and their showing.** -/
def Unforgeable : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.ImageNear G.views.S e δ → 0 ≤ δ →
  ∀ (o₀ : G.views.S.Off) (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ bound w W eS μ e δ o₀ (toBase 𝒜) qh qm + qh / 2 ^ 256
/-- **The same with one term of MLWE for each key.** -/
def UnforgeableLate : Prop := ∀ (G : Setting) (w : ℕ), G.Fit → G.SchemeCalls w → ∀ (W : Widths) (eS μ e δ : ℝ),
  G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  chance 𝒜 Ending.Forged ≤ boundLate w W eS e δ (toBase 𝒜) qh qm + qh / 2 ^ 256
end Freshet.Dealing.Showing
