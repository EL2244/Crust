import Pingo.Statement.Drawn
import Pingo.Lasting.Proof.Lines

/-! # Pingo: the plan of the proof of `Middle`

`truth` answers the calls of the inner game as the vaults do. `WireHop` passes from the protocol to the outer layer over
`truth`, and `InnerHops` from `truth` to the simulator, for every program in the place of the outer layer. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Real
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The state of the true inner game: tapes and coins, the secrets of attempts and blocks, covers and locks once drawn, the
claim that a prover folds, the picks, the messages on which attempts were steered, and the flag for a right guess at a secret
that was not yet shown. -/
structure Truth (Γ : Family) where
  (tapes : Tapes Γ) (fair : Fair Γ)
  att : Dig → Serial → Serial → Place Γ → Option (Secret Γ) := fun _ _ _ _ => none
  sd : Dig → Serial → Place Γ → Sd := fun _ _ _ => 0
  pad : Dig → Serial → Place Γ → Cells := fun _ _ _ => 0
  cover : Dig → Place Γ → Place Γ → Option Sd := fun _ _ _ => none
  lock : Dig → Place Γ → Option (Vec 5 Fq) := fun _ _ => none
  vals : Dig → Place Γ → Option (Relation.Public × Shared ℤ) := fun _ _ => none
  vecs : Dig → Place Γ → (ℕ → F) × (ℕ → F) := fun _ _ => 0
  pick : Dig → Serial → Serial → Option Challenge := fun _ _ _ => none
  msgs : List Bytes := []
  bad : Prop := False
def Truth.put (s : Truth Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (x : Secret Γ) : Truth Γ :=
  { s with att := fun p b' k' j' => if (p, b', k', j') = (pid, b, k, j) then some x else s.att p b' k' j' }
def Truth.flag (s : Truth Γ) (P : Prop) : Truth Γ := { s with bad := s.bad ∨ P }

section Host
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (l : Ledger Γ)
/-- The masks of the folding of `j` for attempt `k` of a content. -/
def foldMask (T : Tapes Γ) (L : Layout Γ) (ct : Dig) (k : Serial) (j : Place Γ) (m : Option (Fin 9 × Bool)) : F :=
  value (without j (cellsAt T L (.elem (.fold ct k (L.S j) m))))
/-- The cover of the gate from `j` to `i`, drawn at its first use. -/
def covering (ct : Dig) (j i : Place Γ) (s : Truth Γ) : Common.P (Sd × Truth Γ) := (s.cover ct j i).elim
  ((fun u => (u, { s with cover := fun c a b => if (c, a, b) = (ct, j, i) then some u else s.cover c a b })) <$> sample (unif _))
  fun u => pure (u, s)
/-- How the true game answers an allowed call. -/
def truth : (x : Inner Γ) → Truth Γ → Common.P (x.Ans × Truth Γ)
  | .read G c, s => pure (s.tapes G c, s)
  | .coins pid, s => pure ((l.layout pid).elim 0 (Ideal.coins ⟨s.tapes, s.fair, fun _ _ _ => False, fun _ _ _ => none⟩ pid), s)
  | .kappa pid n j, s => pure ((l.layout pid).elim 0 fun L t =>
      (part (L.S j) (L.team n)).kappa t + value (without j (piecesAt s.tapes L (.kappa pid n (L.S j) t))), s)
  | .leaf pid b k j, s => do
    let (a, h) ← sample Γ.draws.fix; let salt ← sample (unif Salt)
    pure ((), s.put pid b k j { leaf := a, salt, held := h })
  | .tryLeaf pid b k i salt, s => pure ((), s.flag (∃ L ∈ l.layout pid, ∃ j, L.S j = i ∧ (∃ a ∈ s.att pid b k j, a.salt = salt) ∧
      ¬ ∃ ct y, l.place ct = some (pid, b, L) ∧ l.proved ct j = some (k, y)))
  | .point lst j, s => pure ((((l.listed lst).bind l.layout).elim (0, none) fun L =>
      let r := cellsAt s.tapes L (.elem (.toss lst))
      (Γ.places.point r j, if j ∉ L.star C then some (Seeds.coeffs Γ.places r) else none)), s)
  | .tryTurn lst a, s => pure ((), s.flag (¬ l.Tossed C lst ∧ ∃ L ∈ (l.listed lst).bind l.layout,
      a = Seeds.coeffs Γ.places (cellsAt s.tapes L (.elem (.toss lst)))))
  | .toss .., s => (·, s) <$> sample (unif _)
  | .commit pid b j, s => (fun sd => ((), { s with sd := fun p b' j' => if (p, b', j') = (pid, b, j) then sd else s.sd p b' j' })) <$>
      sample (unif Sd)
  | .cells pid b k j w, s => ((l.layout pid).bind fun L => (s.att pid b k j).map (L, ·)).elim (pure (0, s)) fun (L, a) => do
    let (y, h) ← sample (Γ.draws.commit key.1.2 (part (L.S j) (L.team b)) w a.leaf a.held); let u ← sample (unif (Pad 10))
    pure (JointTest.cells (image key.1.2 (JointTest.parts y)) + u, { s.put pid b k j { a with nonce := y, held := h } with
      pad := fun p b' j' k' => if (p, b', j', k') = (pid, b, j, k) then u else s.pad p b' j' k' })
  | .trySd pid b i sd, s => pure ((), s.flag (∃ L ∈ l.layout pid, ∃ j, L.S j = i ∧ l.Has (.commit pid b j) ∧ s.sd pid b j = sd ∧
      ¬ l.Openable C pid b j))
  | .gate ct j i, s => (l.place ct).elim (pure (0, s)) fun (_, _, L) =>
      (fun u => ((s.tapes {L.S j, L.S i} (.gate ct (L.S j) (L.S i)), u.1), u.2)) <$> covering ct j i s
  | .tryGate ct j i g, s => pure ((), s.flag (∃ y ∈ l.place ct, ∃ p p', y.2.2.S p = j ∧ y.2.2.S p' = i ∧ j ∉ C ∧ i ∉ C ∧
      ¬ Γ.Active y.2.1 p ∧ p' ∈ Γ.keepers y.2.1 ∧ s.tapes {j, i} (.gate ct j i) = g ∧ ¬ l.Has (.gate ct p p')))
  | .reply ct j known, s => (l.place ct).elim (pure (0, s)) fun (pid, b, L) =>
      (List.finRange _).foldlM (fun r p => if j ∈ Γ.keepers b ∧ ¬ Γ.Active b p ∧ L.S p ∉ C then
        (fun u => (r.1 + u.1, u.2)) <$> covering ct p j r.2 else pure r) (s.sd pid b j + known, s)
  | .opens ct j last, s => (l.place ct).elim (pure (0, s)) fun (pid, b, L) => last.elim (pure ((s.sd pid b j, s.pad pid b j), s)) fun y => do
    let r ← below L.size none fun k => do
      let c ← steer Γ.rules key (← digest call key.pk y.1)
        (JointTest.cells (image key.1.2 (JointTest.parts ((s.att pid b k j).elim 0 (·.nonce)))) + y.2 k)
      pure (c.map (·.c))
    pure ((s.sd pid b j, s.pad pid b j), { s with pick := update s.pick pid (update (s.pick pid) b r), msgs := y.1 :: s.msgs })
  | .score pid b k j c, s => ((l.layout pid).bind fun L => (s.att pid b k j).map (L, ·)).elim (pure (0, s)) fun (L, a) => do
    let (n, h) ← sample (Γ.draws.score (part (L.S j) (L.team b)) c a.held)
    pure (Coin.shown n (Coin.mask j (bitsAt s.tapes L pid b k j)), s.put pid b k j { a with held := h, score := n })
  | .prove ct k j, s => ((l.place ct).bind fun (pid, b, L) => do
      pure (pid, b, L, ← s.att pid b k j, ← l.twist pid b k j, ← l.scored pid b k j)).elim (pure (none, s)) fun (pid, b, L, a, w, c, o) => do
    let ϱ ← sample (Γ.draws.radius a.held); let y := publicOf c w o
    let r := Relation.masks j (masksAt s.tapes L ⟨pid, b, L.S j, ct, k, 0⟩ j)
    pure (((⟨(part (L.S j) (L.team b)).kappa, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, r.sums⟩ : Squares.Secrets).entries
      Γ.row y).elim (none, s) fun val => let v := val.masked r
        if v.Lengths Γ.row then (some (a.salt, v.leaf, v.later),
          { s with vals := fun c j' => if (c, j') = (ct, j) then some (y, val) else s.vals c j' }) else (none, s))
  | .weights ct j w, s => pure (((l.place ct).bind fun y => do pure (y.2.2, (← l.proved ct j).1, ← s.vals ct j)).elim (0, s) fun (L, k, y, val) =>
      let μ := foldMask s.tapes L ct k j; let g := claim (Γ := Γ) y (val.map Int.cast) (μ none) w
      (Folding.sent (2 ^ 8) g.X g.Y (levels μ 0), { s with vecs := fun c j' => if (c, j') = (ct, j) then (g.X, g.Y) else s.vecs c j' }))
  | .coin ct j x, s => pure (((l.place ct).bind fun y => (l.proved ct j).map (y.2.2, ·.1)).elim (.inr 0, s) fun (L, k) =>
      let n := (l.folded ct j).length; let X := Folding.halve (2 ^ (8 - n)) x (s.vecs ct j).1; let Y := Folding.halve (2 ^ (8 - n)) x (s.vecs ct j).2
      (if h : n + 1 < 9 then .inl (Folding.sent (2 ^ (7 - n)) X Y (levels (foldMask s.tapes L ct k j) ⟨_, h⟩)) else .inr (X 0),
        { s with vecs := fun c j' => if (c, j') = (ct, j) then (X, Y) else s.vecs c j' }))
  | .part vw j p, s => pure (((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim 0 fun (x, _, b, L) =>
      x.partAt s.tapes L vw (Γ.seat j b p) j, s)
  | .respond vw j, s => ((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim (pure (0, s)) fun (x, pid, b, L) => do
    let u ← if j ∈ Γ.keepers b then sample (unif _) else pure 0
    pure (Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt s.tapes L (.mask vw)) u
      (modq (JointTest.parts ((s.att pid b x.k j).elim 0 (·.nonce))).1 +
        scale ((l.scored pid b x.k j).elim 0 (·.1)) (part (L.S j) (L.team b)).share) j,
      { s with lock := fun v j' => if (v, j') = (vw, j) then some u else s.lock v j' })
  | .tryKey vw i x, s => pure (((l.scene vw).bind fun y => (l.place y.ct).map (y, ·)).elim (none, s) fun (y, _, b, L) =>
      if e : ∃ p, L.S p = i ∧ i ∉ C ∧ p ∈ Γ.keepers b ∧ keyAt s.tapes L vw p = x then
        if y.Clears s.tapes L C ∧ ∃ a, Γ.seat e.choose b a = e.choose ∧ ∀ j, L.S j ∉ C → l.Has (.part vw j a) then (s.lock vw e.choose, s)
        else (none, s.flag True)
      else (none, s))
  | .pool .., s | .list .., s | .content .., s | .bind .., s | .view .., s => pure ((), s)
end Host

/-- The run of `D` in the true inner game: its result, the key, the ledger, the flag for a foul and the last state. -/
def play {α : Type} (C : Finset (Party Γ)) (h : Handed Γ) (D : h.Open → KeyOnly.Public → Outer Γ α) :
    Common.P (α × KeyOnly.Public × Ledger Γ × Prop × Truth Γ) := do
  let a ← sample (unif (Rho × Mat)); let d ← sample Γ.deal; let key : KeyOnly.Public := (a, image a.2 d.1)
  let T ← sample (unif (Tapes Γ)); let E ← sample (unif (Fair Γ))
  let r ← (D (h.seen d.2) key).serve (guarded C call (fun s => (s.tapes, s.pick)) (truth C key d.2.2))
    ([], False, { tapes := T, fair := E })
  pure (r.1, key, r.2)
/-- The chance that `D` forges on a message on which no attempt was steered, or guesses a secret. A foul changes no state, so it
is not read here. -/
def wins (C : Finset (Party Γ)) (h : Handed Γ) (D : h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig)) : ℝ := Pr do
  let ((msg, σ), key, _, _, s) ← play C h D
  pure ((← accepts call 55 key.pk msg σ) ∧ msg ∉ s.msgs ∨ s.bad)
/-- The outer layer with its forgery. -/
def wired (C : Finset (Party Γ)) (h : Handed Γ) (A : Adversary (scheme Γ) (Forgery (types Γ))) (o : h.Open) (key : KeyOnly.Public) :
    Outer Γ (Bytes × Sig) := (fun r => (format r.1.msg, r.1.sig)) <$> wire C h A o key

/-- The calls that test a guess. -/
def guesses : Bytes ⊕ Inner Γ → Bool
  | .inr (.tryLeaf ..) | .inr (.trySd ..) | .inr (.tryTurn ..) | .inr (.tryGate ..) | .inr (.tryKey ..) => true
  | _ => false
/-- At most `g` guesses, `n` masked `κ`, `s` proofs and `r` responses, and `a` attempts in all pools. -/
def Counts {α : Type} (D : Outer Γ α) (g n s r a : ℕ) : Prop :=
  Law.Calls guesses D g ∧ Law.Calls (fun | .inr (.kappa ..) => true | _ => false) D n ∧
  Law.Calls (fun | .inr (.prove ..) => true | _ => false) D s ∧ Law.Calls (fun | .inr (.respond ..) => true | _ => false) D r ∧
  Weighs (fun | .inr (.pool _ L) => L.blocks * L.size | _ => 0) D a

/-- `Family.Sound`, on any row that keeps a line of the table. -/
structure _root_.Pingo.Family.SoundOn (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair)) :
    Prop where
  row : Lasting.OnLine Γ.row
  few : #C ≤ Γ.row.f
  draws : Γ.Drawn
  twists : Γ.tw.Fit
  deal : Γ.deal = deal.map Prod.swap
  fits : ∀ d ∈ Γ.deal.support, h.Fits C d.2 d.1

/-- **From the protocol to the outer layer.** The terms pay for equal bytes, clashes, false proofs that pass and coins 0 or 1. -/
def WireHop : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair))
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget), Γ.SoundOn C h deal → N.Holds A →
  forgery Γ C A ≤ N.n ^ 2 / 2 ^ 257 + 4 * N.calls ^ 2 / 2 ^ 512 + N.calls / 2 ^ 252 + wins C h (wired C h A)
/-- **The calls of the outer layer.** -/
def WireCounts : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget), Lasting.OnLine Γ.row → N.Holds A → ∀ o key,
  Counts (wired C h A o key) (2 * N.calls) (N.n * Γ.row.active) N.s N.r N.a
/-- **From the true inner game to the simulator**, for every program. -/
def InnerHops : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (deal : PMF (Dealt Γ × Pair))
  (D : h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig)) (N : Budget) (g L : ℕ) (α : ℝ), Γ.SoundOn C h deal → 2 ≤ α → α ≤ 2 ^ 12 →
  (∀ o key, Counts (D o key) g (N.n * Γ.row.active) N.s N.r N.a) →
  wins C h D ≤ g / 2 ^ 253 + N.s / 2 ^ 159 + 1 / 2 ^ 219 + exp (N.masks Γ.row α) *
    (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (simulated C h some D) ^ (1 - 1 / α)
end Pingo.Game
