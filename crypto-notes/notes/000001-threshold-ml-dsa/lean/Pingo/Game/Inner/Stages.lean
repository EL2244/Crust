import Pingo.Game.Plan

/-! # Pingo: the stages of the inner game

One host with a number `n` for its stage. Stage 1 is `truth`, where groups with no corrupt member read a table of their own. From
stage 2 on salts are drawn at Prove, from 3 gates at their call, from 4 replies and padded cells are uniform, and from 5 no guess
at a toss counts. Stage 6 loses on a matrix that does not smooth. From 7 the direction is drawn at Prove, and from 8 a failed
honest proof loses. Then parts (9), responses (10), foldings (11), masked entries (12), coins and scores (13) are simulated, and from
14 `u` and the nonce are drawn when the state opens. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Real MeasureTheory
open Common Common.Threshold Coin Relation
variable {Γ : Family}

/-- The distribution of the rounded direction and the hidden state, given what was drawn. -/
abbrev Pending (Γ : Family) := PMF ((Fin 257 → ℤ) × Γ.draws.Held)
/-- Draws the first part, and keeps the distribution of the second part given the first. -/
def apartFrom {β σ : Type} (p : PMF (β × σ)) : PMF (β × PMF σ) :=
  (p.map Prod.fst).map fun b => (b, (given p (·.1 = b)).map Prod.snd)
/-- The nonce and the score, where the direction stays pending. -/
def lateCommit (Γ : Family) (A : Mat) (x : Part) (w : Γ.tw.W) (u : ℤ) (h : Pending Γ) : PMF (Nonce × Pending Γ) :=
  apartFrom (h.bind fun s => (Γ.draws.commit A x w (leafOf s.1 u) s.2).map fun y => (y.1, s.1, y.2))
def lateScore (Γ : Family) (x : Part) (c : Challenge) (h : Pending Γ) : PMF (ℤ × Pending Γ) :=
  apartFrom (h.bind fun s => (Γ.draws.score x c s.2).map fun n => (n.1, s.1, n.2))
/-- The secrets of an attempt from stage 7 on. -/
structure Late (Γ : Family) where (u : ℤ) (held : Pending Γ) (nonce : Nonce := 0) (score : ℤ := 0)
structure St (Γ : Family) extends Truth Γ where
  hid : Hid Γ
  late : Dig → Serial → Serial → Place Γ → Option (Late Γ) := fun _ _ _ _ => none
  lost : Prop := False
  key : Dig → Party Γ → Option F := fun _ _ => none
  locks : Dig → Option (Place Γ → Vec 5 Fq) := fun _ => none
  /-- The true values `y + c · share` under a view. -/
  value : Dig → Place Γ → Vec 5 Fq := fun _ _ => 0
def St.keep (s : St Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (x : Late Γ) : St Γ :=
  { s with late := fun p b' k' j' => if (p, b', k', j') = (pid, b, k, j) then some x else s.late p b' k' j' }
/-- The layout under which a call reads tapes. -/
def layoutFor (l : Ledger Γ) : Inner Γ → Option (Layout Γ)
  | .coins pid | .kappa pid .. | .score pid .. => l.layout pid
  | .point lst _ | .tryTurn lst _ => (l.listed lst).bind l.layout
  | .gate ct .. | .tryGate ct .. | .prove ct .. | .weights ct .. | .coin ct .. => (l.place ct).map (·.2.2)
  | .part vw .. | .respond vw _ | .tryKey vw .. => ((l.scene vw).bind (l.place ·.ct)).map (·.2.2)
  | _ => none
/-- The direction and the radius, drawn together from the held distribution. -/
def finish (h : Pending Γ) : PMF ((Fin 257 → ℤ) × ℤ) := h.bind fun s => (Γ.draws.radius s.2).map (s.1, ·)

section Host
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (n : ℕ) (l : Ledger Γ)
def St.at (s : St Γ) (L : Layout Γ) : Tapes Γ := merge C L s.tapes s.hid
/-- Stage 1. -/
def base (x : Inner Γ) (s : St Γ) : Common.P (x.Ans × St Γ) :=
  (fun r => (r.1, { s with toTruth := { r.2 with tapes := s.tapes } })) <$>
    truth C key part l x { s.toTruth with tapes := (layoutFor l x).elim s.tapes (s.at C) }
/-- The nonce of an attempt. -/
def St.nonce (s : St Γ) (pid : Dig) (b k : Serial) (j : Place Γ) : Nonce :=
  if n < 7 then (s.att pid b k j).elim 0 (·.nonce) else (s.late pid b k j).elim 0 (·.nonce)
/-- Draws the nonce of an attempt under the string `w`. -/
def St.commit (s : St Γ) (L : Layout Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (w : Γ.tw.W) : PMF (St Γ) :=
  if n < 7 then (s.att pid b k j).elim (pure s) fun a =>
    (fun y => { s with toTruth := s.put pid b k j { a with nonce := y.1, held := y.2 } }) <$>
      Γ.draws.commit key.1.2 (part (L.S j) (L.team b)) w a.leaf a.held
  else (s.late pid b k j).elim (pure s) fun a => (fun y => s.keep pid b k j { a with nonce := y.1, held := y.2 }) <$>
    lateCommit Γ key.1.2 (part (L.S j) (L.team b)) w a.u a.held
/-- Draws `u` and the nonce of an attempt, from stage 14 on. -/
def St.draw (s : St Γ) (L : Layout Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (w : Γ.tw.W) : PMF (St Γ) := do
  let u ← Scores.shift
  let y ← lateCommit Γ key.1.2 (part (L.S j) (L.team b)) w u Γ.draws.start
  pure (s.keep pid b k j { u, held := y.2, nonce := y.1 })
/-- The call opens, from stage 4 on. -/
def opens (ct : Dig) (j : Place Γ) (last : Option (Bytes × Cells)) (s : St Γ) : Common.P ((Sd × Cells) × St Γ) :=
  (l.place ct).elim (pure (0, s)) fun (pid, b, L) => do
    let sd := (l.findSome? fun | ⟨.reply c j' x, a⟩ => if (c, j') = (ct, j) then some (a - x) else none | _ => none).getD 0 -
      ∑ p, (l.got (.gate ct p j)).elim 0 (·.2)
    let s ← if n < 14 then pure s else (List.finRange _).foldlM (fun s k => if k < L.size then
      (l.twist pid b k j).elim (pure s) fun w => sample (s.draw key part L pid b k j w) else pure s) s
    let r ← below L.size (0, none) fun k => (l.twist pid b k j).elim (pure (0, none)) fun w => do
      let x := JointTest.cells (image key.1.2 (JointTest.parts (s.nonce n pid b k j)))
      let c ← last.elim (pure none) fun y => do steer Γ.rules key (← digest call key.pk y.1) (x + y.2 k)
      pure ((l.got (.cells pid b k j w)).getD 0 - x, c.map (·.c))
    pure ((sd, fun k => (r k).1), last.elim s fun y =>
      { s with pick := update s.pick pid (update (s.pick pid) b fun k => (r k).2), msgs := y.1 :: s.msgs })
/-- The call score, from stage 7 on. -/
def scores (pid : Dig) (b k : Serial) (j : Place Γ) (c : Challenge) (s : St Γ) : Common.P (Score × St Γ) :=
  ((l.layout pid).bind fun L => (s.late pid b k j).map (L, ·)).elim (pure (0, s)) fun (L, a) => do
    let (v, h) ← sample (lateScore Γ (part (L.S j) (L.team b)) c a.held)
    let s' := s.keep pid b k j { a with held := h, score := v }
    if n < 13 then pure (Coin.shown v (Coin.mask j (bitsAt (s.at C L) L pid b k j)), s')
    else if ∀ p ∈ Γ.actives b, L.S p ∉ C → p ≠ j → l.scored pid b k p ≠ none then do
      let E ← sample Γ.row.flagged
      let total : ℤ := E.1 + ∑ p ∈ Γ.actives b with L.S p ∉ C, (s'.late pid b k p).elim 0 (·.score)
      pure (total - (l.got (.coins pid)).elim 0 (· b k) + ∑ p ∈ Γ.actives b,
        if L.S p ∈ C then (Coin.mask p (bitsAt s.tapes L pid b k p) : Score) else -(l.scored pid b k p).elim 0 (·.2), s')
    else (·, s') <$> sample (unif _)
/-- The sums of all bits but the kept one. -/
def known (T : Tapes Γ) (L : Layout Γ) (pid : Dig) (b k : Serial) (j : Place Γ) (m : Fin 13) : ℤ :=
  others C L j fun U => (bitsAt T L pid b k j m U).toNat
/-- The call prove, from stage 2 on. -/
def proves (ct : Dig) (k : Serial) (j : Place Γ) (s : St Γ) : Common.P (Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × St Γ) :=
  if n < 7 then do
    let salt ← sample (unif Salt)
    (fun r => (r.1.map fun y => (salt, y.2), r.2)) <$> base C key part l (.prove ct k j) s
  else if n < 12 then ((l.place ct).bind fun (pid, b, L) => do
      pure (pid, b, L, ← s.late pid b k j, ← l.twist pid b k j, ← l.scored pid b k j)).elim (pure (none, s)) fun (pid, b, L, a, w, c, o) => do
    let salt ← sample (unif Salt); let (x, ϱ) ← sample (finish a.held); let y := publicOf c w o
    let r := Relation.masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)
    let e := (⟨(part (L.S j) (L.team b)).kappa, x, a.u, ϱ, a.score, r.sums⟩ : Squares.Secrets).entries Γ.row y
    pure (if 8 ≤ n ∧ ¬ ∃ val ∈ e, Holds Γ.row y val ∧ Squares.Table (known C (s.at C L) L pid b k j) val then (none, { s with lost := True })
      else e.elim (none, s) fun val => let v := val.masked r
        if v.Lengths Γ.row then (some (salt, v.leaf, v.later),
          { s with vals := fun c j' => if (c, j') = (ct, j) then some (y, val) else s.vals c j' }) else (none, s))
  else (·, s) <$> (l.place ct).elim (pure none) fun (pid, b, L) => do
    let salt ← sample (unif Salt); let x ← every fun e => sample (blank C (s.at C L) L j (.leaf pid b (L.S j) e))
    let y ← every fun e => (· + match e with
      | .half m => known C (s.at C L) L pid b k j m / 2
      | _ => 0) <$> sample (blank C (s.at C L) L j (.later ct k (L.S j) e))
    pure (if (⟨(l.got (.kappa pid (turnOf j b) j)).getD 0, x, y⟩ : Sent).Lengths Γ.row then some (salt, x, y) else none)
/-- The locks of a released view, from stage 10 on, where `v` is the sum of the honest values. -/
def setLocks (T : Tapes Γ) (L : Layout Γ) (b : Serial) (vw : Dig) (v : Vec 5 Fq) : PMF (Place Γ → Vec 5 Fq) :=
  let H := (Γ.actives b).filter (L.S · ∉ C); let K := (Γ.keepers b).filter (L.S · ∉ C)
  (fun u i => if K.min = i then ∑ j ∈ H, ((l.got (.respond vw j)).getD 0 -
      Seeds.pads (Γ.actives b \ H) (pairAt T L (.mask vw)) j) - v - ∑ j ∈ K.erase i, u j else u i) <$> unif (Place Γ → Vec 5 Fq)
/-- The call part, from stage 9 on. -/
def parts (vw : Dig) (j : Place Γ) (p : Slot Γ) (s : St Γ) : Common.P (F × St Γ) :=
  ((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim (pure (0, s)) fun (x, _, b, L) =>
    if l.Closes C L vw j p ∧ x.Clears s.tapes L C then do
      let i := Γ.seat j b p
      let ξ ← if L.S i ∈ C then pure (keyAt s.tapes L vw i) else sample (unif F)
      let u ← if n < 10 then pure (fun q => (s.lock vw q).getD 0) else
        (s.locks vw).elim (sample (setLocks C l s.tapes L b vw (∑ q ∈ Γ.actives b with L.S q ∉ C, s.value vw q))) pure
      pure (ξ - ∑ q, if L.S q ∈ C then x.partAt s.tapes L vw i q else (l.got (.part vw q p)).getD 0,
        { s with
          key := if L.S i ∈ C then s.key else update s.key vw (update (s.key vw) (L.S i) (some ξ))
          locks := update s.locks vw (some u) })
    else (·, s) <$> sample (unif F)
/-- The call respond, from stage 10 on. -/
def responds (vw : Dig) (j : Place Γ) (s : St Γ) : Common.P (Vec 5 Fq × St Γ) :=
  ((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim (pure (0, s)) fun (x, pid, b, L) =>
    let v := modq (JointTest.parts (s.nonce n pid b x.k j)).1 + scale ((l.scored pid b x.k j).elim 0 (·.1)) (part (L.S j) (L.team b)).share
    (·, { s with value := fun w q => if (w, q) = (vw, j) then v else s.value w q }) <$> sample (unif _)
/-- How stage `n ≥ 1` answers an allowed call. -/
def stage : (x : Inner Γ) → St Γ → Common.P (x.Ans × St Γ)
  | .leaf pid b k j, s => if n < 7 then base C key part l (.leaf pid b k j) s else if n < 14 then
      (fun u => ((), s.keep pid b k j { u, held := Γ.draws.start })) <$> sample Scores.shift
    else pure ((), s)
  | .tryLeaf pid b k i salt, s => if n < 2 then base C key part l (.tryLeaf pid b k i salt) s else pure ((), s)
  | .prove ct k j, s => if n < 2 then base C key part l (.prove ct k j) s else proves C key part n l ct k j s
  | .gate ct j i, s => if n < 3 then base C key part l (.gate ct j i) s else if n < 4 then do
      let g ← sample (unif Salt); (fun r => ((g, r.1.2), r.2)) <$> base C key part l (.gate ct j i) s
    else (·, s) <$> sample (unif _)
  | .tryGate ct j i g, s => if n < 3 then base C key part l (.tryGate ct j i g) s else pure ((), s)
  | .commit pid b j, s => if n < 4 then base C key part l (.commit pid b j) s else pure ((), s)
  | .trySd pid b i sd, s => if n < 4 then base C key part l (.trySd pid b i sd) s else pure ((), s)
  | .reply ct j x, s => if n < 4 then base C key part l (.reply ct j x) s else (·, s) <$> sample (unif _)
  | .cells pid b k j w, s => if n < 4 then base C key part l (.cells pid b k j w) s else do
      let s ← if n < 14 then (l.layout pid).elim (pure s) fun L => sample (s.commit key part n L pid b k j w) else pure s
      (·, s) <$> sample (unif _)
  | .opens ct j last, s => if n < 4 then base C key part l (.opens ct j last) s else opens key part n l ct j last s
  | .tryTurn lst a, s => if n < 5 then base C key part l (.tryTurn lst a) s else pure ((), s)
  | .score pid b k j c, s => if n < 7 then base C key part l (.score pid b k j c) s else scores C part n l pid b k j c s
  | .part vw j p, s => if n < 9 then base C key part l (.part vw j p) s else parts C n l vw j p s
  | .tryKey vw i x, s => if n < 9 then base C key part l (.tryKey vw i x) s else
      pure (if s.key vw i = some x then ((l.scene vw).bind (l.place ·.ct)).bind fun y =>
        (s.locks vw).bind fun u => if e : ∃ p, y.2.2.S p = i then some (u e.choose) else none else none, s)
  | .respond vw j, s => if n < 7 then base C key part l (.respond vw j) s else if n < 10 then
      ((l.scene vw).bind fun x => (l.place x.ct).map (x, ·)).elim (pure (0, s)) fun (x, pid, b, L) => do
        let u ← if j ∈ Γ.keepers b then sample (unif _) else pure 0
        pure (Seeds.response (Γ.actives b) (Γ.keepers b) (pairAt (s.at C L) L (.mask vw)) u
          (modq (JointTest.parts (s.nonce n pid b x.k j)).1 + scale ((l.scored pid b x.k j).elim 0 (·.1)) (part (L.S j) (L.team b)).share) j,
          { s with lock := fun v j' => if (v, j') = (vw, j) then some u else s.lock v j' })
    else responds part n l vw j s
  | .weights ct j w, s => if n < 11 then base C key part l (.weights ct j w) s else (·, s) <$> sample (unif _)
  | .coin ct j x, s => if n < 11 then base C key part l (.coin ct j x) s else
      (·, s) <$> if (l.folded ct j).length < 8 then .inl <$> sample (unif _) else .inr <$> sample (unif _)
  | .kappa pid m j, s => if n < 12 then base C key part l (.kappa pid m j) s else
      (·, s) <$> (l.layout pid).elim (pure 0) fun L => every fun t => sample (blank C (s.at C L) L j (.kappa pid m (L.S j) t))
  | .coins pid, s => if n < 13 then base C key part l (.coins pid) s else (·, s) <$> (l.got (.coins pid)).elim ((fun d b k =>
      if ∃ L ∈ l.layout pid, b < L.blocks ∧ k < L.size then d b k else 0) <$> sample (unif Coins)) pure
  | x, s => base C key part l x s
end Host

/-- The matrix has even cosets. -/
def Smooths (A : Mat) : Prop := Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A
/-- The run of `D` in stage `n`. -/
def playAt {α : Type} (n : ℕ) (C : Finset (Party Γ)) (h : Handed Γ) (D : h.Open → KeyOnly.Public → Outer Γ α) :
    Common.P (α × KeyOnly.Public × Ledger Γ × Prop × St Γ) := do
  let a ← sample (unif (Rho × Mat)); let d ← sample Γ.deal; let key : KeyOnly.Public := (a, image a.2 d.1)
  let T ← sample (unif (Tapes Γ)); let E ← sample (unif (Fair Γ)); let H ← sample (unif (Hid Γ))
  let r ← (D (h.seen d.2) key).serve (guarded C call (fun s => (s.tapes, s.pick)) (stage C key d.2.2 n))
    ([], False, { tapes := T, fair := E, hid := H })
  pure (r.1, key, r.2)
/-- The chance of a win in stage `n`. -/
def winsAt (n : ℕ) (C : Finset (Party Γ)) (h : Handed Γ) (D : h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig)) : ℝ := Pr do
  let ((msg, σ), key, _, _, s) ← playAt n C h D
  pure (((← accepts call 55 key.pk msg σ) ∧ msg ∉ s.msgs ∨ s.bad) ∧ (6 ≤ n → Smooths key.1.2) ∧ ¬ s.lost)

/-- A claim on all sound families and all programs with counts. -/
def Hop (P : (Γ : Family) → (C : Finset (Party Γ)) → (h : Handed Γ) → (h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig)) →
    Budget → ℕ → Prop) : Prop :=
  ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (deal : PMF (Dealt Γ × Pair)) (D : h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig))
    (N : Budget) (g : ℕ), Γ.SoundOn C h deal → (∀ o key, Counts (D o key) g (N.n * Γ.row.active) N.s N.r N.a) → P Γ C h D N g
/-- The hop from stage `n` to the next costs `ε`. -/
def Step (n : ℕ) (ε : Budget → ℕ → ℝ) : Prop := Hop fun _ C h D N g => winsAt n C h D ≤ winsAt (n + 1) C h D + ε N g
def Split : Prop := Hop fun _ C h D _ _ => wins C h D ≤ winsAt 1 C h D
def Salts : Prop := Step 1 fun _ g => g / 2 ^ 256
def Gates : Prop := Step 2 fun _ g => g / 2 ^ 256
def Replies : Prop := Step 3 fun _ g => g / 2 ^ 384
def Turns : Prop := Step 4 fun _ g => g / prime
def Matrices : Prop := Step 5 fun _ _ => 1 / 2 ^ 219
def Directions : Prop := Step 6 fun _ _ => 0
def Failures : Prop := Step 7 fun N _ => N.s / 2 ^ 159
def Locks : Prop := Step 8 fun _ g => g / prime
def Responses : Prop := Step 9 fun _ _ => 0
def Foldings : Prop := Step 10 fun _ _ => 0
def Masking : Prop := Hop fun Γ C h D N _ => ∀ α : ℝ, 2 ≤ α → α ≤ 2 ^ 12 →
  winsAt 11 C h D ≤ exp (N.masks Γ.row α) * winsAt 12 C h D ^ (1 - 1 / α)
def Scoring : Prop := Step 12 fun _ _ => 0
def Nonces : Prop := Step 13 fun _ _ => 0
def Attempts : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (deal : PMF (Dealt Γ × Pair))
  (D : h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig)) (N : Budget) (g L : ℕ), Γ.SoundOn C h deal →
  (∀ o key, Counts (D o key) g (N.n * Γ.row.active) N.s N.r N.a) →
  winsAt 14 C h D ≤ (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (simulated C h some D)
end Pingo.Game
