import Common.Channels.Statement
import Common.Layer
/-! # A simulator that reads commitments with no look at calls

It is the simulator of `Common.Channels` but for `G`. It answers `G(c, j, r)` by `(f(c, j, r), g(c, j, f(c, j, r)))` for two
private random functions `f` and `g`, except at the opening of a released honest commitment, where it writes the pair that
fits. A corrupt commitment `(f, g + x)` then opens to `x` alone, and the simulator computes `x` by one call of `g`. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-- What the adversary gets at the start: the public set-up, and the states of the corrupt parties. -/
abbrev Start (P : Protocol τ O RO ρ) (Γ : Suite ρ) := τ.Pub × (τ.Id → Option (Real P Γ).State)
/-- The simulator's private random functions: a fingerprint for each input of `G`, and a pad for each context, party and
fingerprint. -/
inductive Priv (Γ : Suite ρ) | fp (c : ρ.Cx) (j : τ.Id) (r : Γ.Rnd) | pad (c : ρ.Cx) (j : τ.Id) (f : Γ.Fp)
abbrev Priv.Ans : Priv Γ → Type | .fp .. => Γ.Fp | .pad .. => Γ.W
/-- Both are uniform. -/
def Priv.law : (z : Priv Γ) → PMF z.Ans | .fp .. => unif Γ.Fp | .pad .. => unif Γ.W
/-- `G` as the simulator answers it: the value that an honest opening wrote, or else the fingerprint `f` with the pad
`g(c, j, f)`. -/
def gOf (written : ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com) (x : ρ.Cx × τ.Id × Γ.Rnd) : Prog (Priv Γ) Priv.Ans Γ.Com :=
  match written x with
  | some y => .ret y
  | none => .ask (.fp x.1 x.2.1 x.2.2) fun f => .ask (.pad x.1 x.2.1 f) fun g => .ret (f, g)
/-- Programs that look at the board and call the private functions. -/
abbrev SimProg (ρ : Rounds τ.Id) (Γ : Suite ρ) := Prog (Look ρ ⊕ Priv Γ) (Two (Look.Ans ρ) (Priv.Ans (Γ := Γ)))
def priv {β : Type} (p : Prog (Priv Γ) Priv.Ans β) : SimProg ρ Γ β := p.via fun z => .ask (.inr z) .ret
def look (x : Look ρ) : SimProg ρ Γ x.Ans := .ask (.inl x) .ret
/-- What the commitment `c` of party `j` holds: `c.2` less the pad `g(c, j, c.1)`. It reads no call of the adversary. -/
def extract (a : ρ.At) (j : τ.Id) (c : Γ.Com) : SimProg ρ Γ ρ.D :=
  (fun g => (Γ.dec (c.2 - g)).getD 0) <$> priv (call (Priv.pad (ρ.ctx a.1) j c.1))
/-- The simulator's state: who is corrupt, each honest party's channel state, the values that honest openings wrote into
`G`, the keys that the adversary named, a random function for tags, the honest parts of the messages shown at each view,
and each party's pad with its corrupt peers in a check. -/
structure QSim (Γ : Suite ρ) where
  (bad : τ.Id → Prop) (loc : τ.Id → Γ.Local) (written : ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com)
  (named : Γ.KN → τ.Id → τ.Id → Γ.K) (tags : Γ.Handle × Γ.Input → Option Γ.Stream)
  (shown : Γ.View → τ.Id → Option ρ.V) (opened : Γ.View → τ.Id → Option ρ.D) (side : ρ.At → τ.Id → ρ.D)
def QSim.init (bad : τ.Id → Prop) : QSim Γ :=
  ⟨bad, fun _ => .init Γ, fun _ => none, fun _ _ _ => default, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => 0⟩
variable (s : QSim Γ)
/-- Channel code of party `c` on the simulator's tables: tags of honest pairs from the random function, streams with corrupt
peers under the named keys, and `G` by `gOf`. -/
def QSim.prim (c : Option τ.Id) : (y : Γ.Prim) → QSim Γ → SimProg ρ Γ (y.Ans × QSim Γ)
  | .stream j x, s => match c with
    | some i => if s.bad i then pure ((0, 0, default), s) else
      if s.bad j then pure (Γ.F (s.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), s)
      else (fun r => (r.1, { s with tags := r.2 })) <$> lookup s.tags (Γ.handle i j x, x)
    | none => pure ((0, 0, default), s)
  | .G a j r, s => (·, s) <$> priv (gOf s.written (a, j, r))
  | .key n i j k, s => pure ((), { s with named := update s.named n (update (s.named n) i (update (s.named n i) j k)) })
def QSim.run {β : Type} (c : Option τ.Id) (p : Γ.Code β) : SimProg ρ Γ (β × QSim Γ) := p.serve (fun y s => s.prim c y) s
/-- The honest part of a padded message, as in the classical simulator. -/
def QSim.part {M : Type} [AddCommGroup M] [Fintype M] (i : τ.Id) (S : Finset τ.Id) (shown : τ.Id → Option M)
    (sum : SimProg ρ Γ (Option M)) : SimProg ρ Γ M :=
  let others := (honest s.bad S).erase i
  if ∀ j ∈ others, (shown j).isSome then (fun t => t.getD 0 - ∑ j ∈ others, (shown j).getD 0) <$> sum
  else sample (unif M)
/-- The corrupt parties' part of a check: the values that their commitments hold, and the honest parties' pads with them. -/
def QSim.offer : Γ.Proof → SimProg ρ Γ (Option (ρ.At × ρ.D))
  | .commitments a L _ => (fun xs => some (a, xs.sum + ∑ j ∈ honest s.bad a.2, s.side a j)) <$>
      ((a.2.filter s.bad).sort (· ≤ ·)).mapM fun j => extract a j (L j)
  | _ => pure none
/-- The message for an honest act, from its head. A commitment is uniform, and its value is written into `G` at a fresh
opening when it is released. -/
def QSim.emit (i : τ.Id) (n : ℕ) (e : Γ.Proof) (x : Act ρ Unit Unit) : SimProg ρ Γ (Γ.Msg × QSim Γ) :=
  let l := s.loc i; let set (l : Γ.Local) (s : QSim Γ) : QSim Γ := { s with loc := update s.loc i l }
  match x with
  | .send a _ => if ρ.Member i a ∧ ¬ l.sent a then do
      let v := (a, l.hist n)
      let (z, s) ← s.run i (zeroShare i (·.1) .pad v (a.2.filter s.bad))
      let m ← s.part i a.2 (s.shown v) (look (.sum a))
      pure (.padded (m + z), set (l.after i n e x) { s with shown := put s.shown v i m })
    else pure (.none, s)
  | .commit a _ => if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let (z, s) ← s.run i (zeroShare i (·.2.1) .check (a, l.hist n) (a.2.filter s.bad))
      let c ← sample (unif Γ.Com)
      let (ts, s) ← s.run i (tagsTo i (.commitment c) (a, l.hist n) a.2)
      pure (.commitment c ts, set (l.vow n a c default) { s with side := update s.side a (update (s.side a) i z) })
    else pure (.none, s)
  | .release a => match l.own a with
    | some (h, c, _) => do
      let m ← s.part i a.2 (s.opened (a, h)) (look (.check a))
      let r ← sample (unif Γ.Rnd)
      let s := { s with opened := put s.opened (a, h) i m
                        written := update s.written (ρ.ctx a.1, i, r) (some (c.1, c.2 - Γ.enc (m + s.side a i))) }
      let l := { l.after i n e x with own := update l.own a (some (h, c, r)) }
      let (ts, s) ← s.run i (tagsTo i (.opening r) (a, l.hist n) a.2)
      pure (.opening r ts, set l s)
    | none => pure (.none, s)
  | .passes a => let l := l.after i n e x
    if i ∈ a.2 then (fun r => (.passed r.1, set l r.2)) <$> s.run i (tagsTo i .passed (a, l.hist n) (ρ.watchers a.1))
    else pure (.none, set l s)
  | x => pure (.none, set (l.after i n e x) s)
/-- Tests a reply as party `i` would, and makes the offer to the board. -/
def QSim.hear (i : τ.Id) (e : Γ.Proof) : SimProg ρ Γ (Prop × QSim Γ) := do
  let ((ok, l), s) ← s.run i (Suite.hear i (s.loc i) e)
  let off ← if ok then s.offer e else pure none
  look (.offer i off (if ok then e.passes else none))
  pure (ok, { s with loc := update s.loc i l })

/-- Board moves, with the private functions beside them. -/
abbrev Moves (P : Protocol τ O RO ρ) (Γ : Suite ρ) := Prog (Move P.onBoard ⊕ Priv Γ) (Two Move.Reply (Priv.Ans (Γ := Γ)))
/-- The simulator looks in its own name, which the game never refuses. -/
def looking {β : Type} (p : SimProg ρ Γ β) : Moves P Γ β := p.via fun
  | .inl x => .ask (.inl (.ideal none (.inr (.inr x)))) fun r => .ret (r.getD (Board.look (fun _ => False) x (.init ρ)).1)
  | .inr z => .ask (.inr z) .ret
/-- How the simulator answers a move of the real game. A call of `G` in the name of corrupt parties reads `gOf`. A step
tests the reply before it, and makes the messages after it, as in the classical simulator. -/
def QSim.answer (b : ℕ) : (x : Move (Real P Γ)) → QSim Γ → Moves P Γ (x.Reply × QSim Γ)
  | .oracle x, s => .ask (.inl (.oracle x)) fun r => .ret (r, s)
  | .corrupt _, s => pure (none, s)
  | .ideal c (.inl y), s => .ask (.inl (.ideal c (.inl y))) fun r => .ret (r, s)
  | .ideal c (.inr (.G a j r)), s =>
    if ∀ i ∈ c, s.bad i then (fun y => (some y, s)) <$> looking (priv (gOf s.written (a, j, r))) else pure (none, s)
  | .ideal c (.inr y), s =>
    if ∀ i ∈ c, s.bad i then (fun r => (some r.1, r.2)) <$> looking (s.run c (.ask y .ret)) else pure (none, s)
  | .step i n x, s => do
    let e := x.elim (fun _ => .none) (·.2)
    let (_, s') ← looking (s.hear i e)
    let some (out, notes) ← (.ask (.inl (.step i n (x.map id (·.1)))) .ret : Moves P Γ _) | pure (none, s)
    let (msgs, s') ← looking do emitAll (fun s x => s.emit i n e x) ((← look .heads).take b) s'
    pure (some ((out, msgs), notes), s')
/-- The simulator as a layer between the adversary and the game over the board, for steps of `b` acts at most. -/
def simLayer (b : ℕ) : Layer (Start P Γ) (Move.Reply (S := Real P Γ)) α (τ.Pub × (τ.Id → Option P.State))
    (Move.Reply (S := P.onBoard)) α where
  σ := QSim Γ
  Z := Priv Γ
  V := Priv.Ans
  ν := Priv.law
  first w := pure ((w.1, fun i => (w.2 i).map (·, .init Γ)), .init fun i => (w.2 i).isSome)
  host := QSim.answer b
  last a _ := pure a
/-- **The simulator**: an adversary over the board, whose private functions are drawn as they are read. -/
def simulator (b : ℕ) (A : Adversary (Real P Γ) α) : Adversary P.onBoard α := (simLayer b).run A
/-- The data that the simulator's answers to quantum calls read: who is corrupt, and the values written into `G`. -/
def data (s : QSim Γ) : (τ.Id → Prop) × (ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com) := (s.bad, s.written)
/-- The simulator's answer to a quantum call, from its data. -/
def ans (t : (τ.Id → Prop) × (ρ.Cx × τ.Id × Γ.Rnd → Option Γ.Com)) : (x : Move (Real P Γ)) → Moves P Γ x.Reply
  | .oracle y => .ask (.inl (.oracle y)) .ret
  | .ideal c (.inr (.G a j r)) => if ∀ i ∈ c, t.1 i then some <$> (gOf t.2 (a, j, r)).via (fun z => .ask (.inr z) .ret)
      else pure none
  | .ideal _ (.inl _) => pure none
  | .ideal _ (.inr _) => pure none
  | .step .. => pure none
  | .corrupt _ => pure none
end Common.Channels.Quantum
