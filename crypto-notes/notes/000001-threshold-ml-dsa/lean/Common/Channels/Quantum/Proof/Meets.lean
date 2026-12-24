import Common.Channels.Quantum.Proof.Worlds
/-! # The real game over a world's way to meet the needs of `G`

Each world between the real game and the last real world keeps the parties' code, and differs only in how it answers `G`,
how it pads a new honest commitment, and when it shows the opening. `Meets` names these three. `coreW` is the parties'
code on random streams over a `Meets`, and `chanLayer` runs an adversary in the game over it, with the protocol's oracles
as private random oracles, so that a box of `Common.Hops` can stand below. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {Q : Type} {R : Q → Type} {κ : Type}

/-- A world's answers: `G` at a point, read with no draw and no change of state; the pair `y` that pads a new honest
commitment, with the opening as far as the world shows it then; and the opening at the release, from the one kept. -/
structure Meets (Γ : Suite ρ) (Q : Type) (R : Q → Type) (κ : Type) where
  get : κ → ρ.Cx × τ.Id × Γ.Rnd → Prog Q R Γ.Com
  commit : ρ.At → τ.Id → κ → Prog Q R ((Γ.Rnd × Γ.Com) × κ)
  release : ρ.At → τ.Id → Γ.Rnd → κ → Prog Q R (Γ.Rnd × κ)
/-- The parties' channel states, their last accepted replies, the named keys, the tags drawn so far, and the world's state. -/
structure WSt (Γ : Suite ρ) (κ : Type) where
  (loc : τ.Id → Γ.Local) (cur : τ.Id → Option Γ.Proof) (named : Γ.KN → τ.Id → τ.Id → Γ.K) (tab : Table Γ) (k : κ)
def WSt.init (k : κ) : WSt Γ κ := ⟨fun _ => .init Γ, fun _ => none, fun _ _ _ => default, fun _ => none, k⟩
variable (m : Meets Γ Q R κ) (bad : τ.Id → Prop)
def wserve (c : Option τ.Id) : (x : Γ.Prim) → WSt Γ κ → Prog Q R (x.Ans × WSt Γ κ)
  | .stream j x, s => match c with
    | some i => if bad i then pure ((0, 0, default), s) else
      if bad j then pure (Γ.F (s.named (Γ.keyOf x.2.2.2.1.1) i j) (Γ.hashed x), s)
      else (fun r => (r.1, { s with tab := r.2 })) <$> lookup s.tab (Γ.handle i j x, x)
    | none => pure ((0, 0, default), s)
  | .G a j r, s => (·, s) <$> m.get s.k (a, j, r)
  | .key n i j k, s => pure ((), { s with named := update s.named n (update (s.named n) i (update (s.named n i) j k)) })
def WSt.run (s : WSt Γ κ) (c : Option τ.Id) (p : Γ.Code β) : Prog Q R (β × WSt Γ κ) := p.serve (wserve m bad c) s
/-- An act of an honest party. A commitment pads its value with the world's pair, and a release takes the world's opening. -/
def WSt.emit (i : τ.Id) (n : ℕ) (e : Γ.Proof) (s : WSt Γ κ) : Act ρ ρ.V ρ.D → Prog Q R (Γ.Msg × WSt Γ κ)
  | .commit a δ => let l := s.loc i
    if ρ.Member i a ∧ ¬ l.used (ρ.ctx a.1) then do
      let (z, s) ← s.run m bad i (zeroShare i (·.2.1) .check (a, l.hist n) a.2)
      let ((r, y), k) ← m.commit a i s.k
      let c := (y.1, y.2 + Γ.enc (δ + z))
      let (ts, s) ← ({ s with k := k } : WSt Γ κ).run m bad i (tagsTo i (.commitment c) (a, l.hist n) a.2)
      pure (.commitment c ts, { s with loc := update s.loc i (l.vow n a c r) })
    else pure (.none, s)
  | .release a => match (s.loc i).own a with
    | some (h, c, r₀) => do
      let (r, k) ← m.release a i r₀ s.k
      let l := { s.loc i with own := update (s.loc i).own a (some (h, c, r)) }
      let ((msg, l), s') ← ({ s with k := k } : WSt Γ κ).run m bad i (Suite.emit i n e l (.release a))
      pure (msg, { s' with loc := update s.loc i l })
    | none => pure (.none, s)
  | x => (fun r => (r.1.1, { r.2 with loc := update s.loc i r.1.2 })) <$> s.run m bad i (Suite.emit i n e (s.loc i) x)
/-- The parties' code over the world. -/
def coreW : (x : Core Γ) → WSt Γ κ → Prog Q R (x.Ans × WSt Γ κ)
  | .hear i e, s => if bad i then pure (False, s) else (fun r => (r.1.1, { r.2 with
      loc := update s.loc i r.1.2, cur := update s.cur i (if r.1.1 then some e else none) })) <$>
      s.run m bad i (Suite.hear i (s.loc i) e)
  | .emit i n x, s => if bad i ∨ ¬ Allowed (s.cur i) (s.loc i) x then pure (.none, s) else
      s.emit m bad i n ((s.cur i).getD .none) x
  | .prim c y, s => if ∀ i ∈ c, bad i then s.run m bad c (.ask y .ret) else pure (y.idle, s)
/-- The calls of the game around the channels: the protocol's oracles become private calls, and the channels run over the
world. -/
def inner : (y : O ⊕ Core Γ) → WSt Γ κ → Prog (Q ⊕ O) (Two R RO) (Two RO Core.Ans y × WSt Γ κ)
  | .inl o, s => .ask (.inr o) fun r => .ret (r, s)
  | .inr x, s => (coreW m bad x s).via fun q => .ask (.inl q) .ret
variable {P : Protocol τ O RO ρ} (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α)
def privO {γ : Type} (p : Prog O RO γ) : Prog (Q ⊕ O) (Two R RO) γ := p.via fun o => .ask (.inr o) .ret
variable (P) in
/-- The game's answer to a move, which refuses steps past the cap `cap`; it counts the steps in its state. -/
def outerCap (bad : τ.Id → Prop) (cap : ℕ) : (x : Move (Real P Γ)) → Outer P × ℕ → Around O RO Γ (x.Reply × Outer P × ℕ)
  | .step i n y, u => if u.2 < cap then (fun r => (r.1, r.2, u.2 + 1)) <$> outer bad M (.step i n y) u.1 else pure (none, u)
  | x, u => (fun r => (r.1, r.2, u.2)) <$> outer bad M x u.1
/-- The program around the channels, for adversaries of at most `cap` steps. -/
def aroundCap (cap : ℕ) (A : Adversary (Real P Γ) α) : Around O RO Γ Prop := do
  let (pub, state, shared) ← lift P.setup
  let (a, g) ← (A (pub, fun i => if i ∈ C then some (state i, .init Γ) else none)).serve (outerCap P M (· ∈ C) cap)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, 0)
  lift (win a g.1.log)
/-- The layer's answer to a move. -/
def chanHost (cap : ℕ) (x : Move (Real P Γ)) (u : Outer P × WSt Γ κ × ℕ) :
    Prog (Q ⊕ O) (Two R RO) (x.Reply × Outer P × WSt Γ κ × ℕ) :=
  (fun r => (r.1.1, r.1.2.1, r.2, r.1.2.2)) <$> (outerCap P M (· ∈ C) cap x (u.1, u.2.2)).serve (inner m (· ∈ C)) u.2.1
/-- **The game over a world**, as a layer around the adversary, with the protocol's oracles drawn by `ν`, for adversaries of
at most `cap` steps. -/
def chanLayer (ν : (x : O) → PMF (RO x)) (k₀ : κ) (cap : ℕ) :
    Layer (Start P Γ) (Move.Reply (S := Real P Γ)) α Unit R Bool where
  σ := Outer P × WSt Γ κ × ℕ
  Z := O
  V := RO
  ν := ν
  first _ := (fun r => ((r.1, fun i => if i ∈ C then some (r.2.1 i, .init Γ) else none),
    (⟨⟨r.1, C.toList.map .corrupt⟩, r.2.1, r.2.2⟩, WSt.init k₀, 0))) <$> privO P.setup
  host := chanHost m M C cap
  last a u := (fun p => decide p) <$> privO (win a u.1.log)
end Common.Channels.Quantum
