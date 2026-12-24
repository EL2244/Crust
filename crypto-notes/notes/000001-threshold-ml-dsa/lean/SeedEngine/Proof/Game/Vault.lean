import SeedEngine.Proof.Game.Tape
/-! The functionality with a helper that makes the values of the record. In the mode `true` the helper reads the hidden streams,
which gives the middle game. In the mode `false` it draws as the simulator does. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen]

variable (G) in
/-- Calls of the helper. -/
inductive Help
  | sides (k : G.Program → G.Dg → G.Sets → G.Side)
  | reveal (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) (ask : Finset G.Place)
  | world (rid : G.Dg) (test : G.Stream → Prop)

@[reducible] def Help.Ans : Help G → Type
  | .sides _ => Unit
  | .reveal .. => G.Msg
  | .world .. => G.Stream

variable (G) in
abbrev Ext := G.Both ⊕ Help G
abbrev Ext.Ans : Ext G → Type := Two (Both.Ans G) Help.Ans

variable (G) in
/-- The functionality's state, the hidden streams of link and check, and records that no answer of the mode `false` reads. -/
structure Vault where
  F : G.Func
  side : G.Dg → G.Side
  kside : Option (G.Program → G.Dg → G.Sets → G.Side)
  /-- The first view, coins and value of each revealed place. -/
  log : G.Dg → (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y)
  asked : G.Dg → G.Place → Prop
  /-- The rest of the hidden stream, from the first start on the name. -/
  pin : G.Dg → Option G.Rest
  opened : G.Dg → Option G.Stream
  /-- A coin was hashed on its value before it was revealed. -/
  early : Prop
  foul : Prop

/-- All streams. -/
def Vault.streams (s : Vault G) : Streams G := fun P =>
  (s.F.streams P, fun rid => pick (s.side rid) (s.kside.getD (fun _ n _ => s.side n) P rid))

/-- The values of a batch. -/
def Vault.world (s : Vault G) (rid : G.Dg) (B : G.Record) : G.World :=
  ⟨B.hand (s.F.streams B.req.prog rid), (s.streams B.req.prog).2 rid⟩

/-- The private values of a batch, once a party has joined. -/
def privs (B : G.Record) (h : ∃ j x, B.priv j = some x) : G.H → G.Priv := B.privs h.choose_spec.choose

/-- The hand of a batch with another hidden stream. -/
def handAt (s : Vault G) (rid : G.Dg) (B : G.Record) (a : G.Stream) : G.Hand := B.hand (pick a (s.F.streams B.req.prog rid))

/-- The place has a matched piece, in the program or in the link and check. -/
def Hidden (P : G.Program) : G.Spot → Prop
  | .prog p => P.Matched p
  | y => P.Recorded y

/-- The rules that a caller keeps. -/
def Fair (M : G.Program → G.Matching) (s : Vault G) : Ext G → Prop
  | .inr (.reveal rid S v _ ask) => S = ∅ ∨ ∃ B, s.F.records rid = some B ∧ B.Joined ∧ (∃ j x, B.priv j = some x) ∧
      s.kside.isSome ∧ B.first = none ∧ Clear B.req.prog v ∧
      (∀ y ∈ S, s.log rid y = none ∧ Hidden B.req.prog y ∧ B.req.prog.when y ≤ v.length + 1 ∧
        (∀ c t, y = .opened c t → v.length + 1 = B.req.prog.closing) ∧
        ∀ p, y = .prog p → (s.opened rid).isSome → B.req.prog.Loose p) ∧
      ∀ p ∈ ask, .prog p ∈ S ∧ (B.req.prog.Loose p ∨ B.req.prog.Opens p .covered) ∧ B.req.prog.round p ≤ B.stage + 1 ∧
        ¬ B.spoiled
  | .inr (.world rid test) => ∃ B, ∃ h : ∃ j x, B.priv j = some x, s.F.records rid = some B ∧ B.spoiled ∧ s.opened rid = none ∧
      ∀ a, test a ↔ some ((M B.req.prog).rest (handAt s rid B a).t) = s.pin rid ∧
        ∀ p b, s.log rid (.prog p) = some b → ¬ B.req.prog.Loose p →
          B.req.prog.truth (handAt s rid B a) (privs B h) (B.req.prog.replies b.1) p = b.2.2
  | .inl (.inr (.show rid places)) => ∀ B, s.F.records rid = some B → ∀ p ∈ places,
      B.req.prog.Opens p .fixed ∨ B.req.prog.Opens p .bare
  | .inl (.inr (.judge i n (some (_, e, _, _)))) => ∀ rid r B x, s.F.stand i n = .going rid r → s.F.records rid = some B →
      B.priv i = some x → ¬ B.spoiled → B.req.prog.span ≤ B.stage ∧ B.run (s.F.streams B.req.prog rid) x = e ∧
      ∀ p, B.req.prog.Matched p → ∃ b, s.log rid (.prog p) = some b ∧
        B.req.prog.before (B.req.prog.round p) (B.req.prog.replies b.1) = B.req.prog.before (B.req.prog.round p) e ∧
        (B.req.prog.Loose p ∨ B.req.prog.Opens p .covered → s.asked rid p)
  | _ => True

/-- The state after the values `m` of the places `S` are revealed. -/
def Vault.shown (s : Vault G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen) (z : ℕ → G.K.Λ) (ask : Finset G.Place) (m : G.Msg)
    (hit : Bool → Prop) : Vault G :=
  { s with
    log := update s.log rid fun y => if y ∈ S then (s.log rid y).or (some (v, z, m y)) else s.log rid y
    asked := fun n p => s.asked n p ∨ (n = rid ∧ p ∈ ask ∧ .prog p ∈ S)
    early := s.early ∨ ∃ b, .coin b ∈ S ∧ s.log rid (.coin b) = none ∧ hit b }

/-- The values that the helper reveals. -/
def reveals (M : G.Program → G.Matching) (mode : Bool) (s : Vault G) (rid : G.Dg) (S : Finset G.Spot) (v : G.Seen)
    (z : ℕ → G.K.Λ) (ask : Finset G.Place) : Prog (Low G) Low.Ans G.Msg :=
  if mode then
    pure fun y => match s.F.records rid with
      | some B => if h : y ∈ S ∧ ∃ j x, B.priv j = some x then actual B.req.prog (s.world rid B) (privs B h.2) v z y else 0
      | none => 0
  else do
    let a ← lift (adversary M (.show rid ask) s.F)
    let u ← sample (unif G.Msg)
    pure fun y => if y ∈ S then (match y with | .prog p => if p ∈ ask then a.1 p else u (.prog p) | y => u y) else 0

/-- The streams that the helper may give after a spoil: the test of the caller, or those that agree with the hidden stream off
the pieces of loose places. -/
def worlds (M : G.Program → G.Matching) (mode : Bool) (s : Vault G) (rid : G.Dg) (test : G.Stream → Prop) : G.Stream → Prop :=
  if mode then fun a => ∀ B, s.F.records rid = some B →
    (M B.req.prog).rest (handAt s rid B a).t = (M B.req.prog).rest (s.F.streams B.req.prog rid) ∧
    ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p →
      (M B.req.prog).piece (handAt s rid B a).t p = (M B.req.prog).piece (s.F.streams B.req.prog rid) p
  else test

/-- The answers, before the flag for a foul. -/
def vault₀ (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) :
    (c : Ext G) → Vault G → Prog (Low G) Low.Ans (Ext.Ans c × Vault G)
  | .inl (.inl (.draw i)), s =>
    if i ∉ G.corrupt ∧ s.F.known.isSome then
      (fun a => (some a, { s with F := { s.F with
        count := update s.F.count i (s.F.count i + 1), salt := update s.F.salt i (some a)
        stood := update s.F.stood i s.F.store } })) <$> call (Low.salt (s.F.store.at none))
    else pure (none, s)
  | .inl (.inl c), s => (fun r => (r.1, { s with
      F := r.2
      pin := fun rid => (s.pin rid).or ((r.2.records rid).map fun B => (M B.req.prog).rest (r.2.streams B.req.prog rid)) })) <$>
        lift (user X c s.F)
  | .inl (.inr c), s => (fun r => (r.1, { s with F := r.2 })) <$> lift (adversary M c s.F)
  | .inr (.sides k), s =>
    let s' := { s with kside := some (s.kside.getD k) }
    (fun _ => ((), s')) <$> call (Low.mark s'.streams)
  | .inr (.reveal rid S v z ask), s => do
    let m ← reveals M mode s rid S v z ask
    let h₁ : Prop ← call (Low.seen (.coin rid false (m (.coin false))))
    let h₂ : Prop ← call (Low.seen (.coin rid true (m (.coin true))))
    pure (m, s.shown rid S v z ask m fun b => if b then h₂ else h₁)
  | .inr (.world rid test), s =>
    (fun a => (a, { s with opened := update s.opened rid (some a) })) <$> sample (given (unif G.Stream) (worlds M mode s rid test))

/-- The host. -/
def vault (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) (c : Ext G) (s : Vault G) :
    Prog (Low G) Low.Ans (Ext.Ans c × Vault G) :=
  (fun r => (r.1, { r.2 with foul := s.foul ∨ ¬ Fair M s c })) <$> vault₀ X M mode c s

variable (G) in
/-- The hidden streams under all names. -/
abbrev Omega := (G.Dg → G.Stream) × (G.Dg → G.Side)

/-- The first state. -/
def Vault.first (ω : Omega G) : Vault G :=
  ⟨⟨ω.1, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none,
    fun _ => none, fun _ _ => False, fun _ _ _ => none⟩, ω.2, none, fun _ _ => none, fun _ _ => False, fun _ => none, fun _ => none, False, False⟩

/-- The host over the tape. -/
def inner (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) :
    (c : Ext G) → Vault G × Tape G → PMF (Ext.Ans c × Vault G × Tape G) := under (tape X) (vault X M mode)

/-- The expansion of a revealed coin is lucky on the view on which it was revealed. -/
def CoinLucky (s : Vault G × Tape G) (b : Bool) : Prop :=
  ∃ rid B l o, s.1.F.records rid = some B ∧ s.1.log rid (.coin b) = some l ∧ B.req.prog.Linked ∧
    l.1.length + 1 = B.req.prog.when (.coin b) ∧ s.2.tab (.coin rid b l.2.2) = some o ∧
    Lucky B.req.prog (s.1.world rid B) l.1 (B.req.prog.expand b o) b

end SeedEngine.Proof.Game
