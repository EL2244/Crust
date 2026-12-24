import LargeTables.Proof.Join.Plan

/-! # The right games, sound states, and the steps -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (Named Stock keyPoints)
open MoulinTables (Name Item Shares KeyTest)
namespace Over
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) {α : Type}

variable (F) in
/-- What the translator's copy plays with: a dealt key, the matrix, the masks, the change of a first batch, and the points of list 4. -/
structure Mode where
  dealt : Option KeyOnly.Key
  matrix : Mat
  own : p.Party → PMF F.setting.Priv
  change : F.setting.Func → F.Dg → F.setting.Func
  last : F.Home × F.setting.Func → F.setting.Outs → p.Party → F.Entries
/-- The public key that the ideal step shows. -/
def shownKey (key : KeyOnly.Key) : Option Public := if KeyTest key.2 then some key.pub else none
/-- On true values. -/
def star (dealer : Bool) (key : KeyOnly.Key) : Mode F :=
  ⟨if dealer then some key else none, key.1.2, fun _ => masks, setKey C' key, fun _ o j => fourthList o key.1.2 j⟩
/-- As in the statement. -/
def blank (dealer : Bool) (k : Option Public) : Mode F :=
  ⟨if dealer then some default else none, (k.map (·.1.2)).getD 0, widened C', fun f g => blanked C' f g ((k.map (·.1.1)).getD 0),
    fun s o j => match s.1.stage j, k with | .listed l .., some k => (l.second.map fun g => moved C' s.2 g k o j).getD {} | _, _ => {}⟩
variable (F) in
abbrev Right := (F.Home × F.setting.Func) × Stock F.rings
variable (key : KeyOnly.Key) (dealer : Bool) (M : Mode F)
/-- A turn of the game on messages. -/
def wiredO (x : Wire.Turn F.rings) (w : Stock F.rings) : O F (x.Reply × Stock F.rings) :=
  (Wire.turn C N C' ν key x w).via fun | .inl z => onHash z | .inr z => onWire z
def wiredAll : List (Wire.Turn F.rings) → Stock F.rings → O F (Stock F.rings)
  | [], w => pure w
  | x :: l, w => do wiredAll l (← wiredO C C' N ν key x w).2
def playedO (x : Move' F) (s : F.Home × F.setting.Func) : O F (x.Ans × F.Home × F.setting.Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> served (turn C C' N F.runPorts M.dealt M.matrix M.own (M.last s) (fun _ => pure 0) x s.1) (copyBy C C' X M.change) onSpare s.2
/-- The turns on messages that a collected batch of items makes. -/
def holds (s : F.Home × F.setting.Func) (j : p.Party) (n : ℕ) : List (Wire.Turn F.rings) := match s.1.runs j n, s.2.passed j n, s.1.stage j with
  | some o, some g, .stored _ => (o.items g).map .make ++ (List.finRange F.most).flatMap fun a =>
      ((o.items g).filter fun z => z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]).map fun z =>
        .hold j (namedFor s.2 g o ((size? o).getD 0) a z)
  | _, _, _ => []
def right : (x : Move' F) → Right F → O F (x.Ans × Right F)
  | .key, s => let k := shownKey key; pure (if dealer then k else none,
      ({ s.1.1 with desk := { s.1.1.desk with book := { s.1.1.desk.book with key := if dealer then k else s.1.1.desk.book.key } } }, s.1.2), s.2)
  | .share y r, s => do
    let w ← wiredAll C C' N ν key (if dealer ∧ s.1.1.desk.book.key ≠ none then [.share y] else []) s.2
    (fun o => (o.1, o.2, w)) <$> playedO C C' N X M (.share y r) s.1
  | .move (.hash z), s => (fun o => (o.1, s.1, o.2)) <$> wiredO C C' N ν key (.move (.hash z)) s.2
  | .move (.late (.plus κ l i)), s => (fun o => (o.1, s.1, o.2)) <$> wiredO C C' N ν key (.move (.late (.plus κ l i))) s.2
  | .move x, s => if s.1.1.desk.book.key = none then (fun o => (o.1, o.2, s.2)) <$> playedO C C' N X M (.move x) s.1
      else (fun o => (o.1, s.1, o.2)) <$> wiredO C C' N ν key (.move x) s.2
  | .collect j n, s => do
    let w ← wiredAll C C' N ν key (holds s.1 j n) s.2
    (fun o => (o.1, o.2, w)) <$> playedO C C' N X M (.collect j n) s.1
  | .take j a y, s => do
    let o ← playedO C C' N X M (.take j a y) s.1
    (fun w => (o.1, o.2, w)) <$> wiredAll C C' N ν key (match s.1.1.stage j, o.2.1.stage j with
      | .listed l .., .stored _ => [.share fun c => keyOf (s.1.2.outs c l.first) (s.1.2.outs c (l.second.getD l.first))] | _, _ => []) s.2
  | x, s => (fun o => (o.1, o.2, s.2)) <$> playedO C C' N X M x s.1
def runR (P : Acts F α) : O F (α × Right F) := do
  whole P (right C C' N X ν key dealer M) (({}, {}), ← wiredAll C C' N ν key [.key] {})

/-! ## Sound states of key generation -/
section Sound
variable (f : F.setting.Func)
/-- A batch on this order has had its first pass with the digest g. -/
def Passed (o : F.Order) (g : F.Dg) : Prop := ∃ rid B x, f.records rid = some B ∧ B.x = .inl (o, x) ∧ B.first = some g
/-- What list 1 shows on true points. -/
def trueOpened (g : F.Dg) : F.Opened := opened fun a => Entries.at (fun l => firstList (f.outs l g)) (.inr a)
/-- Each second batch holds the true slots of list 1. List 3 leaves only for a key that passes and whose copy modulo q is true. A stored key is the key. -/
def Sound (s : F.Home) : Prop := dealer ∨
  (∀ rid B g o x, f.records rid = some B → B.x = .inl (.second g o, x) → o = trueOpened f g) ∧
  (s.seeded → KeyTest key.2 ∧ ∀ g o g₂, Passed f (.second g o) g₂ → ∀ e, F.toQ (slotsAt f g₂ .res (.copy e) F.base) = coefficient key.2 e) ∧
  ∀ k ∈ s.desk.book.key, k = key.pub ∧ ¬ s.split
end Sound
def Short (key : KeyOnly.Key) : Prop := size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4

def gameL (P : F.Runner) : O F Prop := do let r ← runL C C' N X ν dealer P; winsL r.1 r.2
def gameM (P : F.Runner) : O F Prop := do let r ← runM C C' N X ν dealer key P; (· ∧ Sound key dealer r.2.2.1 r.2.1) <$> winsL r.1 r.2.1
def gameS (P : F.Runner) : O F Prop := do
  let r ← runR C C' N X ν key dealer (star C' dealer key) P; (· ∧ Sound key dealer r.2.1.2 r.2.1.1) <$> winsR key r.1 r.2.2
def gameR (P : F.Runner) : O F Prop := do
  let key ← sample (ideal Stock.key); let r ← runR C C' N X ν key dealer (blank C' dealer (shownKey key)) P; winsR key r.1 r.2.2
/-- The chance of an event, with all oracles lazy. -/
def odds (x : O F Prop) : ENNReal := lazy law x (fun _ => none) True
end Over
open Over

/-- The games of the statement on this family of oracles. -/
def Normal : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (dealer : Bool),
  (∀ P : F.Runner, onRuns C C' N X dealer ν P = (odds (gameL C C' N X ν dealer P)).toReal ∧
    Pr (Wire.game C N C' ν (beside (pure ())) fun _ => toWire C C' N X dealer P) = (odds (gameR C C' N X ν dealer P)).toReal) ∧
  ∀ (α : Type) (P : Acts F α) (E : F.Home → Prop), (func C C' X.profile).Pr (closed ((fun r => E r.2) <$> runs C C' N F.runPorts dealer ν P)) =
    (odds ((fun r => E r.2) <$> runL C C' N X ν dealer P)).toReal
/-- The key is drawn first and items are drawn late. It is exact. -/
def StepMid : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (dealer : Bool) (α : Type) (P : Acts F α),
  Setup F X C C' → (runL C C' N X ν dealer P).Same do let key ← sample (keyLaw F dealer); (fun r => (r.1, r.2.1)) <$> runM C C' N X ν dealer key P
/-- Keys of both laws are short. -/
def KeysShort : Prop := ∀ (p : Profile) (F : Frame p) (dealer : Bool), F.Ok → ∀ key ∈ (keyLaw F dealer).support, Short key
/-- A run ends sound, but for a lucky or early call, a false sum or a clash. -/
def StepBad : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (key : KeyOnly.Key) (α : Type) (P : Acts F α)
  (h h' n m e l : ℕ), Setup F X C C' → Short key → P.Calls h h' n m → Runner.Counts P e l →
  odds ((fun r => ¬ Sound key false r.2.2.1 r.2.1) <$> runM C C' N X ν false key P) ≤ .ofReal (F.keyTerm (e * (l + 1) + n + m) m)
/-- A sound end is good. -/
def SoundGood : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (key : KeyOnly.Key) (α : Type) (P : Acts F α),
  Setup F X C C' → Short key → ∀ (σ : Type) (h : (z : Z F) → σ → PMF (ZV F z × σ)) (t : σ),
  ∀ r ∈ (lawWith h (runM C C' N X ν false key P) t).support, Sound key false r.1.2.2.1 r.1.2.1 → r.1.2.1.Good C C'
/-- The middle game and the translator on true values agree. -/
def StepSim : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (dealer : Bool) (key : KeyOnly.Key)
  (P : F.Runner), Setup F X C C' → Short key → odds (gameM C C' N X ν key dealer P) ≤ odds (gameS C C' N X ν key dealer P)
/-- The lists show masks alone, at the factor of key generation. -/
def StepBlank : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair) (dealer : Bool) (P : F.Runner),
  Setup F X C C' → odds (sample (keyLaw F dealer) >>= fun key => gameS C C' N X ν key dealer P) ≤ .ofReal (factor dealer) * odds (gameR C C' N X ν dealer P)
/-- The counts of the second translator. -/
def WireCalls : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (N : ℕ) (dealer : Bool) (P : F.Runner) (h h' n m : ℕ),
  P.Calls h h' n m → (toWire C C' N X dealer P).Calls h h' (F.moves n m)

end LargeTables.Run
