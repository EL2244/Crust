import MoulinMajority.Sealed.OnBytes.ChosenMoves.Statement
import MoulinMajority.Sealed.OnBytes.Tables.Games
/-! # The plan of the step from bytes to the process with key runs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev Low := Rear
abbrev Mask := Fin 2 → Fin 256
def Broad.law (G : Setup) : (z : Broad G) → PMF (Broad.Ans G z) := laws (Oracle.law G) (laws (laws Fun.law (laws Spot.law More.law)) fun _ => unif _)
/-- The public keys, and the mask on the hashes of committees. -/
abbrev Pinned (G : Setup) := (Party G → Bytes) × (Low → Mask)
/-- Keys have their length and differ. -/
def Pinned.Good (w : Pinned G) : Prop := (∀ j, (w.1 j).length = 1568) ∧ Injective w.1
variable (T : Site) (K : MoulinMajority.Kem) (w : Pinned G)
/-- The first bytes of names under the first mask, and of names of resharings under the value g of the second. -/
def Pinned.top (m : Made) : Bytes := T.top (w.2 (block 62 m.cx 0)) m
def Pinned.topAt (g : Mask) (m : Made) : Bytes := if m.old = m.new then w.top T m else T.top g m
/-- The committee whose hash has the input f. -/
def cohortAt (pk : Party G → Bytes) (f : Fun) : Option (ℕ × ℕ) := if h : ∃ x : Bytes × ℕ, (Lists pk x.1 x.2 ∧ x.1.length < 2 ^ 64) ∧ hashIn "cohort" [x.1] = f then some (h.choose.2, h.choose.2) else none
/-- The committees of the task whose hash has the input f. -/
def taskAt (f : Fun) : Option (ℕ × ℕ) :=
  if h : ∃ x : List Bytes × ℕ × ℕ, further (G := G) w.1 (w.top T) (.context x.1 x.2.1 x.2.2) = some f then some h.choose.2 else none
/-- The string with these last bytes, whose first bytes name the committees under the mask g. -/
def masked (f : Fun) (ρ : ℕ × ℕ) (y : Low) (g : Mask) : f.Ans := ofBytes f fun k => (T.top g ⟨List.ofFn y, 0, ρ.1, ρ.2⟩ ++ List.ofFn y).getD k 0
def lowOf (f : Fun) (y : f.Ans) : Low := fun k => bytesOf f y (k + 2)
/-- The first mask stands, on bytes and under the relay. -/
def pinLeft : (z : Octet G) → Octets G (Octet.Ans G z)
  | .inr (.inl f) => (cohortAt w.1 f).elim (fn f) fun ρ => (fun y => masked T f ρ (lowOf f y) (w.2 (lowOf f y))) <$> fn f
  | z => call z
def pinRight : (z : Broad G) → Broads G (Broad.Ans G z) | .inr (.inr (true, y)) => pure (w.2 y) | z => call z

/-! ## The game as one program, where machines keep first bytes -/
/-- Calls of the adversary; calls of the process, with the first bytes that the machine keeps; and a hash whose first bytes the machine notes. -/
abbrev Asked (G : Setup) := Octet G ⊕ (Oracle G × (Made → Bytes)) ⊕ Bytes
abbrev Asked.Ans (G : Setup) : Asked G → Type := Two (Octet.Ans G) (Two (fun x => Oracle.Ans G x.1) fun _ => Dig)
abbrev Askeds (G : Setup) := Prog (Asked G) (Asked.Ans G)
def notes (y : Bytes) (ρ ρ' : ℕ) (l : Tops) : Askeds G (Rear × Tops) :=
  .ask (.inr (.inr y)) fun v => .ret (fun k => nth v (k + 2), l ++ [(⟨(List.ofFn v).drop 2, 0, ρ, ρ'⟩, (List.ofFn v).take 2)])
def keeping (pk : Party G → Bytes) : (z : Oracle G) → Tops → Askeds G (Oracle.Ans G z × Tops)
  | .inr (.context parts ρ ρ'), l => if (further (G := G) pk l.read (.context parts ρ ρ')).isSome then notes (encode (label "task" :: parts)) ρ ρ' l
    else .ask (.inr (.inl (.inr (.context parts ρ ρ'), l.read))) fun y => .ret (y, l)
  | .inr (.cohort y ρ), l => if Lists pk y ρ then notes (encode [label "cohort", y]) ρ ρ l else .ask (.inr (.inl (.inr (.cohort y ρ), l.read))) fun y => .ret (y, l)
  | z, l => .ask (.inr (.inl (z, l.read))) fun y => .ret (y, l)
/-- The step of machine i on the order o. -/
def acting (W : Wire G) (i : Party G) (s : (RealKem.real K W).State) (o : Command (types G Unit) ⊕ Order G) :
    Prog (Oracle G) (Oracle.Ans G) ((Said G × Desk G) × RealKem.Purse G) :=
  ((s.1.2.step i W o).via (Wish.real i s.1.1.1 s.1.1.2)).serve (RealKem.Purse.use K i) s.2
def ordered (i : Party G) (l : Kept) (x : Command (types G Unit) ⊕ Bid) : Octets G (Command (types G Unit) ⊕ Order G) :=
  x.elim (pure ∘ .inl) fun b => .inr <$> order w.1 K i l b
section Par
variable {Q : Type} {R : Q → Type} (left : (z : Octet G) → Prog Q R (Octet.Ans G z)) (right : (z : Oracle G) → Tops → Prog Q R (Oracle.Ans G z × Tops))
/-- The answer to a move, where left serves calls on bytes and right those of a machine. -/
def answering : (x : Threshold.Move (onBytes K G)) → Config (onBytes K G) → Prog Q R (x.Reply × Config (onBytes K G))
  | .oracle z, g => (·, g) <$> left z
  | .step i run x, g => if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then do
      let o ← (ordered K w i (g.state i).2.2 x).via left
      (fun y => (some (y.1.1.1, []), stepped g i run x (y.1.1.1, []) ((((g.state i).1.1.1, y.1.1.2), y.1.2), y.2, (g.state i).2.2.after y.1.1.1) g.shared)) <$>
        (acting K (wire K G) i (g.state i).1 o).serve right (g.state i).2.1
    else pure (none, g)
  | .corrupt _, g => pure (none, g)
  | .ideal c j, g => pure (if ∀ i ∈ c, g.log.Corrupt i then some (g.shared j) else none, g)
variable (win : Goal (layered (wire K G)) α)
/-- The verdict, which asks that keys differ. -/
def ending (a : α) (g : Config (onBytes K G)) : Prog Q R Prop := (fun b => w.Good ∧ (b ∨ RealKem.Twice K (wire K G) (asRead g) ∨ Split g)) <$>
  ((win a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])).via left
end Par
abbrev Dealt (G : Setup) := (types G Unit).Pub × (Party G → (onBytes K G).State) × (Party G → Bytes)
/-- The set-up draws spare keys, hedges, seeds and the first mask. -/
def drawn {Z : Type} {V : Z → Type} (k : Dealt K G → Pinned G → Prog Z V β) : Prog Z V β :=
  .draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge => .draw (unif (Party G → Dig)) fun x => .draw (unif (Low → Mask)) fun c =>
    k (([], ()), fun i => ((((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x }), [], []), RealKem.publicKeys K x) (RealKem.publicKeys K x, c)
/-- The game over the tables ν, with these readings. -/
def parGame (win : Goal (layered (wire K G)) α) {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (left : Pinned G → (z : Octet G) → Prog Z V (Octet.Ans G z))
    (right : Pinned G → (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops)) : Game (Start K G) (Threshold.Move.Reply (S := onBytes K G)) α :=
  .on ν (drawn K fun y w => pure ((begun (onBytes K G) G.corrupt y).1, (begun (onBytes K G) G.corrupt y).2, w))
    (fun x s => (fun y => (y.1, y.2, s.2)) <$> answering K s.2 (left s.2) (right s.2) x s.1) fun a s => (fun b => decide b) <$> ending K s.2 (left s.2) win a s.1
/-- The same, where r reads the three kinds of calls. -/
def keptGame (win : Goal (layered (wire K G)) α) {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (r : Pinned G → (z : Asked G) → Prog Z V (Asked.Ans G z)) :=
  parGame K win ν (fun w z => r w (.inl z)) fun w z l => (keeping w.1 z l).via (r w)
/-- As in the game on bytes, and the same under the first mask. -/
def asPlain : (z : Asked G) → Octets G (Asked.Ans G z) | .inl z => call z | .inr (.inl x) => oracle w.1 x.2 x.1 | .inr (.inr y) => fn (.hash y)
def asBytes : (z : Asked G) → Octets G (Asked.Ans G z) | .inl z => pinLeft T w z | .inr (.inl x) => oracle w.1 x.2 x.1 | .inr (.inr y) => pinLeft T w (.inr (.inl (.hash y)))
/-- The tables on bytes, and the masks. -/
abbrev Veiled (G : Setup) := Octet G ⊕ Low
abbrev Veiled.Ans (G : Setup) : Veiled G → Type := Two (Octet.Ans G) fun _ => Mask
def Veiled.law (G : Setup) : (z : Veiled G) → PMF (Veiled.Ans G z) := laws (Octet.law G) fun _ => unif _
abbrev Veileds (G : Setup) := Prog (Veiled G) (Veiled.Ans G)
def open' (p : Octets G β) : Veileds G β := p.via fun z => .ask (.inl z) .ret
/-- The hash of a task has its first bytes from the mask. -/
def veiledFn (f : Fun) : Veileds G f.Ans := match taskAt T w f with
  | some ρ => .ask (.inl (.inr (.inl f))) fun y => .ask (.inr (lowOf f y)) fun g => .ret (masked T f ρ (lowOf f y) g)
  | none => open' (pinLeft T w (.inr (.inl f)))
def veiled : (z : Octet G) → Veileds G (Octet.Ans G z) | .inr (.inl f) => veiledFn T w f | z => .ask (.inl z) .ret
def asVeiled : (z : Asked G) → Veileds G (Asked.Ans G z)
  | .inl z => veiled T w z | .inr (.inl x) => open' (oracle w.1 x.2 x.1) | .inr (.inr y) => veiledFn T w (.hash y)
/-- A machine reads the first bytes from the masks and keeps none. -/
def fromMask (z : Oracle G) : Veileds G (Oracle.Ans G z) := match z with
  | .inr (.half k a b h) => .ask (.inr (block 62 h.1.cx 0)) fun g => open' (oracle w.1 (w.topAt T g) (.inr (.half k a b h)))
  | z => open' (oracle w.1 (w.top T) z)

/-! ## Both sides at a fixed mask -/
abbrev Mixed (G : Setup) := Octet G ⊕ Oracle G
abbrev Mixed.Ans (G : Setup) : Mixed G → Type := Two (Octet.Ans G) (Oracle.Ans G)
abbrev Mixeds (G : Setup) := Prog (Mixed G) (Mixed.Ans G)
def onLeft : (z : Mixed G) → Veileds G (Mixed.Ans G z) | .inl z => veiled T w z | .inr z => fromMask T w z
def onRight : (z : Mixed G) → Broads G (Mixed.Ans G z) | .inl z => (back T w.1 z).via (pinRight w) | .inr z => .ask (.inl z) .ret

/-! ## The steps -/
/-- The goal calls H and ExpandA alone, and reads no input of the network. -/
structure Seemly {W : Wire G} (win : Goal (layered W) α) : Prop where
  calls : ∀ a c, ∃ p : X Prop, win a c = p.via fun z => .ask (.inl (.inl z)) .ret
  same : ∀ a (c : Config (RealKem.real K W)), Fed (RealKem.plain c).log → win a (RealKem.plain ⟨⟨c.log.pub, c.log.events.map fun
    | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, c.state, c.shared⟩) = win a (RealKem.plain c)
/-- Equal keys are paid for. -/
def Draws : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire K G)) α) A, Even K →
  reach K win A ≤ (keptGame K win (Octet.law G) asPlain).chance A + G.n ^ 2 * sameKey K
/-- The first bytes of hashes of committees come from a mask. -/
def Masks : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire K G)) α) (v : Gains) M A, Seemly K win →
  v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M →
  (keptGame K win (Octet.law G) asPlain).chance A ≤ (keptGame K win (Octet.law G) (asBytes T)).chance A + v.factor 1 (8 * M) (2 ^ 496)
/-- The first bytes of hashes of tasks come from a second mask. -/
def Veils : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire K G)) α) (v : Gains) M A, Seemly K win →
  v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M →
  (keptGame K win (Octet.law G) (asBytes T)).chance A ≤ (keptGame K win (Veiled.law G) (asVeiled T)).chance A + v.factor 1 (8 * M) (2 ^ 496)
/-- Bytes list one committee, and parts name one pair of committees. -/
def Unique : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G), G.Ok → T.Codes G → w.Good → (∀ y ρ, Lists w.1 y ρ → cohortAt w.1 (hashIn "cohort" [y]) = some (ρ, ρ)) ∧
  ∀ parts ρ ρ', (further (G := G) w.1 (w.top T) (.context parts ρ ρ')).isSome → taskAt T w (hashIn "task" parts) = some (ρ, ρ')
/-- A machine keeps the bytes of the masks for each name that it uses. -/
def Forgets : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire K G)) α) A, G.Ok → T.Codes G →
  (keptGame K win (Veiled.law G) (asVeiled T)).chance A ≤ (parGame K win (Veiled.law G) (veiled T) fun w z l => (·, l) <$> fromMask T w z).chance A
/-- An input names one atom. -/
def OneToOne : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G) (μ : Low → Mask), G.Ok → T.Codes G → w.Good → let top (m : Made) := w.topAt T (μ (block 62 m.cx 0)) m
  ∀ (a a' : Atom G) f, a.input w.1 top = some f → a'.input w.1 top = some f → a = a'
/-- A program sees the same tables on both sides, but for spent streams. -/
def Swaps : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G), G.Ok → T.Codes G → w.Good → ∀ P : Mixeds G Prop,
  lazy (Veiled.law G) (P.via (onLeft T w)) (fun _ => none) True ≤ lazy (Broad.law G) (P.via (onRight T w)) (fun _ => none) True + .ofReal (1 / 2 ^ 1900)
/-- The game under the relay. -/
def Relayed' : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire K G)) α) A, Seemly K win →
  (parGame K win (Broad.law G) (fun w z => onRight T w (.inl z)) fun w z l => (·, l) <$> onRight T w (.inr z)).chance A ≤
    RealKem.reach K (wire K G) win ((relay T K G α).run A)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
