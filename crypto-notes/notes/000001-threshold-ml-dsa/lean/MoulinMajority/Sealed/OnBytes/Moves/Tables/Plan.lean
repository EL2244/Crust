import MoulinMajority.Sealed.OnBytes.Moves.Statement
import MoulinMajority.Sealed.OnBytes.Tables.Games
/-! # The plan of the step from bytes to the process with key runs -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

abbrev Low := Fin 62 → Fin 256
abbrev Mask := Fin 2 → Fin 256
def Broad.law (G : Setup) : (z : Broad G) → PMF (Broad.Ans G z) := laws (Oracle.law G) (laws (laws Fun.law (laws Spot.law More.law)) fun _ => unif _)
/-- The committees with members. -/
abbrev Manned (G : Setup) := {ρ // ρ ∈ univ.image G.committee}
/-- The public keys and the hashes of the committees. -/
abbrev Pinned (G : Setup) := (Party G → Bytes) × (Manned G → Dig)
def Pinned.cx (w : Pinned G) (ρ : ℕ) : Bytes := if h : ρ ∈ univ.image G.committee then List.ofFn (w.2 ⟨ρ, h⟩) else []
/-- Keys have their length and differ, and so do the hashes of the committees. -/
def Pinned.Good (w : Pinned G) : Prop := (∀ j, (w.1 j).length = 1568) ∧ Injective w.1 ∧ Injective w.2
variable (T : Site) (K : MoulinMajority.Kem) (w : Pinned G)
abbrev Site.cohortIn (pk : Party G → Bytes) (ρ : ℕ) : Fun := .hash (encode [label "cohort", T.bytes pk ρ])
/-- The hashes of the committees stand, on bytes and in the process. -/
def pinLeft : (z : Octet G) → Octets G (Octet.Ans G z)
  | .inr (.inl f) => if h : ∃ ρ : Manned G, T.cohortIn w.1 ρ = f then pure (ofBytes f (nth (w.2 h.choose))) else fn f
  | z => call z
def pinRight : (z : Broad G) → Broads G (Broad.Ans G z)
  | .inl (.inl (.inr (.hash x))) => if h : ∃ ρ : Manned G, (cohort (G := G) ρ).raw = x then pure (w.2 h.choose) else .ask (.inl (.inl (.inr (.hash x)))) .ret
  | z => call z
/-- The committees of the task whose hash has the input f. -/
def taskAt (f : Fun) : Option (ℕ × ℕ) :=
  if h : ∃ x : List Bytes × ℕ × ℕ, further (G := G) w.1 w.cx (fun _ => []) (.context x.1 x.2.1 x.2.2) = some f then some h.choose.2 else none
/-- The string with these last bytes, whose first bytes name the committees under the mask g. -/
def masked (f : Fun) (ρ : ℕ × ℕ) (y : Low) (g : Mask) : f.Ans := ofBytes f fun k => (T.top g ⟨List.ofFn y, ρ.1, ρ.2⟩ ++ List.ofFn y).getD k 0
def lowOf (f : Fun) (y : f.Ans) : Low := fun k => bytesOf f y (k + 2)

/-! ## The game as one program, where machines keep first bytes -/
/-- Calls of the adversary; calls of the process, with the first bytes that the machine keeps; and the hash of a task. -/
abbrev Kept (G : Setup) := Octet G ⊕ (Oracle G × (Made → Bytes)) ⊕ List Bytes
abbrev Kept.Ans (G : Setup) : Kept G → Type := Two (Octet.Ans G) (Two (fun x => Oracle.Ans G x.1) fun _ => Dig)
abbrev Kepts (G : Setup) := Prog (Kept G) (Kept.Ans G)
def keeping : (z : Oracle G) → Tops → Kepts G (Oracle.Ans G z × Tops)
  | .inr (.context parts ρ ρ'), l => if (further (G := G) w.1 w.cx (fun _ => []) (.context parts ρ ρ')).isSome then
      .ask (.inr (.inr parts)) fun y => .ret (fun k => nth y (k + 2), l ++ [(⟨(List.ofFn y).drop 2, ρ, ρ'⟩, (List.ofFn y).take 2)])
    else .ask (.inr (.inl (.inr (.context parts ρ ρ'), fun _ => []))) fun y => .ret (y, l)
  | z, l => .ask (.inr (.inl (z, fun m => (l.lookup m).getD []))) fun y => .ret (y, l)
/-- The names and public parts that a machine holds. -/
def namesOf (d : Desk G) : List (Bytes × KeyInfo) := d.named.map fun y => (y.1, y.2.1)
/-- The step of machine i on the order o. -/
def acting (W : Wire G) (i : Party G) (s : (RealKem.real K W).State) (o : Command (types G Unit) ⊕ Order G) :
    Prog (Oracle G) (Oracle.Ans G) ((Said G × Desk G) × RealKem.Purse G) :=
  ((s.1.2.step i W o).via (Wish.real i s.1.1.1 s.1.1.2)).serve (RealKem.Purse.use K i) s.2
def ordered (i : Party G) (l : List (Bytes × KeyInfo)) (x : Command (types G Unit) ⊕ Bid) : Octets G (Command (types G Unit) ⊕ Order G) :=
  x.elim (pure ∘ .inl) fun b => .inr <$> order w.1 w.cx i l b
section Par
variable {Q : Type} {R : Q → Type} (left : (z : Octet G) → Prog Q R (Octet.Ans G z)) (right : (z : Oracle G) → Tops → Prog Q R (Oracle.Ans G z × Tops))
/-- The answer to a move, where left serves calls on bytes and right those of a machine. -/
def answering : (x : Threshold.Move (onBytes T K G)) → Config (onBytes T K G) → Prog Q R (x.Reply × Config (onBytes T K G))
  | .oracle z, g => (·, g) <$> left z
  | .step i run x, g => if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then do
      let o ← (ordered w i (namesOf (g.state i).1.1.2) x).via left
      (fun y => (some (y.1.1.1, []), stepped g i run x (y.1.1.1, []) ((((g.state i).1.1.1, y.1.1.2), y.1.2), y.2) g.shared)) <$>
        (acting K (wire G) i (g.state i).1 o).serve right (g.state i).2
    else pure (none, g)
  | .corrupt _, g => pure (none, g)
  | .ideal c j, g => pure (if ∀ i ∈ c, g.log.Corrupt i then some (g.shared j) else none, g)
variable (win : Goal (layered (wire G)) α)
/-- The verdict, which asks that keys and hashes differ. -/
def ending (a : α) (g : Config (onBytes T K G)) : Prog Q R Prop := (fun b => w.Good ∧ (b ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g)) <$>
  ((win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])).via left
end Par
abbrev Dealt (G : Setup) := (types G Unit).Pub × (Party G → (onBytes T K G).State) × (Party G → Bytes)
/-- The set-up draws spare keys, hedges, seeds and the hashes of the committees. -/
def drawn {Z : Type} {V : Z → Type} (k : Dealt T K G → Pinned G → Prog Z V β) : Prog Z V β :=
  .draw (unif (Party G × Party G → Dig)) fun u => .draw (unif (Party G → Dig)) fun hedge => .draw (unif (Party G → Dig)) fun x => .draw (unif (Manned G → Dig)) fun c =>
    k (([], ()), fun i => ((((fun j => u (pairOf i j), hedge i), {}), { seed := x i, pk := RealKem.publicKeys K x }), []), RealKem.publicKeys K x) (RealKem.publicKeys K x, c)
/-- The game over the tables ν, with these readings. -/
def parGame (win : Goal (layered (wire G)) α) {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (left : Pinned G → (z : Octet G) → Prog Z V (Octet.Ans G z))
    (right : Pinned G → (z : Oracle G) → Tops → Prog Z V (Oracle.Ans G z × Tops)) : Game (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) α :=
  .on ν (drawn T K fun y w => pure ((begun (onBytes T K G) G.corrupt y).1, (begun (onBytes T K G) G.corrupt y).2, w))
    (fun x s => (fun y => (y.1, y.2, s.2)) <$> answering T K s.2 (left s.2) (right s.2) x s.1) fun a s => (fun b => decide b) <$> ending T K s.2 (left s.2) win a s.1
/-- The same, where r reads the three kinds of calls. -/
def keptGame (win : Goal (layered (wire G)) α) {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (r : Pinned G → (z : Kept G) → Prog Z V (Kept.Ans G z)) :=
  parGame T K win ν (fun w z => r w (.inl z)) fun w z l => (keeping w z l).via (r w)
/-- As in the game on bytes. -/
def asBytes : (z : Kept G) → Octets G (Kept.Ans G z)
  | .inl z => pinLeft T w z | .inr (.inl x) => (T.oracle w.1 w.cx x.2 x.1).via (pinLeft T w) | .inr (.inr parts) => fn (hashIn "task" parts)
/-- The tables on bytes, and the masks. -/
abbrev Veiled (G : Setup) := Octet G ⊕ Low
abbrev Veiled.Ans (G : Setup) : Veiled G → Type := Two (Octet.Ans G) fun _ => Mask
def Veiled.law (G : Setup) : (z : Veiled G) → PMF (Veiled.Ans G z) := laws (Octet.law G) fun _ => unif _
abbrev Veileds (G : Setup) := Prog (Veiled G) (Veiled.Ans G)
def open' (p : Octets G β) : Veileds G β := p.via fun z => .ask (.inl z) .ret
/-- The hash of a task has its first bytes from the mask. -/
def veiledFn (f : Fun) : Veileds G f.Ans := match taskAt w f with
  | some ρ => .ask (.inl (.inr (.inl f))) fun y => .ask (.inr (lowOf f y)) fun g => .ret (masked T f ρ (lowOf f y) g)
  | none => open' (pinLeft T w (.inr (.inl f)))
def veiled : (z : Octet G) → Veileds G (Octet.Ans G z) | .inr (.inl f) => veiledFn T w f | z => .ask (.inl z) .ret
def asVeiled : (z : Kept G) → Veileds G (Kept.Ans G z)
  | .inl z => veiled T w z | .inr (.inl x) => open' ((T.oracle w.1 w.cx x.2 x.1).via (pinLeft T w)) | .inr (.inr parts) => veiledFn T w (hashIn "task" parts)
/-- A machine reads the first bytes from the mask and keeps none. -/
def fromMask (z : Oracle G) : Veileds G (Oracle.Ans G z) := match z with
  | .inr (.half k a b h) => .ask (.inr (block 62 h.1.cx 0)) fun g => open' ((T.oracle w.1 w.cx (T.top g) (.inr (.half k a b h))).via (pinLeft T w))
  | z => open' ((T.oracle w.1 w.cx (fun _ => []) z).via (pinLeft T w))

/-! ## Both sides at a fixed mask -/
abbrev Mixed (G : Setup) := Octet G ⊕ Oracle G
abbrev Mixed.Ans (G : Setup) : Mixed G → Type := Two (Octet.Ans G) (Oracle.Ans G)
abbrev Mixeds (G : Setup) := Prog (Mixed G) (Mixed.Ans G)
def onLeft : (z : Mixed G) → Veileds G (Mixed.Ans G z) | .inl z => veiled T w z | .inr z => fromMask T w z
def onRight : (z : Mixed G) → Broads G (Mixed.Ans G z) | .inl z => (back T w.1 w.cx z).via (pinRight w) | .inr z => pinRight w (.inl z)

/-! ## The steps -/
/-- The goal calls H and ExpandA alone, and reads no input of the network. -/
structure Seemly {W : Wire G} (win : Goal (layered W) α) : Prop where
  calls : ∀ a c, ∃ p : X Prop, win a c = p.via fun z => .ask (.inl (.inl z)) .ret
  same : ∀ a (c : Config (RealKem.real K W)), Fed (RealKem.plain c).log → win a (RealKem.plain ⟨⟨c.log.pub, c.log.events.map fun
    | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, c.state, c.shared⟩) = win a (RealKem.plain c)
/-- The hashes of the committees are drawn first, and equal keys and hashes are paid for. -/
def Draws : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire G)) α) A, Even K →
  reach T K win A ≤ (keptGame T K win (Octet.law G) (asBytes T)).chance A + G.n ^ 2 * (sameKey K + 1 / 2 ^ 512)
/-- The first bytes of hashes of tasks come from a mask. -/
def Veils : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire G)) α) (v : Gains) M A, G.Ok → Seemly K win →
  v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M →
  (keptGame T K win (Octet.law G) (asBytes T)).chance A ≤ (keptGame T K win (Veiled.law G) (asVeiled T)).chance A + v.factor 1 (4 * M) (2 ^ 496)
/-- A machine keeps the bytes of the mask for each name that it uses. -/
def Forgets : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire G)) α) A, G.Ok → (∀ ρ, (T.context ρ).length = 96) →
  (keptGame T K win (Veiled.law G) (asVeiled T)).chance A ≤ (parGame T K win (Veiled.law G) (veiled T) fun w z l => (·, l) <$> fromMask T w z).chance A
/-- An input names one atom. -/
def OneToOne : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G) (μ : Low → Mask), G.Ok → T.Codes G → w.Good → let top (m : Made) := T.top (μ (block 62 m.cx 0)) m
  ∀ (a a' : Atom G) f, a.input T w.1 w.cx top = some f → a'.input T w.1 w.cx top = some f → a = a'
/-- A program sees the same tables on both sides, but for spent streams. -/
def Swaps : Prop := ∀ (G : Setup) (T : Site) (w : Pinned G), G.Ok → T.Codes G → w.Good → ∀ P : Mixeds G Prop,
  lazy (Veiled.law G) (P.via (onLeft T w)) (fun _ => none) True ≤ lazy (Broad.law G) (P.via (onRight T w)) (fun _ => none) True + .ofReal (1 / 2 ^ 1900)
/-- The game under the relay. -/
def Relayed' : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type) (win : Goal (layered (wire G)) α) A, Seemly K win →
  (parGame T K win (Broad.law G) (fun w z => onRight T w (.inl z)) fun w z l => (·, l) <$> onRight T w (.inr z)).chance A ≤
    RealKem.reach K (wire G) win ((relay T K G α).run A)
end MoulinMajority.Sealed.OnBytes.Moves.Making
