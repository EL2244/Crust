import MoulinTables.Statement.Engine.Program
import RobustTools.Statement.BatchSimulator

/-! # Robust Frazil on the engine: the program of a batch

The setting, the places and the circuits are those of `MoulinTables/Statement/Engine`. Section 2 of proofs/frazil-robust.md changes four things. The request
names the preparers, any `2f + 1` or more. The batch reads no key and has no place for `e_u`. A party makes no test on squares, and reads an odd reply as the even number
below it. The program is not sealed, so lifted bits and `e_o` are bare places, and a spoil shows all sources.

A request is a string, which a public rule decodes. It also holds the name of the key and the 32 bytes of the coordinator, which only the name of the batch reads. A batch
of coins alone is refused, since it has no bare place, so that the engine counts it as sealed and allows no spoil. Slots follow from the index of an item, whatever the preparers, and places are
packed only where the preparers suffice for all slots (`RobustTools/Statement/BatchSimulator`). -/
noncomputable section
namespace RobustTables.Batch
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinCores.Run (total const times lin)
open MoulinCores.Circuits (root)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- What a request holds: the numbers of nonces, kits and coins, the salts, and the preparers. -/
structure Request (F : Frame p) extends F.Order where crew : Finset p.Party
/-- The even number at or below a reply. -/
def even {n : ℕ} (θ : ZMod (2 ^ (n + 1))) : ZMod (2 ^ (n + 1)) := θ - (θ.val % 2 : ℕ)
/-- The bit under a square as a value of its ring, on the reply to the square. -/
def upWire (r : F.Root) : F.Line C C' (.ring r.size) := times (fun e => Ring.inverse (-1 - 2 * root (even (e (.square r)))))
  ((rootWire r).add (const (slotOf r.item) _ fun e => -root (even (e (.square r)))))
/-- The bit that opened under a lifted mask, as a value of the ring of the mask. -/
def bitWire (l : F.Lifted) : F.Line C C' (.ring (Root.mask l).size) :=
  let e (e : F.Values) : ZMod (2 ^ ((Root.mask l).size.val + 1)) := ZMod.val (n := 2) (e (.lifted l))
  (const (slotOf l.item) _ e).add (times (fun y => 1 - 2 * e y) (upWire (.mask l)))
/-- The nonce at a place, `x = ∑ 2^b (m_b ⊕ s) - 15 s` or `- 31 s`. -/
def nonceWire (a : F.Index) (n : Fin 22) : Entry → F.Line C C' (.ring n)
  | .inl i => total (F.nonceSlot a) (scaleTo n (-15) (upWire (.sign a (.inl i))) ::
      (List.finRange 4).map fun b => scaleTo n (2 ^ b.val) (bitWire (.wide a i b)))
  | .inr i => total (F.nonceSlot a) (scaleTo n (-31) (upWire (.sign a (.inr i))) ::
      (List.finRange 5).map fun b => scaleTo n (2 ^ b.val) (bitWire (.narrow a i b)))
/-- `o - E_lo - ϱ`. -/
def differenceForm (a : F.Index) : (F.setting C C').Form (F.kind (.ring 21)) :=
  ⟨[], draw (F.kitSlot a) (.ring 21) (fun t => (-(scaled (t.mask a, t.round a) : ℕ) : Dial)) ::
    ((List.finRange 22).map fun b => scaleTo 21 (2 ^ b.val) (upWire (.cell a b))) ++
    (List.finRange 15).map fun b => scaleTo 21 (-2 ^ b.val) (bitWire (.low a b))⟩

namespace Request
variable (o : Request F) (L : F.Layout C C')
/-- Squares and gates are those of the base. -/
def role : (x : F.Spot) → (F.setting C C').Role (F.kind x.sort)
  | .cover .. => .idle
  | .lifted l => if o.Has l.item then .opened (L.panel (.lifted l)) ⟨(liftedForm l).prods, parityWire (.mask l) :: (liftedForm l).lin⟩ .bare else .idle
  | .difference a => if o.Has (false, a) then .opened (L.panel (.difference a)) (differenceForm a) .bare else .idle
  | x => o.toOrder.role L x
/-- The outputs of the base, but for `û`. -/
def out : (s : Sort' p) → F.Made s → Option ((F.setting C C').Output (F.kind s))
  | .ring n, (a, i) => if a.val < o.nonces ∧ n = i.elim (fun _ => 16) fun _ => 15 then some ⟨nonceWire a n i, none, ∅⟩ else none
  | .wide, (_, some _) => none
  | s, x => o.toOrder.out s x
def program : (F.setting C C').Program := { o.toOrder.program L with
  preparers := o.crew, targets := o.crew, role := o.role L, out := o.out, test := fun _ _ => True, needs := fun _ _ => False
  round := fun | .cover .. => 0 | x => if o.Has x.item then x.round else 0 }
/-- The sizes are within the profile, and there are enough preparers. -/
def Fits : Prop := o.toOrder.Fits ∧ p.T ≤ #o.crew ∧ (0 < o.nonces ∨ 0 < o.kits)
end Request

/-- The matching for rule (W2). Matched pieces are the masks of gates, and the rest of the hidden stream holds all sources. -/
def matching (P : (F.setting C C').Program) : (F.setting C C').Matching where
  piece t := (t C').2
  rest t := ((t C').1, fun x => if P.Matched x then 0 else (t C').2 x)
  rank := P.round
  gap _ _ _ _ := 0

variable (F C C') in
/-- The public rules: the reading of requests, a layout for each, and the reading of replies. -/
structure Rules where
  decode : Bytes → Option (Request F)
  layout : Request F → F.Layout C C'
  read : (F.setting C C').Program → ℕ → F.Str → Option (F.setting C C').Msg
namespace Rules
variable (X : Rules F C C')
/-- The request that a string holds, if it fits. -/
def request (s : Bytes) : Option (Request F) := (X.decode s).filter fun o => decide o.Fits
/-- The engine's profile. -/
def profile : (F.setting C C').Profile where
  parse | .inr s => (X.request s).map fun o => ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ | .inl _ => none
  read := X.read
  used := univ
  rowed := univ
  width := p.N + 2
/-- The layouts meet the engine's rules on panels, rows, bundles and coins. A ring of the batch checks each place in use, and the ring that it leaves out has no level. -/
def Ok : Prop := ∀ o : Request F, o.Fits → let P := o.program (X.layout o)
  (∀ x S φ, (P.role x = .kept S φ ∨ ∃ how, P.role x = .opened S φ how) → P.Panel S φ) ∧
  (P.wide ⊆ P.preparers ∧ 2 * p.f + 1 ≤ #P.wide) ∧ (P.narrow ⊆ P.preparers ∧ p.f + 1 ≤ #P.narrow) ∧ (P.lines.Nodup ∧ ∀ l, l ∈ P.lines) ∧
  (∀ c, (P.blocks c).length ≤ F.top ∧ ∀ b ∈ P.blocks c, 1 ≤ b ∧ b ≤ 8) ∧
  (∀ c o W v s, if P.Folds c then ∀ i ≤ (P.entries c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
    else P.entries c o W v s = [] ∨ 3 * p.f + 1 ≤ #P.preparers) ∧ P.Separates ∧
  (∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) ∧ P.Fair ∧
  (∀ x, P.Checked x → P.Checks x.sort) ∧ ¬ P.Folds (.more !(X.layout o).small)
end Rules

/-- **The program meets the rules of the engine and of robust batches, and has no link.** -/
def ProgramGood : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : Rules F C C'), F.Ok → X.Ok → 2 * p.f + 1 ≤ p.T →
  X.profile.Ok matching ∧ ∀ x y, X.profile.parse x = some y → RobustTools.Extra.Robust y.prog ∧ ¬ y.prog.Linked

end RobustTables.Batch
