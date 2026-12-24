import LargeTables.Statement.Programs.Joined
import MoulinCores.Proof.Cells

/-! # From the functionality to ideal batches: four games on one family of oracles, and the steps

L is the game over the functionality. In the middle game the key is drawn first and set at the first pass of the first batch, and the values of items are drawn
when a result is first read. The right games are the translator with parameters: on true values (star) and as in the statement. -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (Named Stock keyPoints bundle)
open MoulinTables (Name Item Shares Row KeyTest product gram)
open MoulinCores (sideSquares)
namespace Over
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) {α : Type}

/-! ## Oracles: H', H, those of key generation and of the messages, and a second copy of the last, which only the translator calls -/
variable (F) in
abbrev Z := ((((F.setting.Hash ⊕ Bytes) ⊕ F.Table) ⊕ Wire.Table F.rings) ⊕ Wire.Table F.rings)
variable (F) in
abbrev ZV : Z F → Type := Two (Two (Two (Two (Hash.Ans F.setting) fun _ => Out) Table.Val) Wire.Table.Val) Wire.Table.Val
variable (F) in
abbrev O := Prog (Z F) (ZV F)
def law : (z : Z F) → PMF (ZV F z)
  | .inl (.inl (.inl (.inl z))) => Hash.law _ z | .inl (.inl (.inl (.inr _))) => unif Out | .inl (.inl (.inr z)) => z.law | .inl (.inr z) | .inr z => z.law
def onPrime (x : F.setting.Code α) : O F α := x.via fun z => call (R := ZV F) (.inl (.inl (.inl (.inl z))))
def onHash (z : Bytes) : O F Out := call (R := ZV F) (.inl (.inl (.inl (.inr z))))
def onKeys (z : F.Table) : O F z.Val := call (R := ZV F) (.inl (.inl (.inr z)))
def onWire (z : Wire.Table F.rings) : O F z.Val := call (R := ZV F) (.inl (.inr z))
def onSpare (z : Wire.Table F.rings) : O F z.Val := call (R := ZV F) (.inr z)
variable (F) in
abbrev Move' := F.Turn F.setting.Adv
abbrev Move'.Ans (x : Move' F) : Type := x.Reply ℕ (Adv.Ans _)
variable (F) in
abbrev Acts := F.Player F.setting.Adv ℕ (Adv.Ans _)
/-- A run under the code k for the moves. -/
def whole {σ : Type} (P : Acts F α) (k : (x : Move' F) → σ → O F (x.Ans × σ)) (s : σ) : O F (α × σ) :=
  P.serve (σ := σ) (fun | .inl z, s => (·, s) <$> onHash z | .inr x, s => k x s) s
/-- The test of the game over the functionality, and that of the game on messages. -/
def winsL (m : Bytes × Sig) (s : F.Home) : O F Prop := match s.desk.book.key with
  | some k => do pure (s.split ∨ (← accepts onHash 55 k.pk m.1 m.2) ∧ m.1 ∉ s.desk.book.signed)
  | none => pure False
def winsR (key : KeyOnly.Key) (m : Bytes × Sig) (s : Stock F.rings) : O F Prop := do
  pure ((← accepts onHash 55 key.pub.pk m.1 m.2) ∧ s.desk.book.key ≠ none ∧ m.1 ∉ s.desk.book.signed)
/-- The code of a turn, with the calls of the engine answered by e. -/
def served {σ : Type} (c : F.Code F.setting.Both (Both.Ans _) α) (e : (z : F.setting.Both) → σ → O F (Both.Ans _ z × σ))
    (wire : (z : Wire.Table F.rings) → O F z.Val) (s : σ) : O F (α × σ) :=
  c.serve (fun
    | .inl (.inl (.inl z)), s => e z s | .inl (.inl (.inr z)), s => (·, s) <$> onHash z | .inl (.inr z), s => (·, s) <$> onKeys z
    | .inr z, s => (·, s) <$> wire z) s

/-! ## The left game -/
def engineL : (z : F.setting.Both) → F.setting.Func → O F (Both.Ans _ z × F.setting.Func)
  | .inl c, f => onPrime (user C X.profile c f) | .inr c, f => onPrime (adversary C C' c f)
def left (dealer : Bool) (key : KeyOnly.Key) (x : Move' F) (s : F.Home × F.setting.Func) : O F (x.Ans × F.Home × F.setting.Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> served (turn C C' N F.runPorts (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s.1)
    (engineL C C' X) onWire s.2
def runL (dealer : Bool) (P : Acts F α) : O F (α × F.Home) := do
  let key ← sample (ideal Stock.key); (fun r => (r.1, r.2.1)) <$> whole P (left C C' N X ν dealer key) ({}, {})

/-! ## New slots -/
/-- Outputs with new slots on some wires, and the same points of C'. -/
def refill (f : F.setting.Func) (g : F.Dg) (new : (ρ : Rg) → (x : F.Wires ρ) → Option (F.σ → (F.kind ρ).P)) (j : p.Party) : F.setting.Outs := fun ρ x =>
  (f.outs j g ρ x).map fun o => (o.1, ((new ρ x).map fun m => (F.kind ρ).fill o.1 C' m (fun l => point (f.outs l g) ρ x) j).getD o.2)
/-- Slots whose lanes hold the values v at the places in use, and old values elsewhere. -/
def mixed {ρ : Rg} {ι : Type} (use : ι → Prop) (at' : ι → F.setting.Pos ρ) (v : ι → F.setting.V ρ) (old : F.σ → (F.kind ρ).P) (z : F.σ) : (F.kind ρ).P :=
  (F.kind ρ).inn fun b => (named use at' v (z, b)).getD ((F.kind ρ).out (old z) b)
def coefficient (s : Pair) : Entry → ℤ := Sum.elim s.1 s.2
/-- The outputs of a first batch, set to the key. -/
def setKey (key : KeyOnly.Key) (f : F.setting.Func) (g : F.Dg) : F.setting.Func :=
  { f with made := update f.made g (some (refill C' f g fun
    | .long, .packed t => some (mixed (ρ := .long) (fun e : Entry => (F.keyAt e).1 = t) (fun e => pos .long (F.keyAt e).2) (fun e => coefficient key.2 e + 4)
        (slotsAt f g .long (.packed t)))
    | .long, .equal e => some fun _ => ((coefficient key.2 e + 4 : ℤ) : F.long.P)
    | .long, .gram k => some fun _ => ((gram key.2 k : ℤ) : F.long.P)
    | .long, .squares => some fun _ => ((sideSquares (gram key.2) : ℤ) : F.long.P)
    | .bit, .seed t => some fun _ => F.bits.whole.repr (F.toK.symm (F.seed.symm key.1.1)) t
    | _, _ => none)) }
variable (F) in
/-- The values of the items at all indices of a batch. -/
abbrev Items := F.Index → (Pair × Vec 5 Fq × p.Toss × (Fin p.T → F.K)) × Kit × LinearMap.ker F.long.tr
variable (F) in
def itemsLaw : PMF (Items F) := each F.most fun _ => do
  pure ((← Row.three.table, ← unif (Vec 5 Fq), ← unif p.Toss, ← unif (Fin p.T → F.K)), ← Kit.law, ← unif (LinearMap.ker F.long.tr))
/-- The slots of the outputs of n attempts or kits, on these values and the key s. -/
def itemSlots (s : Pair) (f : F.setting.Func) (g : F.Dg) (n : ℕ) (d : Items F) : (ρ : Rg) → (x : F.Wires ρ) → Option (F.σ → (F.kind ρ).P)
  | .short, .x i e => some (mixed (ρ := .short) (fun a : F.Index => a.val < n ∧ (F.spot a).1 = i) (fun a => pos .short (F.spot a).2)
      (fun a => (e.elim (d a).1.1.1 fun k => 2 * (d a).1.1.2 k : ℤ)) (slotsAt f g .short (.x i e)))
  | .short, .u k => some (mixed (ρ := .short) (fun z : F.Index × Fin 256 => z.1.val < n ∧ (F.uAt z).1 = k) (fun z => pos .short (F.base, (F.uAt z).2))
      (fun z => product (d z.1).1.1 s z.2) (slotsAt f g .short (.u k)))
  | .res, .mu a i => some fun z => F.toQ.symm (bundle (R := F.rings) (d a).1.2.1 i z)
  | .bit, .toss a t => some fun _ => F.bits.whole.repr (F.toK.symm (F.enc (d a).1.2.2.1)) t
  | .bit, .blind a l t => some fun _ => F.bits.whole.repr (F.toK.symm ((d a).1.2.2.2 l)) t
  | .long, .rho k => some (mixed (ρ := .long) (fun a : F.Index => a.val < n ∧ (F.rhoAt a).1 = k) (fun a => pos .long (F.base, (F.rhoAt a).2))
      (fun a => (d a).2.1.mask.val) (slotsAt f g .long (.rho k)))
  | .long, .cover a => some fun _ => (d a).2.2
  | .bit, .verdict a b => some fun _ => if (d a).2.1.Passes b.val then 1 else 0
  | _, _ => none
/-- The order of the run n of party i. -/
def orderOf (f : F.setting.Func) (i : p.Party) (n : ℕ) : Option F.Order :=
  ((f.joined i n).bind f.records).bind fun B => Sum.elim (fun x => some x.1) (fun _ => none) (B.x : F.Order × (p.Party → F.Dg) ⊕ Bytes)
/-- The size of a batch of items. -/
def size? : F.Order → Option ℕ | .attempts _ n | .kits _ n => some n | _ => none

/-! ## The copy of the functionality, with a change at the first pass of a first batch -/
def copyBy (change : F.setting.Func → F.Dg → F.setting.Func) : (z : F.setting.Both) → F.setting.Func → O F (Both.Ans _ z × F.setting.Func)
  | .inr (.pass i n e a y), f => (fun r => match r.2.passed i n with
      | some g => if f.made g = none ∧ orderOf f i n = some .first then ((), change r.2 g) else r
      | none => r) <$> onPrime (adversary C C' (.pass i n e a y) f)
  | z, f => engineL C C' X z f

/-! ## The middle game -/
variable (F) in
abbrev Mid := F.Home × F.setting.Func × (F.Dg → Option (Items F))
def engineM (key : KeyOnly.Key) : (z : F.setting.Both) → F.setting.Func × (F.Dg → Option (Items F)) → O F (Both.Ans _ z × F.setting.Func × (F.Dg → Option (Items F)))
  | .inl (.result i n), s => match s.1.passed i n, (orderOf s.1 i n).bind size? with
    | some g, some m => (fun d => (some (g, refill C' s.1 g (itemSlots key.2 s.1 g m d) i), s.1, update s.2 g (some d))) <$>
        sample ((s.2 g).elim (itemsLaw F) .pure)
    | _, _ => (fun r => (r.1, r.2, s.2)) <$> engineL C C' X (.inl (.result i n)) s.1
  | z, s => (fun r => (r.1, r.2, s.2)) <$> copyBy C C' X (setKey C' key) z s.1
def middle (dealer : Bool) (key : KeyOnly.Key) (x : Move' F) (s : Mid F) : O F (x.Ans × Mid F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> served (turn C C' N F.runPorts (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s.1)
    (engineM C C' X key) onWire s.2
variable (F) in
/-- The law of the key: from a dealer, or from the circuit. -/
def keyLaw (dealer : Bool) : PMF KeyOnly.Key := if dealer then ideal Stock.key else
  let one : PMF ℤ := (unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map fun b => (F.key.value b : ℤ) - 4
  ideal (indep₂ (fun _ => one) fun _ => one)
def runM (dealer : Bool) (key : KeyOnly.Key) (P : Acts F α) : O F (α × Mid F) := whole P (middle C C' N X ν dealer key) ({}, {}, fun _ => none)
end Over
end LargeTables.Run
