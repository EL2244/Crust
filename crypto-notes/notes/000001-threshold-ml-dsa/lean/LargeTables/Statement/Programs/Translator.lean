import LargeTables.Statement.Programs.Game
import LargeTables.Statement.Wire.Translator

/-! # Frazil for large groups on the engine: two translators

The first one puts the simulator of the engine between a forger and the functionality. The second one plays the functionality and key generation itself, and
reaches the game on messages over ideal batches (steps 3 to 5 in the proof of Theorem 7 of proofs/frazil-large.md).

**The simulator of key generation** runs the honest code on values of its own, with these changes. In the first batch it sets s + 4, Γ and Y₂ to zero, so that
the lists show masks alone and the key test passes, and it sets the seed to that of the ideal key. The first dealer outside C' of each row draws its masks on the
wider range that mask plus secret can reach. In list 4 it moves the slots to those of t. The simulator of Proposition 6 (b) in proofs/frazil-large.md gives up if the two forms of the key
differ. This one does not, since lists 1 and 2 have the same form in both worlds. -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting
open LargeTables.Wire (Named bundled)
open MoulinTables (Name Item product)

namespace Frame
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules)

/-! ## From the engine to its functionality -/
/-- The forger behind the simulator. Calls of honest parties that the simulator must see are its starts. -/
def toRuns (P : F.Forger) : F.Runner := do
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) ℕ (Adv.Ans F.setting)))
  let adv {α : Type} (x : Prog F.setting.Both (Both.Ans _) α) (user : (c : F.setting.User) → F.Player _ ℕ (Adv.Ans _) (User.Ans _ c)) :=
    x.via fun | .inl c => user c | .inr c => ask (.inr (.engine c))
  let t ← sample (unif F.setting.Table)
  Prod.fst <$> P.serve (σ := F.setting.Sim) (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.start j x), s => adv (front C C' X.profile (.start j (.inl x) 0) s) fun
      | .start .. => ask (.inr (.start j x)) | .store .. => pure () | .draw _ | .result .. => pure none
    | .inr (.engine z), s => adv (front C C' X.profile z.call s) fun | .store .. => pure () | .start .. | .draw _ | .result .. => pure none
    | .inr .key, s => (·, s) <$> ask (.inr .key) | .inr (.share y r), s => (·, s) <$> ask (.inr (.share y r))
    | .inr (.draw j), s => (·, s) <$> ask (.inr (.draw j)) | .inr (.collect j n), s => (·, s) <$> ask (.inr (.collect j n))
    | .inr (.take j a y), s => (·, s) <$> ask (.inr (.take j a y)) | .inr (.weights g), s => (·, s) <$> ask (.inr (.weights g))
    | .inr .matrix, s => (·, s) <$> ask (.inr .matrix) | .inr (.move x), s => (·, s) <$> ask (.inr (.move x))) { parties := { hid := t } }

/-! ## From the functionality to ideal batches -/
section Values
variable (s : F.setting.Func) (g : F.Dg)
/-- The slots of an output, in the copy of the functionality. -/
def slotsAt (ρ : Rg) (x : F.Wires ρ) (a : F.σ) : (F.kind ρ).P := (F.kind ρ).extend univ (fun j => point (s.outs j g) ρ x) ((F.kind ρ).slots.a a)
/-- The outputs of a first batch with new slots on some wires, and the same points of C'. -/
def blanked (seed : Rho) : F.setting.Func :=
  let new : (ρ : Rg) → (x : F.Wires ρ) → Option (F.σ → (F.kind ρ).P)
    | .long, .packed t => some fun a => F.long.inn fun b =>
        if (t, a, F.downL.lane b) ∈ Set.range F.keyAt then 0 else F.long.out (slotsAt s g .long (.packed t) a) b
    | .long, .equal _ | .long, .gram _ | .long, .squares => some 0
    | .bit, .seed t => some fun _ => F.bits.whole.repr (F.toK.symm (F.seed.symm seed)) t
    | _, _ => none
  { s with made := update s.made g (some fun j ρ x => (s.outs j g ρ x).map fun o =>
      (o.1, ((new ρ x).map fun m => (F.kind ρ).fill o.1 C' m (fun l => point (s.outs l g) ρ x) j).getD o.2)) }
/-- What the first pass names for an item: other items of the batch lie at their places, and all other slots and lanes keep the values of the copy. -/
def namedFor (o : F.Order) (n : ℕ) (a : F.Index) : Item → Named F.rings :=
  let y (l : p.Party) := learn {} g (s.outs l g) o
  let mixed {ρ : Rg} {ι : Type} (use : ι → Prop) (at' : ι → F.setting.Pos ρ) (v : ι → F.setting.V ρ) (old : F.σ → (F.kind ρ).P) (z : F.σ) : (F.kind ρ).P :=
    (F.kind ρ).inn fun b => (named use at' v (z, b)).getD ((F.kind ρ).out (old z) b)
  let x (e : Entry) (v : F.Index → ℤ) := mixed (ρ := .short) (fun a' : F.Index => a'.val < n ∧ (F.spot a').1 = (F.spot a).1) (fun a' => pos .short (F.spot a').2)
    (fun a' => v a') (slotsAt s g .short (.x (F.spot a).1 e))
  fun
  | .attempt k => .attempt k ⟨fun _ => pos .short (F.spot a).2, fun _ => pos .short (F.spot a).2, fun c => F.lane (F.uAt (a, c)).2 .short⟩
      (fun V i => x (.inl i) fun a' => (V (F.name g a')).1 i) (fun V i => x (.inr i) fun a' => 2 * (V (F.name g a')).2 i)
      (fun key V c => mixed (ρ := .short) (fun z : F.Index × Fin 256 => z.1.val < n ∧ (F.uAt z).1 = (F.uAt (a, c)).1) (fun z => pos .short (F.base, (F.uAt z).2))
        (fun z => product (V (F.name g z.1)) key z.2) (slotsAt s g .short (.u (F.uAt (a, c)).1)) F.base) fun l => (y l).attempt k
  | .kit k => .kit k (F.lane (F.rhoAt a).2 .long) (fun V => mixed (ρ := .long) (fun a' : F.Index => a'.val < n ∧ (F.rhoAt a').1 = (F.rhoAt a).1)
      (fun a' => pos .long (F.base, (F.rhoAt a').2)) (fun a' => (V (F.name g a')).mask.val) (slotsAt s g .long (.rho (F.rhoAt a).1)) F.base) fun l => (y l).kit k
  | .coin k => .coin k fun l => (y l).coin k
/-- The points of list 4, moved so that its slots are those of t. The move vanishes on C'. -/
def moved (k : Public) (o : F.setting.Outs) (j : p.Party) : F.Entries :=
  let v (e : Entry) := F.toQ (slotsAt s g .res (.copy e) F.base); let Δ := k.2 - (k.1.2.app (fun i => v (.inl i)) + fun i => v (.inr i))
  let φ := lagrange (Sum.elim F.slotsQ.a F.ptsQ.x) (univ.disjSum C') (Sum.elim 1 0) (F.ptsQ.x j)
  { t i := (fourthList o k.1.2 j).t i + if F.κz ∣ i.val then
      ∑ ς, ∑ l : Fin (6 * 256) with l.val = i.val + ς.val, F.slotsQ.basis (F.zslot ς) (F.ptsQ.x j) * φ * Δ l else 0 }
end Values
/-- The masks of j, on the ranges of s + 4 + r and of ⟨c, s + 4⟩ + m where j is the first dealer outside C'. -/
def widened (j : p.Party) : PMF F.setting.Priv := do
  let a ← unif ((F.Keys × F.σ × F.bits.Lane → Fin (2 ^ 33 + 8)) × (Fin 12 → Fin (2 ^ 56 + 2 ^ 38))); let x ← masks
  let first (row : F.Keys ⊕ Fin 12) : Prop := (F.dealers row \ C').min = some j
  let r {V : Type} [NatCast V] (old : F.Masks V) : F.Masks V :=
    (fun i => if first (.inl i.1) ∧ i ∈ Set.range F.keyAt then (a.1 i).val else old.1 i, fun k => if first (.inr k) then (a.2 k).val else old.2 k)
  pure (r x.1, r x.2)

variable (F) in
/-- Code that calls H and the game on messages, beside oracles of its own: H', those of key generation and those of the messages. -/
abbrev Relay := Prog ((Bytes ⊕ Wire.Turn F.rings) ⊕ F.setting.Hash ⊕ F.Table ⊕ Wire.Table F.rings)
  (Two (Two (fun _ => Out) Wire.Turn.Reply) (Two (Hash.Ans _) (Two Table.Val Wire.Table.Val)))
def wired (x : Wire.Turn F.rings) : F.Relay x.Reply :=
  call (R := Two (Two (fun _ => Out) Wire.Turn.Reply) (Two (Hash.Ans _) (Two Table.Val Wire.Table.Val))) (.inl (.inr x))
/-- One call of the copy of the functionality. At the first pass on a first batch it changes the outputs. -/
def copied (k : Option Public) (c : F.setting.Both) (s : F.setting.Func) : F.Relay (Both.Ans _ c × F.setting.Func) :=
  let own {α : Type} (x : F.setting.Code α) : F.Relay α :=
    x.via fun z => call (R := Two (Two (fun _ => Out) Wire.Turn.Reply) (Two (Hash.Ans _) (Two Table.Val Wire.Table.Val))) (.inr (.inl z))
  match c with
  | .inl c => own (user C X.profile c s)
  | .inr (.pass i n e a y) => do
    let r ← own (adversary C C' (.pass i n e a y) s)
    match r.2.passed i n, ((s.joined i n).bind s.records).map (fun B => (B.x : F.Order × (p.Party → F.Dg) ⊕ Bytes)) with
    | some g, some (Sum.inl x) => pure (if s.made g = none ∧ x.1 = .first then ((), blanked C' r.2 g ((k.map (·.1.1)).getD 0)) else r)
    | _, _ => pure r
  | .inr c => own (adversary C C' c s)
/-- The code of the game, on this copy. It draws no noise here. -/
def played (dealer : Bool) (k : Option Public) (x : F.Turn F.setting.Adv) (s : F.Home × F.setting.Func) :
    F.Relay (x.Reply ℕ (Adv.Ans _) × F.Home × F.setting.Func) :=
  let R := Two (Two (fun _ => Out) (Wire.Turn.Reply (R := F.rings))) (Two (Hash.Ans F.setting) (Two (Table.Val (F := F)) (Wire.Table.Val (R := F.rings))))
  let last (o : F.setting.Outs) (j : p.Party) : F.Entries := match s.1.stage j, k with
    | .listed l .., some k => (l.second.map fun g => moved C' s.2 g k o j).getD {} | _, _ => {}
  (fun r => (r.1.1, r.1.2, r.2)) <$> (turn C C' N F.runPorts (if dealer then some default else none) ((k.map (·.1.2)).getD 0) (widened C') last (fun _ => pure 0) x s.1).serve (fun
    | .inl (.inl (.inl c)), t => copied C C' X k c t
    | .inl (.inl (.inr z)), t => (·, t) <$> call (R := R) (.inl (.inl z))
    | .inl (.inr z), t => (·, t) <$> call (R := R) (.inr (.inr (.inl z)))
    | .inr z, t => (·, t) <$> call (R := R) (.inr (.inr (.inr z)))) s.2
/-- One turn. Moves go to the game on messages. So do the items of a batch, which are drawn and held when a holder collects them, and the points of C' on the key. -/
def relayed (dealer : Bool) (k : Option Public) : (x : F.Turn F.setting.Adv) → F.Home × F.setting.Func →
    F.Relay (x.Reply ℕ (Adv.Ans _) × F.Home × F.setting.Func)
  | .key, s => pure (if dealer then k else none, { s.1 with desk := { s.1.desk with book := { s.1.desk.book with key := if dealer then k else s.1.desk.book.key } } }, s.2)
  | .share y r, s => do
    (if dealer ∧ s.1.desk.book.key ≠ none then wired (.share y) else pure () : F.Relay Unit)
    played C C' N X dealer k (.share y r) s
  | .move (.hash z), s => (·, s) <$> wired (.move (.hash z))
  | .move (.late (.plus κ l i)), s => (·, s) <$> wired (.move (.late (.plus κ l i)))
  | .move x, s => if s.1.desk.book.key = none then played C C' N X dealer k (.move x) s else (·, s) <$> wired (.move x)
  | .collect j n, s => do
    (match s.1.runs j n, s.2.passed j n, s.1.stage j with
    | some o, some g, .stored _ => do
      (o.items g).forM fun z => wired (.make z)
      (List.finRange F.most).forM fun a => ((o.items g).filter fun z => z ∈ [Item.attempt (F.name g a), .coin (F.name g a),
        .kit (F.name g a)]).forM fun z => wired (.hold j (namedFor s.2 g o (match o with | .attempts _ m | .kits _ m => m | _ => 0) a z))
    | _, _, _ => pure () : F.Relay Unit)
    played C C' N X dealer k (.collect j n) s
  | .take j a y, s => do
    let r ← played C C' N X dealer k (.take j a y) s
    (match s.1.stage j, r.2.1.stage j with
    | .listed l .., .stored _ => wired (.share fun c => keyOf (s.2.outs c l.first) (s.2.outs c (l.second.getD l.first)))
    | _, _ => pure () : F.Relay Unit)
    pure r
  | x, s => played C C' N X dealer k x s
/-- The adversary on messages over ideal batches. It asks for the key first. -/
def toWire (dealer : Bool) (P : F.Runner) : Wire.Player F.rings (Bytes × Sig) :=
  Prod.fst <$> aside (fun | .inl z => Hash.law _ z | .inr (.inl z) => z.law | .inr (.inr z) => z.law) do
    let k ← wired .key
    P.serve (fun
      | .inl z, s => (·, s) <$> call (R := Two (Two (fun _ => Out) Wire.Turn.Reply) (Two (Hash.Ans _) (Two Table.Val Wire.Table.Val))) (.inl (.inl z))
      | .inr x, s => relayed C C' N X dealer k x s) ({}, {})
end Frame

end LargeTables.Run
