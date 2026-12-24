import Graupel.Keygen.Joins.Statement.Engine
import Graupel.Keygen.Links.Statement.Many
/-! # Rounds 23 to 32 on real messages, followed by any later game

The parties' steps, the key store and the limits are those of Graupel.Keygen.Links.Statement.Wire, and the terms are those of Claim in
the same folder. A store hands on the party's history as the origin of its handle. The simulator is that of Links.Statement.Simulator,
which here also names this history with each reply. The solvers of the terms run the later game and decide its goal, and Solvers counts
their calls. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided (Bits shareBits)
open Common.Channels (prfMany)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α)

/-! ## The game -/
/-- A move of the later game, a call of an oracle, of a stream or of G, and an order to a party in key generation. -/
abbrev Call := F.Q ⊕ (Oracle ⊕ Stream) ⊕ (Digest × Party × Digest) ⊕ Party × Order Λ
abbrev Call.Ans : Call Λ F → Type
  | .inl x => F.R x | .inr (.inl z) => Two Oracle.Ans Stream.Ans z | .inr (.inr (.inl _)) => Vow | .inr (.inr (.inr _)) => Option Message
/-- The parties in key generation, the record of formed shares and the state of the later game. -/
abbrev Floor := (Party → Seat Λ) × Formed × F.S
variable {Λ} in
/-- The share that a party forms from its view and its points. -/
def stake (s : Seat Λ) : RQ := coefficientElement fun k => s.view.opened (.ok k) + s.points.1 k
/-- The answers, over the key store. A party forms its share when it sends in round 29. -/
def front : (x : Call Λ F) → Floor Λ F → Steps Λ (x.Ans × Floor Λ F)
  | .inl x, (s, f, g) => (fun r => (r.1, s, f, r.2)) <$> onOracles Λ (F.answer x g)
  | .inr (.inl z), u => .ask (.inl z) fun r => .ret (r, u)
  | .inr (.inr (.inl x)), u => (·, u) <$> prim (.G x)
  | .inr (.inr (.inr (i, o))), (s, f, g) => if i ∉ honest N C then pure (none, s, f, g) else
      (fun y => let b := y.2.2; (y.1, update s i b, if (s i).round = 28 ∧ b.round = 29 then update f i (stake b) else f,
        y.2.1.elim g fun p => F.store ⟨p, f, b.hist⟩ g)) <$> (s i).step T N loads o
/-- **Key generation on real messages followed by F**, as a protocol over the engine, on a random function for the secret streams. -/
def wire : Host α where
  S := Floor Λ F × Ring Λ
  Z := Public ⊕ Λ.Secret Λ.Name Λ.Hist
  Q := Call Λ F
  I := Unit
  V := Two Public.Ans (Tools.Secret.Ans Λ)
  R := Call.Ans Λ F
  ν | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z
  init := pure ((), (Seat.blank, fun _ => none, F.init), ⟨default, 0, fun _ => none⟩)
  enter h s := pure ((fun i => { s.1.1 i with held := h i, round := 22 }, s.1.2), s.2)
  answer x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front Λ T N C loads F x s.1).serve (below Λ N C) s.2
  last a s := ((∃ i, (s.1.1 i).round = 32) ∧ ·) <$> (F.last a s.1.2.2).via fun x => .ask (.inl (.inl (.inl x))) .ret
abbrev Adversary := (wire Λ T N C loads F).Adversary

/-! ## The simulator -/
variable {Λ}
/-- Programs that move in the game of Engine. -/
abbrev Moves := Prog (Whole.Joins.Call F ⊕ Names) (Tamper.Named (Whole.Joins.Call.Ans F) Names)
/-- Runs channel code on the tables, with the oracles of that game. -/
def running {β : Type} (p : Steps Λ β) (t : Tables Λ) : Moves F (β × Tables Λ) := p.serve (fun
  | .inl z, t => .ask (.inl (.inr (.inl z))) fun r => .ret (r, t)
  | .inr x, t => Tables.answer C x t) t
/-- The real message of party b in round ι, from its message m on ideal channels. -/
def dress (b : Seat Λ) (ι : ℕ) (m : Whole.Message) (t : Tables Λ) : Moves F (Message × Seat Λ × Tables Λ) :=
  let b := { b with round := ι }; let i := b.me; let h := b.hist
  let tagged (e : Echoed) (y : Message) (b : Seat Λ) (t : Tables Λ) :=
    (fun r => ({ y with tags := r.1 }, b, r.2)) <$> running C F (b.tagsTo N e) t
  match ι with
  | 24 => let sealed (j : Party) := if i.val < T ∧ Peer N i j ∧ j ∉ follows T N i then
        if j ∈ C then m.points j + (t.known i j (i, j, .encrypt h.1 h)).2.1 else t.sealed i j else 0
    pure ({ rows := m.rows, sealed }, b, t)
  | 30 => do let c ← sample (unif Vow); tagged (.vow c) { vow := c } { b with vow := c } t
  | 31 => do
    let r ← sample (unif Digest); let x := shareBits (m.padded + t.sides N C i 31 (h.1, h.2.tail)).2.2.2
    tagged (.opening r) { opening := r } { b with opening := r } { t with com := update t.com (Λ.sid h.1, i, r) (b.vow.1, b.vow.2 - x) }
  | _ => do
    let u ← if t.Split N C i ι h then sample (unif Padded) else pure 0
    let y : Message := { padded := used ι (m.padded + u + t.sides N C i ι h), shown := m.shown, list := m.list }
    let t := { t with said := update t.said ι (update (t.said ι) i (t.names i, h)) }
    if ι = 28 then tagged .weights y b t else pure (y, b, t)
/-- One order to party i. -/
def relay (i : Party) (o : Order Λ) (s : Party → Seat Λ) (t : Tables Λ) : Moves F (Option Message × Seat Λ × Tables Λ) :=
  let b := s i; let send (r : Reply) (h : Λ.Hist) : Moves F (Option Whole.Message) := .ask (.inl (.inr (.inr (i, r, h)))) .ret
  let dressed (b : Seat Λ) (t : Tables Λ) (m : Option Whole.Message) := m.elim (pure (none, { b with round := 0 }, t)) fun m =>
    (fun y => (some y.1, y.2)) <$> dress T N C F b (b.round + 1) m t
  match o with
  | .begin name past names keys => if b.round ≠ 22 then pure (none, b, t) else do
      dressed { b with hist := (name, past.map .inl) } { t with names := update t.names i names, keys := update t.keys i keys }
        (← send .begin b.hist)
  | .reply p sealed tags => let p := p.cut N
    match b.view.take b.round (p.reply 0 0 0 0 0) with
    | none => pure (none, b, t)
    | some next => do
      let (ok, t) ← running C F (b.hear N tags p) t
      if ¬ ok then pure (none, { b with round := 0 }, t) else
      let (v, t) ← running C F (next.via fun z => .ask (.inl z) .ret) t
      let b := b.after p sealed v
      let m ← send (t.told T N C s b p) b.hist
      if b.round = 31 then (fun r => (some { tags := r.1 }, { b with round := 32 }, r.2)) <$> running C F (b.tagsTo N (.stored b.group)) t
      else dressed b t m
/-- How the simulator answers a move of the real game. -/
def simulated : (x : Call Λ F ⊕ Names) → Desk Λ → Moves F (Tamper.Named (Call.Ans Λ F) Names x × Desk Λ)
  | .inr σ, (named, s, t) => .ask (.inr σ) fun _ => .ret ((), true, if named then s else fun i => { s i with round := 22 }, t)
  | .inl (.inl x), d => .ask (.inl (.inl x)) fun r => .ret (r, d)
  | .inl (.inr (.inl z)), d => .ask (.inl (.inr (.inl z))) fun r => .ret (r, d)
  | .inl (.inr (.inr (.inl x))), (named, s, t) => (fun r => (r.1, named, s, r.2)) <$> Tables.answer C (.G x) t
  | .inl (.inr (.inr (.inr (i, o)))), (named, s, t) => if i ∉ honest N C then pure (none, named, s, t) else
      (fun y => (y.1, named, update s i y.2.1, y.2.2)) <$> relay T N C F i o s t
/-- **The simulator.** -/
def simulate {loads : Table → Prop} (A : Adversary Λ T N C loads F) : Whole.Joins.Adversary T N C loads F := fun _ => do
  let sealed ← sample (unif _)
  Prod.fst <$> (A ()).serve (simulated T N C F)
    (false, Seat.blank, ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)

/-! ## The claims -/
variable {T N C loads F} (A : Adversary Λ T N C loads F)
/-- The real game with the secret streams left open. -/
def opened : Reader Λ Λ.Name Λ.Hist Public.Ans Prop := (wire Λ T N C loads F).game N C A
/-- **The chance of a win on real messages**, under uniform keys. -/
def forgery : ℝ := keyed (opened A) (.random Public.dist)
/-- The advantages against the PRF and the hash of key generation. -/
def keyTerms : ℝ := prfMany (.random Public.dist) Λ.pair (toPair (opened A)) + coinTerms (opened A) (.random Public.dist)
/-- The calls of oracles and streams, the calls of G, and all other moves. -/
def isOracle : Call Λ F ⊕ Names → Bool | .inl (.inl x) => F.isOracle x | .inl (.inr (.inl _)) => true | _ => false
def isHash : Call Λ F ⊕ Names → Bool | .inl (.inr (.inr (.inl _))) => true | _ => false
def isMessage (x : Call Λ F ⊕ Names) : Bool := !isOracle x && !isHash x
def Counted (qH q M : ℕ) : Prop := Law.Calls isOracle (A ()) qH ∧ Law.Calls isHash (A ()) q ∧ Law.Calls isMessage (A ()) M
abbrev Always (p : ∀ (Λ : Tools) T N C loads (α : Type) (F : After Λ.Hist α), Adversary Λ T N C loads F → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ Λ T N C loads α F A qH q M, Counted A qH q M → p Λ T N C loads α F A qH q M
/-- **On a random function, a win on real messages is a win on ideal channels**, but for the guesses. -/
def OnRandom : Prop := Always fun Λ T N C loads _ F A _ q M => T ≤ N → N ≤ 128 →
  (wire Λ T N C loads F).chance N C A ≤ Whole.Joins.forge T N C loads F (simulate T N C F A) + guesses q M
/-- **Calls of the simulator.** -/
def Costs : Prop := Always fun _ T N C loads _ F A qH _ M => Whole.Joins.Counted T N C loads F (simulate T N C F A) (qH + 3 * M) M
/-- **Under keys, down to the ideal key generation.** -/
def ToIdeal : Prop := Always fun _ T N C loads _ F A qH q M => T ≤ N → N ≤ 128 → #C < T →
  forgery A ≤ checks (qH + 4 * M) + price (Ideal.chance T N C F (Whole.Joins.tied T N C loads F (simulate T N C F A))) + guesses q M + keyTerms A
end Graupel.Keygen.Links.Joins
