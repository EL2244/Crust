import Graupel.Keygen.Quantum.Statement.Game
import Graupel.Keygen.Quantum.Statement.Late
/-! # The game, the reductions and the solvers of all rounds as layers

Each layer repeats the steps of a definition of Links or of MoulinUnaided.Statement.Crossed around the adversary, on the same hosts. A
translation of calls is written out again only where it has no name there. The claims of Claim say that the runs agree. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Solvers
open Classical Finset Function Common Common.Threshold Common.Channels Links MoulinUnaided

/-! ## Keys of pairs -/
section
open Crossed (stream judge marking)
open KeyChain (Plan siding)
variable {I O K₀ K X Y Z α : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → π.Id) [Inhabited Y]
/-- The answers to a program that reads streams. -/
abbrev Streams (π : Plan) (κ : Capsule K₀) (σ : Slots) (RO : O → Type) (Z K Y : Type) := Two (Two RO (Crossed.Asks.Ans π κ σ Z K)) fun _ : Bool × π.H => Y
/-- The steps of gated. -/
def gated : Layer I (Streams π κ σ RO Z K Y) Prop I (Two (Two RO (Channels.Public.Ans κ σ K (X := Z))) fun _ : Crossed.Use π κ σ => Y) Prop :=
  behind (Crossed.gate party) (fun _ => none, False) fun r => r.1 ∧ ¬ r.2.2
variable [AddCommGroup K] [Fintype K] [Fintype Y] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X)
/-- The steps of Crossed.real. -/
def keys : Layer Unit (Streams π κ σ RO Z K Y) Prop Unit RO Prop :=
  (gated party).comp <| relayed (fun _ => sample (drawAll (κ := κ) (σ := σ))) (fun _ => ()) fun (keys, cap) => fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) => pure (stream F hashed (F₀ (cap p.slot).2 (.inr (.inr (π.origin s, b, p.both))) +
        F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (π.origin s, !b, p.both)))) s stored x)
/-- The steps of Crossed.network. -/
def network : Layer Unit (Streams π κ σ RO Z K Y) Prop
    (Fin σ.U → κ.EK) (Two RO (Exchange.Ans κ σ K (X := KeyChain.Context π κ σ Z))) Prop :=
  (gated party).comp <| relayed pure (fun _ => ()) fun ek => fun
    | .inl (.inl y) => .ask (.inl y) .ret
    | .inl (.inr .keys) => pure ek
    | .inl (.inr (.send a)) => .ask (.inr (.send a)) .ret
    | .inl (.inr (.half j c z)) => .ask (.inr (.half j c (.inl (z, j, c)))) .ret
    | .inr ((s, b), p, stored, x) => .ask (.inr (.half (σ.host p.slot) (p.from b) (.inr (π.origin s, b, p.both)))) fun k =>
        .ask (.inr (.half p.host (p.from !b) (.inr (π.origin s, !b, p.both)))) fun k' => .ret (stream F hashed (k + k') s stored x)
/-- The steps of sided. -/
def sided {Q : Type} {R : Q → Type} : Layer I (Two (Two RO (Channels.Public.Ans κ σ K (X := Z))) R) α I (Two RO R) α :=
  hosted (fun i => (i, ·) <$> sample drawAll) (·.1) (fun y => siding F₀ y.2) (fun _ => none) Prod.fst
/-- The steps of toSession. -/
def toSession : Layer Unit (Streams π κ σ RO Z K Y) Prop
    Unit (Two RO fun _ : Crossed.Key π κ × (X ⊕ π.Lab) => Y × K) Prop := ((gated party).comp (sided F₀)).comp <| renamed fun
  | .inl y => .ask (.inl y) .ret
  | .inr ((s, _), p, false, x) => .ask (.inr ((π.origin s, p.both), .inl (hashed x))) fun r => .ret r.1
  | .inr ((s, _), p, true, x) => .ask (.inr ((π.origin s, p.both), .inr (π.label s))) fun r => .ret (F r.2 (.inl (hashed x))).1
/-- The steps of toStored. -/
def toStored : Layer Unit (Streams π κ σ RO Z K Y) Prop
    Unit (Two RO fun _ : (Crossed.Key π κ × π.Lab) × (X ⊕ π.Lab) => Y × K) Prop := (((gated party).comp (sided F₀)).comp <| renamed fun
  | .inl y => .ask (.inl (.inl y)) .ret
  | .inr ((s, _), p, false, x) => .ask (.inr ((π.origin s, p.both), hashed x)) .ret
  | .inr ((s, _), p, true, x) => .ask (.inl (.inr (((π.origin s, p.both), π.label s), .inl (hashed x)))) fun r => .ret r.1).comp
  (holding fun _ : Crossed.Key π κ × X => unif Y)
/-- The steps of judged, apart and toClash, and then a map f of the two inputs. -/
def toClash (x₀ : π.H) (f : π.H × π.H → α) : Layer Unit (Streams π κ σ RO Z K Y) Prop Unit RO α :=
  (((behind (judge party) (fun _ => none) Prod.fst).comp (sided F₀)).comp
    (behind marking ⟨fun _ => False, fun _ => False, False⟩ fun r => r.1 ∧ ¬ r.2.late)).comp <|
  behind (keeps fun _ => unif Y) (fun _ => none) fun r => let Met (x : π.H) := ∃ b, r.2 (b, x) ≠ none
    f (if h : ∃ y : π.H × π.H, Met y.1 ∧ Met y.2 ∧ y.1 ≠ y.2 ∧ hashed y.1 = hashed y.2 then h.choose else (x₀, x₀))
end
section
variable {O K Y X : Type} {RO : O → Type} {κ : Capsule K} {σ : Slots} [AddCommGroup Y] [Fintype Y] [Fintype K] [Inhabited K]
  (F : K → Half κ σ X → Y)
/-- The steps of toCca. -/
def toCca (a : Fin σ.n) : Layer (Fin σ.U → κ.EK) (Two RO (Exchange.Ans κ σ Y (X := X))) Prop
    (κ.EK × κ.CT × K) (Two RO fun _ : κ.CT => Option K) Prop :=
  relayed (fun w => do
      let keys ← sample (each σ.U fun _ => κ.keygen); let ek := update (fun j => (keys j).1) (σ.host a) w.1
      pure (w, keys, ek, ← sample (each σ.n fun s => κ.encaps (ek (σ.host s))), ← sample (unif (Fin σ.n → K))))
    (·.2.2.1) fun (w, keys, _, cap, u) => let ct := update (fun s => (cap s).1) a w.2.1
      let mine (s) (x) := pure (F (if s < a then u s else if s = a then w.2.2 else (cap s).2) x)
      exchange ct (fun y => .ask (.inl y) .ret) mine (spared F ct mine fun j c =>
        if j = σ.host a then .ask (.inr c) fun r => .ret (r.getD default) else pure (κ.decaps (keys j).2 c))
/-- The steps of toPrfOfSlots. -/
def toSlots : Layer (Fin σ.U → κ.EK) (Two RO (Exchange.Ans κ σ Y (X := X))) Prop Unit (Two RO fun _ : Fin σ.n × Half κ σ X => Y) Prop :=
  relayed (fun _ => sample drawAll) (fun y j => (y.1 j).1) fun (keys, cap) => let mine (s) (x) := .ask (.inr (s, x)) .ret
    exchange (fun s => (cap s).1) (fun y => .ask (.inl y) .ret) mine (spared F (fun s => (cap s).1) mine fun j c => pure (κ.decaps (keys j).2 c))
end

/-! ## Keys of coins -/
section
variable {Λ : Tools} {O : Type} {RO : O → Type}
/-- The steps of rooted. -/
def rooted : Layer Unit (Two RO fun _ : Λ.Drawn Λ.Hist => Coins) Prop Unit (Two RO fun _ : Party × (Digest × Digest × Fin 3 ⊕ CoinInput) => Coins) Prop :=
  let key (s : Λ.Name) (i : Party) (a : Fin 3) (f : Digest → Coins) := Prog.ask (.inr (s, i)) fun st =>
    .ask (.inl (.inr (i, .inl (st, Λ.sid s, a)))) fun y => .ret (f y.2.2.1)
  (renamed fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.masks s i) => key s i 0 (Λ.own · .masks)
    | .inr (.errors s i h) => key s i 1 fun k => Λ.own (Λ.own k (.errorKey (Λ.digest h))).2.2.1 .errors
    | .inr (.opening s i h x) => key s i 2 (Λ.own · (.opening (Λ.digest h) x))
    | .inr (.coinKey i h x) => .ask (.inl (.inr (i, .inr (.coinKey (Λ.digest h) x)))) .ret).comp (holding fun _ : Λ.Name × Party => unif Digest)
/-- The steps of toRuns. -/
def toRuns : Layer Unit (Two RO fun _ : Λ.Drawn Λ.Hist => Coins) Prop Unit (Two RO fun _ : Owned Λ × CoinInput => Coins) Prop :=
  (renamed fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.coinKey i h x) => .ask (.inr (.coinKey i (Λ.digest h) x)) .ret
    | .inr y => (drawing y.hashed).via fun z => .ask (.inl z) .ret).comp (holding fun _ : Λ.Drawn Digest => unif Coins)
/-- The steps of Drawer.reader. -/
def reader : Layer Unit (Two RO fun _ : Λ.Drawn Λ.Hist => Coins) Prop Unit (Two RO (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))) Prop :=
  renamed fun | .inl z => .ask (.inl z) .ret | .inr y => .ask (.inr (.inr y)) .ret
/-- The steps of toErrors. -/
def toErrors : Layer Unit (Two RO (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))) Prop
    Unit (Two RO fun _ : (Λ.Name × Party × Digest) × CoinInput => Coins) Prop :=
  ((renamed fun y => hashing (call y)).comp <| renamed fun
    | .inl y => .ask (.inl (.inl y)) .ret
    | .inr (.inl y) => .ask (.inr (.inl y)) .ret
    | .inr (.inr (.errors s i dg)) => .ask (.inl (.inr ((s, i, dg), .errors))) .ret
    | .inr (.inr y) => .ask (.inr (.inr y)) .ret).comp (holding (Tools.Secret.dist Λ))
/-- The steps of toHash. -/
def toHash : Layer Unit (Two RO (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))) Prop
    Unit RO ((Λ.Name ⊕ Digest × (Λ.Past ⊕ Links.Part)) × (Λ.Name ⊕ Digest × (Λ.Past ⊕ Links.Part))) :=
  behind (keeps (Tools.Secret.dist Λ)) (fun _ => none) fun r => let Met (h : Λ.Hist) := ∃ x, r.2 x ≠ none ∧ Reads h x
    if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2 then
      parting Λ.hash e.choose.1.1 e.choose.2.1 e.choose.1.2 e.choose.2.2 else (.inl default, .inl default)
end

/-! ## The game and the reductions -/
open Whole MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) (L : Limits) (n : ℕ) {X K₀ : Type} (RX : X → Type)
/-- The game before its calls are named anew. -/
def code : _root_.Quantum.Code ((J.face loads F Q).I × Crs (Program.setup T N C R)) (Two (Asking (J.face loads F Q) J.engine) RX) (Forgery types) Unit
    (Two (Own.Later J loads F Q).V (Two (Two RX (Game.Hashing.Ans J.engine)) fun _ : EngineWire.Read (Program.setup T N C R) => Wide.Ans J.engine)) Prop where
  σ := Crs (Program.setup T N C R) × Own.State J loads F Q
  first _ := (fun s => (((), s), s, (Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none)) <$> constants
  host x u := (fun r => (r.1, u.1, r.2)) <$> Game.host J loads F Q L n u.1 x u.2
  last a u := (· = true) <$> ((Own.Later J loads F Q).last a u.2.1.2).via fun y => .ask (.inl y) .ret
variable {J loads F Q RX} in
/-- The new names of the calls. -/
def outward : (y : (Own.Later J loads F Q).Z ⊕ (X ⊕ Game.Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R)) →
    Prog ((Game.Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two (Game.Outer.Ans J) RX) fun _ => Broad)
      (Two (Own.Later J loads F Q).V (Two (Two RX (Game.Hashing.Ans J.engine)) fun _ => Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl (.inl z)))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl (.inl z)) => .ask (.inl (.inr z)) .ret
  | .inr (.inl (.inr (.inl y))) => .ask (.inl (.inl (.inl (.inr y)))) fun v => .ret (Game.Raw.value y v)
  | .inr (.inl (.inr (.inr y))) => Early.part (fun x => .ask (.inl (.inl (.inl (.inr x)))) fun v => .ret (Game.Raw.value x v)) y
  | .inr (.inr y) => .ask (.inr (y.1 = some (Cut.session y.2).2.2, .inl y.2)) fun r => .ret r.1
/-- The steps of Game.reading. -/
def reading := (coded (code J loads F Q L n RX)).comp (renamed outward)
/-- The steps of Own.passed and of kept. -/
def kept : Layer ((J.face loads F Q).I × Crs (Program.setup T N C R)) (Two (Asking (J.face loads F Q) J.engine) RX) (Forgery types)
    ((J.face loads F Q).I × Crs (Program.setup T N C R)) (Two (Asking (J.face loads F Q) J.engine) RX) (Forgery types) :=
  (behind Own.passing ⟨.init J, fun _ => none, fun _ => False, fun _ => False⟩ Prod.fst).comp <| behind (fun
    | .inl x, b => (keeping J loads F Q x b).via fun z => .ask (.inl z) .ret
    | .inr z, b => .ask (.inr z) fun r => .ret (r, b)) (.init J) Prod.fst
variable {J} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key)
/-- The steps of Game.real. -/
def real := (reading J loads F Q L n _).comp (keys party (OnKem.half party G) J.prf J.flat)
/-- **The game**: the steps of derived around those of Game.real. The strings of runs are its private oracles. -/
def game (Φ : Rooted J.late) := ((real loads F Q L n party G).comp rooted).comp (behind (underKeys Φ.F) (fun _ => none) Prod.fst)
/-- The steps of Game.finder. -/
def finder := (reading J loads F Q L n _).comp <| toClash party (OnKem.half party G) J.flat (.inr (0, 0, .stored J.late.neN.default))
  fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2 then h.choose
    else (.inr closingReply, .inr closingReply)
/-- The steps of OnKem.alone after those of Own.passed. -/
def left := ((((kept J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)).comp <|
    renamed fun | .inl x => .ask (.inl (.inl x)) .ret | .inr z => .ask (.inl (.inr z)) .ret).comp
  (behind (Crossed.judge (Y := Unit) party) (fun _ => none) Prod.fst)).comp <| renamed fun
    | .inl z => .ask (.inl z) .ret | .inr (.inl s) => .ask (.inr s) .ret | .inr (.inr _) => pure ()).comp
  (sided (R := fun _ : Crossed.Side J.plan => Unit) (OnKem.half party G))
/-- **Down to the engine's network.** -/
def compiled := (((left loads F Q party G).comp (behind relabel (fun _ => False) Prod.fst)).comp (Early.guarding J.wider)).comp
  (Early.compiler _ _ J.engine L)
/-- **Down to ideal channels**, for the guess g of the session. -/
def lowered (g : ℕ) := ((((compiled loads F Q L party G).comp
  (Engine.Shared.simulator (naming L (Program.setup T N C R)) (Program.rules T N C R n))).comp
  (behind (Program.translator (many J.late T N C loads F Q) T N C R) [] Prod.fst)).comp (Late.guesser J.late T N C loads F Q g)).comp
  (Late.simulator J.late T N C F)
end Graupel.Keygen.Quantum.Solvers
