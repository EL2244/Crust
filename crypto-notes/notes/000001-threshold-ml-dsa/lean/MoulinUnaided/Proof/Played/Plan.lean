import MoulinUnaided.Witness.WholePlay
import MoulinUnaided.Proof.Played.Walk
import MoulinUnaided.Proof.Joined.PathSign
import MoulinUnaided.Proof.EngineWitness.Path
import MoulinUnaided.Proof.Joined.Members
import MoulinUnaided.Proof.Keyed.Fine
/-! # The parts of the path through the whole game -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Played
open Common Common.Channels Moulin.Engine Classical Finset MoulinUnaided.Played
open MoulinUnaided.Engine.Witness (honestRun Plain)
variable {G : Setup} {F : Face G} {Γ : Suite G}

/-- Draws take any value that can occur, streams are `g` under the handles in `ok`, and the later game takes each entry, which is logged. -/
def top (g : Handle G × (Input G Piece Piece ⊕ PadInput G) → (Γ.Tag × Dealt) × Pad) (ok : Handle G → Prop) (y : F.T) :
    Host (Two (Top.Reply F) fun _ : Handle G × (Input G Piece Piece ⊕ PadInput G) => (Γ.Tag × Dealt) × Pad) (List (F.W × Outputs G))
  | .inl (.base _), _, _, _ => False
  | .inl (.draw exact l), s, z, s' => z ∈ (l.pmf exact).support ∧ s' = s
  | .inl (.enter v e), s, r, s' => r = some y ∧ s' = (v, e) :: s
  | .inr x, s, r, s' => ok x.1 ∧ r = g x ∧ s' = s
/-- The entry holds what the honest parties hold. -/
def Holds (D : Scene G) (a : Party G → Kept G) (out : Results) (e : Outputs G) : Prop := e.t = D.t ∧ e.told = out.told ∧
  (∀ j ∈ D.t.old \ G.C, e.shares j = out.held.map (D.share j (a j).σ) ∧ e.wide j = (a j).lo.2.2) ∧ ∀ j ∈ D.t.new \ G.C, e.given j = (a j).given
/-- Under any pads that cancel, a run under the honest coordinator can end in outputs that meet `P`. -/
def Ends (D : Scene G) (P : (Party G → Kept G) → Results → Prop) : Prop :=
  ∀ v : Party G → Body G → Fin 192 → Cell → Moulin.Fp, (∀ b, pos QK (∑ j ∈ D.t.old, padOf (v j b)) = 0) → ∃ a out,
    (fun j => if j ∈ D.t.old ∪ D.t.new then some (a j) else none) ∈
      (honestRun D 0 fun j => .mk (Engine.Witness.naming (v j) (do D.party j (← drawn j) : Steps G _).run)).support ∧
    (∀ j ∈ D.t.old, (a j).out = some out) ∧ P a out
/-- A party that receives no dealing is given nothing on real messages. -/
def trimmed (t : Task G) (j : Party G) (a : Kept G) : Kept G := if j ∈ t.new then a else { a with given := 0 }
/-- A session of the relay is a path of the network. `Idle w ts κ`: the state after sessions on the tasks `ts`, of which `κ` dealt. -/
def Plays : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G),
  ∃ Idle : Whole Γ → Set (Task G) → ℕ → Prop, Idle .init ∅ 0 ∧ ∀ g ok w ts κ (t : Task G) n P, let o := w.2.2.1.runs.length
    G.Ok → t.Ok → Idle w ts κ → t ∉ ts → (t.to.isSome → κ < G.R ∧ κ < L.tries) → o + #((t.old ∪ t.new) \ G.C) ≤ ρ.nb →
    w.2.1.matrices L s.W t = some s.W → (ρ.lay t).Fits t → Plain t (ρ.lay t) n →
    (∀ i ∈ (t.old ∪ t.new) \ G.C, ∀ j ∈ (t.old ∪ t.new) \ G.C, i < j → ok (keyOf (t, nonces t o) i j, i, j)) → Ends (scene ρ s t) P →
    ∃ a out e w' d told, (t.to = none → told = some out.told) ∧ P a out ∧ (∀ j ∈ t.old, (a j).out = some out) ∧ Holds (scene ρ s t) a out e ∧
      Idle w' (insert t ts) (κ + if t.to.isSome then 1 else 0) ∧ w'.2.2.1.runs.length = o + #((t.old ∪ t.new) \ G.C) ∧
      (∀ c ∈ t.to, w'.2.1.seeded (c, κ + 1) = some 0) ∧ ∀ (v : Piece → F.W) y log, Walk (top g ok y)
        ((session Φ t o s ρ (n + 7) v).serve (lines Φ ρ L s) w) log
        ((some y, fun j => if j ∈ (t.old ∪ t.new) ∩ G.C then some (trimmed t j (a j)) else none, d, told), w') ((v d, e) :: log)
end MoulinUnaided.EngineWire.Played

namespace MoulinUnaided.OneKey.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Moulin.Engine (Crs Tossed scene)
open EngineWire.Played (Ends Holds)
open IdealSigner (Oracle)
open Middle (Table)
open _root_.MoulinUnaided.Keyed (Fine sig)
open _root_.MoulinUnaided.Joined.Path (Tried upto)

/-- The values of key generation, with the matrix and the key. -/
structure Draw extends Keying where (A : Mat) (s : Pair)
def keyOn (x : Draw) : Key := keyOf x.sd (maskedImage x.A x.s x.κ)
/-- The shares of the three parties sum to the values of `x`. -/
structure Keyed (f : ℕ → Fetched) (me : Fetched) (x : Draw) : Prop where
  sum : (f 0).keying + (f 1).keying + me.keying = (0, 0, (x.total x.s).2.2)
  key : x.M = authOf x.s x.M.2.1
  wide : ∀ i ≤ 1, (f i).wide = 0 ∧ (f i).dealt = (x.M, 0)
  own : me.wide = 0 ∧ me.dealt.2 = 0
abbrev bat (x : Draw) (old : ℕ) : Task := .batch old ⟨keyOn x, com⟩ {0, 1} .small
/-- What the two sessions of the engine hand to the parties, on the string `str` that gives the key `s`. -/
def Values (str : Crs G₃) (s : Pair) : Prop :=
  Ends (scene (rules 4) str made) (fun a out => ∀ e, Holds (scene (rules 4) str made) a out e → ∀ (v : Entry) A,
    ∃ f ∈ (handed v (Engine.honestPart e)).support, ∃ x, Keyed f (mine str (some (a 2))) ⟨x, A, s⟩) ∧
  ∀ old, Ends (scene (rules 4) str (loaded old)) fun a out => ∀ e, Holds (scene (rules 4) str (loaded old)) a out e → ∀ x sid,
    Live (loaded old) (Layout.unlisted e.told) 0 ∧ ∃ g ∈ (handed ⟨sid, keyOn x, 0, 0⟩ (Engine.honestPart e)).support,
      (g 0).pub 0 = pubOf (loaded old) (Layout.unlisted e.told) 0 ∧ ∃ X, Tried g X

variable (T : Tools G₃)
abbrev Cfg := Config (Wired T)
variable {T}
/-- How the game answers a move of the relay. -/
def host (x : Move (Real (closed caps T limits 4) T.suite)) (c : Cfg T) : Prog (Opened T) (Opened.Ans T) (x.Reply × Cfg T) :=
  ((up x).via (carry (τ := τ))).serve (model T).answer c
variable (T) in
/-- The table of the oracles, the streams on the path, and the handles under which they may be read. -/
structure Streams where
  (tab : Table)
  (g : EngineWire.Handle G₃ × Early G₃ → (Octets 32 × Engine.Dealt) × EngineWire.Pad) (ok : EngineWire.Handle G₃ → Prop)
  (fl : T.suite.Handle × T.suite.Input → T.suite.Stream) (ok' : T.suite.Handle → Prop)
variable (σ : Streams T)
def rel : Host (Opened.Ans T) Unit
  | .inl (.inl z), _, r, _ => r = σ.tab z
  | .inl (.inr y), _, r, _ => σ.ok y.1 ∧ r = σ.g y
  | .inr y, _, r, _ => σ.ok' y.1 ∧ r = σ.fl y
def Can {α : Type} (p : Moves T α) (c : Cfg T) (P : α → Cfg T → Prop) : Prop := ∃ a c', Walk (rel σ) (p.serve host c) () (a, c') () ∧ P a c'
/-- The same for a relay that may stop, and does not. -/
def Gets {α : Type} (p : Net T α) (c : Cfg T) (P : α → Cfg T → Prop) : Prop := Can σ p.run c fun r c' => ∃ a, r = some a ∧ P a c'
/-- The log: party 2 is corrupt, party `i` started the runs below `k i` on the commands `cmd`, and the notes. -/
structure Told (cmd : ℕ → Command τ) (w : Log (Wired T)) (k : ℕ → ℕ) (notes : List (ℕ × ℕ × Note τ)) : Prop where
  corrupt : w.Corrupt = (· = 2)
  started : ∀ i n t, w.Started i n t ↔ n < k i ∧ t = cmd n
  noted : ∀ i n y, w.Noted i n y ↔ (i, n, y) ∈ notes
def cmd (x : Draw) (old sid : ℕ) (msg : Bytes) : ℕ → Command τ
  | 0 => .keygen com (.keygen old) | 1 => .other (.batch sid old {0, 1} .small) | 2 => .sign (request (keyOn x) sid msg)
  | _ => .coordinate (request (keyOn x) sid msg)
/-- The part of the goal that reads the messages, where both signers sign in their run 2. -/
abbrev Tied (c : Cfg T) (p : Session τ) (r : Request τ) : Prop :=
  Witness.Built c.log (·, .none) (fun i => (c.state i).1.1) (fun _ _ _ => Witness.padded c.log id (fun _ => 2) r) 0 p r
/-- The shares that the batch `sid` read give `s₁`. -/
def Shared (c : Cfg T) (sid : ℕ) (s : Pair) : Prop :=
  ∃ b ∈ (c.state 0).1.1.loaded sid, ∑ i ∈ ({0, 1} : Finset ℕ), b.task.weight Fq i • (c.state i).1.1.sq b.old = modq s.1
/-- The later rounds are paths of the game. `Mid` says what the parties and the table of commitments hold between the two sessions. -/
def Later : Prop := ∀ (T : Tools G₃) (σ : Streams T) old, ∃ Mid : (ℕ → Fetched) → Draw → (ℕ → (Wired T).State) → T.suite.Net → Prop,
  (∀ (c : Cfg T) f me (x : Draw) u b live coins N msg p, Fine σ.tab x.A x.s msg p → (∀ cmd, Told cmd c.log (upto 0) []) → c.state = (fun _ => ((.init, ∅), .init _)) →
    c.shared = ((u, (b, live), coins), .init _, ()) → Keyed f me x → b.named old = some (.keygen com, N) → b.drawn old = some f →
    b.fetched = ∅ → σ.ok' ((old, .keygen com), 0, 1) → Gets σ (keygen old me) c fun key c' => key = keyOn x ∧
      (∀ sid msg, Told (cmd x old sid msg) c'.log (upto 1) [(1, 0, .key key), (0, 0, .key key)]) ∧ Mid f x c'.state c'.shared.2.1 ∧
      c'.shared.1 = (u, ((b.give 0 old false f).give 1 old false f, live), coins)) ∧
  ∀ (c : Cfg T) f me (x : Draw) g X sid msg notes u b live coins N p, Fine σ.tab x.A x.s msg p → sid ≠ old → Told (cmd x old sid msg) c.log (upto 1) notes →
    Mid f x c.state c.shared.2.1 → c.shared.1 = (u, (b, live), coins) → Keyed f me x → Tried g X → live sid 0 →
    b.named sid = some (bat x old, N) → b.drawn sid = some g → (∀ i, (i, sid, false) ∉ b.fetched) → σ.ok' ((sid, bat x old), 0, 1) →
    (∀ y, (0, 3, y) ∉ notes) → Gets σ (sign (keyOn x) old sid ((g 0).pub 0) msg) c fun _ c' => Told (cmd x old sid msg) c'.log
      (update (upto 3) 0 4) ((0, 3, .signature (sig x.A x.s p)) :: (1, 2, .release []) :: (0, 2, .release []) :: notes) ∧
      Tied c' ⟨⟨keyOn x, com⟩, 0, 3⟩ (request (keyOn x) sid msg) ∧ Shared c' sid x.s
end MoulinUnaided.OneKey.Played
