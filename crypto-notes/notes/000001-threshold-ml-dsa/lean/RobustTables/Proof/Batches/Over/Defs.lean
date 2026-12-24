import RobustTables.Statement.Batches.Translator
import RobustTables.Proof.Batches.Program.Values
import MoulinTables.Proof.Engine.LawTouch
import MoulinTables.Proof.Engine.Touch.Law

/-! # From the functionality to ideal batches: both games under fixed oracles -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α : Type}

/-! ## Fixed oracles -/
variable (Y) in
/-- The oracles of the holders with the hash of the signature. -/
abbrev Cells := ((Bytes ⊕ Table F.R) ⊕ Y.firm.After) ⊕ Y.firm.Ahead
abbrev Cells.Val : Cells Y → Type := Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val
variable (Y) in
abbrev Ora := (z : Cells Y) → z.Val
namespace Ora
variable (g : Ora Y)
def H (z : Bytes) : Out := g (.inl (.inl (.inl z)))
def coinKeys (n : Name) : CoinKeys F.R := g (.inl (.inl (.inr (.coinKeys n))))
def kitKeys (n : Name) : KitKeys F.R := g (.inl (.inl (.inr (.kitKeys n))))
def early (z : Y.firm.Early) : z.Val := g (.inr (.inl z))
def keys (a : Name) : Y.firm.Keys := g (.inr (.inr a))
end Ora
variable (E) in
/-- The hashes of batches. -/
abbrev Hashes := (z : (F.setting C C').Hash ⊕ E.Hash) → Two (Setting.Hash.Ans (F.setting C C')) (fun _ => F.Dg) z
variable (Y E) in
/-- Functions in place of all oracles of both games. -/
structure Fns where
  hash : Hashes E
  (left right : Ora Y)
  hidden : Name → Fin 256 → Short
  own : (z : Y.firm.Early) → z.Val
/-- The cells in which the two games may differ. -/
def Apart : Cells Y → Prop
  | .inl (.inl (.inr (.coinKeys _))) | .inl (.inl (.inr (.kitKeys _))) | .inr (.inl (.leaf ..)) | .inr (.inl (.root ..)) => True
  | _ => False
/-- The games share all other cells, and the translator answers leaves and roots from the cells of the holders. -/
structure Shared (g : Fns Y E) : Prop where
  same : ∀ z, ¬ Apart z → g.left z = g.right z
  leaf : ∀ a j s m, g.own (.leaf a j s m) = g.left.early (.leaf a j s m)
  root : ∀ b j l, g.own (.root b j l) = g.left.early (.root b j l)
variable (F) in
/-- A name of a batch, a set of preparers and an index. -/
abbrev Place := F.Dg × Finset p.Party × F.Index
variable (Y) in
def nameOf (i : Place F) : Name := Y.name i.1 i.2.1 i.2.2
/-- The hidden pieces of the masks at the names of items are set. -/
def Fns.lay (g : Fns Y E) (ρ : Place F → Fin 256 → Short) : Fns Y E := { g with hidden := setAt (nameOf Y) ρ g.hidden }
/-- The hidden keys at the names of items are set. -/
def Fns.keyed (g : Fns Y E) (τ : Place F → CoinKeys F.R × KitKeys F.R) : Fns Y E := { g with right := fun
  | .inl (.inl (.inr (.coinKeys n))) => setAt (nameOf Y) (fun i => (τ i).1) g.right.coinKeys n
  | .inl (.inl (.inr (.kitKeys n))) => setAt (nameOf Y) (fun i => (τ i).2) g.right.kitKeys n
  | z => g.right z }

/-! ## The batches over the functionality -/
variable (X : Rules F C C') (N : ℕ)
variable (E) in
abbrev Eng := (E.Mem × E.Sim) × (F.setting C C').Func
variable (E) in
abbrev Lower := (F.setting C C').Both ⊕ E.Hash
abbrev Lower.Ans : Lower E → Type := Two (Both.Ans (F.setting C C')) fun _ => F.Dg
/-- The functionality under fixed hashes. -/
def funcHost (h : Hashes E) : (c : Lower E) → (F.setting C C').Func → PMF (c.Ans × (F.setting C C').Func)
  | .inl (.inl u), f => fixed (fun z => h (.inl z)) (user X.profile u f)
  | .inl (.inr z), f => fixed (fun z => h (.inl z)) (adversary matching z f)
  | .inr z, f => .pure (h (.inr z), f)
def up (c : (F.setting C C').Both) : Prog (Lower E) Lower.Ans (Both.Ans _ c) := call (R := Lower.Ans) (.inl c)
/-- The order of acts with the simulator of batches. -/
def code (c : E.Call) (s : E.Mem × E.Sim) : Prog (Lower E) Lower.Ans (Extra.Call.Ans E c × E.Mem × E.Sim) :=
  Extra.front X.profile (fun z => up (.inr (.hash z))) (fun z => call (R := Lower.Ans) (.inr z)) (Extra.simulator X.profile matching up) True c s
/-- One call of the batches. -/
def eng (h : Hashes E) (c : E.Call) (e : Eng E) : PMF (Extra.Call.Ans E c × Eng E) :=
  (lawWith (funcHost X h) (code X c e.1) e.2).map fun r => (r.1.1, r.1.2, r.2)
def firstSim : E.Sim := ⟨⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩, none, [], fun _ => none,
  fun _ => none, fun _ _ => none, fun _ => none⟩
def firstFunc (t : F.Dg → F.Sources × F.Values) : (F.setting C C').Func :=
  ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none, fun _ => none, fun _ => none,
    fun _ _ => False, fun _ _ _ => none⟩

/-! ## Whole games -/
/-- The host of the adversary, from the answers to moves. -/
def host {σ : Type} (g : Ora Y) (k : (x : Turn Y E) → σ → PMF (x.Reply × σ)) :
    (x : Bytes ⊕ Turn Y E) → σ → PMF (Two (fun _ => Out) Turn.Reply x × σ)
  | .inl z, s => .pure (g.H z, s)
  | .inr x, s => k x s
/-- The last test. -/
def last (g : Ora Y) (key : Key) (B : Book p) (y : Bytes × Sig) : ℝ≥0∞ := fixed (V := fun _ => Out) g.H (forged key B y) True
/-- The chance of a forgery. -/
def win {σ : Type} (g : Ora Y) (key : Key) (P : Player Y E (Bytes × Sig)) (k : (x : Turn Y E) → σ → PMF (x.Reply × σ)) (book : σ → Book p) (s : σ) : ℝ≥0∞ :=
  mean (lawWith (host g k) P s) fun r => last g key (book r.2) r.1

/-! ## The left side -/
variable (g : Fns Y E) (key : Key)
variable (Y E) in
abbrev Left := Home Y × Eng E
def hostL : (x : E.Call ⊕ Inner Y) → Eng E → PMF (Two (Extra.Call.Ans E) Inner.Val x × Eng E)
  | .inl z, e => eng X g.hash z e
  | .inr (.inl z), e => .pure (g.left z, e)
  | .inr (.inr a), e => .pure (g.hidden a, e)
def runL (c : Code Y E.Call (Extra.Call.Ans E) α) (e : Eng E) : PMF (α × Eng E) := lawWith (hostL X g) c e
def ports : Ports E E.Call (Extra.Call.Ans E) := ⟨call, fun _ _ => pure none⟩
def left (υ : F.Dg → Finset p.Party → F.Rounds) (x : Turn Y E) (l : Left Y E) : PMF (x.Reply × Left Y E) :=
  (runL X g (turn X N true ports key υ x l.1) l.2).map fun r => (r.1.1, r.1.2, r.2)
def firstL (t : F.Dg → F.Sources × F.Values) : Left Y E := ({}, (.start, firstSim), firstFunc t)
def winL (υ : F.Dg → Finset p.Party → F.Rounds) (t : F.Dg → F.Sources × F.Values) (P : Player Y E (Bytes × Sig)) : ℝ≥0∞ :=
  win g.left key P (left X N g key υ) (·.1.held.desk.book) (firstL t)

/-! ## The right side -/
variable (Y E) in
abbrev Right := Copy Y E × Y.firm.State
def hostR : (x : (Bytes ⊕ Y.firm.Move) ⊕ Own Y E) → Y.firm.State → PMF (Two (Two (fun _ => Out) Firm.Move.Reply) Own.Val x × Y.firm.State)
  | .inl (.inl z), w => .pure (g.right.H z, w)
  | .inl (.inr x), w => fixed g.right (Firm.move C C'.1 N key x w)
  | .inr (.inl z), w => .pure (g.hash z, w)
  | .inr (.inr z), w => .pure (g.own z, w)
def runR (c : Relay Y E α) (w : Y.firm.State) : PMF (α × Y.firm.State) := lawWith (hostR N g key) c w
def right (x : Turn Y E) (r : Right Y E) : PMF (x.Reply × Right Y E) := (runR N g key (r.1.move X x) r.2).map fun a => (a.1.1, a.1.2, a.2)
def firstR : Right Y E := ({ mem := .start, sim := firstSim, func := firstFunc fun _ => (default, 0) }, {}, {}, {})
def winBy (k : (x : Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)) (P : Player Y E (Bytes × Sig)) : ℝ≥0∞ :=
  win g.right key P k (·.2.2.1.desk.book) firstR
/-- A call of the batches on the copy. -/
def engOn (h : Hashes E) (s : Copy Y E) (c : E.Call) : PMF (Extra.Call.Ans E c × Copy Y E) :=
  (eng X h c ((s.mem, s.sim), s.func)).map fun a => (a.1, { s with mem := a.2.1.1, sim := a.2.1.2, func := a.2.2 })

/-! ## The right side with its secrets drawn first -/
variable (F) in
/-- What is drawn when a name appears with a set of preparers. -/
abbrev Raw := Fresh F × (F.Index → Fp)
variable (F) in
/-- All such draws, and the streams of the copy. -/
abbrev Drawn := (F.Dg → Finset p.Party → Raw F) × (F.Dg → F.Sources × F.Values)
instance : Fintype (Raw F) := inferInstance
instance : Fintype (F.Dg → Finset p.Party → Raw F) := inferInstance
instance : Fintype (Drawn F) := inferInstance
instance : Nonempty (Raw F) := ⟨(fun _ => (0, 0, 0, 0), fun _ => (0, 0, 0, 0), fun _ => 0), 0⟩
instance : Nonempty (F.Dg → Finset p.Party → Raw F) := inferInstance
instance : Nonempty (Drawn F) := inferInstance
variable (F) in
/-- All that the left side draws first. -/
abbrev FirstL := (Place F → Fin 256 → Short) × (F.Dg → Finset p.Party → F.Rounds) × (F.Dg → F.Sources × F.Values)
variable (F) in
/-- All that the right side draws first. -/
abbrev FirstR := (Place F → CoinKeys F.R × KitKeys F.R) × Drawn F
instance : Fintype (F.Dg → Finset p.Party → F.Rounds) := inferInstance
instance : Fintype (F.Dg → F.Sources × F.Values) := inferInstance
instance : Fintype (Place F → Fin 256 → Short) := inferInstance
instance : Fintype (Place F → CoinKeys F.R × KitKeys F.R) := inferInstance
instance : Fintype ((F.Dg → Finset p.Party → F.Rounds) × (F.Dg → F.Sources × F.Values)) := inferInstance
instance : Fintype (FirstL F) := inferInstance
instance : Nonempty (FirstL F) := ⟨0, 0, fun _ => (default, 0)⟩
instance : Fintype (FirstR F) := inferInstance
instance : Nonempty (FirstR F) := inferInstance
variable (C') in
def roundsOf (w : Raw F) : F.Rounds := fun U a => if U = C' then w.2 a else gather (C' := C') (w.1.2.1 a).1 U
variable (C') in
/-- The kits under a name, beside the known streams. -/
def kitsOf (k : F.Streams) (w : Raw F) (a : F.Index) : Kit p.seeds := kitFrom (spread (C' := C') fun U => (k U).1.mask a) (w.1.2.1 a)
variable (C') in
/-- The nonces under a name, beside the known pieces of the masks. -/
def noncesOf (r : Name → Sets p.Party p.f → Fin 256 → Short) (rid : F.Dg) (S : Finset p.Party) (w : Raw F) (a : F.Index) : Nonce p.seeds :=
  nonceFrom key.2 (spread (C' := C') (r (Y.name rid S a))) (w.1.1 a)
/-- The pieces enter the known streams of the copy and of the simulator. -/
def enter (s : Copy Y E) (rid : F.Dg) (S : Finset p.Party) (υ : F.Rounds) : Copy Y E := { s with
  func := { s.func with known := s.func.known.map fun n P => if P.preparers = S then update (n P) rid (withRounds (n P rid) υ) else n P }
  sim := { s.sim with base := { s.sim.base with known := s.sim.base.known.map fun n P =>
    if P.preparers = S then { n P with src := update (n P).src rid (withRounds ((n P).src rid) υ) } else n P } } }
/-- A name appears. If the pieces entered at the start, nothing enters now. -/
def touched (full : Bool) (w : Raw F) (r : Right Y E) (rid : F.Dg) (S : Finset p.Party) : Right Y E := if (r.1.rounds rid S).isSome then r else
  let s := r.1; let W := r.2.2.1; let V := r.2.2.2
  let k : F.Streams := if h : Nonempty (F.setting C C').Program then s.known rid h.some else fun _ => (default, 0)
  let n := noncesOf (Y := Y) C' key (s.home.fixed.getD 0).1 rid S w; let κ := kitsOf C' k w
  let s' : Copy Y E := { s with
    rounds := update s.rounds rid (update (s.rounds rid) S (some (roundsOf C' w, fun a => (κ a).reply)))
    replies := setAt (Y.name rid S) (fun a => (n a).reply) s.replies }
  (if full then s' else enter s' rid S (roundsOf C' w), r.2.1,
    { W with desk := { W.desk with book := { W.desk.book with made := {y | ∃ a, Y.At rid S a y} ∪ W.desk.book.made } } },
    { V with nonces := setAt (Y.name rid S) n V.nonces, kits := setAt (Y.name rid S) κ V.kits, coins := setAt (Y.name rid S) w.1.2.2 V.coins })
/-- The hidden stream of the copy is set. -/
def dealt (s : Copy Y E) (rid : F.Dg) (o : Request F) (h : F.Sources × F.Values) : Copy Y E := { s with func := { s.func with
  hid := update s.func.hid rid (dialed (C' := C') (s.known rid (o.program (X.layout o))) h (((s.rounds rid o.crew).map (·.2)).getD 0)) } }
/-- The translator on the draws. If full holds, all pieces enter the known streams when these are named. -/
def ahead (full : Bool) (ω : Drawn F) : (x : Turn Y E) → Right Y E → PMF (x.Reply × Right Y E)
  | .fix k marks beside, r => if r.1.home.fixed.isSome then .pure ((), r) else
      (engOn X g.hash r.1 (.inr (.fix (fun P => if full then { k with src := fun rid => withRounds (k.src rid) (roundsOf C' (ω.1 rid P.preparers)) } else k)
        marks))).map fun a => ((), { a.2 with home := { r.1.home with fixed := some beside } }, r.2)
  | .read rid S, r => .pure (if r.1.home.fixed.isSome ∧ r.1.key ≠ none ∧ p.T ≤ #S then
      let r' := touched key full (ω.1 rid S) r rid S; ((r'.1.rounds rid S).map (·.1), r') else (none, r))
  | .start j t, r => if r.1.home.fixed.isSome ∧ r.1.key ≠ none then (X.request t).elim (.pure (.refused, r)) fun o =>
      let rid : F.Dg := g.hash (.inl (.name (.inr t))); let r' := touched key full (ω.1 rid o.crew) r rid o.crew
      (engOn X g.hash r'.1 (.inr (.start j (.inr t) ()))).map fun a : E.Answer × Copy Y E =>
        let s := if r.1.func.records rid = none ∧ a.2.func.records rid ≠ none then dealt X a.2 rid o (ω.2 rid) else a.2
        (a.1, match a.1 with
          | .started rid _ => { s with home := { r.1.home with runs := update r.1.home.runs j (update (r.1.home.runs j) (r.1.home.salts j) (some (rid, o))) } }
          | _ => s, r'.2)
    else .pure (.refused, r)
  | x, r => right X N g key x r

end RobustTables.Batch.Over
