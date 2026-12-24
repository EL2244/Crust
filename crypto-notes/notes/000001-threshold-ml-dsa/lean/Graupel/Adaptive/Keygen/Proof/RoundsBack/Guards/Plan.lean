import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Base
import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Quiet
/-! # Part (b) on real messages, the points and the commitment of h: the game over three parts, the relation and the steps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point Padded View Halves Public follows handed honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Vow Part Lines Coins Peer Hosting Message less used)
open Wire (Spare Stand Vault Store Secret Spot Notes Note note noting)
open Wire.Guard (Hashes Tags Prints Heard Dealing dealCell dealValue sent stopped)
open Back.Gather (Low low known inCell)
open MoulinUnaided (Bits shareBits)
open scoped ENNReal
variable {Λ : Tools} {T N : ℕ} (h : Party) (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (U : Back.Under T N F)
  (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (e : Spare) (y : Tapes) (S : Stand)

/-! ## The parts -/
abbrev Value (Λ : Tools) := Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)
abbrev Read (Λ : Tools) := Keygen.Links.Plant.Call (Value Λ) fun _ : Party => Lines
/-- A read of a secret stream, which may name the party to which h deals, a write, and a read that takes u if the cell is empty. -/
inductive Shelf (Λ : Tools) | read (c : Read Λ) | write (z : Secret Λ) (u : Value Λ z) | fill (z : Λ.Paired Λ.Name Λ.Hist) (u : Lines)
abbrev Shelf.Ans : Shelf Λ → Type | read c => Value Λ c.x | write .. => Unit | fill .. => Lines
/-- The table of the streams. With values v, the first new cell that names party j takes v j. -/
def shelf (v : Option (Party → Lines)) : Hosting (Shelf.Ans (Λ := Λ)) (Wire.Guard.Streams Λ × (Party → Prop))
  | .read c, s => v.elim ((Keygen.Links.Plant.real c s.1).map fun r => (r.1, r.2, s.2)) fun v => Keygen.Links.Plant.planted v c s
  | .write z u, s => .pure ((), update s.1 z u, s.2)
  | .fill z u, s => let u := (s.1 (.inl z)).getD u; .pure (u, update s.1 (.inl z) u, s.2)
abbrev Deep (T N : ℕ) (F : Primitives E) := After.Call After.ideal F T N ⊕ Stream
abbrev Deep.Ans : Deep T N F → Type := Two (After.Reply After.ideal F T N) Stream.Ans
abbrev Piece (Λ : Tools) (T N : ℕ) (F : Primitives E) := Deep T N F ⊕ Keygen.Links.Vows.Call Digest Party Digest Bits ⊕ Shelf Λ
abbrev Piece.Ans : Piece Λ T N F → Type := Two Deep.Ans (Two (Keygen.Links.Vows.Call.Ans Digest) Shelf.Ans)
abbrev Pieces (Λ : Tools) (T N : ℕ) (F : Primitives E) := Prog (Piece Λ T N F) Piece.Ans
def vowing (x : Keygen.Links.Vows.Call Digest Party Digest Bits) : Pieces Λ T N F (x.Ans Digest) := .ask (.inr (.inl x)) .ret
def readAt (x : Read Λ) : Pieces Λ T N F (Value Λ x.x) := .ask (.inr (.inr (.read x))) .ret
/-- The calls over the tables as calls of the parts. The real code writes no point of G and searches none. -/
def down : (x : Deep T N F ⊕ Note Λ) → Pieces Λ T N F (Two Deep.Ans (Note.Ans Λ) x)
  | .inl x => .ask (.inl x) .ret
  | .inr (.read (.inl z)) => vowing (.G z) | .inr (.read (.inr z)) => readAt ⟨z, none⟩
  | .inr (.write (.inl _) _) => pure () | .inr (.write (.inr z) u) => .ask (.inr (.inr (.write z u))) .ret
  | .inr (.fill z u) => .ask (.inr (.inr (.fill z u))) .ret | .inr (.search _) => pure none
variable (Λ) in
abbrev Ground := Low U × Keygen.Links.Vows.State Digest Party Digest Digest Bits × Wire.Guard.Streams Λ × (Party → Prop)
def parts (vows : Bool) (v : Option (Party → Lines)) : Hosting (Piece.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (Ground Λ U) :=
  Keygen.Links.both (low U) (Keygen.Links.both (Keygen.Links.Vows.host vows) (shelf v))

/-! ## The game over the parts -/
abbrev Told (Λ : Tools) := Wire.Guard.Asked Λ
/-- The store of owned, with the cells that h deals on named and the commitment of h made by its part. -/
def laying (C : Finset Party) (x : (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ) (w : Store Λ) : Pieces Λ T N F (Told Λ x × Store Λ) :=
  let real (x) := (fun r => (r.1, r.2.store)) <$> (keeping N P o e C h x ⟨w, 0, 0, 0⟩).via down
  match x with
  | .inr (.point i j s z) => if i = h ∧ s ∧ j ∉ C ∧ j ∉ w.2 i then
      (·.2.1, w) <$> readAt ⟨.inl (Wire.cell w i j (i, j, .point z.1 z)), some ⟨j, .refl _⟩⟩ else real (.inr (.point i j s z))
  | .inr (.encrypt i j z u) => if i = h ∧ j ∉ C ∧ j ∉ w.2 i then
      (u + ·.2.1, w) <$> readAt ⟨.inl (Wire.cell w i j (i, j, .encrypt z.1 z)), some ⟨j, less u⟩⟩ else real (.inr (.encrypt i j z u))
  | .inr (.vow i z u) => if i ≠ h then real (.inr (.vow i z u)) else do
      let r ← real (.inr (.pad i 31 z 0)); (·, r.2) <$> vowing (.vow (Λ.sid z.1) i (some (shareBits (u + r.1).2.2.2)))
  | .inr (.reveal i) => if i ≠ h then real (.inr (.reveal i)) else (·, w) <$> vowing (.reveal i 0)
  | x => real x
/-- The state with nothing of what the layer notes. -/
def bare (k : Wire.Desk Λ) : Wire.Desk Λ := { k with vault := ⟨k.vault.store, 0, 0, 0⟩, commits := 0, dealt := false }
abbrev Result (Λ : Tools) := Option Message × Option Secrets × Seat Λ
/-- The parties, with the set of parties that had fallen at the first store. -/
abbrev Laid (Λ : Tools) := Option (Finset Party) × Wire.Desk Λ
/-- The change at the first store, with the shares x. -/
def changing (k : Wire.Desk Λ) (i : Party) (p : Secrets) (x : Party → RQ) (keys : Party × Party → Key) : Lower Λ T N F Unit :=
  lower N (call (Sum.inl (Sum.inl (Sum.inr (Back.settle d.made b (k.seats i).view (Back.totalOf d (k.seats i).view) x keys (some p.handle))))))
def shares (k : Wire.Desk Λ) (i j : Party) : RQ := coefficientElement fun n => (k.seats i).view.opened (.ok n) + (k.seats j).points.1 n
/-- The rest of an order over the parts, after the step with the result r and the store w. -/
def endL (B : Option (Finset Party)) (k : Wire.Desk Λ) (i : Party) (a : Order Λ) (r : Result Λ) (w : Store Λ) :
    Pieces Λ T N F (Option Message × Laid Λ) := let V : Vault Λ := ⟨w, 0, 0, 0⟩
  if r.1.isSome ∧ ¬ Echoed N { k with vault := V } i a r.2.2 then pure (none, B, stopped k i V) else
  match r.1, r.2.1 with
  | some m, some p => if k.handle.isSome then pure (some m, B, sent k i r.2.2 V) else
      (fun _ => (some m, some (B.getD k.fallen), { sent k i r.2.2 V with handle := p.handle })) <$> (do
        let keys ← k.keys N 0 e (relay T N F P)
        changing d b k i p (← spread T N (relay T N F P) k (fun _ => True) (shares k i)) keys).via down
  | some m, none => let g := exacted T (y i).1 r.2.2 m; pure (some g.2, B, sent k i g.1 V)
  | none, _ => pure (none, B, { k with seats := update k.seats i r.2.2, vault := V })
def laid : (x : Asked Λ T N F) → Laid Λ → Pieces Λ T N F (x.Ans × Laid Λ)
  | .inl (.order i a), (B, k) => if i ∉ honest N k.fallen then pure (none, B, k) else do
      (primed y k i a : Lower Λ T N F Unit).via down
      let r ← ((k.seats i).step T N loads a).serve (laying h P o e k.fallen) k.vault.store
      endL P d b e y B k i a r.1 r.2
  | x, (B, k) => (fun r => (r.1, B, r.2.desk)) <$> (owned h loads P d b o e y x ⟨k, fun _ _ => none, none⟩).via down
/-- The values that the cells of h take. -/
def values (j : Party) : Lines := ((e.dealt j).1, if j ∈ follows T N h then S.streams j else e.sealed j, (e.dealt j).2.2)
def first (l : Low U) : Ground Λ U := (l, (fun _ => none, fun _ => none), fun _ => none, fun _ => False)
/-- The chance of a win in the cell of h, over the parts. -/
def laidWin (vows : Bool) (v : Option (Party → Lines)) (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) (l : Low U) : ℝ≥0∞ :=
  mean (lawWith (under (parts U vows v) (laid h loads P d b o e y)) Y ((none, .start Λ), first U l)) fun r =>
    inCell h U r.1 r.2.1.2.fallen r.2.2.1.2

/-! ## The three steps -/
/-- The real parts give the game of the real code. -/
def Lays : Prop := Setting fun Λ T N h loads _ F U P d b o y l => ∀ e (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)),
  laidWin h loads U P d b o e y true none Y l ≤ mean (lawWith (under (sheets U) (owned h loads P d b o e y)) Y
    (⟨.start Λ, fun _ _ => none, none⟩, fun _ => none, l)) fun r => inCell h U r.1 r.2.1.desk.fallen r.2.2.2.2
/-- Values that are drawn before the run, and an ideal commitment of h. -/
def Plants : Prop := Setting fun Λ T N h loads _ F U P d b o y l => ∀ (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) q M,
  Law.Calls (Wire.isHash Λ T N F) Y q → Law.Calls (Wire.isMessage Λ T N F) Y M →
  (mean Spare.law fun e => mean (unif _) fun x =>
    laidWin h loads U P d b o e y false (some (values (T := T) (N := N) h e (standing (y h).2 x))) Y l) ≤
    (mean Spare.law fun e => laidWin h loads U P d b o e y true none Y l) + 2 * (q + 256 * M) ^ 2 / 2 ^ 512
/-- The tables of the layer against the ideal parts. -/
def Couples : Prop := Setting fun Λ T N h loads _ F U P d b o y l => ∀ e x (Y : Prog (Asked Λ T N F) Asked.Ans (Forgery types)) q M,
  Law.Calls (Wire.isHash Λ T N F) Y q → Law.Calls (Wire.isMessage Λ T N F) Y M →
  (mean (lawWith (under (sheets U) (middle h loads P d b o e y (standing (y h).2 x))) Y (.start Λ, fun _ => none, l)) fun r =>
      inCell h U r.1 r.2.1.fallen r.2.2.2.2) ≤
    laidWin h loads U P d b o e y false (some (values (T := T) (N := N) h e (standing (y h).2 x))) Y l +
      (128 * M / 2 ^ 256 + (q + 256 * M) ^ 2 / 2 ^ 512)

/-! ## The hosts of the last step -/
variable (Λ) in
abbrev Tables := Notes Λ × Low U
def pieces : Hosting (Piece.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (Ground Λ U) := parts U false (some (values (T := T) (N := N) h e S))
def storeL (C : Finset Party) : Hosting (Told Λ) (Store Λ × Ground Λ U) := under (pieces h U e S) (laying h P o e C)
def storeR (C : Finset Party) : Hosting (Told Λ) (Vault Λ × Tables Λ U) := under (sheets U) (Wire.guarded N h (relay T N F P) C e S)
def left : Hosting (Asked.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (Laid Λ × Ground Λ U) := under (pieces h U e S) (laid h loads P d b o e y)
def right : Hosting (Asked.Ans (Λ := Λ) (T := T) (N := N) (F := F)) (Wire.Desk Λ × Tables Λ U) := under (sheets U) (middle h loads P d b o e y S)
variable {U} in
/-- The answers that are fixed below. -/
def fixed (l : Low U) : Answers | .inl (.inl z) => known P l (.inl z) | .inl (.inr _) => none | .inr z => known P l (.inr z)

/-! ## The relation -/
variable (k : Wire.Desk Λ)
/-- The cells on which the tables may differ. -/
def Apart : Secret Λ → Prop
  | .inl z => ∃ j ∉ k.fallen, Dealing h j z
  | .inr (.coinKey ..) => False
  | .inr (.masks _ i) | .inr (.errors _ i _) | .inr (.opening _ i ..) => i = h
variable (T N) in
structure Cells (t : Wire.Guard.Streams Λ) (X : Party → Prop) (t' : Notes Λ) : Prop where
  same : ∀ z, ¬ Apart h k z → t z = t' (.inr z)
  blind : ∀ j ∉ k.fallen, ∀ z, Dealing h j z → ¬ Wire.Shown k.fallen (.inl z) → t' (.inr (.inl z)) = none
  deals : ∀ j ∉ k.fallen, (¬ k.dealt → ¬ X j) ∧ ∀ z, Dealing h j z → t (.inl z) =
    if k.dealt ∧ Peer N h j ∧ z = dealCell T N h k j then some (dealValue T N h e k j) else none
  given : k.dealt → ∀ j ∈ follows T N h, ∃ u, t (.inl (Wire.turned (k.vault.store.2 h) (dealCell T N h k j))) = some u ∧ u.2.1 = k.vault.given j
variable {U} in
structure Core (B : Option (Finset Party)) (n : ℕ) (x : Ground Λ U) (z : Tables Λ U) : Prop where
  below : z.2 = x.1
  fell : k.fallen = U.fallen x.1.2
  hashes : ∀ c, z.1 (.inl c) = x.2.1.1 c
  size : {c | x.2.1.1 c ≠ none}.encard ≤ n
  order : Wire.Guard.Orderly N h k B (fixed P x.1)
  tags : Tags k x.2.2.1
  prints : Prints N h k B x.2.1.1 x.2.1.2
  cells : Cells T N h e k x.2.2.1 x.2.2.2 z.1
omit k in
variable {U} in
def Tie (n : ℕ) (x : Laid Λ × Ground Λ U) (z : Wire.Desk Λ × Tables Λ U) : Prop := x.1.2 = bare z.1 ∧ Core h P e z.1 x.1.1 n x.2 z.2
omit k in
variable {U} in
/-- From x and z to x' and z', the states below are equal and keep their answers and their fallen parties, the tables of streams
gain equal values at cells of A alone, and the named parties and the commitment of h stay. -/
structure Gains (A : Secret Λ → Prop) (x x' : Ground Λ U) (z z' : Tables Λ U) : Prop where
  below : z'.2 = x'.1 ∧ (∀ c u, fixed P x.1 c = some u → fixed P x'.1 c = some u) ∧ U.fallen x'.1.2 = U.fallen x.1.2
  cells : ∀ c, x'.2.2.1 c = x.2.2.1 c ∧ z'.1 (.inr c) = z.1 (.inr c) ∨ A c ∧ x.2.2.1 c = none ∧ z.1 (.inr c) = none ∧ z'.1 (.inr c) = x'.2.2.1 c
  used : x'.2.2.2 = x.2.2.2
  vowed : x'.2.1.2 = x.2.1.2
omit k in
/-- One statement for all settings. -/
def All (p : ∀ (_ : Tools) (T N : ℕ) (_ : Party) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Back.Under T N F) (_ : Public)
    (_ : Keygen.Whole.Drawn) (_ : Halves) (_ : Padded) (_ : Spare) (_ : Tapes) (_ : Stand), Prop) : Prop :=
  ∀ Λ T N h loads E F U P d b o e y x, Retains U → Plays.Fit T N h → o.2.2.2 = 0 → p Λ T N h loads E F U P d b o e y (standing (y h).2 x)
omit k in
/-- The tests are alike in both games, and tests that pass give Heard, but for an error. -/
def Hears : Prop := All fun Λ _ N h _ _ _ U P _ _ o e _ S => ∀ (k : Wire.Desk Λ) B n x z i p tags, Core h P e k B n x z →
  i ∈ honest N k.fallen → ((k.seats i).view.take (k.seats i).round ((Part.cut N p).reply 0 0 0 0 0)).isSome →
  Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = k.vault.store ∧ r'.2.1 = { k.vault with opened := r'.2.1.opened } ∧
      Gains P (Wire.Guard.Tested k i) x r.2.2 z r'.2.2 ∧ (∀ c, r'.2.2.1 (.inl c) = r.2.2.2.1.1 c) ∧ (∀ c u, x.2.1.1 c = some u → r.2.2.2.1.1 c = some u) ∧
      {c | r.2.2.2.1.1 c ≠ none}.encard ≤ (n + 128 : ℕ) ∧ Prints N h k B r.2.2.2.1.1 r.2.2.2.1.2 ∧
      (r.1 → Heard N k i (p.cut N) r'.2.1 r.2.2.2.1.1))
    1 (128 * ((n + 128 : ℕ) / 2 ^ 512) + 128 / 2 ^ 256)
    (lawWith (storeL h U P o e S k.fallen) ((k.seats i).hear N tags (p.cut N)) (k.vault.store, x))
    (lawWith (storeR h U P e S k.fallen) ((k.seats i).hear N tags (p.cut N)) (k.vault, z))
omit k in
/-- The call c keeps the relation but for an error. It sets at most m points of G, and it tests at most m' tags. -/
def Keeps (m m' : ℕ) (c : Asked Λ T N F) : Prop := ∀ n x z, Tie h P e n x z → (z.1.named = false → (z.1.seats h).round = 21) →
  Coupled (fun r r' => r.1 = r'.1 ∧ Tie h P e (n + m) r.2 r'.2 ∧ (r'.2.1.named = false → (r'.2.1.seats h).round = 21)) 1
    (m * ((n + m : ℕ) / 2 ^ 512) + m' / 2 ^ 256) (left h loads U P d b o e y S c x) (right h loads U P d b o e y S c z)
omit k in
def Orders : Prop := All fun Λ _ _ h loads _ _ U P d b o e y S => ∀ i (a : Order Λ), Keeps h loads U P d b o e y S 256 128 (.inl (.order i a))
omit k in
def Others : Prop := All fun Λ _ _ h loads _ _ U P d b o e y S =>
  (∀ x, Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.move x))) ∧ (∀ z, Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.stream z))) ∧
  (∀ x, Keeps (Λ := Λ) h loads U P d b o e y S 1 0 (.inl (.hash x))) ∧ (∀ i, Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.fall i))) ∧
  (∀ z : Secret Λ, Keeps h loads U P d b o e y S 0 0 (.inl (.look z))) ∧ (∀ j x, Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inl (.seat j x))) ∧
  ∀ σ, Keeps (Λ := Λ) h loads U P d b o e y S 0 0 (.inr σ)
end Graupel.Adaptive.Keygen.RoundsBack.Guard
