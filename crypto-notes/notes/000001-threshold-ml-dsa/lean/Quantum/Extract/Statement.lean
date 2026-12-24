import Quantum.Textbook.Statement
/-! # Online extraction from short hash values

A player queries a random oracle from C to Y, classically or in superposition, and commits to a point c by the short
value mark c (H c). A classical reduction finds c in its list of queries. A quantum reduction has no such list. It
simulates the oracle by Zhandry's compressed database (Crypto 2019) and measures the database, as Don, Fehr, Majenz and
Schaffner do (Eurocrypt 2022, section 4, where mark is f, hash is S.RO and extract is S.E). Here the player with the
database inside is again a tree of the model, so all other rules hold for it on the oracles that remain. The simulator
differs from theirs in two points. A cell that was read classically stays uncompressed, so that on classical queries it
is the usual list (Listed), and a classical query that meets an empty cell gets a uniform value.

This file has the simulator and the two main bounds. Moves compares two simulated games, Points says what holds of
extracted points, and Front packs the simulator for a game.

Limits. C is finite, so hash inputs need a bound on their length. Extraction is a classical call. The mark is one
function for the run, and a key that arrives later must be part of the cell. A slot makes one query or calls other
oracles, and a routine that does both is unrolled first. With s = q + h and marks of b bits, Binding passes 1 near
s = 2^(b/3 - 1). At 2^128 queries it says nothing for 384 bits and gives 2^-125 for 512 bits. BindingDeep uses a bound on
depth, and Quantum.Hybrid.BindingHybrid is better in h. Gentle and the moves have no form with depth. The database has
(|Y| + 1)^|C| basis states as written. Local shows that q + h entries carry it, and its time is not counted. -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix
variable {C T Q G Y α β σ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-- hash queries the oracle, extract asks for a point that has the mark t, and other is any other call. -/
inductive Call (C T Q : Type) | hash (c : C) | extract (t : T) | other (x : Q)
abbrev Call.Reply (Y : Type) (R : Q → Type) : Call C T Q → Type | .hash _ => Y | .extract _ => Option C | .other x => R x
abbrev Code (C T Y : Type) (R : Q → Type) := Prog (Call C T Q) (Call.Reply Y R)
/-- The adversary together with the part of the game that hashes and extracts. -/
abbrev Player (S : Regs) (C T Y : Type) (R : Q → Type) := Tree S (Call C T Q) (Call.Reply Y R)
def lift (g : Prog Q R β) : Code C T Y R β := g.via fun x => call (Call.other x)
/-- The routine of a slot is one query of the oracle, or it makes at most j other calls, all of them marked by o. -/
def Slot (o : Q → Bool) (j : ℕ) (f : Code C T Y R β) : Prop :=
  (∃ c, ∃ e : Y → β, f = .ask (.hash c) fun y => .ret (e y)) ∨ ∃ g, Law.Plain o g j ∧ f = lift g
/-- q slots in d layers, h classical queries of the oracle and l extractions. -/
def Fits (o : Q → Bool) (j q d h l : ℕ) (t : Player S C T Y R α) : Prop :=
  t.Caps (· matches .hash _) (Slot o j) q d h ∧ t.Caps (· matches .extract _) (Slot o j) q d l
/-- The player does not read the answers to extract: its code is the same for each answer. Defers covers a player whose
next mark depends on an earlier answer. -/
def Blind : Player S C T Y R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Blind (k b)
  | .ask (.extract _) k => (∀ a, k a = k none) ∧ Blind (k none)
  | .ask (.hash _) k => ∀ y, Blind (k y)
  | .ask (.other _) k => ∀ r, Blind (k r)
  | .act _ _ k => ∀ i, Blind (k i)
  | .layer _ _ k => Blind k
/-- The same player, which also returns its extractions and its classical queries with their answers. -/
def logged : Player S C T Y R α → List (T × Option C) → List (C × Y) → Player S C T Y R (α × List (T × Option C) × List (C × Y))
  | .ret a, E, H => .ret (a, E, H)
  | .draw p k, E, H => .draw p fun b => logged (k b) E H
  | .ask (.extract t) k, E, H => .ask (.extract t) fun c => logged (k c) ((t, c) :: E) H
  | .ask (.hash c) k, E, H => .ask (.hash c) fun y => logged (k y) E ((c, y) :: H)
  | .ask (.other x) k, E, H => .ask (.other x) fun r => logged (k r) E H
  | .act m op k, E, H => .act m op fun i => logged (k i) E H
  | .layer l f k, E, H => .layer l f (logged k E H)

/-! ## The compressed oracle -/
/-- A database holds a value for some cells. -/
abbrev DB (C Y : Type) := C → Option Y
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
/-- The reflection that exchanges the empty cell with the uniform superposition of all values. -/
def swap : Matrix (Option Y) (Option Y) ℂ
  | none, none => 0
  | none, some _ | some _, none => 1 / (√(Fintype.card Y) : ℝ)
  | some u, some v => (if u = v then 1 else 0) - 1 / Fintype.card Y
/-- swap on each cell outside L, the cells that were read classically. It turns a database into a table, and back. -/
def turn (L : Finset C) : Matrix (DB C Y) (DB C Y) ℂ :=
  fun D D' => ∏ c, if c ∈ L then (if D c = D' c then 1 else 0) else swap (D c) (D' c)
/-- The player's registers, with the database beside the memory. -/
abbrev regs (S : Regs) (C Y : Type) [Fintype C] [LinearOrder C] [Fintype Y] : Regs := { X := S.X, V := S.V, W := S.W × DB C Y, K := S.K }
/-- db and own are the two parts of a basis state, and onDB and onOwn act on one part alone. -/
def db (z : (regs S C Y).Basis) : DB C Y := z.2.2.2
def own (z : (regs S C Y).Basis) : S.Basis := (z.1, z.2.1, z.2.2.1)
def onDB (M : Matrix (DB C Y) (DB C Y) ℂ) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ :=
  fun z z' => if own z = own z' then M (db z) (db z') else 0
def onOwn (M : Matrix S.Basis S.Basis ℂ) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ :=
  fun z z' => if db z = db z' then M (own z) (own z') else 0
/-- The projection on the databases that meet P. -/
def part (P : DB C Y → Prop) : Matrix (DB C Y) (DB C Y) ℂ := diagonal fun D => if P D then 1 else 0
/-- What a slot that queries the oracle adds on the table D. An empty cell reads as the default value. -/
def hashed : Code C T Y R S.V → DB C Y → S.V
  | .ask (.hash c) k, D => match k ((D c).getD default) with | .ret v => v | _ => 0
  | _, _ => 0
/-- What is left of a routine once the queries of the oracle are answered. -/
def rest : Code C T Y R S.V → Prog Q R S.V
  | .ask (.hash _) _ => .ret 0
  | f => f.via fun | .hash _ => pure default | .extract _ => pure none | .other x => call x
/-- Adds to each listed slot its value on the table. -/
def adds (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ := fun z z' =>
  if z = (z'.1, fun i => if i ∈ l then z'.2.1 i + hashed (f (z'.1 i)) (db z') else z'.2.1 i, z'.2.2) then 1 else 0
/-- A layer of queries: uncompress, add the values, compress. On each input it touches the queried cells alone (Local). -/
def query (L : Finset C) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ :=
  onDB (turn L) * adds l f * onDB (turn L)
/-- Measures the cell c of a table. An empty cell, which only an earlier extraction can cause, gets a uniform value. -/
def settle (c : C) : Y ⊕ Y → Matrix (DB C Y) (DB C Y) ℂ
  | .inl y => part (· c = some y)
  | .inr y => fun D D' => if D' c = none ∧ D = Function.update D' c (some y) then 1 / (√(Fintype.card Y) : ℝ) else 0
/-- A classical query: uncompress the cell c, and measure it. -/
def look (L : Finset C) (c : C) (v : Y ⊕ Y) : Matrix (regs S C Y).Basis (regs S C Y).Basis ℂ :=
  onDB (turn (insert c L) * settle c v * turn L)
/-- An operation whose outcomes lie in any finite type. -/
def measuring {B : Type} [Fintype B] [Nonempty B] (op : B → Matrix S.Basis S.Basis ℂ) (k : B → Tree S Q R α) : Tree S Q R α :=
  let e := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := B))).symm).symm
  .act _ (fun i => op (e i)) fun i => k (e i)
variable (mark : C → Y → T)
/-- The least cell of the database whose value has the mark t. -/
def first (t : T) (D : DB C Y) : Option C := (Finset.univ.filter fun c => ∃ y, D c = some y ∧ mark c y = t).min
/-- The player with the compressed oracle inside. -/
def compress : Player S C T Y R α → Finset C → Tree (regs S C Y) Q R α
  | .ret a, _ => .ret a
  | .draw p k, L => .draw p fun b => compress (k b) L
  | .ask (.other x) k, L => .ask x fun r => compress (k r) L
  | .ask (.hash c) k, L => measuring (look L c) fun v => compress (k (v.elim id id)) (insert c L)
  | .ask (.extract t) k, L => measuring (fun v : Option C => onDB (part (first mark t · = v))) fun v => compress (k v) L
  | .act m op k, L => .act m (fun i => onOwn (op i)) fun i => compress (k i) L
  | .layer l f k, L => .act 0 (fun _ => query L l f) fun _ => .layer l (fun x => rest (f x)) (compress k L)
/-- The first vector, beside the empty database. -/
def empty (ψ : S.Basis → ℂ) (z : (regs S C Y).Basis) : ℂ := if db z = fun _ => none then ψ (own z) else 0
/-- The player with the simulated oracle, as a program on the other calls. -/
def simulated (t : Player S C T Y R α) (ψ : S.Basis → ℂ) : Prog Q R α := (compress mark t ∅).shadow (empty ψ)
/-- The player with a true random oracle, where extract gives nothing. -/
def real (t : Player S C T Y R α) (ψ : S.Basis → ℂ) : Prog Q R α := aside (fun _ : C => unif Y) <|
  (t.shadow ψ).via fun | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x)
/-- The chance of E on the result and the last state of the host. -/
def chance (host : (x : Q) → σ → PMF (R x × σ)) (s : σ) (E : α × σ → Prop) (p : Prog Q R α) : ℝ :=
  Textbook.pr (lawWith host p s) E
/-- Some classical query has the mark of an extraction that gave another point, or none. -/
def Missed (E : List (T × Option C)) (H : List (C × Y)) : Prop := ∃ e ∈ E, ∃ v ∈ H, mark v.1 v.2 = e.1 ∧ e.2 ≠ some v.1

/-! ## The claims -/
/-- γ bounds the chance that a uniform value has a given mark at a given cell. -/
def Rare (γ : ℝ) : Prop := 0 ≤ γ ∧ ∀ c τ, Textbook.pr (unif Y) (mark c · = τ) ≤ γ
/-- γ' bounds the chance that a uniform value at one cell has the mark of a given value at another cell. Rare gives this
at γ' = γ, and γ' may be 0, as for ciphertexts that decrypt with no error. -/
def Apart (γ' : ℝ) : Prop := 0 ≤ γ' ∧ ∀ c c' y', c ≠ c' → Textbook.pr (unif Y) (mark c · = mark c' y') ≤ γ'
/-- Extraction disturbs a blind player by at most 8 (q + h) sqrt(l γ), as a difference of chances and of their roots. At
l = 0 the simulation is exact. Don and others give 8 l (q + l) sqrt(2 γ), where l queries follow the run (Corollary 4.8). -/
def Gentle : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ o (j q d h l : ℕ) (γ : ℝ) (host : (x : Q) → σ → PMF (R x × σ)) s E,
  mass ψ = 1 → Fits o j q d h l t → Rare mark γ → Still o host → Blind t →
  Textbook.Close (chance host s E (real t ψ)) (chance host s E (simulated mark t ψ)) (8 * (q + h) * √(l * γ)) 0
/-- Each player, blind or not, opens a mark at another point than the extracted one only by a collision of marks or by a
search for a listed mark. The bound of Don and others is on blind players. It has the term 8 l (q + 1) sqrt(2 γ) + 2/|Y| where
this one has 8 (q + h)² l γ. BindingAfter counts that search from the first extraction on. -/
def Binding : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ o (j q d h l : ℕ) (γ γ' : ℝ) (host : (x : Q) → σ → PMF (R x × σ)) s,
  mass ψ = 1 → Fits o j q d h l t → Rare mark γ → Apart mark γ' → Still o host →
  chance host s (fun r => Missed mark r.1.2.1 r.1.2.2) (simulated mark (logged t [] []) ψ) ≤
    8 * (q + h) ^ 2 * ((q + h) * γ' + l * γ)
/-- The player with the database inside is an adversary with the same slots, layers and other classical calls. -/
def Stays : Prop := ∀ (C T Q Y α : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) (ψ : S.Basis → ℂ) o (c : Q → Bool) j q d n L,
  mass (empty (C := C) (Y := Y) ψ) = mass ψ ∧ (t.Caps (fun | .other x => c x | _ => false) (Slot o j) q d n →
    (compress mark t L).Caps c (Law.Plain o · j) q d n)
/-- The host w on the other calls, which passes queries and extractions on. -/
def beside (w : (x : Q) → σ → Prog G RG (R x × σ)) : (x : Call C T Q) → σ → Code C T Y RG (x.Reply Y R × σ)
  | .hash c, s => .ask (.hash c) fun y => .ret (y, s)
  | .extract t, s => .ask (.extract t) fun c => .ret (c, s)
  | .other x, s => lift (w x s)
/-- A host on the other calls may stand inside or outside the simulator. So one simulated adversary serves for all
later games, which see extracted points as parts of its messages. -/
def Commutes : Prop := ∀ (C T Q G Y α β σ : Type) (R : Q → Type) (RG : G → Type) (S : Regs) [Fintype C] [LinearOrder C]
  [Fintype Y] [Inhabited Y] (mark : C → Y → T) (t : Player S C T Y R α) o o' j k q d L (w : (x : Q) → σ → Prog G RG (R x × σ))
  (fin : α → σ → Prog G RG β) s, t.Caps (fun _ => false) (Slot o j) q d 0 → Law.Pointwise o o' k w →
  (t.serve (beside w) (fun a s => lift (fin a s)) s).Caps (fun _ => false) (Slot o' (j * k)) q d 0 ∧ ∀ φ,
  Alike (((compress mark t L).serve w fin s).shadow φ) ((compress mark (t.serve (beside w) (fun a s => lift (fin a s)) s) L).shadow φ)
/-- Each database in the vector has at most n entries. -/
def Within (n : ℕ) (φ : (regs S C Y).Basis → ℂ) : Prop := ∀ z, φ z ≠ 0 → (Finset.univ.filter fun c => db z c ≠ none).card ≤ n
/-- A query adds at most one entry, so a list of entries can hold the database. The cost of that list in gates is not
counted here. -/
def Sparse : Prop := ∀ (C T Q Y : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (φ : (regs S C Y).Basis → ℂ) n L, (∀ ψ, Within 0 (empty (C := C) (Y := Y) (S := S) ψ)) ∧ (Within n φ →
    (∀ l (f : S.X → Code C T Y R S.V), Within (n + l.card) (query L l f *ᵥ φ)) ∧ (∀ c v, Within (n + 1) (look L c v *ᵥ φ)) ∧
    (∀ P, Within n (onDB (part P) *ᵥ φ)) ∧ (∀ M, Within n (onOwn M *ᵥ φ)) ∧ ∀ l v, Within n (shift l v φ))
def Claim : Prop := Gentle ∧ Binding ∧ Stays ∧ Commutes ∧ Sparse
end Quantum.Extract
