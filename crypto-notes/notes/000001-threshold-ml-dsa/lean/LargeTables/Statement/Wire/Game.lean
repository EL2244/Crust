import LargeTables.Statement.Wire.Messages

/-! # Frazil for large groups on messages: the moves, and the game over ideal batches

The first part holds the moves after a pass, on the points that a party holds. It serves this game and the join with the engine. In the second part key
generation and batches are ideal, and give points. A value and the points of the f holders C⁺ fix all points of a wire, and the adversary names those of C⁺.

Items share wires. The first pass on an item names where its values lie, and what the wires hold in each slot, as functions of the key and of all nonces
or kits that were drawn by then. No test is made on these functions. The values of this item are written over its places. So the other slots and lanes may
hold values of other items, or values that the adversary names, where proofs/frazil-large.md has uniform ones. -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Row Plus Item Shares lookUp KeyTest product gram)
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-! ## Moves after a pass -/
/-- The adversary calls Hash, has a party send its Commit, asks for step 3, shows a party a key, or makes another call of Signers. -/
inductive Move
  | hash (z : Hash R) | commit (j : p.Party) (a : Name) | release (j : p.Party) (n : Name) (numbers : List Long) (count : ℕ) (π : Proof R)
  | show (j : p.Party) (n i : ℕ) (k : R.K) | late (x : Call p)
variable {R} in
abbrev Move.Reply : Move R → Type
  | hash z => z.Val | commit .. | release .. => Option (Message R) | «show» .. => Prop | late (.plus ..) => Plus | late _ => Option (Message R)
/-- The book, who has sent Commit, the table of H₊ and the points of each party. -/
structure Desk where
  book : Book p := {}
  committed : Set (p.Party × Name) := ∅
  shifts : p.Toss × Listing p × ℕ → Option Plus := fun _ => none
  mine : p.Party → Mine R := fun _ => {}
/-- The fixed answers of the ideal steps that messages replace. -/
def blank : (x : Ask p) → x.Reply
  | .key | .verdict .. => none | .nonce _ | .kit _ | .coin _ => () | .commit .. | .plus .. | .number .. => 0 | .complete _ => default
variable {R} (C : Finset p.Party) (Q : ℕ)
/-- The book after a call that asks neither the hash nor the vault. -/
def still (B : Book p) (x : Call p) : Book p := match Book.step C Q x B with | .ret r => r.2 | _ => B
namespace Desk
variable (W : Desk R) {X : Type} {Y : X → Type} (hashed : Bytes → With R X Y Out) (ν : Shares → PMF Pair)
/-- Party j has passed the batch of the attempt and has not sent its Commit, and the cap on attempts allows it. -/
def Waits (j : p.Party) (a : Name) : Prop :=
  W.book.mark j (.attempt a) = some .waits ∧ (j, a) ∉ W.committed ∧ (a ∈ W.book.committed ∨ W.book.tries < Q)
/-- The desk after this Commit. The first one on an attempt counts against the cap. -/
def commits (j : p.Party) (a : Name) : Desk R := { W with
  book := if a ∈ W.book.committed then W.book else { W.book with committed := insert a W.book.committed, tries := W.book.tries + 1 }
  committed := insert (j, a) W.committed }
def matrix : Mat := (W.book.key.map (·.1.2)).getD 0
/-- A step of the book, with H, H₊ and the fixed answers. -/
def booked (x : Call p) : With R X Y (x.Reply × Desk R) :=
  (fun r => (r.1.1, { W with book := r.1.2, shifts := r.2 })) <$> (Book.step C Q x W.book).serve (fun
    | .inl z, T => (·, T) <$> hashed z
    | .inr (.plus κ l i), T => sample (lookUp T (κ, l, i))
    | .inr z, T => pure (blank z, T)) W.shifts
/-- The view on which the body of position i of the list n was sent, in a chain. -/
def shown (j : p.Party) (n i : ℕ) : Option (View p) := (W.book.lists j n).bind fun o => if i < o.view.sent then some (home o.view i) else none

/-- One move, where honest parties draw their noise by ν. -/
def move : (x : Move R) → With R X Y (x.Reply × Desk R)
  | .hash z => (·, W) <$> look (.hash z)
  | .commit j a => if W.Waits Q j a then do
      let y ← sample (ν ((W.mine j).shares j a))
      (fun u => (some u, W.commits j a)) <$> (W.mine j).send C j [] W.matrix y (.commit a)
    else pure (none, W)
  -- A keeper sends its first release only after true.
  | .release j n numbers count π => (W.book.next j n numbers count).elim (pure (none, W)) fun o => do
      let ok ← if j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1 then π.holds C o.view j ((W.mine j).numbers o.chals o.view) else pure True
      if ok then (fun u => (some u, { W with book := still C Q W.book (.release j n numbers count) })) <$>
        (W.mine j).send C j o.chals W.matrix 0 (.release o.view)
      else pure (none, W)
  | .show j n i k => (W.shown j n i).elim (pure (False, W)) fun v => do
      pure (if k = (← look (.key .lock v i j)) then (True, { W with book := W.book.free j n i }) else (False, W))
  | .late (.plus κ l i) => W.booked C Q hashed (.plus κ l i)
  | .late (.list j l) => do
      let (r, W) ← W.booked C Q hashed (.list j l)
      if r.isSome then (fun u => (some u, W)) <$> (W.mine j).send C j [] W.matrix 0 (.list l) else pure (none, W)
  | .late (.number j n toss) => do
      let (r, W) ← W.booked C Q hashed (.number j n toss)
      r.elim (pure (none, W)) fun o => (fun u => (some u, W)) <$> (W.mine j).send C j o.1.chals W.matrix 0 (.number o.1.view)
  -- A party takes w* only after its own Commit.
  | .late (.take j a w) => pure (none, if (j, a) ∈ W.committed then { W with book := still C Q W.book (.take j a w) } else W)
  | .late (.close j n) => pure (none, { W with book := still C Q W.book (.close j n) })
  | .late (.spend j y) => pure (none, { W with book := still C Q W.book (.spend j y) })
  | .late (.restart j) => pure (none, { W with book := still C Q W.book (.restart j) })
  | .late .key | .late (.nonce _) | .late (.kit _) | .late (.coin _) | .late (.commit ..) | .late (.hold ..) | .late (.release ..) | .late (.ask _)
  | .late (.reclaim ..) => pure (none, W)
end Desk

/-! ## Ideal batches -/
variable (R) in
/-- What the first pass on an item names: places, the slots of its wires, and the points of C⁺. -/
inductive Named
  | attempt (a : Name) (at' : Places R) (x₁ : (Name → Pair) → Vec 5 (R.σ → R.short.P)) (x₂ : (Name → Pair) → Vec 6 (R.σ → R.short.P))
      (u : Pair → (Name → Pair) → Fin 256 → R.short.P) (y : p.Party → AttemptPoints R)
  | kit (κ : Name) (lane : R.long.Lane) (rho : (Name → Kit) → R.long.P) (y : p.Party → KitPoints R)
  | coin (n : Name) (y : p.Party → R.K)
namespace Named
def item : Named R → Item | attempt a .. => .attempt a | kit κ .. => .kit κ | coin n _ => .coin n
/-- The wires hold x₁, 2 x₂, u and ρ of this item at its places, whatever the key, the nonces and the kits are. -/
def Right : Named R → Prop
  | attempt a at' x₁ x₂ u _ => ∀ s X, (∀ i, R.short.out (x₁ X i (at'.x₁ i).1) (at'.x₁ i).2 = (X a).1 i) ∧
      (∀ i, R.short.out (x₂ X i (at'.x₂ i).1) (at'.x₂ i).2 = 2 * (X a).2 i) ∧ ∀ k, R.short.out (u s X k) (at'.u k) = product (X a) s k
  | kit κ lane rho _ => ∀ K, R.long.out (rho K) lane = (K κ).mask.val
  | coin .. => True
/-- The element y with the value v in lane b. -/
def written (k : Ring p.Party R.σ) (y : k.P) (b : k.Lane) (v : k.A) : k.P := y + k.inn (Pi.single b (v - k.out y b))
/-- The wires, put right: the values of this item are written over its places. Wires that are right stay as they are. -/
def fixed : Named R → Named R
  | attempt a at' x₁ x₂ u y => let put (m : R.σ → R.short.P) (z : Place R) (v : ℤ) := update m z.1 (written R.short (m z.1) z.2 v)
    attempt a at' (fun X i => put (x₁ X i) (at'.x₁ i) ((X a).1 i)) (fun X i => put (x₂ X i) (at'.x₂ i) (2 * (X a).2 i))
      (fun s X k => written R.short (u s X k) (at'.u k) (product (X a) s k)) y
  | kit κ lane rho y => kit κ lane (fun K => written R.long (rho K) lane (K κ).mask.val) y
  | coin n y => coin n y
variable (R) in
/-- The further values of one item: blinds for an attempt, and a cover with trace zero for a kit. -/
abbrev Drawn := (Fin p.T → R.K) × LinearMap.ker R.long.tr
/-- What party j adds to its points at its pass, for the key s, the vault V and the values d. -/
def learn (C' : Finset p.Party) (s : Pair) (V : Vault p) (d : Drawn R) : Named R → p.Party → Mine R → Mine R
  | attempt a at' x₁ x₂ u y, j, m => { m with
      places := update m.places a (some at')
      attempt := update m.attempt a
        { x₁ := fun i => R.short.fill univ C' (x₁ V.nonces i) (fun l => (y l).x₁ i) j, x₂ := fun i => R.short.fill univ C' (x₂ V.nonces i) (fun l => (y l).x₂ i) j
          u := fun k => R.short.fill {R.base} C' (fun _ => u s V.nonces k) (fun l => (y l).u k) j, μ := bundled (R := R) C' (V.masks a) (y · |>.μ) j
          blind := fun i => R.ptsK.fill R.slotK C' (d.1 i) (fun l => (y l).blind i) j } }
  | kit κ lane rho y, j, m => { m with
      lane := update m.lane κ lane
      kit := update m.kit κ
        { rho := R.long.fill {R.base} C' (fun _ => rho V.kits) (y · |>.rho) j, cover := R.long.fill {R.base} C' (fun _ => d.2) (y · |>.cover) j
          bit := fun b => R.ptsK.fill R.slotK C' (if (V.kits κ).Passes b.val then 1 else 0) (fun l => (y l).bit b) j } }
  | coin n y, j, m => { m with coin := update m.coin n (R.ptsK.fill R.slotK C' (R.enc (V.coins n)) y j) }
end Named
/-- The points of j of the key s, from the points y of C⁺. -/
def keyPoints (C' : Finset p.Party) (s : Pair) (y : p.Party → KeyPoints R) (j : p.Party) : KeyPoints R where
  turn ς := bundled (R := R) C' (modq (rot (ς.val : ZMod 512) s.1)) (fun l => (y l).turn ς) j
  gram k := R.long.fill {R.base} C' (fun _ => gram s k) (fun l => (y l).gram k) j

variable (R) in
/-- The adversary asks for the key, names the points of C⁺ on it, has an item drawn, lets a party pass, or moves. -/
inductive Turn | key | share (y : p.Party → KeyPoints R) | make (y : Item) | hold (j : p.Party) (y : Named R) | move (x : Move R)
abbrev Turn.Reply : Turn R → Type | key => Option Public | move x => x.Reply | _ => Unit
variable (R) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Turn R) (Two (fun _ => Out) Turn.Reply) α
variable (R) in
/-- The desk, the vault, whether the key is shared, and for each item what a party learns at its pass. -/
structure Stock where
  desk : Desk R := {}
  vault : Vault p := {}
  shared : Prop := False
  wires : Item → Option (p.Party → Mine R → Mine R) := fun _ => none
/-- The call that draws an item. -/
def making : Item → Call p | .attempt a => .nonce a | .kit κ => .kit κ | .coin n => .coin n
/-- A party may pass: it is honest, the key is shared, and the item is drawn and new to it. -/
def Passing (B : Book p) (shared : Prop) (j : p.Party) (y : Named R) : Prop := j ∉ C ∧ shared ∧ y.item ∈ B.made ∧ B.mark j y.item = none
def hashed (z : Bytes) : With R Bytes (fun _ => Out) Out := call (R := Two (fun _ => Out) Table.Val) (.inl z)
variable (C' : Finset p.Party) (ν : Shares → PMF Pair)
/-- A step of the book with the true answers of the vault. -/
def Stock.asks (s : Stock R) (key : Key) (x : Call p) : With R Bytes (fun _ => Out) (x.Reply × Stock R) :=
  (fun r => (r.1.1, { s with desk := { s.desk with book := r.1.2 }, vault := r.2 })) <$> (Book.step C Q x s.desk.book).serve (fun
    | .inl z, V => (·, V) <$> hashed z | .inr z, V => sample (Vault.answer key z V)) s.vault
/-- One turn under a key. -/
def turn (key : Key) : (x : Turn R) → Stock R → With R Bytes (fun _ => Out) (x.Reply × Stock R)
  | .key, s => s.asks C Q key .key
  | .share y, s => pure ((), if s.desk.book.key ≠ none ∧ ¬ s.shared then
      { s with shared := True, desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' key.2 y j } } } else s)
  | .make y, s => (fun r => ((), r.2)) <$> s.asks C Q key (making y)
  | .hold j y, s => let y := y.fixed
    if Passing C s.desk.book s.shared j y then do
      let w := (s.wires y.item).getD (y.learn C' key.2 s.vault (← sample (unif (Named.Drawn R))))
      pure ((), { s with
        wires := update s.wires y.item (some w)
        desk := { s.desk with book := still C Q s.desk.book (.hold j y.item), mine := update s.desk.mine j (w j (s.desk.mine j)) } })
    else pure ((), s)
  | .move x, s => (fun r => (r.1, { s with desk := r.2 })) <$> s.desk.move C Q hashed ν x
/-- The game of Sampled on messages, for a set C' = C⁺ of f holders. -/
def game {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : P Prop := do
  let (key, w) ← sample start
  let ((msg, σ), s) ← aside Table.law ((A w).serve (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn C Q C' ν key x s) {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

end LargeTables.Wire
