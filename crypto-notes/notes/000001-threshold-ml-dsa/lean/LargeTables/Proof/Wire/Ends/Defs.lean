import LargeTables.Proof.Wire.Fixed
import LargeTables.Proof.Wire.Plan
import Common.KeyOnly.Proof.Whole

/-! # The signer as a caller of the board, under a fixed function in place of the hash -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares Plus lookUp gram)
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {R : Rings p}

/-! ## Steps of the book -/
abbrev Shifts (p : Profile) := p.Toss × Listing p × ℕ → Option Plus
variable (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
/-- The answers on messages: g, H₊ and fixed values. -/
def half : (z : Bytes ⊕ Ask p) → Shifts p → PMF (Two (fun _ => Out) Ask.Reply z × Shifts p)
  | .inl z, T => .pure (g z, T)
  | .inr (.plus κ l i), T => lookUp T (κ, l, i)
  | .inr z, T => .pure (blank z, T)
/-- The true answers. -/
def whole : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (g z, V)
  | .inr z, V => Vault.answer key z V
/-- Desk.booked under g. -/
def booked (W : Desk R) (x : Call p) : PMF (x.Reply × Desk R) :=
  (lawWith (half g) (Book.step C Q x W.book) W.shifts).map fun r => (r.1.1, { W with book := r.1.2, shifts := r.2 })

/-! ## The state and the jobs -/
variable (R) in
/-- The desk, whose points are those that the translator keeps, the vault, what the first pass on an item named, and the noises of each attempt. -/
structure State where
  desk : Desk R := {}
  vault : Vault p := {}
  shared : Prop := False
  named : Item → Option (Named R × Set Item) := fun _ => none
  noise : Name → p.Party → Pair := 0
/-- The nonces and kits among the items seen. -/
def cutNonces (seen : Set Item) (X : Name → Pair) : Name → Pair := fun b => if .attempt b ∈ seen then X b else 0
def cutKits (seen : Set Item) (K : Name → Kit) : Name → Kit := fun b => if .kit b ∈ seen then K b else ⟨0, 0, 0⟩
/-- The points of the key and of the items that meet P. -/
def only (P : Item → Prop) (m : Mine R) : Mine R where
  key := m.key
  attempt a := if P (.attempt a) then m.attempt a else {}
  places a := if P (.attempt a) then m.places a else none
  kit κ := if P (.kit κ) then m.kit κ else {}
  lane κ := if P (.kit κ) then m.lane κ else R.first
  coin n := if P (.coin n) then m.coin n else 0
namespace State
variable (s : State R)
/-- The values of u, ρ and Γ in the place of points. -/
def values : Mine R where
  key := { gram := fun k => gram key.2 k }
  attempt a := match s.named (.attempt a) with | some (.attempt _ _ _ _ u _, seen) => { u := u key.2 (cutNonces seen s.vault.nonces) } | _ => {}
  places a := match s.named (.attempt a) with | some (.attempt _ at' .., _) => some at' | _ => none
  kit κ := match s.named (.kit κ) with | some (.kit _ _ rho _, seen) => { rho := rho (cutKits seen s.vault.kits) } | _ => {}
  lane κ := match s.named (.kit κ) with | some (.kit _ lane .., _) => lane | _ => R.first
/-- The job of Commit on an attempt, with the noises y. -/
def commitJob (y : p.Party → Pair) (a : Name) : Job R :=
  ⟨s.desk.matrix, fun c => only (· = .attempt a) (s.desk.mine c), y, s.vault.masks a, default, 0, fun _ _ => False, 0⟩
/-- The job of a list, which reads the key and the items of this list alone. -/
def listJob (l : Listing p) : Job R := let x := position ({ list := l } : View p); let n := l.positions.length
  ⟨s.desk.matrix, fun c => only (· ∈ l.all) (s.desk.mine c), 0, 0, s.vault.coins l.coin,
    fun i c => if i < n then (s.values key).masked (x i).attempt (x i).kit c else 0, fun i b => i < n ∧ (s.vault.kits (x i).kit).Passes b.val,
    fun i c => if i < n then s.vault.masks (x i).attempt + modq (scale c key.2.1) else 0⟩
def onDesk (W : Desk R) : State R := { s with desk := W }
def onBook (B : Book p) : State R := { s with desk := { s.desk with book := B } }
/-- All noises of an attempt, as the ideal Commit draws them. -/
def noises (a : Name) : PMF (p.Party → Pair) := (((s.named (.attempt a)).bind (Named.split C C')).map fun u =>
  each p.N fun j => if j ∈ C then pure 0 else ν (u.shares a s.vault.nonces j)).getD (pure 0)
end State

/-! ## The caller -/
def post (x : Post R) : Env R x.Reply := call (R := Post.Reply) x
/-- Desk.move, with messages, tests and showings left to the board. -/
def outerMove : (x : Move R) → State R → Env R (x.Reply × State R)
  | .hash z, s => (·, s) <$> post (.hash z)
  | .commit j a, s => if s.desk.Waits Q j a then do
      let y ← if a ∈ s.desk.book.committed then pure s.noise else update s.noise a <$> sample (s.noises C C' ν a)
      (fun u => (some ⟨.commit a, u⟩, { s with desk := s.desk.commits j a, noise := y })) <$> post (.send j (.commit a) (s.commitJob (y a) a) [])
    else pure (none, s)
  | .release j n numbers count π, s => (s.desk.book.next j n numbers count).elim (pure (none, s)) fun o => do
      let ok : Prop ← if j ∈ keepers o.view.list.signers ∧ o.view.counts.length = 1 then post (.test j o.view π) else pure True
      if ok then ((fun u => (some ⟨.release o.view, u⟩, s.onBook (still C Q s.desk.book (.release j n numbers count)))) <$>
        post (.send j (.release o.view) (s.listJob key o.view.list) o.chals))
      else pure (none, s)
  | .show j n i k, s => (s.desk.shown j n i).elim (pure (False, s)) fun v =>
      (fun ok : Prop => if ok then (True, s.onBook (s.desk.book.free j n i)) else (False, s)) <$> post (.show j v (.ofNat 16 i) k)
  | .late (.plus κ l i), s => (fun r => (r.1, s.onDesk r.2)) <$> sample (booked g C Q s.desk (.plus κ l i))
  | .late (.list j l), s => do
      let r ← sample (booked g C Q s.desk (.list j l))
      if r.1.isSome then (fun u => (some ⟨.list l, u⟩, s.onDesk r.2)) <$> post (.send j (.list l) (s.listJob key l) []) else pure (none, s.onDesk r.2)
  | .late (.number j n toss), s => do
      let r ← sample (booked g C Q s.desk (.number j n toss))
      r.1.elim (pure (none, s.onDesk r.2)) fun o =>
        (fun u => (some ⟨.number o.1.view, u⟩, s.onDesk r.2)) <$> post (.send j (.number o.1.view) (s.listJob key o.1.view.list) o.1.chals)
  | .late (.take j a w), s => pure (none, if (j, a) ∈ s.desk.committed then s.onBook (still C Q s.desk.book (.take j a w)) else s)
  | .late (.close j n), s => pure (none, s.onBook (still C Q s.desk.book (.close j n)))
  | .late (.spend j y), s => pure (none, s.onBook (still C Q s.desk.book (.spend j y)))
  | .late (.restart j), s => pure (none, s.onBook (still C Q s.desk.book (.restart j)))
  | .late .key, s | .late (.nonce _), s | .late (.kit _), s | .late (.coin _), s | .late (.commit ..), s | .late (.hold ..), s | .late (.release ..), s
  | .late (.ask _), s | .late (.reclaim ..), s => pure (none, s)
/-- A step of the book with the true answers. -/
def asks (s : State R) (x : Call p) : PMF (x.Reply × State R) :=
  (lawWith (whole g key) (Book.step C Q x s.desk.book) s.vault).map fun r => (r.1.1, { s.onBook r.1.2 with vault := r.2 })
/-- The state after the first pass on an item names its wires. -/
def State.name (s : State R) (y : Named R) : State R := if s.named y.item = none then { s with
  named := update s.named y.item (some (y, s.desk.book.made)), desk := { s.desk with mine := fun c => y.learn C' 0 {} 0 c (s.desk.mine c) } } else s
def outerTurn : (x : Turn R) → State R → Env R (x.Reply × State R)
  | .key, s => sample (asks g C Q key s .key)
  | .share y, s => pure ((), if s.desk.book.key ≠ none ∧ ¬ s.shared then
      { s with shared := True, desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' 0 y j } } } else s)
  | .make y, s => (fun r => ((), r.2)) <$> sample (asks g C Q key s (making y))
  | .hold j y, s => let y := y.fixed
    pure ((), if Tested C s.desk.book s.shared (s.named y.item = none) j y then
      (s.name C' y).onBook (still C Q s.desk.book (.hold j y.item)) else s)
  | .move x, s => outerMove g C C' Q ν key x s
def outerHost : (x : Bytes ⊕ Turn R) → State R → Env R (Two (fun _ => Out) Turn.Reply x × State R)
  | .inl z, s => pure (g z, s)
  | .inr x, s => outerTurn g C C' Q ν key x s
/-- The last test. -/
def won (a : Bytes × Sig) (B : Book p) : P Prop := do pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ B.key ≠ none ∧ a.1 ∉ B.signed)
/-- The whole game as a caller of the board. -/
def outer {W : Type} (start : PMF (Key × W)) (A : W → Player R (Bytes × Sig)) : Env R Prop := do
  let y ← sample start
  let r ← (A y.2).serve (outerHost g C C' Q ν y.1) {}
  sample (fixed (V := fun _ => Out) g (won y.1 r.1 r.2.desk.book))

/-! ## Weakest preconditions beside the record -/
/-- Each post meets P, and on the replies that meet ok the program ends in Φ. -/
def Wp {α : Type} (P : Rec R → Post R → Prop) (ok : Rec R → (x : Post R) → x.Reply → Prop) : Env R α → Rec R → (α → Rec R → Prop) → Prop
  | .ret a, B, Φ => Φ a B
  | .draw l k, B, Φ => ∀ b ∈ l.support, Wp P ok (k b) B Φ
  | .ask x k, B, Φ => P B x ∧ ∀ r, ok B x r → Wp P ok (k r) (B.after C x r) Φ
/-- On all replies each post is allowed. -/
abbrev Always {α : Type} := Wp (R := R) (α := α) C (fun B x => B.Allows C x) fun _ _ _ => True
/-- On strict replies each post is allowed and fresh. -/
abbrev Strictly {α : Type} := Wp (R := R) (α := α) C (fun B x => B.Allows C x ∧ B.Fresh C x) fun B x r => B.Strict x r

/-! ## The parts -/
def PartFair : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (W : Type) (ν : Shares → PMF Pair) (start : PMF (Key × W))
  (A : W → Player R (Bytes × Sig)) g, Fine (R := R) C C' → Fair C (outer g C C' Q ν start A) {}
def PartReal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (W : Type) (ν : Shares → PMF Pair) (start : PMF (Key × W))
  (A : W → Player R (Bytes × Sig)) g, Fine (R := R) C C' →
  fixed (V := fun _ => Out) g (game C Q C' ν start A) True ≤ win₁ C C' (beside' (realO C C') (outer g C C' Q ν start A))
def PartCounts : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (W : Type) (ν : Shares → PMF Pair) (start : PMF (Key × W))
  (A : W → Player R (Bytes × Sig)) g h h' m, (∀ w, (A w).Calls h h' m) → Law.Calls counted (outer g C C' Q ν start A) (h' + m)
def PartRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (W : Type) (ν : Shares → PMF Pair) (start : PMF (Key × W))
  (A : W → Player R (Bytes × Sig)) g, Fine (R := R) C C' →
  win₁ C C' (beside' (leanO C C') (outer g C C' Q ν start A)) ≤ fixed (V := fun _ => Out) g (gameShown ν C Q start fun w => translate C Q C' (A w)) True

end LargeTables.Wire.Ends
