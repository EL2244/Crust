import Gyre.Keyed.Quantum.Proof.Defs
/-! # What holds in each game on fixed tables while no clash has come -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {π : Primitives}

abbrev Table (p : Setup) (π : Primitives) := (x : Late.In (kinds p π) ⊕ Side p π) → Two Late.In.Out Side.Out x
/-- A program on fixed tables. -/
def onT {α : Type} (T : Table p π) (c : Tabs p π α) : Prog Empty Nil α := c.via fun x => pure (T x)
/-- The result of a program with no draw on fixed tables. -/
def evalT {α : Type} [Inhabited α] (T : Table p π) : Tabs p π α → α
  | .ret a => a | .draw .. => default | .ask x k => evalT T (k (T x))
instance (x : In p π) : Inhabited x.Out := by cases x <;> infer_instance
def Table.hash (T : Table p π) (x : Node p π) : Digest := T (.inl (.hash x))
def Table.keys (T : Table p π) (a : Address p) : (Party p → Key) × (Party p → Key) := T (.inr (.inr (.inr a)))
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop)
/-- The value that honest code reads. -/
def rd (m : Mem p π) (x : In p π) : x.Out := evalT T (look z ν True inlaid m x)
/-- The reply of the ideal service to `link i l`, for an honest `i`. -/
def linkOf (b : Book p.N π) (i l : Party p) : Option (π.kem.CT × Key) :=
  if l ∉ p.C then some ((z.link i l).1, (uniformKey p.C True z l (z.link i l).1).getD (z.link i l).2) else (b.links l).map (· i)
/-- The polynomials that the streams give to dealer `j`, and the parcel, header and points that it makes. -/
def streamAt (m : Mem p π) (r : ℕ) (sid : Digest) (j l : Party p) : Rows p Fq :=
  spread r (rd T z ν inlaid m (.stream ((T.keys (sid, j)).1 l) sid j l))
def polyAt (m : Mem p π) (r : ℕ) (sid : Digest) (M : Hellos p π) (j : Party p) : Rows p (Poly p) := fun t =>
  through (listed M) j (streamAt T z ν inlaid m r sid j · t)
def parcelAt (m : Mem p π) (r : ℕ) (b : Batch p π) (j l : Party p) : Option (Parcel π) :=
  ((b.M l).filter fun _ => l ≠ j).bind fun a =>
    (if (l, j) ∈ b.objections then some (π.wrap a.2 ((T.keys (b.sid, j)).2 l)) else linkOf z m.book j l).map fun e =>
      let k := (T.keys (b.sid, j)).1 l
      let κ : Digest := rd T z ν inlaid m (.kappa k b.sid j l)
      ⟨e.1, k + rd T z ν inlaid m (.mask (decide ((l, j) ∈ b.objections)) e.2 e.1 b.sid j l κ), κ,
        if l ∈ seeded (listed b.M) j then [] else
          flat r fun t => (polyAt T z ν inlaid m r b.sid b.M j t).at l - streamAt T z ν inlaid m r b.sid j l t⟩
def headAt (m : Mem p π) (r : ℕ) (b : Batch p π) (j : Party p) : Head p :=
  let d := (roll (listed b.M)).map fun l => T.hash (.parcel (parcelAt T z ν inlaid m r b j l))
  ⟨d, values (listed b.M) j (header r (polyAt T z ν inlaid m r b.sid b.M j) (T (.inl (.challenge (T.hash (.gamma b.sid j d)))))).sigma⟩
/-- Process `x` of `i` has dealt in the batch `sid`. -/
def Dealer (s : State p π) (sid : Digest) (i : Party p) (x : Proc p π) : Prop := x ∈ s.procs ∧ x.party = i ∧ x.batch.map (·.sid) = some sid
/-- Why the honest party `i` signed the digest `d` in the context `u`. -/
def Signed (s : State p π) (l : Log p π) (i : Party p) (d : Digest) : Use → Prop
  | .link => ∃ u, (.link u (z.kem i).1, d) ∈ l
  | .hello => ∃ x ∈ s.procs, x.party = i ∧ (.hello x.task i x.nonce x.spare.1, d) ∈ l
  | .header => ∃ x ∈ s.procs, x.party = i ∧ ∃ b ∈ x.batch, ∃ h ∈ x.own, (.head b.sid i h.1, d) ∈ l
  | .objection => ∃ c ∈ s.record, ∃ j ∈ p.C, (.objection (c.keys i).2 (c.keys j).1, d) ∈ l
  | .statement => ∃ x ∈ s.procs, x.party = i ∧ d ∈ x.said
  | .approval => ∃ rho t m, ∃ k : Digest × Digest, (.key rho t, k.2) ∈ l ∧ (.approval k m, d) ∈ l ∧ (i, (rho, t), m) ∈ s.approved
  | .certificate => True
/-- What holds of process number `n`. -/
structure Fine (m : Mem p π) (l : Log p π) (n : ℕ) (x : Proc p π) : Prop where
  honest : x.party ∉ p.C ∧ n < p.procs ∧ x.nonce = ν n
  task : ∃ c ∈ m.state.record, match x.job with
    | .keygen => (.task .keygen c.name none, x.task) ∈ l ∧ x.key = (0, 0, 0) ∧ x.s1 = 0
    | .sign a w B => (.task (.sign a w B) c.name (some x.key.2.2), x.task) ∈ l ∧ (.key x.key.1 x.key.2.1, x.key.2.2) ∈ l ∧
        ∃ k ∈ m.state.stored x.party a, k.rho = x.key.1 ∧ k.t = x.key.2.1 ∧ k.s1 = x.s1
  idle : x.batch = none → x.own = none ∧ x.seen = none ∧ x.said = [] ∧ x.halted = false ∧ x.keys = (fun _ => none) ∧ x.objected = ∅
  listed : ∀ b ∈ x.batch, (.list x.task b.M b.objections, b.sid) ∈ l ∧ b.M x.party = some (x.nonce, x.spare.1) ∧
    p.T ≤ #{i | (b.M i).isSome} ∧ #{i | (b.M i).isSome} ≤ p.T + p.f ∧
    (∀ i ∉ p.C, ∀ a ∈ b.M i, ∃ y ∈ m.state.procs, y.party = i ∧ y.task = x.task ∧ (y.nonce, y.spare.1) = a) ∧
    (∀ a ∈ b.objections, a.1 ≠ a.2 ∧ (b.M a.1).isSome ∧ (b.M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) ∧
    ∀ a, (b.M a).isSome → (a, x.party) ∈ b.objections ∨ (linkOf z m.book x.party a).isSome
  dealt : ∀ b ∈ x.batch, let r := rows x.job b.M
    (x.out, x.coins) = T.keys (b.sid, x.party) ∧ x.own = some (headAt T z ν inlaid m r b x.party, parcelAt T z ν inlaid m r b x.party) ∧
    (x.mine = fun t => (polyAt T z ν inlaid m r b.sid b.M x.party t).at x.party) ∧
    ∀ a, (b.M a).isSome → (.parcel (parcelAt T z ν inlaid m r b x.party a), T.hash (.parcel (parcelAt T z ν inlaid m r b x.party a))) ∈ l
  objected : x.objected ⊆ p.C
  keys : ∀ b ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ x.keys i, ∃ y, Dealer m.state b.sid i y ∧ y.out x.party = k
  said : ∀ b ∈ x.batch, ∀ d ∈ x.said, ∃ u V a, (.statement u b.sid V a, d) ∈ l
  halts : ∀ b ∈ x.batch, ∀ d ∈ x.said, ∃ u V a, (.statement u b.sid V a, d) ∈ l ∧ (u = 7 → a = 0 → x.halted = true)
  seen : ∀ V ∈ x.seen, ∀ i ∈ V.D, i = x.party ∨ (x.keys i).isSome
  approved : ∀ d ∈ x.approved, ∃ a, (.message a, d) ∈ l ∧ (x.party, (x.key.1, x.key.2.1), a) ∈ m.state.approved
variable (enc : Use × Digest → Bytes)
structure Sound (m : Mem p π) (l : Log p π) : Prop where
  log : ∀ a ∈ l, a.2 = T.hash a.1
  signed : ∀ a ∈ m.book.signed, a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧ Signed z m.state l a.1 d u
  procs : ∀ (n : ℕ) x, m.state.procs[n]? = some x → Fine T z ν inlaid m l n x
  record : m.state.procs ≠ [] → ∃ c ∈ m.state.record, Function.Injective fun i => (c.keys i).1
  forged : m.state.forged = false
  opened : ∀ a ∈ m.opened, ∃ x, Dealer m.state a.1 a.2 x
  early : m.state.record = none → m.state.first = []
  closed : ∀ a ∈ m.opened, ∃ x, Dealer m.state a.1 a.2 x ∧ x.halted = true
/-- The invariant is kept until a clash, the list only grows, and a clash stays. -/
def Kept : Prop := ∀ (p : Setup) (π : Primitives) (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E (T : Table p π) x s,
  Function.Injective enc → Function.Injective ω.2 →
  Leaves (fun y => s.2 <:+ y.2.2 ∧ (Sound T z (nth ω.2) (g = 3) enc s.1 s.2 → Clash y.2.2 ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2))
    (onT T (host g z ω enc mat Γ H E x s))
end Gyre.Keyed.Typed.Lifted
