import Gyre.Records.Quantum.Proof.Defs
/-! # What holds in each game on fixed tables while no clash has come -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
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
/-- The keys of an address, by the number of the receiver. -/
def Table.keys (T : Table p π) (a : Address) : ℕ → Key := nth (T (.inr (.inr (.inr a))))
variable (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (inlaid : Prop)
/-- The value that honest code reads. -/
def rd (m : Mem p π) (x : In p π) : x.Out := evalT T (look z ν True False inlaid m x)

/-! ## Links -/
/-- The ciphertext of a link, and its key on the ideal service. -/
def linkV (t : Tag π.seats) (s : Slot π) : π.kem.CT × Key := ((z.link t s).1, (uniformKey True z s (z.link t s).1).getD (z.link t s).2)
/-- The kept encapsulation of slot `a` to the key `ek`. -/
def wrapOf (b : Book p.N π) (a : Slot π) (ek : π.kem.EK) : Option (π.kem.CT × Key) :=
  if ∃ c ∉ b.shown, (z.kem c).1 = ek then none else (b.wraps.find? (·.1 = (a, ek))).map (·.2)
/-- The value of `linkTo`, read from the book after the call. -/
def linkOf (σ : Drawn p π) (b : Book p.N π) (a : Slot π) (i : Party p) (u : Digest) (c : Committee p) (ek : π.kem.EK) : Option (π.kem.CT × Key) :=
  match σ.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u, σ.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u with
  | some s, _ => (seatOf π c i).map fun k => linkV z (tag k false) s
  | none, some s => (seatOf π c i).map fun k => linkV z (tag k true) s
  | none, none => wrapOf z b a ek
/-- The encapsulation of process `x` to the key `ek`. -/
def linkFor (m : Mem p π) (x : Proc p π) (ek : π.kem.EK) : Option (π.kem.CT × Key) :=
  linkOf z m.state.seeds m.book x.slot x.party x.duty.purpose x.duty.who.com ek

/-! ## What a dealer and a giver make -/
/-- The polynomials that the streams give to the dealer `x` in the batch `b`, and the parcel, header and points that it makes. -/
def streamAt (m : Mem p π) (x : Proc p π) (b : Batch p π) (l : Party p) : Rows p Fq :=
  if (b.M l).isSome then spread (x.duty.rows b.M) (rd T z ν inlaid m (.stream (x.out l) b.sid (x.num x.party) (x.num l))) else 0
def polyAt (m : Mem p π) (x : Proc p π) (b : Batch p π) : Rows p (Poly p) := fun t =>
  through x.duty.who.com (listed b.M) x.party (streamAt T z ν inlaid m x b · t)
def parcelAt (m : Mem p π) (x : Proc p π) (b : Batch p π) (l : Party p) : Option (Parcel π) :=
  ((b.M l).filter fun _ => l ≠ x.party).bind fun a =>
    (if (l, x.party) ∈ b.objections then some (π.wrap a.2 (x.coins l)) else linkFor z m x (x.duty.who.keys l)).map fun e =>
      let κ : Digest := rd T z ν inlaid m (.kappa (x.out l) b.sid (x.num x.party) (x.num l))
      ⟨e.1, x.out l + rd T z ν inlaid m (.mask (decide ((l, x.party) ∈ b.objections)) e.2 e.1 b.sid (x.num x.party) (x.num l) κ), κ,
        if l ∈ seeded x.duty.who.com (listed b.M) x.party then [] else
          flat (x.duty.rows b.M) fun t => x.duty.who.com.at (polyAt T z ν inlaid m x b t) l - streamAt T z ν inlaid m x b l t⟩
def headAt (m : Mem p π) (x : Proc p π) (b : Batch p π) : Head p :=
  let d := (roll x.duty.who.com (listed b.M)).map fun l => T.hash (.parcel (parcelAt T z ν inlaid m x b l))
  ⟨d, values x.duty.who.com (listed b.M) x.party (header (x.duty.rows b.M) (polyAt T z ν inlaid m x b)
    (T (.inl (.challenge (T.hash (.gamma b.sid (x.num x.party) d)))))).sigma⟩
/-- The parcel of the giver `x` for the newcomer `j`, with the noted share. -/
def giftAt (m : Mem p π) (x : Proc p π) (sid V : Digest) (j : Party p) : Option (Gift π) :=
  (linkFor z m x (x.duty.next.keys j)).map fun e => (e.1, fun k => m.gifts (sid, x.num x.party) (num x.duty.next.com j) e.1 k +
    nth (show Long from rd T z ν inlaid m (.give e.2 e.1 sid V (x.num x.party) (num x.duty.next.com j))) k)
/-- Process `x` of `i` has dealt in the batch `sid`. -/
def Dealer (s : State p π) (sid : Digest) (i : Party p) (x : Proc p π) : Prop := x ∈ s.procs ∧ x.party = i ∧ x.batch.map (·.sid) = some sid
/-- Process `x` has dealt at the address `a`. -/
def DealerAt (s : State p π) (a : Address) (x : Proc p π) : Prop := Dealer s a.1 x.party x ∧ x.num x.party = a.2
/-- The process has released a resharing at the view `V`, and `ds` holds the digests of its parcels for honest newcomers. -/
def Gave (m : Mem p π) (l : Log p π) (x : Proc p π) (sid V : Digest) (ds : List Digest) : Prop :=
  (∃ a n, x.duty.job = .reshare a n) ∧ Told x ∧ (∃ u e, ∃ y ∈ x.said, (.body [], e) ∈ l ∧ (.statement u sid V e, y) ∈ l) ∧
    ∀ j ∈ x.duty.next.com.members, j ∉ p.C →
      ∃ w ∈ giftAt T z ν inlaid m x sid V j, ∃ e, (.gift w, e) ∈ l ∧ ds[(everyone x.duty.next.com).idxOf j]? = some e
/-- Why the honest party `i` signed the digest `d` in the context `u`. -/
def Signed (m : Mem p π) (l : Log p π) (i : Party p) (d : Digest) : Use → Prop
  | .link => ∃ u o ek, (.link u ek, d) ∈ l ∧ (i, u, o, ek) ∈ m.state.seeds
  | .hello => ∃ x ∈ m.state.procs, x.party = i ∧ (.hello x.duty.task (x.num i) x.nonce x.spare.1, d) ∈ l
  | .header => ∃ x ∈ m.state.procs, x.party = i ∧ ∃ b ∈ x.batch, ∃ h ∈ x.own, (.head b.sid (x.num i) (h.1.lines x.duty.who.com), d) ∈ l
  | .objection => ∃ ek vk, (.objection ek vk, d) ∈ l ∧ ∀ j ∉ p.C, vk ≠ some (z.public j)
  | .statement => ∃ x ∈ m.state.procs, x.party = i ∧ d ∈ x.said
  | .approval => ∃ rho t a, ∃ k : Digest × Digest, (.key rho t, k.2) ∈ l ∧ (.approval k a, d) ∈ l ∧ (i, k.1, (rho, t), a) ∈ m.state.approved
  | .given => ∃ x ∈ m.state.procs, x.party = i ∧ ∃ b ∈ x.batch, ∃ V ds, (.given x.duty.task b.sid V ds, d) ∈ l ∧
      Gave T z ν inlaid m l x b.sid V ds
  | .certificate | .stored => True

/-! ## Records, tasks, slots and stored shares -/
/-- Each honest member has drawn its key in the record for the purpose `u`. -/
def Covers (σ : Drawn p π) (c : Record p π) (u : Digest) : Prop := ∀ i ∈ c.com.members, i ∉ p.C → ∃ o, (i, u, o, c.keys i) ∈ σ
/-- The link key in slot `n`, with its purpose and the purpose of the old record. -/
structure Slotted (l : Log p π) (n : ℕ) (a : Party p × Digest × Option Digest × π.kem.EK) : Prop where
  honest : a.1 ∉ p.C
  key : ∃ h : n < π.slots, (z.kem ⟨n, h⟩).1 = a.2.2.2
  purpose : ∃ label origin parent f T ids, (.purpose label origin parent f T ids, a.2.1) ∈ l ∧ a.1 ∈ (seats z.public f T ids).members ∧
    a.2.2.1.elim (parent = 0) fun v => ∃ links, (.record v links, parent) ∈ l
/-- Party `i` holds the share `s1` under the name, with the record and key of the task. -/
def Holds (s : State p π) (i : Party p) (name : Digest) (d : Duty p π) (s1 : Vec 5 Fq) : Prop :=
  s.stored i name = some (⟨i, name, d.key.1, d.key.2.1, d.who, d.purpose, d.committee, d.root, d.fit⟩, s1)
/-- A stored share comes from a key generation of its party, or from a resharing that an honest party has released. -/
def Came (s : State p π) (l : Log p π) (k : Held p π) : Prop :=
  ∃ x ∈ s.procs, ∃ b ∈ x.batch, ∃ V d, (.name b.sid V d, k.name) ∈ l ∧ (.key k.rho k.t, d) ∈ l ∧
    ((∃ n, x.duty.job = .keygen n) ∧ x.party = k.party ∧ k.record = x.duty.who ∧ k.root = k.name ∧ k.fit = k.record.com.Fit ∨
      (∃ a n, x.duty.job = .reshare a n) ∧ Told x ∧ k.record = x.duty.next ∧ (k.rho, k.t) = (x.duty.key.1, x.duty.key.2.1) ∧
        k.root = x.duty.root ∧ k.fit = (x.duty.fit ∧ k.record.com.Fit) ∧ x.duty.who.com.Fit)
variable [Inhabited π.kem.EK]
/-- A record that has passed the checks, with the digests of its purpose and of itself. -/
structure Named (l : Log p π) (c : Record p π) (u a : Digest) : Prop where
  purpose : (.purpose c.label c.origin c.parent c.f c.T c.ids, u) ∈ l
  record : (.record u c.links, a) ∈ l
  seated : Seated z.public c
  ok : c.com.Ok
  one : 1 ≤ c.com.f
  inj : Set.InjOn c.keys c.com.members
  links : (everyone c.com).map c.keys = c.links
  ids : (everyone c.com).map c.vk = c.ids.map some
/-- A task with the digests that name it. -/
structure Tasked (l : Log p π) (d : Duty p π) : Prop where
  who : Named z l d.who d.purpose d.committee
  job : match d.job with
    | .keygen n => (.task (.keygen n) d.committee none none, d.task) ∈ l ∧ d.key = (0, 0, 0) ∧ d.next = d.who ∧ d.who.origin = 0 ∧ d.who.parent = 0 ∧
        d.root = 0 ∧ d.fit = d.who.com.Fit
    | .sign a w B => (.task (.sign a w B) d.committee (some d.key.2.2) none, d.task) ∈ l ∧ (.key d.key.1 d.key.2.1, d.key.2.2) ∈ l
    | .reshare a n => (∃ u e, (.task (.reshare a n) d.committee (some d.key.2.2) (some e), d.task) ∈ l ∧ Named z l d.next u e) ∧
        (.key d.key.1 d.key.2.1, d.key.2.2) ∈ l ∧ d.next.origin = a ∧ d.next.parent = d.committee
/-- What holds of a stored share. -/
structure Stored (s : State p π) (l : Log p π) (k : Held p π) : Prop where
  honest : k.party ∉ p.C
  member : k.party ∈ k.record.com.members
  named : Named z l k.record k.purpose k.committee
  covers : Covers s.seeds k.record k.purpose
  came : Came s l k
/-- What holds of process number `n`. -/
structure Fine (m : Mem p π) (l : Log p π) (n : ℕ) (x : Proc p π) : Prop where
  honest : x.party ∉ p.C ∧ n < p.procs ∧ x.nonce = ν n
  task : Tasked z l x.duty
  member : x.party ∈ x.duty.who.com.members
  covers : Covers m.state.seeds x.duty.who x.duty.purpose
  slot : ∃ o, m.state.seeds[x.slot.val]? = some (x.party, x.duty.purpose, o, x.duty.who.keys x.party)
  share : match x.duty.job with
    | .keygen _ => x.s1 = 0
    | .sign a .. | .reshare a _ => Holds m.state x.party a x.duty x.s1
  newcomers : ∀ {k} a, x.duty.job = .reshare a k → ∀ j ∈ x.duty.next.com.members, j ∉ p.C →
    ∃ u e, Named z l x.duty.next u e ∧ (j, u, some x.duty.purpose, x.duty.next.keys j) ∈ m.state.seeds
  idle : x.batch = none → x.own = none ∧ x.seen = none ∧ x.said = [] ∧ x.halted = false ∧ x.keys = (fun _ => none) ∧ x.objected = ∅
  listed : ∀ b ∈ x.batch, (.list x.duty.task (hellos x.duty.who.com b.M) (pairs x.duty.who.com b.objections), b.sid) ∈ l ∧
    b.M x.party = some (x.nonce, x.spare.1) ∧
    x.duty.who.com.T ≤ #{i | (b.M i).isSome} ∧ #{i | (b.M i).isSome} ≤ x.duty.who.com.T + x.duty.who.com.f ∧
    (∀ i ∉ p.C, ∀ a ∈ b.M i, ∃ y ∈ m.state.procs, y.party = i ∧ y.duty.task = x.duty.task ∧ (y.nonce, y.spare.1) = a) ∧
    (∀ a ∈ b.objections, a.1 ≠ a.2 ∧ (b.M a.1).isSome ∧ (b.M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) ∧
    ∀ a, (b.M a).isSome → (a, x.party) ∈ b.objections ∨ (linkFor z m x (x.duty.who.keys a)).isSome
  within : ∀ b ∈ x.batch, ∀ i, (b.M i).isSome → i ∈ x.duty.who.com.members
  dealt : ∀ b ∈ x.batch, (∀ a, (b.M a).isSome → x.out a = T.keys (b.sid, x.num x.party) (x.num a)) ∧
    x.own = some (headAt T z ν inlaid m x b, parcelAt T z ν inlaid m x b) ∧
    (x.mine = fun t => x.duty.who.com.at (polyAt T z ν inlaid m x b t) x.party) ∧
    ∀ a, (b.M a).isSome → (.parcel (parcelAt T z ν inlaid m x b a), T.hash (.parcel (parcelAt T z ν inlaid m x b a))) ∈ l
  address : ∀ b ∈ x.batch, ((b.sid, x.num x.party), (p.C ∩ x.duty.who.com.members).image x.num) ∈ m.dealt
  objected : x.objected ⊆ p.C
  keys : ∀ b ∈ x.batch, ∀ i ∉ p.C, ∀ k ∈ x.keys i, ∃ y, Dealer m.state b.sid i y ∧ y.out x.party = k
  keyed : ∀ b ∈ x.batch, ∀ i, (x.keys i).isSome → (b.M i).isSome ∧ i ≠ x.party
  said : ∀ b ∈ x.batch, ∀ d ∈ x.said, ∃ u V a, (.statement u b.sid V a, d) ∈ l
  halts : ∀ b ∈ x.batch, ∀ d ∈ x.said, ∃ u V a, (.statement u b.sid V a, d) ∈ l ∧ (u = 7 → a = 0 → x.halted = true)
  seen : ∀ V ∈ x.seen, ∀ i ∈ V.D, i = x.party ∨ (x.keys i).isSome
  dealers : ∀ V ∈ x.seen, x.party ∈ V.D ∧ x.duty.who.com.T ≤ #V.D
  approved : ∀ d ∈ x.approved, ∃ a, (.message a, d) ∈ l ∧ (x.party, x.duty.committee, (x.duty.key.1, x.duty.key.2.1), a) ∈ m.state.approved
variable (enc : Use × Digest → Bytes)
structure Sound (m : Mem p π) (l : Log p π) : Prop where
  log : ∀ a ∈ l, a.2 = T.hash a.1
  signed : ∀ a ∈ m.book.signed, a.1 ∉ p.C ∧ ∃ u d, a.2 = enc (u, d) ∧ Signed T z ν inlaid m l a.1 d u
  procs : ∀ (n : ℕ) x, m.state.procs[n]? = some x → Fine T z ν inlaid m l n x
  seeds : ∀ (n : ℕ) a, m.state.seeds[n]? = some a → Slotted z l n a
  once : m.state.seeds.Pairwise fun a b => ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1)
  shown : ∀ c, c ∈ m.book.shown ↔ c.val < m.state.seeds.length
  disk : ∀ k ∈ m.state.disk, Stored z m.state l k.1
  alike : ∀ k ∈ m.state.disk, ∀ k' ∈ m.state.disk, k.1.name = k'.1.name → k'.1 = { k.1 with party := k'.1.party }
  dealt : ∀ a ∈ m.dealt, ∃ x, DealerAt m.state a.1 x ∧ a.2 = (p.C ∩ x.duty.who.com.members).image x.num
  opened : ∀ a ∈ m.opened, ∃ x, DealerAt m.state a x
  closed : ∀ a ∈ m.opened, ∃ x, DealerAt m.state a x ∧ x.halted = true
  noted : ∀ a, m.gifts a ≠ 0 → ∃ x, DealerAt m.state a x ∧ ∃ name n, x.duty.job = .reshare name n
/-- The list only grows, nothing changes after a clash or a touch, and the invariant is kept until then. -/
def Kept : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] (g : Stage) (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) enc mat Γ H E
  (T : Table p π) x s, Function.Injective enc → Function.Injective ω.2 → Apart z →
  Leaves (fun y => s.2 <:+ y.2.2 ∧ (Clash s.2 ∨ Touch z s.1.book → y.2 = s) ∧ (Sound T z (nth ω.2) (g = 3) enc s.1 s.2 →
      Clash y.2.2 ∨ Touch z y.2.1.book ∨ Sound T z (nth ω.2) (g = 3) enc y.2.1 y.2.2))
    (onT T (host g z ω enc mat Γ H E x s))
end Gyre.Records.Typed.Lifted
