import Refine.MoulinSealedBound.Chosen.Statement
import Refine.MoulinSealedBound.Proof.BatchDefs
import Refine.MoulinSealedBound.Proof.Online
/-! # The plan of the proof for key generation

At fixed tables each step of the game on bytes is a function of the machine and its purse. A machine of the code mirrors it while no ciphertext of the purse has two secrets. -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

/-- What stays fixed for one machine: the committee, the tables, two spare tables, the seeds of all KEM keys, the machine, its spare keys and its hedge. -/
structure Machine (G : Setup) where
  (T : Site) (X : Tables) (e : (x : Point G) → x.Ans) (e' : (x : More G) → x.Ans) (seeds : Party G → Dig) (i : Party G) (spare : Party G → Dig) (hedge : Dig)
namespace Machine
variable (M : Machine G)
def pk (j : Party G) : Bytes := (M.X.K.gen (M.seeds j)).1
abbrev W : Wire G := M.T.wire M.X.K
/-- The oracles of the game on bytes, the hash of a committee, and the oracles of the process. -/
def octet : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl (.inl z) => M.X.ora z | .inl (.inr (.inl f)) => M.X.fn f | .inl (.inr (.inr x)) => M.e x | .inr x => M.e' x
def cx (y : Bytes) : Bytes := List.ofFn (M.X.hashOf "cohort" [y])
def oracle (z : Oracle G) : Oracle.Ans G z := Hop.eval M.octet (M.T.oracle M.pk z)
def more (x : More G) : x.Ans := M.oracle (.inr x)
/-- The steps of the machine on the purse b, with the purse that they leave. -/
def runs (b : Purse G) (p : Acts G α) : α × Purse G :=
  Hop.eval M.oracle ((p.via (Wish.real M.i M.spare M.hedge)).serve (Purse.use M.X.K M.i) b)
/-- The purse holds the machine's seed and the directory, and the machine is honest. -/
def Keeps (b : Purse G) : Prop := b.seed = M.seeds M.i ∧ b.pk = M.pk ∧ M.i ∉ G.corrupt
/-- No ciphertext of the purse has two secrets. -/
def Once (b : Purse G) : Prop := ∀ x ∈ b.made, ∀ y ∈ b.made, x.1 = y.1 → x.2 = y.2
variable (b : Purse G)
/-- The secret of a ciphertext to j, and the key toward j under a name. -/
def secret (j : Party G) (c : Ct) : Sealed.OnBytes.Chosen.Short := if j = M.i then decaps M.X.K b.seed c else (b.made.lookup (j, c)).getD 0
def keyAt (j : Party G) : Option (Handle G) → Dig
  | none => M.spare j
  | some h => if j ∈ G.corrupt then fun k => M.more (.half h.1.2 M.i j h.bare) k ^^^ M.more (.half (M.secret b M.i (h.from j M.i)) j M.i h.bare) k
    else fun k => M.more (.half (M.secret b j (h.from M.i j)) M.i j h) k ^^^ M.more (.half (M.secret b M.i (h.from j M.i)) j M.i h) k
/-- Each name toward an honest party holds a ciphertext that the purse knows, so its key stays as the purse grows. -/
def Owns (κ : Ring G) : Prop := ∀ j ≠ M.i, j ∉ G.corrupt → ∀ h ∈ κ j, (b.made.lookup (j, h.from M.i j)).isSome
/-- The machine of the game without key generation that holds the shares l, named nm, under the keys κ. -/
def under (κ : Ring G) (nm : Bytes) (l : Shares G) : Fixed G Unit :=
  ⟨{ M.T.setting M.pk with level := (formOf M.W).level, «name» := fun _ => nm }, M.X, M.e, M.i, (l, fun j => M.keyAt b j (κ j), M.hedge)⟩
/-- The same in the committee with the bytes y. -/
def inside (y : Bytes) (κ : Ring G) (nm : Bytes) (l : Shares G) : Fixed G Unit := { M.under b κ nm l with N := { (M.under b κ nm l).N with committee := y } }
/-- The bytes y have the form of a committee and list the keys of the honest members, of which the machine is one. -/
structure Lists (y : Bytes) : Prop where
  (formed : Formed (G.threshold M.T.home) #(G.members M.T.home) y) (keys : ∀ j ∈ G.members M.T.home \ G.corrupt, Making.keyAt y j = M.pk j)
  (member : M.i ∈ G.members M.T.home \ G.corrupt)
/-- The answers to wishes that make no ciphertext. -/
def asks (x : Wish G) : x.Ans := (M.runs b (wish x)).1
/-- What the process a does with the bytes y. -/
def takes (armed : List (Request (types G Unit))) (a : Sealed.OnBytes.Chosen.Seat G) (y : Feed) : Result G :=
  Hop.eval (M.asks b) (a.take M.i M.W armed (Hop.eval (M.asks b) (a.reads M.i M.W y)))
/-- The share x of the code is the record y under its name. -/
structure Holds (x : KeyInfo × committee.Share) (y : Bytes × Record G) : Prop where
  (key : y.2.1 = x.1) (named : y.1 = bytes x.2.public.name.val) (points : pointsOf x.2 = y.2.2.1) (owns : M.Owns b y.2.2.2)
  (lists : M.Lists (bytes x.2.public.committee.bytes.val)) (good : (M.inside b (bytes x.2.public.committee.bytes.val) y.2.2.2 y.1 [(M.i, x.1, y.2.2.1)]).Good)
  share : let F := M.inside b (bytes x.2.public.committee.bytes.val) y.2.2.2 y.1 [(M.i, x.1, y.2.2.1)]; ShareIs M.X x.2 M.i x.1 F.N.committee (record F.N M.i F.store x.1 y.2.2.1)
variable (MakingAt : Purse G → sealed.party.KeyGen → Bool → Sealed.OnBytes.Chosen.Seat G → Prop)
/-- The seat of the code stands for the process a. -/
def Seated (s : Seat G) (a : Sealed.OnBytes.Chosen.Seat G) : Prop := match s with
  | .making x stored rid age => a.proc.t = .keygen M.T.home ∧ rid = (if a.proc.depth = 0 then none else some a.proc.rid) ∧ age = a.proc.age ∧ MakingAt b x stored a
  | .using e => (e.stands matches .dropped ∧ Fixed.Seated (fun _ _ => False) (fun _ _ _ => False) e a.proc) ∨
      ∃ S key K nm y, a.proc.t = .batch S key K ∧ M.Owns b a.ring ∧ M.Lists y ∧ let F := M.inside b y a.ring nm [(M.i, key, a.share)]
        F.Good ∧ Fixed.Seated F.BatchAt (Online.ReadyAt F) e a.proc
structure Mirrors (d : Bench G) (d' : Desk G) : Prop where
  (armed : d.armed = d'.armed) (shares : List.Forall₂ (M.Holds b) d.shares d'.named) (records : d'.records = d'.named.map (·.2))
  (procs : ∀ p, Option.Rel (M.Seated b MakingAt) (d.procs p) (d'.procs p))
/-- The answer w of the code at process p is the step of the process a on the bytes y. -/
def Agrees (d : Bench G) (p : ℕ) (a : Sealed.OnBytes.Chosen.Seat G) (y : Feed) (w : Option (Said G × Bench G)) : Result G → Prop
  | none => w = some ({}, d)
  | some (x, c, r) => ∃ s new, w = some ({ word := printed M.i (formOf M.W) (faceOf c.proc.memory y.slot) x
                                           mark := if c.proc.depth = 0 then none else some (c.proc.t, c.proc.rid, a.proc.age)
                                           stored := r.map (·.1), «name» := r.elim [] fun _ => List.ofFn c.proc.th
                                           cohort := r.elim [] fun _ => c.proc.parts.getD 3 [] },
      { d with shares := d.shares ++ new, procs := update d.procs p (some s) }) ∧
      M.Seated b MakingAt s { c with proc.age := if c.proc.depth = 0 then 0 else a.proc.age + 1 } ∧
      List.Forall₂ (M.Holds b) new (r.toList.map (List.ofFn c.proc.th, ·)) ∧ ∀ x ∈ new, cohortOf M.X x.2 = c.proc.parts.getD 3 []
/-- The names, the public parts and the hashes of the committees of the shares of the code. -/
def kept (d : Bench G) : Making.Kept := d.shares.map fun x => (bytes x.2.public.name.val, x.1, cohortOf M.X x.2)
/-- The order that a bid gives at a machine that keeps l. -/
def order (l : Making.Kept) (x : Bid) : Order G := Hop.eval M.octet (Making.lifted (M.T.order M.pk M.X.K M.i l x))
/-- The first call on a task of this kind: the code starts where the game does, and else both refuse. -/
def Opens (making : Bool) : Prop := ∀ b d d' p (task : Bytes) period u (y : Bytes), task.length < 2 ^ 60 → y.length < 2 ^ 60 → decide (part task 1 = [1]) = making → M.Keeps b →
  M.Mirrors b MakingAt d d' → let z := M.runs b (d'.step M.i M.W (.inr (M.order (M.kept d) (.open p task period u y))))
  ∃ w, opens M.T M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u y = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 MakingAt w.2 z.1.2 ∧ w.2.shares = d.shares ∧ w.1.stored = none
/-- The later calls on a seat of this kind. -/
def Feeds (making : Bool) : Prop := ∀ b (d : Bench G) p s a y, MoulinSealedBound.Short (G := G) (V := Unit) (.inr (.feed p y)) → M.Keeps b → Once b →
  d.procs p = some s → (s matches .making ..) = making → M.Seated b MakingAt s a →
  M.Agrees b MakingAt d p a y (feeds M.T M.X M.pk M.i d p s y) (M.takes b d.armed a y)
/-- The relation stays as the purse grows. -/
def Lasts : Prop := ∀ (b b' : Purse G) x s a, b'.seed = b.seed → b.made <+: b'.made → MakingAt b x s a → MakingAt b' x s a
end Machine
/-- The values of wishes. A program that makes no ciphertext leaves the purse, and each program only adds to it. A call under names is a call under their keys. -/
def WishPart : Prop := ∀ (G : Setup) (M : Machine G) (b : Purse G),
  (∀ (α : Type) (p : Acts G α), NoDraw p → Law.Calls (· matches .send ..) p 0 → M.runs b p = (Hop.eval (M.asks b) p, b)) ∧
  (∀ (α : Type) (p : Acts G α), (M.runs b p).2.seed = b.seed ∧ (M.runs b p).2.pk = b.pk ∧ b.made <+: (M.runs b p).2.made) ∧
  (∀ κ nm l x, M.asks b (.old κ x) = (M.under b κ nm l).asks x) ∧
  ∀ (b' : Purse G) κ, b'.seed = b.seed → b.made <+: b'.made → M.Owns b κ → M.Owns b' κ ∧ ∀ nm l, M.under b' κ nm l = M.under b κ nm l ∧ ∀ y, M.inside b' y κ nm l = M.inside b y κ nm l
/-- Batches and online phases on shares that key generation made. -/
def UsingPart : Prop := ∀ (G : Setup) (M : Machine G), Suits M.T G M.X.K → ∀ MakingAt, M.Opens MakingAt false ∧ M.Feeds MakingAt false
/-- Key generation. -/
def MakingPart : Prop := ∀ (G : Setup) (M : Machine G), Suits M.T G M.X.K → ∃ MakingAt, Machine.Lasts MakingAt ∧ M.Opens MakingAt true ∧ M.Feeds MakingAt true
end Refine.MoulinSealedBound.Chosen
