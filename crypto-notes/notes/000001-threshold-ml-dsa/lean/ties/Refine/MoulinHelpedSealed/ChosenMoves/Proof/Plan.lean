import Refine.MoulinHelpedSealed.ChosenMoves.Statement
import Refine.MoulinHelpedSealed.Proof.BatchDefs
import Refine.MoulinHelpedSealed.Proof.Online
/-! # The plan of the proof for key generation and resharing

At fixed tables each step of the game on bytes is a function of the machine, its purse and the first bytes of the hashes that it has read. A machine of the code mirrors it while no ciphertext has two
secrets and no name has two such values. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α : Type}

abbrev Held (G : Setup) := Sealed.OnBytes.ChosenMoves.Seat G
/-- The purse, and the first bytes of the hashes of tasks. -/
structure Wallet (G : Setup) extends Purse G where (tops : Tops)
/-- The wallet b' holds what b holds. -/
def Grows (b b' : Wallet G) : Prop := b'.seed = b.seed ∧ b.made <+: b'.made ∧ b.tops <+: b'.tops
/-- What stays fixed for one machine: the tables, two spare tables, the seeds of all KEM keys, the machine, its spare keys and its hedge. -/
structure Machine (G : Setup) where
  (X : Tables) (e : (x : Spot G) → x.Ans) (e' : (x : More G) → x.Ans) (seeds : Party G → Dig) (i : Party G) (spare : Party G → Dig) (hedge : Dig)
namespace Machine
variable (M : Machine G)
def pk (j : Party G) : Bytes := (M.X.K.gen (M.seeds j)).1
abbrev home : ℕ := G.committee M.i
abbrev W : Wire G := wire M.X.K G
/-- The oracles of the game on bytes, and the hash of a committee. -/
def octet : (z : Making.Octet G) → Making.Octet.Ans G z
  | .inl z => M.X.ora z | .inr (.inl f) => M.X.fn f | .inr (.inr (.inl x)) => M.e x | .inr (.inr (.inr x)) => M.e' x
def cx (y : Bytes) : Bytes := List.ofFn (M.X.hashOf "cohort" [y])
/-- The value at a point, and at a further point under the first bytes l. -/
def spot (x : Spot G) : x.Ans := Hop.eval M.octet (value M.pk x)
def more (l : Tops) (x : More G) : x.Ans := Hop.eval M.octet (valueMore M.pk l.read x)
/-- The steps of the machine on the wallet b, with the wallet that they leave. -/
def runs (b : Wallet G) (p : Acts G α) : α × Wallet G :=
  let r := Hop.eval M.octet (((p.via (Wish.real M.i M.spare M.hedge)).serve (Purse.use M.X.K M.i) b.toPurse).serve (Making.serve M.pk) b.tops)
  (r.1.1, ⟨r.1.2, r.2⟩)
/-- The setting suits the code, and the machine is honest. -/
structure Ok : Prop extends Suits G M.X.K where (honest : M.i ∉ G.corrupt)
/-- The purse holds the machine's seed and the directory. -/
def Keeps (b : Wallet G) : Prop := b.seed = M.seeds M.i ∧ b.pk = M.pk
/-- The bytes y have the form of committee ρ and list the keys of its honest members. -/
structure Listed (y : Bytes) (ρ : ℕ) : Prop where
  (formed : Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y) (manned : (G.members ρ).Nonempty) (keys : ∀ j ∈ G.members ρ \ G.corrupt, Making.keyAt y j = M.pk j)
/-- No ciphertext has two secrets, and no name has two values. -/
def Once (b : Wallet G) : Prop := (∀ x ∈ b.made, ∀ y ∈ b.made, x.1 = y.1 → x.2 = y.2) ∧ ∀ x ∈ b.tops, ∀ y ∈ b.tops, x.1 = y.1 → x.2 = y.2
variable (b : Wallet G)
/-- The secret of a ciphertext to j, and the key toward j under a name. -/
def secret (j : Party G) (c : Ct) : Sealed.OnBytes.ChosenMoves.Short := if j = M.i then decaps M.X.K b.seed c else (b.made.lookup (j, c)).getD 0
def keyAt (j : Party G) : Option (Handle G) → Dig
  | none => M.spare j
  | some h => if j ∈ G.corrupt then fun k => M.more b.tops (.half h.1.own M.i j h.bare) k ^^^ M.more b.tops (.half (M.secret b M.i (h.from j M.i)) j M.i h.bare) k
    else fun k => M.more b.tops (.half (M.secret b j (h.from M.i j)) M.i j h) k ^^^ M.more b.tops (.half (M.secret b M.i (h.from j M.i)) j M.i h) k
/-- The wallet knows the ciphertext and the first bytes of each name, so its key stays as the wallet grows. -/
def Owns (κ : Ring G) : Prop := ∀ j, ∀ h ∈ κ j, (j ≠ M.i → j ∉ G.corrupt → (b.made.lookup (j, h.from M.i j)).isSome) ∧ (j ∉ G.corrupt → h.bare = h) ∧ (b.tops.lookup h.bare.1).isSome
/-- The machine of the game without key runs that holds the shares l, named nm, under the keys κ, in the committee with the bytes z. Its spare table holds the values of this game. -/
def under (z : Bytes) (κ : Ring G) (nm : Bytes) (l : Shares G) : Fixed G Unit := let κ₀ : Ring G := ⟨fun _ => none, ∅⟩
  ⟨{ setting M.X M.home z with «name» := fun _ => nm }, M.X, fun y => unspot M.i κ₀ y (M.spot (Sealed.OnBytes.ChosenMoves.spot M.i κ₀ y)), M.i,
    (l, fun j => M.keyAt b j (κ j), M.hedge)⟩
/-- The answers to wishes that leave the wallet. -/
def asks (x : Wish G) : x.Ans := (M.runs b (wish x)).1
/-- What the process a does with the bytes y: as a value, and with the wallet that it leaves. -/
def takes (armed : List (Request (types G Unit))) (a : Held G) (y : Feed) : Result G :=
  Hop.eval (M.asks b) (a.take M.i M.W armed (Hop.eval (M.asks b) (a.reads M.i M.W y)))
def steps (armed : List (Request (types G Unit))) (a : Held G) (y : Feed) : Result G × Wallet G := M.runs b (a.reads M.i M.W y >>= a.take M.i M.W armed)
/-- The share x of the code is the record y under its name. -/
structure Holds (x : KeyInfo × committee.Share) (y : Bytes × Record G) : Prop where
  (key : y.2.1 = x.1) (named : y.1 = bytes x.2.public.name.val) (points : pointsOf x.2 = y.2.2.1) (owns : M.Owns b y.2.2.2)
  (listed : M.Listed (bytes x.2.public.committee.bytes.val) M.home)
  (good : (M.under b (bytes x.2.public.committee.bytes.val) y.2.2.2 y.1 [(M.i, x.1, y.2.2.1)]).Good) (inside : ∀ j ∉ G.members M.home, y.2.2.2 j = none)
  share : let F := M.under b (bytes x.2.public.committee.bytes.val) y.2.2.2 y.1 [(M.i, x.1, y.2.2.1)]; ShareIs M.X x.2 M.i x.1 F.N.committee (record F.N M.i F.store x.1 y.2.2.1)
variable (MakingAt : Wallet G → moulin_helped.sealed.KeyGen → Bool → Held G → Prop) (MovingAt : Wallet G → moulin_helped.sealed.Reshare → Bool → Held G → Prop)
/-- The code of a batch holds these names: in parts 3 and 5 of its task, and then in the ready batch. -/
def _root_.Refine.MoulinHelpedSealed.ChosenMoves.Naming (v : Bytes × Bytes) : MoulinHelpedSealed.Stands → Prop
  | .batch s => ((owned s.inner.early.task.parts.val).getD 3 [], (owned s.inner.early.task.parts.val).getD 5 []) = v
  | .ready z _ => (bytes z.named.1.val, bytes z.named.2.val) = v
  | .dropped => True
/-- The seat of the code stands for the process a. -/
def Seated (s : Seat G) (a : Held G) : Prop := match s with
  | .making x stored rid age => a.proc.t = .keygen M.home ∧ rid = (if a.proc.depth = 0 then none else some a.proc.rid) ∧ age = a.proc.age ∧ MakingAt b x stored a
  | .moving x t stored rid age => a.proc.t = t ∧ rid = (if a.proc.depth = 0 then none else some a.proc.rid) ∧ age = a.proc.age ∧ MovingAt b x stored a
  | .using e kept => (e.stands matches .dropped ∧ Fixed.Seated (fun _ _ => False) (fun _ _ _ => False) e a.proc) ∨
      ∃ S key K nm z, a.proc.t = .batch S key K ∧ M.Owns b a.ring ∧ a.ring.new = ∅ ∧ M.Listed z M.home ∧ let F := M.under b z a.ring nm [(M.i, key, a.share)]
        F.Good ∧ Fixed.Seated F.BatchAt (Online.ReadyAt F (Online.Quick F)) e a.proc ∧ (∃ x ∈ kept, ShareIs M.X x M.i key F.N.committee (record F.N M.i F.store key a.share)) ∧
          a.proc.parts.getD 3 [] = M.cx z ∧ a.proc.parts.getD 5 [] = nm ∧ a.proc.parts.getD 0 [] = text "moulin-h-1" ∧
          (∀ z ph, e.stands = .ready z ph → z.dropped = true → Refine.Helped.GroupIs z.batch.ch.group a.proc.t.afterCommit) ∧ Naming (M.cx z, nm) e.stands
structure Mirrors (d : Bench G) (d' : Desk G) : Prop where
  (armed : d.armed = d'.armed) (shares : List.Forall₂ (M.Holds b) d.shares d'.named)
  (procs : ∀ p, Option.Rel (M.Seated b MakingAt MovingAt) (d.procs p) (d'.procs p))
/-- The word of the process c, by place. -/
def placing (c : Held G) (x : Word G) : Word G := Desk.byPlace M.i { procs := fun _ => some c } 0 x
/-- The answer w of the code at process p is the step of the process a on the bytes y. -/
def Agrees (d : Bench G) (p : ℕ) (a : Held G) (y : Feed) (w : Option (Said G × Bench G)) : Result G → Prop
  | none => ∃ s, w = some ({}, { d with procs := update d.procs p (some s) }) ∧ M.Seated b MakingAt MovingAt s a ∧
      (a.proc.live → ¬ a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) .nothing)
  | some (x, c, r) => ∃ s new, w = some ({ word := printed M.i (formOf M.W) (faceOf c.proc.memory y.slot) (M.placing c x)
                                           mark := if c.proc.depth = 0 then none else some (c.proc.t, c.proc.rid, a.proc.age)
                                           stored := r.map (·.1), «name» := r.elim [] fun _ => List.ofFn c.proc.th
                                           about := r.elim [] fun _ => listing c.proc.t c.about M.i },
      { d with shares := d.shares ++ new, procs := update d.procs p (some s) }) ∧
      M.Seated b MakingAt MovingAt s { c with
        proc.age := if c.proc.depth = 0 then 0 else a.proc.age + 1
        proc.live := c.proc.live && !a.falls M.i M.W (Hop.eval (M.asks b) (a.reads M.i M.W y)) x } ∧
      List.Forall₂ (M.Holds b) new (r.toList.map (List.ofFn c.proc.th, ·)) ∧ ∀ x ∈ new, bytes x.2.public.committee.bytes.val = listing c.proc.t c.about M.i
/-- The names, the public parts and the committees of the shares of the code. -/
def shelf (d : Bench G) : Making.Kept := d.shares.map fun x => (bytes x.2.public.name.val, x.1, bytes x.2.public.committee.bytes.val)
/-- The order that a bid gives at a machine that keeps l. -/
def order (l : Making.Kept) (x : Bid) : Order G := Hop.eval M.octet (Making.order M.pk M.X.K M.i l x)
/-- The kinds of runs: 0 for a batch, 1 for a key generation and 3 for a resharing. -/
def kindOf (task : Bytes) (joins : Option KeyInfo) : ℕ := if joins.isSome ∨ part task 1 = [3] then 3 else if part task 1 = [1] then 1 else 0
def _root_.Refine.MoulinHelpedSealed.ChosenMoves.Seat.kind : Seat G → ℕ | .making .. => 1 | .moving .. => 3 | .using .. => 0
/-- The first call on a task of this kind: the code starts where the game does, and else both refuse. -/
def Opens (kind : ℕ) : Prop := ∀ b d d' p (task : Bytes) period u joins old new, Short (G := G) (.inr (.open p task period u joins old new)) → kindOf task joins = kind → M.Keeps b →
  M.Mirrors b MakingAt MovingAt d d' → let z := M.runs b (d'.step M.i M.W (.inr (M.order (shelf d) (.open p task period u joins old new))))
  Once z.2 → ∃ w, opens M.X M.pk M.i (M.seeds M.i) M.hedge d p task period u joins old new = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 MakingAt MovingAt w.2 z.1.2 ∧
    w.2.shares = d.shares ∧ w.1.stored = none
/-- The feed is no request with three parts. -/
def Plain (y : Feed) : Prop := ∀ k z, y = .sign k z → ((decodeParts z).getD []).length ≠ 3
/-- The later calls on a seat of this kind. -/
def Fed (kind : ℕ) : Prop := ∀ b (d : Bench G) p s a y, Short (G := G) (.inr (.feed p y)) → M.Keeps b → d.procs p = some s → s.kind = kind → (kind = 0 → Plain y) →
  M.Seated b MakingAt MovingAt s a → let z := M.steps b d.armed a y; Once z.2 → M.Agrees z.2 MakingAt MovingAt d p a y (feeds M.X M.i d p s y) z.1
/-- A batch refuses a plain request with three parts, and signs a key file where the game does. -/
def Files : Prop := ∀ b (d : Bench G) p e kept a k, d.procs p = some (.using e kept) → M.Seated b MakingAt MovingAt (.using e kept) a →
  (∀ y : Bytes, y.length < 2 ^ 60 → ((decodeParts y).getD []).length = 3 → ∃ s, feeds M.X M.i d p (.using e kept) (.sign k y) = some ({}, { d with procs := update d.procs p (some s) }) ∧
    M.Seated b MakingAt MovingAt s a) ∧
  ∀ report numbers : Bytes, report.length < 2 ^ 58 → numbers.length < 2 ^ 58 → let y := Feed.sign k (encode [numbers, 255 :: List.ofFn (M.X.hashOf "holds" [report]), report])
    M.Agrees (M.steps b d.armed a y).2 MakingAt MovingAt d p a y (files M.X M.i d p k report numbers (.using e kept)) (M.steps b d.armed a y).1
def Feeds (kind : ℕ) : Prop := M.Fed MakingAt MovingAt kind ∧ (kind = 0 → M.Files MakingAt MovingAt)
end Machine
/-- The relation stays as the wallet grows. -/
def Lasts {σ : Type} (At : Wallet G → σ → Bool → Held G → Prop) : Prop := ∀ b b' x s a, Grows b b' → At b x s a → At b' x s a
/-- The wish changes the wallet. -/
def noted : Wish G → Bool | .send .. | .context .. | .cohort .. => true | _ => false
/-- The call reads no use of a key, nonce or secret as a public point. No process does. -/
def fair : Want G → Bool | .pub (.keyed ..) | .pub (.nonce ..) | .pub (.secret ..) => false | _ => true
/-- The values of wishes. A program with no ciphertext and no hash of a task or a committee leaves the wallet, and each program only adds to it. Outside a resharing a call under names is a call under their keys. -/
def WishPart : Prop := ∀ (G : Setup) (M : Machine G) (b : Wallet G),
  (∀ (α : Type) (p : Acts G α), NoDraw p → Law.Calls noted p 0 → M.runs b p = (Hop.eval (M.asks b) p, b)) ∧
  (∀ (α : Type) (p : Acts G α), (M.runs b p).2.pk = b.pk ∧ Grows b (M.runs b p).2) ∧
  (M.Ok → ∀ z (κ : Ring G) nm l x, M.Listed z M.home → κ.new = ∅ → fair x → M.asks b (.old κ x) = (M.under b z κ nm l).asks x) ∧
  (∀ (b' : Wallet G) κ, Grows b b' → M.Owns b κ → M.Owns b' κ ∧ (∀ j, M.keyAt b' j (κ j) = M.keyAt b j (κ j)) ∧ ∀ z nm l, M.under b' z κ nm l = M.under b z κ nm l) ∧
  ∀ armed (a : Held G) y, ¬ (a.proc.t matches .reshare ..) ∨ a.proc.depth ≠ 0 → M.steps b armed a y = (M.takes b armed a y, b)
/-- Batches and online phases on shares that key runs made. -/
def UsingPart : Prop := ∀ (G : Setup) (M : Machine G), M.Ok → ∀ MakingAt MovingAt, Lasts MakingAt → Lasts MovingAt →
  M.Opens MakingAt MovingAt 0 ∧ M.Feeds MakingAt MovingAt 0
/-- Key generation. -/
def MakingPart : Prop := ∀ (G : Setup) (M : Machine G), M.Ok → ∃ MakingAt, Lasts MakingAt ∧ ∀ MovingAt, Lasts MovingAt →
  M.Opens MakingAt MovingAt 1 ∧ M.Feeds MakingAt MovingAt 1
/-- Resharing. -/
def MovingPart : Prop := ∀ (G : Setup) (M : Machine G), M.Ok → ∃ MovingAt, Lasts MovingAt ∧ ∀ MakingAt, Lasts MakingAt →
  M.Opens MakingAt MovingAt 3 ∧ M.Feeds MakingAt MovingAt 3
end Refine.MoulinHelpedSealed.ChosenMoves
