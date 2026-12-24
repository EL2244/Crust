import Frm.PadsPairFill
import Frm.MacFree
namespace Frm.Tag
open Skel Comp Classical Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Z I M Ky T H B H' B' N D α : Type} [CommRing K] [Mod K T]

/-- A payload consists of an index (the request) and a message (the opening share). A tag is mac of the message plus a one-time value. -/
structure Code (Z I M Ky T : Type) where
  ix : Z → I
  ms : Z → M
  mac : Ky → M → T
/-- The number of messages of i in the log (newest first), and its message number n. -/
noncomputable def cnt : List (Pt × Z) → Pt → Nat
  | [], _ => 0
  | e :: l, i => if e.1 = i then cnt l i + 1 else cnt l i
noncomputable def nth : List (Pt × Z) → Pt → Nat → Option Z
  | [], _, _ => none
  | e :: l, i, n => if e.1 = i ∧ n = cnt l i then some e.2 else nth l i n
/-- Sender, receiver, index and number of the message. -/
abbrev Ix (Pt I : Type) := Pt × Pt × I × Nat
abbrev Tab (Pt I T : Type) := Ix Pt I → Option T
abbrev Keys (Pt Ky : Type) := Pt → Pt → Ky
def Tab.at (K : Type) [CommRing K] [Mod K T] (t : Tab Pt I T) (p : Ix Pt I) : T := (t p).getD 0
inductive MH (Pt Z T : Type) | send (i : Pt) (x : Z) | verify (k j : Pt) (x : Z) (n : Nat) (t : T)
inductive MA (Pt I : Type) | log | tag (j k : Pt) (n : Nat) | key (p : Ix Pt I)
inductive MC (Pt Z Ky T : Type) | log (l : List (Pt × Z)) | tag (o : Option T) | key (o : Option (Ky × T))
abbrev MS (Pt Z I Ky T : Type) := Keys Pt Ky × Tab Pt I T × List (Pt × Z)
variable (K) (c : Code Z I M Ky T) (cor : Pt → Bool) (d : Dist T)
noncomputable def mH : Step (MS Pt Z I Ky T) (MH Pt Z T) Bool
  | s, .send i x => .pure (true, (s.1, s.2.1, (i, x) :: s.2.2))
  | s, .verify k j x n t => (draw d s.2.1 (j, k, c.ix x, n)).map fun b =>
      (decide (t = c.mac (s.1 j k) (c.ms x) + Tab.at K b (j, k, c.ix x, n)), (s.1, b, s.2.2))
noncomputable def mA : Step (MS Pt Z I Ky T) (MA Pt I) (MC Pt Z Ky T)
  | s, .log => .pure (.log s.2.2, s)
  | s, .tag j k n => match nth s.2.2 j n with
    | some x => (draw d s.2.1 (j, k, c.ix x, n)).map fun b =>
        (.tag (some (c.mac (s.1 j k) (c.ms x) + Tab.at K b (j, k, c.ix x, n))), (s.1, b, s.2.2))
    | none => .pure (.tag none, s)
  | s, .key p => if cor p.1 = true ∨ cor p.2.1 = true then
      (draw d s.2.1 p).map fun b => (.key (some (s.1 p.1 p.2.1, Tab.at K b p)), (s.1, b, s.2.2)) else .pure (.key none, s)
/-- **Tags from dealt keys**: a key for each sender and receiver, drawn from Ω, and a value for each sender, receiver, index and
number, drawn from d at its first use. The adversary reads all messages, their tags for each receiver, and the keys and values of
pairs with a corrupt party. Only this view reads cor. -/
@[reducible] noncomputable def macs (Ω : Dist (Keys Pt Ky)) : Res (MH Pt Z T) Bool (MA Pt I) (MC Pt Z Ky T) :=
  ⟨MS Pt Z I Ky T, Ω.map fun a => (a, fun _ => none, []), mH K c d, mA K c cor d⟩

/-- A program over ideal tags, with all checks answered by true. -/
def pass : Prog (H ⊕ TgH Pt Z) (B ⊕ Bool) α → Prog (H ⊕ MH Pt Z T) (B ⊕ Bool) α
  | .ret x => .ret x
  | .ask (.inl q) k => .ask (.inl q) fun a => pass (k a)
  | .ask (.inr (.send i x)) k => .ask (.inr (.send i x)) fun a => pass (k a)
  | .ask (.inr (.check _ _)) k => pass (k (.inr true))
  | .coin e k => .coin e fun b => pass (k b)
/-- The receiver k verifies the tags tg j of the senders j on their payloads x j. -/
def verifyEach (k : Pt) (x : Pt → Z) (tg : Pt → Nat × T) : List Pt → Prog (MH Pt Z T) Bool Bool
  | [] => .ret true
  | j :: l => .ask (.verify k j (x j) (tg j).1 (tg j).2) fun b => if b then verifyEach k x tg l else .ret false
/-- For a delivery: its receiver (none for other activations), the senders whose tags are checked, their payloads, and the answer to a refused delivery. -/
structure Shape (Pt Z N D : Type) where
  rcv : N → Option Pt
  snd : N → List Pt
  pay : N → Pt → Z
  no : D
/-- **The parties π with tags from dealt keys.** A delivery comes with tags. The receiver verifies them first and then runs π. -/
def withMacs (π : Proto H' B' N D (H ⊕ TgH Pt Z) (B ⊕ Bool)) (s : Shape Pt Z N D) :
    Proto H' B' (N × (Pt → Nat × T)) D (H ⊕ MH Pt Z T) (B ⊕ Bool) where
  τ := π.τ
  t0 := π.t0
  hon t q := pass (π.hon t q)
  net t q := match s.rcv q.1 with
    | none => pass (π.net t q.1)
    | some k => if cor k then .ret (s.no, t) else
      (inR (verifyEach k (s.pay q.1) q.2 (s.snd q.1))).bind fun b => if b then pass (π.net t q.1) else .ret (s.no, t)
/-- A delivery costs 1. -/
def Shape.cost (s : Shape Pt Z N D) (A : Type) : (N × (Pt → Nat × T)) ⊕ A → Nat :=
  Sum.elim (fun q => if (s.rcv q.1).isSome then 1 else 0) fun _ => 0

/-- The simulator's test. The table holds the values of pairs with a corrupt party, and the tags that were shown for other pairs. -/
noncomputable def test (a : Keys Pt Ky) (l : List (Pt × Z)) (k : Pt) (x : Pt → Z) (tg : Pt → Nat × T) :
    List Pt → Tab Pt I T → Dist (Bool × Tab Pt I T)
  | [], v => .pure (true, v)
  | j :: js, v => if cor j then (draw d v (j, k, c.ix (x j), (tg j).1)).bind fun v' =>
        if (tg j).2 = c.mac (a j k) (c.ms (x j)) + Tab.at K v' (j, k, c.ix (x j), (tg j).1) then test a l k x tg js v' else .pure (false, v')
      else if nth l j (tg j).1 = some (x j) ∧ v (j, k, c.ix (x j), (tg j).1) = some (tg j).2 then test a l k x tg js v
      else .pure (false, v)
/-- The answer to a call at the adversary's interface of the keys, from the log of the ideal tags. -/
noncomputable def answer (a : Keys Pt Ky) (l : List (Pt × Z)) (v : Tab Pt I T) (q : MA Pt I) : Dist (MC Pt Z Ky T × Tab Pt I T) :=
  match q with
  | .tag j k n => if cor j = true ∨ cor k = true then (mA K c cor d (a, v, l) q).map fun r => (r.1, r.2.2.1) else
      match nth l j n with
      | some x => (draw d v (j, k, c.ix x, n)).map fun v' => (.tag (some (Tab.at K v' (j, k, c.ix x, n))), v')
      | none => .pure (.tag none, v)
  | _ => (mA K c cor d (a, v, l) q).map fun r => (r.1, r.2.2.1)
noncomputable def step (s : Shape Pt Z N D) (A C : Type) (u : Keys Pt Ky × Tab Pt I T) : (N × (Pt → Nat × T)) ⊕ (A ⊕ MA Pt I) →
    Prog (N ⊕ (A ⊕ Unit)) (D ⊕ (C ⊕ List (Pt × Z))) ((D ⊕ (C ⊕ MC Pt Z Ky T)) × (Keys Pt Ky × Tab Pt I T))
  | .inl q => match s.rcv q.1 with
    | none => (inL (call q.1)).map fun y => (.inl y, u)
    | some k => if cor k then .ret (.inl s.no, u) else (inR (inR (call ()))).bind fun l =>
      .coin (test K c cor d u.1 l k (s.pay q.1) q.2 (s.snd q.1) u.2) fun r =>
        if r.1 then (inL (call q.1)).map fun y => (.inl y, (u.1, r.2)) else .ret (.inl s.no, (u.1, r.2))
  | .inr (.inl a) => (inR (inL (call a))).map fun y => (.inr (.inl y), u)
  | .inr (.inr q) => (inR (inR (call ()))).bind fun l => .coin (answer K c cor d u.1 l u.2 q) fun r => .ret (.inr (.inr r.1), (u.1, r.2))
/-- The simulator draws keys for the pairs with a corrupt party, shows uniform tags for the other pairs, and passes a delivery on
if each tag of an honest sender is one that it has shown. -/
noncomputable def sim (Ω : Dist (Keys Pt Ky)) (s : Shape Pt Z N D) (A C : Type) :
    Simu ((N × (Pt → Nat × T)) ⊕ (A ⊕ MA Pt I)) (D ⊕ (C ⊕ MC Pt Z Ky T)) (N ⊕ (A ⊕ Unit)) (D ⊕ (C ⊕ List (Pt × Z))) :=
  ⟨Option (Keys Pt Ky × Tab Pt I T), none, drawStep (step K c cor d s A C) (Ω.map fun a => (a, fun _ => none))⟩

noncomputable def mixK (a ω : Keys Pt Ky) : Keys Pt Ky := fun j k => if cor j = true ∨ cor k = true then a j k else ω j k
/-- Index and message determine the payload, keys of pairs with a corrupt party are independent of the others, d is uniform, and
a tag on another message, or a value, is guessed with probability at most ε. -/
structure Sound (Ω : Dist (Keys Pt Ky)) (ε : Rat) : Prop where
  inj : ∀ x y, c.ix x = c.ix y → c.ms x = c.ms y → x = y
  split : ∀ G, Ω.E G = Ω.E fun a => Ω.E fun ω => G (mixK cor a ω)
  flat : Flat K d
  other : ∀ j k e e' (y : T), e ≠ e' → Ω.Pr (fun ω => decide (c.mac (ω j k) e' + neg K (c.mac (ω j k) e) = y)) ≤ ε
  point : ∀ y : T, d.Pr (fun b => decide (b = y)) ≤ ε
/-- All calls of the program satisfy ok. -/
def Asks {Q X : Type} (ok : Q → Prop) : Prog Q X α → Prop
  | .ret _ => True
  | .ask q k => ok q ∧ ∀ a, Asks ok (k a)
  | .coin _ k => ∀ b, Asks ok (k b)
/-- π checks tags only on a delivery, and only those that the shape names. -/
structure Fits (π : Proto H' B' N D (H ⊕ TgH Pt Z) (B ⊕ Bool)) (s : Shape Pt Z N D) : Prop where
  hon : ∀ t q, Asks (fun y => ∀ j x, y ≠ .inr (.check j x)) (π.hon t q)
  net : ∀ t q, Asks (fun y => ∀ j x, y = .inr (.check j x) → s.rcv q ≠ none ∧ j ∈ s.snd q ∧ x = s.pay q j) (π.net t q)

end Frm.Tag
