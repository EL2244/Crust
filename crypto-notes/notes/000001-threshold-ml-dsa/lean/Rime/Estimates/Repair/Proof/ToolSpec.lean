import Common.Hops.Statement.Boxes
import Rime.Proof.Problems
/-! # Suites 7 and 11: two tools, for names at many places and for key encapsulation under a key that lasts -/
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair
open Classical Function Shared.Games Common

namespace Many
variable {N P H X : Type} (Y : X → Type) (places : X → List P) (pos : H → P)
/-- Each handle stands at its own place, and a plain name stands only where no handle can. -/
def Fits (x : X) (ns : List (N ⊕ H)) : Prop := ∀ k : ℕ, (∀ h, ns[k]? = some (.inr h) → (places x)[k]? = some (pos h)) ∧
  ∀ n h, ns[k]? = some (.inl n) → (places x)[k]? ≠ some (pos h)
/-- ask calls the oracle at a stem and a list of names, eval calls it with handles in place of names, and reveal gives the
name of a handle. -/
inductive Call (N : Type) (places : X → List P) (pos : H → P)
  | ask (x : X) (ns : List N) | eval (x : X) (ns : List (N ⊕ H)) (ok : Fits places pos x ns) | reveal (h : H)
abbrev Call.Reply : Call N places pos → Type | .ask x _ => Y x | .eval x .. => Y x | .reveal _ => N
/-- A cell with plain names alone is an input of the oracle, and the other cells are private. -/
inductive Cell (N H X : Type) | point (x : X) (ns : List (N ⊕ H)) | name (h : H)
abbrev Cell.Ans : Cell N H X → Type | .point x _ => Y x | .name _ => N
/-- Each name that was shown for a handle of its place gives way to the first such handle. -/
def marked (s : List (H × N)) (x : X) (ns : List N) : List (N ⊕ H) := ns.mapIdx fun k n =>
  match s.find? fun y => y.2 = n ∧ (places x)[k]? = some (pos y.1) with | some y => .inr y.1 | none => .inl n
variable {Y} [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x))
def Cell.law : (c : Cell N H X) → PMF (c.Ans Y) | .point x _ => ν x | .name _ => unif N
/-- eval reads the oracle at the names of its handles. -/
def early : Game Unit (Call.Reply (N := N) Y places pos) Bool := Hop.box (V := Cell.Ans Y) (Cell.law ν) () (fun
  | .ask x ns, s => .ask (.point x (ns.map .inl)) fun y => .ret (y, s)
  | .eval x ns _, s => (ns.mapM (Sum.elim pure fun h => call (Cell.name h)) : Prog _ (Cell.Ans Y) (List N)) >>= fun l =>
      .ask (.point x (l.map .inl)) fun y => .ret (y, s)
  | .reveal h, s => .ask (.name h) fun n => .ret (n, s)) fun _ => True
/-- eval reads the cell at its handles, and a name is drawn when it is shown. -/
def late : Game Unit (Call.Reply (N := N) Y places pos) Bool := Hop.box (V := Cell.Ans Y) (Cell.law ν) ([] : List (H × N)) (fun
  | .ask x ns, s => .ask (.point x (marked places pos s x ns)) fun y => .ret (y, s)
  | .eval x ns _, s => .ask (.point x ns) fun y => .ret (y, s)
  | .reveal h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif N) fun n => .ret (n, s ++ [(h, n)])) fun _ => True
end Many
/-- The two games are near if the places of one stem have at most b handles in all. The last term pays for two handles
with one name. -/
def Places : Prop := ∀ (N P H X : Type) (Y : X → Type) (places : X → List P) (pos : H → P) [Fintype N] [Nonempty N] [Fintype H]
  [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (b : ℕ) (B : Caller (Many.Call.Reply (N := N) Y places pos)) (v : Gains),
  (∀ x, ((places x).map fun p => (Finset.univ.filter (pos · = p)).card).sum ≤ b) → v.Bounds (· matches .ask ..) B →
  let μ : ℝ := b / Fintype.card N
  Near ((Many.early places pos ν).chance B) ((Many.late places pos ν).chance B) (v.hideX 1 0 μ)
    (v.hideE 1 0 μ + Fintype.card H ^ 2 / (2 * Fintype.card N))

/-- The chance that a new ciphertext lies in a list made before it, or fails to decapsulate. The program gets the seed of
the key pair, so the term is statistical: a failure rate of ML-KEM-1024 plus a guess of a ciphertext (Statement.Slip). -/
def slip (K : Kem) (S : Dig → Closed (List K.CT)) : ℝ := odds do
  let x ← sample (unif Dig); let l ← S x; let c := K.enc (K.gen x).1 (← sample (unif Key))
  pure (decide (c.1 ∈ l ∨ K.dec (K.gen x).2 c.1 ≠ c.2))
/-- key gives the key of a label, enc a ciphertext and a shared key for a label and a tag, and dec a decapsulation. -/
inductive Lasting (K : Kem) (L D : Type) | key (l : L) | enc (l : L) (d : D) | dec (l : L) (ct : K.CT)
namespace Lasting
variable {K : Kem} {L D Q : Type} {R : Q → Type}
/-- The type of the reply to each call. -/
abbrev Reply : Lasting K L D → Type | key _ => Option K.EK | enc .. => Option (K.CT × Key) | dec .. => Option Key
/-- The private values: the seed of the key pair of a label, and the coins and a uniform key for each ciphertext. -/
abbrev Ans : L ⊕ L × D → Type | .inl _ => Dig | .inr _ => Key × Key
/-- All private values are uniform. -/
def law : (c : L ⊕ L × D) → PMF (Ans c) | .inl _ => unif _ | .inr _ => unif _
/-- The labels in the order of their first use, the ciphertexts made, and those decapsulated. -/
structure Book (K : Kem) (L D : Type) where (keys : List L) (made : List (L × D × K.CT × Key)) (seen : List (L × K.CT))
variable (s : Book K L D)
/-- It lists the label l, if it is new. -/
def Book.add (l : L) : Book K L D := { s with keys := if l ∈ s.keys then s.keys else s.keys ++ [l] }
/-- The number of ciphertexts made under l. -/
def Book.count (l : L) : ℕ := s.made.countP (·.1 = l)
/-- The ciphertext and key that were made for the label l and the tag d. -/
def Book.again (l : L) (d : D) : Option (K.CT × Key) := (s.made.find? fun y => y.1 = l ∧ y.2.1 = d).map (·.2.2)
/-- The key that went with the first ciphertext ct made under l. -/
def Book.given (l : L) (ct : K.CT) : Option Key := (s.made.find? fun y => y.1 = l ∧ y.2.2.1 = ct).map (·.2.2.2)
/-- The ciphertexts that were made or decapsulated under l. -/
def Book.met (l : L) : List K.CT := (s.made.filter (·.1 = l)).map (·.2.2.1) ++ (s.seen.filter (·.1 = l)).map (·.2)
/-- One call, with at most a labels and b ciphertexts for a label. -/
def serve {U Z : Type} {V : Z → Type} (a b : ℕ) (ek : L → Book K L D → U → Prog Z V K.EK)
    (make : L → D → Book K L D → U → Prog Z V ((K.CT × Key) × U)) (undo : L → K.CT → Book K L D → U → Prog Z V (Option Key × U)) :
    (x : Lasting K L D) → Book K L D × U → Prog Z V (x.Reply × Book K L D × U)
  | .key l, (s, u) => if l ∈ s.keys ∨ s.keys.length < a then (fun e => (some e, s.add l, u)) <$> ek l (s.add l) u
      else pure (none, s, u)
  | .enc l d, (s, u) => match s.again l d with
    | some y => pure (some y, s, u)
    | none => if l ∈ s.keys ∧ s.count l < b then
        (fun y => (some y.1, { s with made := s.made ++ [(l, d, y.1)] }, y.2)) <$> make l d s u else pure (none, s, u)
  | .dec l ct, (s, u) => if l ∈ s.keys then (fun y => (y.1, { s with seen := (l, ct) :: s.seen }, y.2)) <$> undo l ct s u
      else pure (none, s, u)
/-- A program that calls the game below and the private values. -/
abbrev Side (L D : Type) (R : Q → Type) := Prog (Q ⊕ L ⊕ L × D) (Two R Ans)
/-- The key pair of the label l. -/
def pairOf (l : L) : Side L D R (K.EK × K.DK) := K.gen <$> call (Sum.inr (Sum.inl l))
/-- The coins and the uniform key for the label l and the tag d. -/
def coins (l : L) (d : D) : Side L D R (Key × Key) := call (Sum.inr (Sum.inr (l, d)))
end Lasting
open Rime.Estimates.Repair.Lasting
variable (K : Kem) (L D : Type) (a b : ℕ)
/-- If real holds, all keys are real. Otherwise each ciphertext comes with a uniform key, which dec returns for it. -/
def lasting (real : Bool) : Game Unit (Lasting.Reply (K := K) (L := L) (D := D)) Bool where
  σ := Book K L D × Unit
  Z := L ⊕ L × D
  V := Ans
  ν := Lasting.law
  first _ := pure ((), ⟨[], [], []⟩, ())
  host := serve a b (fun l _ _ => (·.1) <$> pairOf l)
    (fun l d _ u => do
      let k ← pairOf l; let m ← coins l d; let c := K.enc k.1 m.1; pure ((c.1, if real then c.2 else m.2), u))
    fun l ct s u => match if real then none else s.given l ct with
      | some y => pure (some y, u)
      | none => (fun k => (some (K.dec k.2 ct), u)) <$> pairOf l
  last r _ := pure r
variable (v j : ℕ)
/-- The distinguisher of ML-KEM-1024 for repairs. Label number v has the problem's key, and its ciphertext number j is the
challenge. Ciphertexts before it have uniform keys and the others real keys. It draws each key when it is first read. -/
def toLast : Layer Unit (Lasting.Reply (K := K) (L := L) (D := D)) Bool (K.EK × K.CT × Key) (fun _ : K.CT => Option Key) Bool where
  σ := Book K L D × (K.EK × K.CT × Key) × Bool × Bool
  Z := L ⊕ L × D
  V := Ans
  ν := Lasting.law
  first y := pure ((), ⟨[], [], []⟩, y, false, false)
  host := serve a b (fun l s u => if s.keys.idxOf l = v then pure u.1.1 else (·.1) <$> pairOf l)
    (fun l d s u => let i := s.keys.idxOf l; let k := s.count l
      if i = v ∧ k = j then pure (u.1.2, u.1, true, u.2.2 || decide (u.1.2.1 ∈ s.met l)) else do
        let e ← if i = v then pure u.1.1 else (·.1) <$> pairOf l
        let m ← coins l d; let c := K.enc e m.1
        pure ((c.1, if i < v ∨ i = v ∧ k < j then m.2 else c.2), u.1, u.2.1, u.2.2 || decide (c.1 ∈ s.met l)))
    fun l ct s u => match s.given l ct with
      | some y => pure (some y, u)
      | none => if s.keys.idxOf l = v then (fun r : Option Key => (r, u.1, u.2.1, u.2.2 || r.isNone)) <$> call (Sum.inl ct)
          else (fun k => (some (K.dec k.2 ct), u)) <$> pairOf l
  last r s := pure (r && s.2.2.1 && !s.2.2.2)
/-- The program of slip. It has the problem's seed at label number v and lists the ciphertexts met under that label before
number j. -/
def toSlip : Layer Unit (Lasting.Reply (K := K) (L := L) (D := D)) Bool Dig Nothing (List K.CT) where
  σ := Book K L D × Dig × List K.CT
  Z := L ⊕ L × D
  V := Ans
  ν := Lasting.law
  first x := pure ((), ⟨[], [], []⟩, x, [])
  host := serve a b (fun l s u => if s.keys.idxOf l = v then pure (K.gen u.1).1 else (·.1) <$> pairOf l)
    (fun l d s u => do
      let k ← if s.keys.idxOf l = v then pure (K.gen u.1) else pairOf l
      let m ← coins l d; pure (K.enc k.1 m.1, u.1, if s.keys.idxOf l = v ∧ s.count l = j then s.met l else u.2))
    fun l ct s u => (fun k => (some (K.dec k.2 ct), u)) <$> if s.keys.idxOf l = v then pure (K.gen u.1) else pairOf l
  last _ s := pure s.2.2
/-- Real keys of repairs give way to uniform ones at a b terms of IND-CCA and of slip, for a key pairs and b ciphertexts
under each. -/
def Outlasts : Prop := ∀ (K : Kem) (L D : Type) (a b : ℕ) B, (lasting K L D a b true).chance B ≤ (lasting K L D a b false).chance B +
  ∑ v ∈ Finset.range a, ∑ j ∈ Finset.range b, (cca K ((toLast K L D a b v j).run B) + slip K ((toSlip K L D a b v j).run B))
end Rime.Estimates.Repair
