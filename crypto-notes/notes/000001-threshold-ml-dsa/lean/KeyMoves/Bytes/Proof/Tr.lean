import KeyMoves.Bytes.Proof.Ahead
import KeyMoves.Proof.OpenDefs

/-! # The translator: an environment of the table game that answers moves on bytes -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (G : Scene F)

variable (T) in
/-- The translator acts in the table game, reads terms, and hands in strings to be looked up: alone, as sums, and as guesses of secrets. -/
inductive Beg | act (x : Act (On T)) | read (σ : Term T) | note (l l' : List ℕ) (g : List (Key (On T) × ℕ))
@[reducible] def Beg.Ans (F : Frame T) : Beg T → Type | .act _ => Shown (On T) | .read _ => Raw F | .note .. => Book F
/-- The terms that the translator has read, the strings that were not found, and the guesses. -/
structure Desk (F : Frame T) where
  book : Book F := {}
  miss : List ℕ := [0]
  lost : List ℕ := [0]
  guess : List (Key (On T) × ℕ) := []
def Raw.zero (F : Frame T) : Raw F := ⟨0, ⟨0, Nat.two_pow_pos _⟩, Classical.arbitrary _, 0, 0⟩
abbrev Outer (F : Frame T) : Act (On T) ⊕ Term T → Type := Two (fun _ => Shown (On T)) fun _ => Raw F
/-- The secrets of slots stay unread. -/
def desk : (c : Beg T) → Desk F → Prog (Act (On T) ⊕ Term T) (Outer F) (c.Ans F × Desk F)
  | .act x, e => (·, e) <$> call (R := Outer F) (.inl x)
  | .read (.sec _), e => pure (Raw.zero F, e)
  | .read σ@(.sig ..), e => (·, e) <$> call (R := Outer F) (.inr σ)
  | .read σ, e => (fun r => (r, { e with book.got := update e.book.got σ (some r) })) <$> call (R := Outer F) (.inr σ)
  | .note l l' g, e => pure (e.book, { e with
      miss := e.miss ++ l.filter fun s => e.book.find G s = none, lost := e.lost ++ l'.filter fun s => e.book.sum G s = none, guess := e.guess ++ g })

abbrev Tr (F : Frame T) := Prog (Beg T) (Beg.Ans F)
/-- The veiled state of the table game, and the digests that were signed. -/
structure View (T : Sorts) where
  state : State (On T) := {}
  signed : List (Place × ℕ) := []
namespace Tr
def act (x : Act (On T)) : Tr F (Shown (On T)) := call (R := Beg.Ans F) (.act x)
def read (σ : Term T) : Tr F (Raw F) := call (R := Beg.Ans F) (.read σ)
def note (l : List ℕ) (l' : List ℕ := []) (g : List (Key (On T) × ℕ) := []) : Tr F (Book F) := call (R := Beg.Ans F) (.note l l' g)
def get (σ : Term T) : Tr F ℕ := (fun r => (G.shown σ r).getD r.str) <$> read σ
def bitsOf : Key (On T) → Tr F ℕ | .own s => pure s | k => get G (.key k)
def digest (n : ℕ) : Tr F ℕ := (G.word n).elim (pure 0) fun w => get G (.hash w)
/-- Looks up a key under the label with the digest `d`. -/
def label (s d : ℕ) : Tr F (Book F) := do let b ← note [s, d] [s]; note [] [] ((G.aim (b.name G d)).toList.map (·, s))
/-- The key of a tag on an answer: the symbol of a slot, or the string. -/
def macKey (k : Key (On T)) : Tr F (Key (On T)) := if G.IsSlot k then pure k else (fun b => .own ((b.base G k).getD 0)) <$> note []

variable (v : View T) (ev : Proofs)
def passes : Need T → Tr F Bool
  | .sig K j w => (K.line j).elim (pure false) fun x => do let d ← get G (.hash w); pure (G.strict v.signed (G.vkBack x.2) d (ev d))
  | .tag k w => do
    let d ← get G (.hash w); if v.state.Knows G.D k then let _ ← read (.mac k (G.H w))
    let b ← note [ev d]; pure (b.find G (ev d) = some (.mac k (G.H w)))
/-- The tests of an act on symbols. -/
def needs (x : Act (On T)) : Tr F (List (Need T)) := let st := v.state; let D := G.D
  let seated (p : Place) (f : Com (On T) → List (Need T)) := (val 0 (st.seat D p)).elim [] fun y => f y.1
  let joined (p : Place) (f : Com (On T) → Genesis (On T) → List (Need T)) := (val 0 (st.member D p)).elim [] fun y => f y.1 y.2.2
  match x with
  | .openCoins p n l => pure (((st.place p).runs n).elim [] fun r => (r.out l).elim [] fun a =>
      [.sig (r.invite.side l.new) l.index (.dispute r.invite (p, n) a)])
  | .admit p kind L heard list => pure (seated p fun K => claims K L .accept (KeyMoves.suOf D K kind L heard list))
  | .holdBare p R su shift rest Q => pure (joined p fun K x => claims K Q .loaded (D.H (.bare (D.H (.genesis x)) K R su shift rest)))
  | .holdPadded p o e Q => pure (joined p fun K _ => claims K Q .loaded (D.H (.padded (D.H (.chain (D.H (.order o)) e)))))
  | .file p n a => match val 0 (st.member D p), (st.place p).asked n with
    | some _, some (q, _) => do let _ ← read (.cap q.ct.secret); pure [.tag (← macKey G q.ct.secret) (.answer q (a.ct.map fun _ => p) a)]
    | _, _ => pure []
  | x => pure (heeds D st x)
/-- The keys that a place reads out of the bytes `w` under a stream that no honest place has used. -/
def uncover (k : Key (On T)) (w : Wrap (On T)) : Tr F (Wrap (On T)) := do
  let l ← w.keys.zipIdx.mapM fun y => (bits y.1 ^^^ ·) <$> get G (.pad k y.2)
  let b ← note l; pure ⟨k, l.map (b.key G)⟩
/-- The act `y` that was read from `x`, with the keys from lines with no honest owner. -/
def mend (x y : Act (On T)) : Tr F (Act (On T)) := let st := v.state; let D := G.D
  match x, y with
  | .roots p n part, .roots _ _ part' => ((st.place p).runs n).elim (pure y) fun r => do
    let l ← (lines.filter fun g => g ∈ givers D r ∧ G.host (r.invite.side false) g = none).mapM fun g => (g, ·) <$> uncover G (r.stream D g g r.me.index) (part g)
    pure (.roots p n fun g => (l.lookup g).getD (part' g))
  | .file p n a, .file _ _ a' => match val 0 (st.member D p), (st.place p).asked n with
    | some (K, _, _), some (q, j) => if G.host q.K j = none then do
        let cells ← (a.cells.zip a'.cells).mapM fun z => match a'.ct with
          | some ct => if q.K = K ∧ z.2.1 ∈ q.names then (z.2.1, z.2.2.1, ·) <$> uncover G (.prf (ct.open p) (D.H (.saltPad q q.ct.target z.2.1 ct))) z.1.2.2
            else pure (z.2.1, z.2.2.1, z.1.2.2)
          | none => pure (z.2.1, z.2.2.1, z.1.2.2)
        pure (.file p n { a' with cells })
      else pure y
    | _, _ => pure y
  | .answer p _, .answer _ q => (val 0 (st.member D p)).elim (pure y) fun _ => do
    let k ← macKey G (q.ct.open p); let _ ← note [] [] [(q.ct.secret, bits k)]; pure y
  | _, _ => pure y
end Tr

end KeyMoves.Bytes
