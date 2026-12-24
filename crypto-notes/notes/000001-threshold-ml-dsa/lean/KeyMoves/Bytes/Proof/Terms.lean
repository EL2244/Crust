import KeyMoves.Bytes.Proof.Scene

/-! # Terms name the strings of a run, and a book holds the terms that were read -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts}

variable (T) in
/-- Names for the entries of the oracles on bytes, in the symbols of the table game. -/
inductive Term
  | hash (w : Word (On T)) | key (k : Key (On T)) | nonce (p n : ℕ) | half (tagKey : Bool) (k : Key (On T)) (nc : Nonce) (i j : Role) | seed (p n i : ℕ)
  /-- The hash of a cell: an honest one by its salt alone, another one by salt and cell. -/
  | seal (k : Key (On T)) | cell (k : Key (On T)) (c : Cell (On T))
  | mark (rid : ℕ) (W : Finset ℕ) (k : Key (On T)) | print (rid j l : ℕ) (k : Key (On T)) | mac (k : Key (On T)) (n : ℕ)
  /-- A place of a stream: the bytes that were sent for the key `x`, or the pad itself. -/
  | cover (k : Key (On T)) (i : ℕ) (x : Key (On T)) | pad (k : Key (On T)) (i : ℕ)
  | other (o : Ora T)
  /-- The coins of an encapsulation, the uniform secret of a slot, a signature, and a value that no honest code reads. -/
  | cap (k : Key (On T)) | sec (k : Key (On T)) | sig (n p d : ℕ) | priv (z : Pos (On T))
  | spare (n : ℕ)
/-- What an entry holds. Each term reads one part. -/
structure Raw (F : Frame T) where (val : Val (On T)) (str : Fin (2 ^ F.bits)) (coins : F.suite.Coins) (secret : GyreHelped.Links.Key) (sig : ℕ)
/-- The terms that were read, and the cells under honest hashes. -/
structure Book (F : Frame T) where
  got : Term T → Option (Raw F) := fun _ => none
  sealed : List (Key (On T) × Cell (On T)) := []
/-- A symbol for a string that no call gave. -/
def junk (k : Key (On T)) : Key (On T) := .both k .common
/-- The forms of keys whose string a call gives. -/
def Made : Key (On T) → Prop | .prf .. | .seed .. | .salts _ => True | _ => False
def Simple (k : Key (On T)) : Prop := Made k ∨ ∃ s, k = .own s
def ordered (i j : Role) : Prop := (i.new = false ∧ j.new = true) ∨ (i.new = j.new ∧ i.index < j.index)

namespace Scene
variable {F : Frame T} (G : Scene F)
def signLaw (p d : ℕ) : PMF ℕ := if h : p < F.n then F.suite.sign (G.links ⟨p, h⟩).2 (F.suite.message d) else .pure 0
def law (σ : Term T) : PMF (Raw F) := do
  pure ⟨← unif _, ← unif _, ← unif _, ← unif _, ← match σ with | .sig _ p d => G.signLaw p d | _ => .pure 0⟩
/-- The honest place of a line. -/
def host (_ : Scene F) (K : Com (On T)) (j : ℕ) : Option Place := (K.line j).bind fun x => if x.1 = x.2 ∧ x.1 < F.n then some x.1 else none
/-- The secret of an encapsulation toward the line of an honest place. -/
def IsSlot : Key (On T) → Prop | .kept _ K j _ => (G.host K j).isSome | _ => False
def capsule (k : Key (On T)) (r : Raw F) : ℕ × GyreHelped.Links.Key := match k with
  | .kept _ K j _ => F.suite.enc (((G.back K).line j).getD (0, 0)).1 r.coins
  | _ => F.suite.enc 0 r.coins
/-- The string under which a term is found. -/
def shown : Term T → Raw F → Option ℕ
  | .cap k, r => some (G.capsule k r).1
  | .pad .., _ | .other _, _ | .sec _, _ | .sig .., _ | .priv _, _ | .spare _, _ => none
  | _, r => some r.str
/-- The key that honest code takes under a label with this ciphertext toward line `j`. -/
def recv (K : Com (On T)) (j : ℕ) (c : Ct (On T)) : Key (On T) := match G.host K j with | some p => c.open p | none => c.secret
/-- One of the two terms of a run key. -/
def side (t : Task (On T)) (v : Invite (On T)) (list : List (Role × Nonce)) (i j : Role) (c c' : Ct (On T)) : Key (On T) :=
  .prf (.prf (G.recv (v.side j.new) j.index c) (G.H (.half v ((list.lookup i).getD (0, 0)) i j c))) (G.H (.pair i j (G.H (.rid t (G.H (.heard v list)))) c'))
def Mates (x y : Key (On T)) : Prop := ∃ t v list i j c c', ordered i j ∧ x = G.side t v list i j c c' ∧ y = G.side t v list j i c' c
/-- The secret of the KEM that belongs to a label. -/
def aim (n : ℕ) : Option (Key (On T)) := match G.word n with
  | some (.half v _ _ j c) | some (.tagKey v _ _ j c) => some (G.recv (v.side j.new) j.index c)
  | some (.cellPad q _ _ c) | some (.saltPad q _ _ c) => some (G.recv q.K q.asker c)
  | some (.answer q ..) => some (if G.IsSlot q.ct.secret then q.ct.secret else .common)
  | _ => none
/-- The labels under a run key. -/
def paired (n : ℕ) : Bool := match G.word n with | some (.deal ..) | some (.coinPad ..) | some (.setup ..) | some (.last ..) => true | _ => false
end Scene

namespace Book
variable {F : Frame T} (G : Scene F) (b : Book F)
def Has (σ : Term T) : Prop := (b.got σ).isSome
def Shows (σ : Term T) (s : ℕ) : Prop := ∃ r ∈ b.got σ, G.shown σ r = some s
def find (s : ℕ) : Option (Term T) := if h : ∃ σ, b.Shows G σ s then some h.choose else none
def Sums (x y : Key (On T)) (s : ℕ) : Prop := G.Mates x y ∧ ∃ u v, b.Shows G (.key x) u ∧ b.Shows G (.key y) v ∧ u ^^^ v = s
def sum (s : ℕ) : Option (Key (On T)) := if h : ∃ z : Key (On T) × Key (On T), b.Sums G z.1 z.2 s then some (.both h.choose.1 h.choose.2) else none
/-- The string of a term, and of a key. -/
def str (σ : Term T) : ℕ := ((b.got σ).bind (G.shown σ)).getD 0
def bitsOf : Key (On T) → ℕ | .own s => s | k => b.str G (.key k)
/-- The string of a secret of the KEM. -/
def base : Key (On T) → Option ℕ
  | k@(.kept ..) => if G.IsSlot k then (b.got (.sec k)).map fun r => F.suite.secretBits r.secret
    else (b.got (.cap k)).map fun r => F.suite.secretBits (G.capsule k r).2
  | .stray p _ c => if h : p < F.n then (match c with
      | .both (.own c) .common => some c
      | k => (b.got (.cap k)).map fun r => (G.capsule k r).1).map fun c => F.suite.secretBits (F.suite.dec (G.keys ⟨p, h⟩).2 c) else none
  | _ => none

/-! ## Reading strings -/
def name (d : ℕ) : ℕ := match b.find G d with | some (.hash w) => G.H w | _ => 2 * d
def key (s : ℕ) : Key (On T) := match b.find G s with | some (.key k) => k | _ => .own s
def nonce (nc : Nonce) : Nonce := match nc.1, b.find G nc.2 with | 0, some (.nonce p n) => (p, n) | _, _ => (F.n + nc.1, nc.2)
/-- A string in the place of a symbol. -/
def via (k : Key (On T)) (f : Term T → Option (Key (On T))) : Key (On T) := match k with
  | .own d => ((b.find G d).bind f).getD (junk k)
  | k => junk k
def ct (c : Ct (On T)) : Ct (On T) := match c.target, b.via G c.secret fun | .cap k => some k | _ => none with
  | 0, k@(.kept _ K j _) => ⟨((K.line j).getD (0, 0)).1, k⟩
  | t, _ => ⟨F.n + t, junk c.secret⟩
def half (t : Bool) (nc : Nonce) (i j : Role) (k : Key (On T)) : Key (On T) :=
  b.via G k fun | .half t' x nc' i' j' => if (t', nc', i', j') = (t, nc, i, j) then some x else none | _ => none
def seedHash (i : ℕ) (k : Key (On T)) : Key (On T) := b.via G k fun | .seed p n i' => if i' = i then some (.seed p n) else none | _ => none
def mark (rid : ℕ) (W : Finset ℕ) (k : Key (On T)) : Key (On T) := b.via G k fun | .mark r W' x => if (r, W') = (rid, W) then some x else none | _ => none
def print (rid j l : ℕ) (k : Key (On T)) : Key (On T) := b.via G k fun | .print r j' l' x => if (r, j', l') = (rid, j, l) then some x else none | _ => none
def «seal» : Seal (On T) → Seal (On T)
  | .honest (.own d) => match b.find G d with
    | some (.seal k) => .honest k
    | some (.cell k c) => .named k c
    | _ => .named (junk (.own d)) 0
  | .honest k => .named (junk k) 0
  | .named k c => .named (.stray 0 0 k) c
/-- The bytes `w` were sent for the keys of `w'`. -/
def Covers (w w' : Wrap (On T)) : Prop := w.stream = .own 0 ∧ w.keys ≠ [] ∧ w.keys.length = w'.keys.length ∧
  ∀ i k k', w.keys[i]? = some k → w'.keys[i]? = some k' → ∃ c, k = .own c ∧ b.find G c = some (.cover w'.stream i k')
def wrap (w : Wrap (On T)) : Wrap (On T) := if h : ∃ w', b.Covers G w w' then h.choose else ⟨junk w.stream, w.keys⟩
/-- The key under a label. -/
def under (s n : ℕ) : Key (On T) := match G.aim n with
  | some k => if b.base G k = some s then k else .own s
  | none => if G.paired n then (b.sum G s).getD (.own s) else b.key G s
end Book

end KeyMoves.Bytes
