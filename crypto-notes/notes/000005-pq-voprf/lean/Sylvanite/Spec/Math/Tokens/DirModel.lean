import Sylvanite.Spec.Tokens.Record
/-! The functions of directory.rs and mirror.rs on lists and natural numbers. -/
namespace Sylvanite.Tok.Dir

abbrev tail : ℕ := 2592000
abbrev maxKeys : ℕ := 1024
def entryOk (e : Entry) : Bool :=
  match kind e.kind with
  | some k => e.key.length = k.keyLen && e.key.head? = some (BitVec.ofNat 8 (e.kind % 16)) && e.nb < e.na
  | none => false

def keyPath (hex : Bytes → Bytes) (e : Entry) : Bytes := ascii "/.well-known/sylvanite/" ++ hex e.key

def together (keys : List Entry) (k t : ℕ) : ℕ := keys.countP fun e => e.kind = k && decide (e.ValidAt t)

def lingers (keys : List Entry) (e : Entry) : Bool := keys.any fun k => k.kind = e.kind && e.nb < k.nb && tail < e.na - k.nb

def lasting (keys : List Entry) (w : ℕ) : Bool :=
  keys.all fun e => w ≤ e.na - e.nb && together keys e.kind e.nb ≤ 2 && !lingers keys e

def spaced (keys : List Entry) (w : ℕ) : Bool := decide (Apart (max w 1) keys) && lasting keys (max w 1)

def Ordered (keys : List Entry) : Prop := keys.Pairwise fun a b => a.kind = b.kind → b.nb < a.nb
instance (keys) : Decidable (Ordered keys) := inferInstanceAs (Decidable (List.Pairwise _ _))

def accept (d : Directory) (t w : ℕ) : Option Consistent :=
  if d.keys.length ≤ maxKeys ∧ spaced d.keys w ∧ Ordered d.keys then some ⟨d, t⟩ else none

def shipped (d : Directory) (w : ℕ) : Option Consistent := accept d 0 w

def valid (c : Consistent) (k now : ℕ) : List Entry :=
  c.listed.keys.filter fun e => e.kind = k && decide (e.ValidAt now)

def newer (keys : List Entry) (e : Entry) (now : ℕ) : Bool :=
  keys.any fun k => k ≠ e && e.nb ≤ k.nb && (k.kind = e.kind && decide (k.nb ≤ now))

def current (c : Consistent) (k now : ℕ) : Option Entry :=
  (valid c k now).head?.filter fun e => !newer c.listed.keys e now

end Sylvanite.Tok.Dir
