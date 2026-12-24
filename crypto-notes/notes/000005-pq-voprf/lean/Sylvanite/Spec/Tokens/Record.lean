import Sylvanite.Spec.Tokens.Wire
/-! The records that clients and mirrors store: their contents, limits and encodings. -/
namespace Sylvanite.Tok

def vecN (n : ℕ) (b : Bytes) : Bytes := be n b.length ++ b
def encList {α} (enc : α → Bytes) (l : List α) : Bytes := be 2 l.length ++ l.flatMap enc

namespace Dir
structure Consistent where
  listed : Directory
  time : ℕ
  deriving DecidableEq

structure Mirror where
  served : Directory
  time : ℕ
  (seen dropped : List Entry)
  deriving DecidableEq
end Dir

namespace Rec
open Dir

def Entries (n : ℕ) (l : List Entry) : Prop := l.length ≤ n ∧ ∀ e ∈ l, e.WF
def DirOk (d : Directory) : Prop := d.uri.length < 2 ^ 16 ∧ Entries 1024 d.keys
def MirrorOk (m : Mirror) : Prop :=
  DirOk m.served ∧ m.time < 2 ^ 64 ∧ Entries 4096 m.seen ∧ Entries 4096 m.dropped
def HeldOk (x : Token × Bytes × ℕ) : Prop := x.1.WF ∧ x.2.1.length ≤ 256 ∧ x.2.2 < 2 ^ 64
/-- A wallet is a version and a list of tokens, each with its extensions and the time at which it ends. -/
def WalletOk (w : ℕ × List (Token × Bytes × ℕ)) : Prop := w.1 < 2 ^ 64 ∧ w.2.length ≤ 1024 ∧ ∀ x ∈ w.2, HeldOk x
def TimesOk (t : List ℕ) : Prop := t.length ≤ 1024 ∧ ∀ x ∈ t, x < 2 ^ 64

def encEntry (e : Entry) : Bytes := be 2 e.kind ++ vecN 2 e.key ++ be 8 e.nb ++ be 8 e.na
def encDir (d : Directory) : Bytes := vecN 2 d.uri ++ encList encEntry d.keys
def encMirror (m : Mirror) : Bytes :=
  encDir m.served ++ be 8 m.time ++ encList encEntry m.seen ++ encList encEntry m.dropped
def encHeld (x : Token × Bytes × ℕ) : Bytes := x.1.enc ++ vecN 2 x.2.1 ++ be 8 x.2.2
def encWallet (w : ℕ × List (Token × Bytes × ℕ)) : Bytes := be 8 w.1 ++ encList encHeld w.2
def encTimes (t : List ℕ) : Bytes := encList (be 8) t

end Rec
end Sylvanite.Tok
