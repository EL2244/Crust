import Sylvanite.Spec.Math.Tokens.DirModel
import Sylvanite.Spec.Tokens.Record
/-! The functions of directory.rs and mirror.rs on lists and natural numbers. -/
namespace Sylvanite.Tok.Dir

abbrev top : ℕ := 2 ^ 64 - 1
abbrev horizon : ℕ := 69120000
abbrev maxAge : ℕ := 86400
abbrev maxSeen : ℕ := 4096

def hasKind (keys : List Entry) (k : ℕ) : Bool := keys.any (·.kind = k)

def far (keys : List Entry) (now : ℕ) : Bool := keys.any fun e => min (now + horizon) top < e.na

def early (keys seen before : List Entry) (edge now : ℕ) : Bool :=
  keys.any fun e => (hasKind seen e.kind || hasKind before e.kind) && e ∉ before && e.nb < edge && now < e.na

def gone (before keys : List Entry) (t : ℕ) : List Entry := before.filter fun e => e ∉ keys && t < e.na

/-! ### The mirror -/

def first (d : Directory) (now w : ℕ) : Option Mirror :=
  if d.keys.length ≤ maxKeys ∧ Ordered d.keys ∧ spaced d.keys w ∧ !far d.keys now then some ⟨d, now, d.keys, []⟩ else none

def union (l keys : List Entry) : List Entry := l ++ keys.filter (· ∉ l)

def behind (keys dropped : List Entry) : Bool :=
  dropped.any fun x => keys.any fun e => e.kind = x.kind && e.nb < x.nb && x.nb < e.na

def spent (keys seen : List Entry) (now : ℕ) : Bool := keys.any fun e => e.na ≤ now && e ∉ seen

def next (m : Mirror) (d : Directory) (now w : ℕ) : Option Mirror :=
  let edge := now + w + maxAge
  let seen := union m.seen d.keys
  let dropped := union m.dropped (gone m.served.keys d.keys 0)
  if m.time ≤ now ∧ edge ≤ top ∧ d.keys.length ≤ maxKeys ∧ m.served.keys.length ≤ maxKeys ∧ m.seen.length ≤ maxSeen ∧
    m.dropped.length ≤ maxSeen ∧ seen.length ≤ maxSeen ∧ dropped.length ≤ maxSeen ∧ Ordered d.keys ∧ spaced seen w ∧
    !far d.keys now ∧ !early d.keys m.seen m.served.keys edge 0 ∧ !behind d.keys dropped ∧
    gone m.served.keys d.keys now = [] ∧ spent d.keys m.seen now = false ∧ m.served.uri = d.uri
  then some ⟨d, now, seen, dropped⟩ else none

end Sylvanite.Tok.Dir
