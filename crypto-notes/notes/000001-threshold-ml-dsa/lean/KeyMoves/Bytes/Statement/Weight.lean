import KeyMoves.Bytes.Statement.Claim

/-! # Moves of a key on bytes: the strings in a move, and the claims

Digests, nonces, keys, hashes and ciphertexts count as strings. Public keys in lists do not. Fields that are functions are read at 128 lines. -/
noncomputable section
namespace KeyMoves
open Common Bytes
variable {T : Sorts}

def Invite.strings : Invite (On T) → List ℕ | .setup .. => [] | .rows _ _ R .. => [R]
def Leaf.strings (x : Leaf (On T)) : List ℕ := [bits x.ct.secret, bits x.half, bits x.tagKey]
def Seal.string : Seal (On T) → ℕ | .honest k | .named k _ => bits k
def sealStrings (x : List (ℕ × List (ℕ × Seal (On T)))) : List ℕ := x.flatMap fun y => y.2.map (·.2.string)
def Sheet.strings (s : Sheet (On T)) : List ℕ := s.rid :: sealStrings s.seals
def Request.strings (q : Request (On T)) : List ℕ := q.nonce.2 :: bits q.ct.secret :: q.names
def Answer.strings (a : Answer (On T)) : List ℕ :=
  a.claims.map (·.2.1) ++ a.ct.toList.map (bits ·.secret) ++ a.cells.flatMap fun y => y.1 :: y.2.2.keys.map bits
def Order.strings (o : Order (On T)) : List ℕ := o.gen :: o.source :: o.su :: o.salts.map (·.2)
def Entry.strings : Entry (On T) → List ℕ | .part w => w.keys.map bits | .seals x => x.map (·.2.string) | _ => []
def Use.strings : Use (On T) → List ℕ | .shift R | .mask R | .blind R _ => [R] | .other _ => []
def PairUse.strings : PairUse (On T) → List ℕ | .pad R | .verdict R _ => [R] | .other _ => []
def Word.strings : Word (On T) → List ℕ
  | .half v nc _ _ c | .tagKey v nc _ _ c => nc.2 :: bits c.secret :: v.strings
  | .leaf v nc x | .dispute v nc x => nc.2 :: v.strings ++ x.strings
  | .heard v l => v.strings ++ l.map (·.2.2)
  | .pair _ _ d c => [d, bits c.secret]
  | .tag _ _ _ d c x => d :: bits c.secret :: x.strings
  | .rid _ d | .setup d .. | .last d .. | .top d _ | .down d _ | .send d .. | .claim _ _ _ d | .deal d .. | .coinPad d .. | .salt d .. | .coins d _
  | .combs d .. | .first _ d | .chain d _ | .weights d | .padded d => [d]
  | .entry d _ _ m k => d :: bits k :: m.map (bits ·.2)
  | .su d l => d :: l.map (·.2)
  | .seeds d x => d :: x.map (bits ·.2)
  | .seals d x => d :: sealStrings x
  | .sheet s => s.strings
  | .cellPad q _ d c | .saltPad q _ d c => d :: bits c.secret :: q.strings
  | .answer q _ a => q.strings ++ a.strings
  | .genesis G => [G.kid]
  | .bare g _ R u _ r => [g, R, u, r]
  | .order o => o.strings
  | .seed d _ u => d :: u.strings
  | .link d _ _ u => d :: u.strings
  | _ => []
def lines : List ℕ := List.range' 1 128
def Act.strings : Act (On T) → List ℕ
  | .bear _ b _ => b.heard :: b.list.map (·.2)
  | .publish _ G => [G.kid]
  | .invite _ v _ => v.strings
  | .hear _ _ l x => l.flatMap fun y => y.2.2 :: (x y.1).strings
  | .roots _ _ x => lines.flatMap fun g => (x g).keys.map bits
  | .accept _ _ l => l.map (·.2)
  | .admit _ _ _ d l => d :: l.map (·.2)
  | .bind _ _ x _ => lines.map fun i => bits (x i)
  | .openCoin _ _ x => lines.flatMap fun j => lines.map fun u => (x j u).string
  | .ask _ _ _ l => l
  | .answer _ q => q.strings
  | .file _ _ a => a.strings
  | .testCell _ s .. | .mend _ s .. => s.strings
  | .bare _ R su | .vouch _ R su _ | .drawSalt _ R su => [R, su]
  | .holdBare _ R su _ r _ => [R, su, r]
  | .sendTerm _ o | .holdPadded _ o .. => o.strings
  | .dropSetup _ d | .sendVerdict _ d _ | .testVerdict _ d _ | .erase _ _ d _ | .lose _ d | .sign _ _ d | .point _ d | .piece _ d _ | .link _ d ..
  | .showSeed _ d _ => [d]
  | .stream _ d _ u => d :: u.strings
  | _ => []
namespace Bytes
def Ora.strings : Ora T → List ℕ
  | .hash w => w.strings
  | .key _ k nc .. | .seed k nc _ => [k, nc.2]
  | .cell k _ | .pad k _ => [k]
  | .mark d _ k | .print d _ _ k | .prf k d | .mac k d => [k, d]
  | .own .. => []
/-- The strings in a move. An act counts also for the signatures and tags of up to 256 lines, and each string counts 16 times for the calls that it causes. -/
def Move.weight {T : Sorts} : @Move T → ℕ
  | .act x _ => 16 * (256 + x.strings.length)
  | .str o => 4 + o.strings.length
  | .check _ _ w _ => 4 + w.strings.length
  | _ => 4
def Realizes : Prop := RealizesWith Move.weight
def NotLost : Prop := NotLostWith Move.weight
end Bytes

end KeyMoves
