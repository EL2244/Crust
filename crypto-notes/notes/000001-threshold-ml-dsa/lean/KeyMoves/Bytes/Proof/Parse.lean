import KeyMoves.Bytes.Proof.Terms

/-! # Messages, words, calls and acts on bytes, read as symbols -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} (G : Scene F)

def Scene.task : Task (On T) → Task (On T) | .setup K kind L => .setup (G.com K) kind L | t => t
def Scene.block (x : Block (On T)) : Block (On T) := x.map fun y => (G.com y.1, G.com y.2)
/-- Role `j` of the set-up with this name is the line of an honest place. -/
def Scene.Takes (rid : ℕ) (j : Role) : Prop := ∃ K kind L h, G.word rid = some (.rid (.setup K kind L) h) ∧ (G.host K j.index).isSome
namespace Book
variable (b : Book F)
def invite : Invite (On T) → Invite (On T)
  | .setup K kind L => .setup (G.com K) kind L
  | .rows old S R new S' t => .rows (G.com old) S (b.name G R) (G.com new) S' t
/-- A leaf as it is sent, toward a line of `K` and under the nonce `nc` that was read. -/
def leaf (K : Com (On T)) (nc : Nonce) (x : Leaf (On T)) : Leaf (On T) :=
  ⟨x.src, x.dst, G.ekIn K x.ek, b.ct G x.ct, b.half G false nc x.src x.dst x.half, b.half G true nc x.src x.dst x.tagKey⟩
def heard (l : List (Role × Nonce)) : List (Role × Nonce) := l.map fun y => (y.1, b.nonce G y.2)
def pairs (l : List ((ℕ × ℕ) × ℕ)) : List ((ℕ × ℕ) × ℕ) := l.map fun y => (y.1, b.name G y.2)
def sealRow (x : List (ℕ × Seal (On T))) : List (ℕ × Seal (On T)) := x.map fun z => (z.1, b.seal G z.2)
def seals (x : List (ℕ × List (ℕ × Seal (On T)))) : List (ℕ × List (ℕ × Seal (On T))) := x.map fun y => (y.1, b.sealRow G y.2)
def sheet (s : Sheet (On T)) : Sheet (On T) := { s with rid := b.name G s.rid, old := G.com s.old, new := G.com s.new, seals := b.seals G s.seals }
def genesis (x : Genesis (On T)) : Genesis (On T) := { x with first := G.com x.first, kid := b.name G x.kid }
def request (q : Request (On T)) : Request (On T) := ⟨G.com q.K, q.asker, q.names.map (b.name G), b.nonce G q.nonce, b.ct G q.ct⟩
/-- Keys under a stream. Toward a line with no honest owner the bytes stand for themselves. -/
def wrapTo (honest : Prop) (w : Wrap (On T)) : Wrap (On T) := if honest then b.wrap G w else ⟨junk w.stream, w.keys⟩
def answer (honest : Prop) (a : KeyMoves.Answer (On T)) : KeyMoves.Answer (On T) :=
  ⟨a.claims.map fun y => (G.com y.1, b.name G y.2.1, y.2.2), a.ct.map (b.ct G), a.cells.map fun y => (b.name G y.1, y.2.1, b.wrapTo G honest y.2.2)⟩
def order (o : Order (On T)) : Order (On T) := ⟨b.name G o.gen, G.com o.K, b.name G o.source, b.name G o.su, o.preparers, o.salts.map (b.nonce G)⟩
def entry (honest : Prop) : Entry (On T) → Entry (On T) | .part w => .part (b.wrapTo G honest w) | .seals x => .seals (b.sealRow G x) | x => x
def use : Use (On T) → Use (On T)
  | .shift R => .shift (b.name G R) | .mask R => .mask (b.name G R) | .blind R v => .blind (b.name G R) v | .other n => .other n
def pairUse : PairUse (On T) → PairUse (On T) | .pad R => .pad (b.name G R) | .verdict R v => .verdict (b.name G R) v | .other n => .other n
def birth (x : Birth (On T)) : Birth (On T) := { x with K := G.com x.K, heard := b.name G x.heard, list := b.pairs G x.list }

def word : Word (On T) → Word (On T)
  | .half v nc i j c => .half (b.invite G v) (b.nonce G nc) i j (b.ct G c)
  | .tagKey v nc i j c => .tagKey (b.invite G v) (b.nonce G nc) i j (b.ct G c)
  | .leaf v nc x => .leaf (b.invite G v) (b.nonce G nc) (b.leaf G (v.side x.dst.new) (b.nonce G nc) x)
  | .dispute v nc x => .dispute (b.invite G v) (b.nonce G nc) (b.leaf G (v.side x.dst.new) (b.nonce G nc) x)
  | .heard v l => .heard (b.invite G v) (b.heard G l)
  | .rid t d => .rid (G.task t) (b.name G d)
  | .pair i j d c => .pair i j (b.name G d) (b.ct G c)
  | .tag s i j d c x => .tag s i j (b.name G d) (b.ct G c) (b.entry G (G.Takes (b.name G d) j) x)
  | .setup d j l => .setup (b.name G d) j l
  | .last d j l => .last (b.name G d) j l
  | .top d W => .top (b.name G d) W
  | .down d W => .down (b.name G d) W
  | .send d g x => .send (b.name G d) g x
  | .entry d j l m k => .entry (b.name G d) j l (m.map fun y => (y.1, b.mark G (b.name G d) y.1 y.2)) (b.print G (b.name G d) j l k)
  | .su d l => .su (b.name G d) (b.pairs G l)
  | .claim K j t d => .claim (G.com K) j t (b.name G d)
  | .deal d i j h => .deal (b.name G d) i j h
  | .coinPad d i j => .coinPad (b.name G d) i j
  | .salt d K u => .salt (b.name G d) (G.com K) u
  | .seeds d x => .seeds (b.name G d) (x.map fun y => (y.1, b.seedHash G y.1 y.2))
  | .seals d x => .seals (b.name G d) (b.seals G x)
  | .coins d x => .coins (b.name G d) x
  | .combs d x r => .combs (b.name G d) x r
  | .sheet s => .sheet (b.sheet G s)
  | .cellPad q h d c => .cellPad (b.request G q) (G.ekIn q.K h) (b.name G d) (b.ct G c)
  | .saltPad q h d c => .saltPad (b.request G q) (G.ekIn q.K h) (b.name G d) (b.ct G c)
  | .answer q t a => .answer (b.request G q) (t.map G.ekOf) (b.answer G (G.host (G.com q.K) q.asker).isSome a)
  | .first g d => .first g (b.name G d)
  | .genesis x => .genesis (b.genesis G x)
  | .bare g K R u s r => .bare (b.name G g) (G.com K) (b.name G R) (b.name G u) s (b.name G r)
  | .order o => .order (b.order G o)
  | .chain d e => .chain (b.name G d) e
  | .weights d => .weights (b.name G d)
  | .padded d => .padded (b.name G d)
  | .seed d U u => .seed (b.name G d) U (b.use G u)
  | .link d j l u => .link (b.name G d) j l (b.pairUse G u)
  | w => w

/-- The term of a call for a string. -/
def term : Ora T → Term T
  | .hash w => .hash (b.word G w)
  | .key t k nc i j => .half t (b.key G k) (b.nonce G nc) i j
  | o@(.seed k nc i) => match b.key G k with
    | .seed p n => if b.nonce G nc = (p, n) ∧ i.new = false then .seed p n i.index else .other o
    | _ => .other o
  | .cell s c => if (b.key G s, c) ∈ b.sealed then .seal (b.key G s) else .cell (b.key G s) c
  | .mark d W k => .mark (b.name G d) W (b.key G k)
  | .print d j l k => .print (b.name G d) j l (b.key G k)
  | .prf s d => .key (.prf (b.under G s (b.name G d)) (b.name G d))
  | .mac s d => .mac (b.under G s (b.name G d)) (b.name G d)
  | .pad s i => if h : ∃ x, b.Has (.cover (b.key G s) i x) then .cover (b.key G s) i h.choose else .pad (b.key G s) i
  | o@(.own use p n) => if use = 0 ∧ p < F.n then .nonce p n else if use = 1 then .key (.seed p n) else if use = 2 ∧ n = 0 then .key (.salts p) else .other o
/-- The place of a call for a value: in the table of the game, or aside if no honest code reads it. -/
def spot : Pos (On T) → Pos (On T) ⊕ Term T
  | z@(some (.own s), d) => match G.word (b.name G d) with
    | none | some (.weights _) => .inr (.priv z)
    | some _ => .inl (some (b.under G s (b.name G d)), b.name G d)
  | z@(some .common, d) => if ∃ o e, b.name G d = G.H (.weights (G.H (.chain (G.H (.order o)) e))) then .inl (some .common, b.name G d) else .inr (.priv z)
  | (none, d) => .inl (none, b.name G d)
  | z => .inr (.priv z)

/-- An act, where `s` is the state of the table game. Parts and answers are read as in words. -/
def act (s : State (On T)) : Act (On T) → Act (On T)
  | .enter p K j => .enter p (G.com K) j
  | .bear g x key => .bear g (b.birth G x) key
  | .publish σ x => .publish σ (b.genesis G x)
  | .invite p v new => .invite p (b.invite G v) new
  | .hear p n l x => .hear p n (b.heard G l) fun i => match (s.place p).runs n with
    | some r => b.leaf G (G.back (r.invite.side (x i).dst.new)) (b.nonce G ((l.lookup i).getD (0, 0))) (x i)
    | none => x i
  | .takeTask p n t => .takeTask p n (G.task t)
  | .roots p n x => .roots p n fun g => b.wrap G (x g)
  | .accept p n l => .accept p n (b.pairs G l)
  | .admit p kind L d l => .admit p kind L (b.name G d) (b.pairs G l)
  | .dropSetup p d => .dropSetup p (b.name G d)
  | .bind p n x y => .bind p n (fun i => b.seedHash G i (x i)) y
  | .openCoin p n x => .openCoin p n fun j u => b.seal G (x j u)
  | .ask p K j l => .ask p (G.com K) j (l.map (b.name G))
  | .answer p q => .answer p (b.request G q)
  | .file p n a => .file p n (b.answer G (∃ y ∈ (s.place p).asked n, (G.host y.1.K y.1.asker).isSome) a)
  | .testCell p x C j => .testCell p (b.sheet G x) C j
  | .mend p x C Q => .mend p (b.sheet G x) C Q
  | .bare p R su => .bare p (b.name G R) (b.name G su)
  | .vouch p R su c => .vouch p (b.name G R) (b.name G su) c
  | .holdBare p R su v r Q => .holdBare p (b.name G R) (b.name G su) v (b.name G r) Q
  | .drawSalt p R su => .drawSalt p (b.name G R) (b.name G su)
  | .sendTerm p o => .sendTerm p (b.order G o)
  | .sendVerdict p d e => .sendVerdict p (b.name G d) e
  | .testVerdict p d e => .testVerdict p (b.name G d) e
  | .holdPadded p o e Q => .holdPadded p (b.order G o) e Q
  | .grow σ x => .grow σ (G.block x)
  | .erase p K R Q => .erase p (G.com K) (b.name G R) Q
  | .lose p R => .lose p (b.name G R)
  | .sign p n d => .sign p n (b.name G d)
  | .point p R => .point p (b.name G R)
  | .piece p d U => .piece p (b.name G d) U
  | .stream p d U u => .stream p (b.name G d) U (b.use G u)
  | .link p d l n => .link p (b.name G d) l n
  | .showSeed p d U => .showSeed p (b.name G d) U
  | x => x
end Book

end KeyMoves.Bytes
