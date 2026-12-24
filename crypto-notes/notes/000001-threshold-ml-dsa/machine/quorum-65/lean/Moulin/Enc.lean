import Model.RO.RParty
import Moulin.Kem
import Lang.Base
/-! Byte strings for vectors, replies, messages and calls of the oracle. -/
namespace Threshold.Moulin
open E2E E2E.RO Fields Classical
noncomputable abbrev K : Kem1 := mlkem
abbrev Place := E2E.Id

def le (n x : Nat) : Bytes := tab n fun i => x / 256 ^ i % 256
/-- Two values modulo P take 9 bytes, a last odd one 5; a value modulo q takes 3. -/
def encP : List FP → Bytes
  | a :: b :: l => le 9 (a.val + 2 ^ 34 * b.val) ++ encP l
  | [a] => le 5 a.val
  | [] => []
def encQ (l : List Fq) : Bytes := l.flatMap fun a => le 3 a.val
def lenP (n : Nat) : Nat := 9 * (n / 2) + 5 * (n % 2)
def body (v : Vec) : Bytes := encP v.p ++ encQ v.q
def encV (v : Vec) : Bytes := le 4 v.p.length ++ le 4 v.q.length ++ body v
def flatY (l : List Y) : Bytes := l.flatMap bytesOf
def ids : List Place := List.finRange 256
/-- The entries that are not empty, each after its place. -/
def encE (e : Place → Vec) : Bytes :=
  let l := ids.filter fun j => (e j).p ≠ [] ∨ (e j).q ≠ []
  le 2 l.length ++ l.flatMap fun j => j.val :: encV (e j)
def encW : Word → Bytes
  | .salt b => 1 :: b
  | .wrnd w => 2 :: le 4 w.length ++ encQ w
  | .vals o => 3 :: le 4 o.length ++ encP o
  | _ => [0]
def encC (c : Common) : Bytes := encV c.sum ++ encE c.ents ++ encW c.word
def encAux : List (List Y) → Bytes
  | [rc] => 1 :: flatY rc
  | _ => [0]
def encT (t : Place → Bytes) : Bytes := let l := ids.filter (t · ≠ []); le 2 l.length ++ l.flatMap fun j => j.val :: t j
def encR (v : Priv) (t : Place → Bytes) : Bytes :=
  encE v.plain ++ encE v.kept ++ encE v.sym ++ encV ⟨v.gS, []⟩ ++ encV v.gW ++ encT t
def encKey (k : Key) : Bytes := rhoBytes k.ρ ++ encQ k.t
/-- Tasks and draws have bytes of their own, so that they never meet a run of another form. -/
def kindByte : Kind → Nat | .keygen => 56 | .batch => 57 | .reshare => 58
def drawByte (k : Nat) : Nat := k + 55
def encTask (hd : Head) (name : Option Y) : Bytes :=
  [kindByte hd.kind, hd.K, hd.kap, if hd.kind = .batch then hd.w else 0] ++ le 8 hd.desc ++ le 8 hd.newDesc ++ hd.S.length :: hd.S.map (·.val) ++
    (name.map (1 :: bytesOf ·)).getD [0] ++ (hd.kh.map (1 :: encKey ·)).getD [0] ++ if hd.kind = .batch then [] else le 64 hd.w
def encChal (c : Sig.NP Int) : Bytes := tab 256 fun n => (c.coeff n % 256).toNat
def encTn : Tn → Bytes
  | .dealt => [0] | .gate => [1] | .locked => [2] | .coin => [3] | .rows => [4] | .omega => [5] | .Tz => [6] | .T => [7]
  | .stored => [8] | .load => [9] | .loaded => [10] | .sign => [11] | .w => [12] | .wListed => [13] | .acc => [14] | .held => [15]
  | .gv cs => 16 :: cs.length :: cs.flatMap encChal
def labByte : Lab → Nat
  | .inl (a, b) => 2 * a.toNat + b.toNat
  | .inr r => 4 + r.val
/-- Seals of a round, of a disclosure, and of the first message of a phase. -/
def wtByte : Wt → Nat | some b => b.toNat | none => 2

def encTy : Ty → Bytes
  | .view y w => 0 :: bytesOf y ++ [wtByte w]
  | .echo th nm x => 1 :: bytesOf th ++ encTn nm ++ encV x
  | .run rid => 2 :: bytesOf rid
  | .term rid p h x => 3 :: bytesOf rid ++ [p, h] ++ encP [x]
def encClaim (st : Claim) : Bytes := 5 :: bytesOf st.name ++ [st.i.val, st.j.val] ++ st.fp ++ encTy st.ty ++ st.tau

/-- The label of a call, and the rest of its input. -/
def encPub : PCall → Nat × Bytes
  | .rid hd name ns => (64, encTask hd name ++ flatY ns)
  | .first rid ns rc => (65, bytesOf rid ++ flatY ns ++ flatY rc)
  | .view th c => (66, bytesOf th ++ encC c ++ encAux c.aux)
  | .sign th I M => (67, bytesOf th ++ I.length :: I.flatMap (le 2) ++ M)
  | .task hd name => (68, encTask hd name)
  | .audit rid salt => (69, bytesOf rid ++ salt)
  | .tie rid sd l => (70, bytesOf rid ++ encP sd ++ [l])
  | .claim st => (71, encClaim st)
  | .ctx d name dg => (71, 1 :: le 8 d ++ bytesOf name ++ bytesOf dg)
  | .rowd name me fps => (71, 2 :: bytesOf name ++ me.val :: fps.flatten)
def encKeyed : KCall K → Nat × Bytes
  | .pair i j cx lo hi => (72, [i.val, j.val] ++ cx.elim (fun d => 0 :: le 64 d) (1 :: bytesOf ·) ++ lo ++ hi)
  | .run rid lo hi => (73, bytesOf rid ++ [lo.val, hi.val])
  | .echo nm i j th x => (74, bytesOf th ++ [i.val, j.val] ++ encTn nm ++ encV x)
  | .late rid lo hi m => (75, bytesOf rid ++ [lo.val, hi.val, m.toNat])
  | .strm l a b m => (76, [labByte l, a.val, b.val, m.toNat])
  | .rkHash rid lo hi => (77, bytesOf rid ++ [lo.val, hi.val])
  | .seedHash nonce i c => (78, bytesOf nonce ++ [i.val, c])
  | .dither rid salt i c => (79, bytesOf rid ++ salt ++ [i.val, c])
  | .wide => (80, [])
  | .vtag i j th w => (81, bytesOf th ++ [i.val, j.val, wtByte w])
  | .stream th i w => (82, bytesOf th ++ [i.val, wtByte w])
  | .thash th j i => (83, bytesOf th ++ [j.val, i.val])
  | .rcpt (.cts l) _ => (84, l.flatten)
  | .rcpt (.later v t) sum => (85, sum.length :: sum ++ encR v t)
  | .draw kind nw per seed => (86, [drawByte kind, nw.toNat] ++ le 8 per ++ bytesOf seed)
  | .nonce e per => (87, le 8 per ++ e)
  | .sv e per => (88, le 8 per ++ e)
  | .coins tk i j e => (89, [i.val, j.val] ++ e ++ encTask tk.1 tk.2)
  | .seed th i c => (90, bytesOf th ++ [i.val, c])
/-- The input of cSHAKE for block number b of the answer to a call. A block has 4,096 bytes. -/
def input : Call K → Nat → Bytes
  | .pub c, b => (encPub c).1 :: le 2 b ++ (encPub c).2
  | .key k c, b => (encKeyed c).1 :: le 2 b ++ k ++ (encKeyed c).2

/-- The calls that have a byte string: lengths and ranges that make input one to one. -/
def Octs (n : Nat) (b : Bytes) : Prop := b.length = n ∧ ∀ x ∈ b, x < 256
def VecOk (v : Vec) : Prop := v.p.length < 2 ^ 32 ∧ v.q.length < 2 ^ 32
def WordOk : Word → Prop
  | .none => True
  | .salt b => Octs 64 b
  | .wrnd w => w.length < 2 ^ 32
  | .vals o => o.length < 2 ^ 32
  | _ => False
def ComOk (c : Common) : Prop := VecOk c.sum ∧ (∀ j, VecOk (c.ents j)) ∧ WordOk c.word ∧ c.aux.length ≤ 1
def PrivOk (v : Priv) (t : Place → Bytes) : Prop := (∀ j, VecOk (v.plain j) ∧ VecOk (v.kept j) ∧ VecOk (v.sym j) ∧ v.ok j = false ∧
  (t j = [] ∨ Octs 32 (t j))) ∧ v.gS.length < 2 ^ 32 ∧ VecOk v.gW
def TaskOk (hd : Head) : Prop := hd.K < 256 ∧ hd.kap < 256 ∧ hd.w < (if hd.kind = .batch then 256 else 2 ^ 512) ∧ hd.desc < 2 ^ 64 ∧ hd.newDesc < 2 ^ 64 ∧ hd.S.length < 256 ∧
  ∀ k, hd.kh = some k → k.t.length = 1536
def TnOk : Tn → Prop
  | .gv cs => cs.length < 256 ∧ ∀ c ∈ cs, ∀ n, n < 256 → -1 ≤ c.coeff n ∧ c.coeff n ≤ 1
  | _ => True
def ClaimOk (st : Claim) : Prop := Octs 64 st.fp ∧ match st.ty with
  | .view .. => Octs 64 st.tau
  | .echo _ nm x => Octs 32 st.tau ∧ TnOk nm ∧ VecOk x
  | .run _ => Octs 192 st.tau
  | .term _ p h _ => Octs 45 st.tau ∧ p < 256 ∧ h < 256
def Wf : Call K → Prop
  | .pub (.rid hd ..) | .pub (.task hd _) => TaskOk hd
  | .pub (.first _ ns rc) => ns.length = rc.length
  | .pub (.view _ c) => ComOk c
  | .pub (.sign _ I M) => I.length < 256 ∧ (∀ x ∈ I, x < 2 ^ 16) ∧ ∀ x ∈ M, x < 256
  | .pub (.audit _ salt) => Octs 64 salt
  | .pub (.tie _ sd l) => sd.length = 12 ∧ l < 256
  | .pub (.claim st) => ClaimOk st
  | .pub (.ctx d ..) => d < 2 ^ 64
  | .pub (.rowd _ _ fps) => ∀ x ∈ fps, Octs 64 x
  | .key k (.pair _ _ cx lo hi) => Octs 32 k ∧ (∀ d, cx = .inl d → d < 2 ^ 64) ∧ Octs 1088 lo ∧ Octs 1088 hi
  | .key k (.echo nm _ _ _ x) => Octs 64 k ∧ TnOk nm ∧ VecOk x
  | .key k (.seedHash _ _ c) | .key k (.seed _ _ c) => Octs 64 k ∧ c < 256
  | .key k (.dither _ salt _ c) => Octs 64 k ∧ Octs 64 salt ∧ c < 256
  | .key k (.stream ..) | .key k (.thash ..) => Octs 64 k
  | .key k (.rcpt (.cts l) sum) => k = [] ∧ sum = [] ∧ ∀ c ∈ l, Octs 1088 c
  | .key k (.rcpt (.later v t) sum) => k = [] ∧ (sum = [] ∨ Octs 64 sum) ∧ PrivOk v t
  | .key k (.draw kind _ per _) => Octs 64 k ∧ kind < 5 ∧ per < 2 ^ 64
  | .key k (.nonce e per) | .key k (.sv e per) => Octs 64 k ∧ Octs 1184 e ∧ per < 2 ^ 64
  | .key k (.coins tk _ _ e) => Octs 64 k ∧ Octs 1184 e ∧ TaskOk tk.1
  | .key k _ => Octs 64 k

/-- The part of an answer that a call reads: bytes, values modulo P or q, or blocks of 16 bytes for Gauss. -/
inductive Use | bytes | modP | modQ | gauss
  deriving DecidableEq
def use : Call K → Use
  | .key _ (.late _ _ _ m) | .key _ (.strm _ _ _ m) => if m then .modQ else .modP
  | .key _ (.dither ..) | .key _ .wide => .gauss
  | _ => .bytes
def Use.blocks : Use → Nat | .bytes | .modP => 2 ^ 13 | .modQ => 2 ^ 12 | .gauss => 231
/-- The number whose bytes, low byte first, are b. -/
def num (b : Bytes) : Nat := b.foldr (fun x a => x + 256 * a) 0
/-- Digit k of x / 2^512 in base m: the k-th of the values modulo m that a chunk of 64 bytes gives. -/
def digit (m x k : Nat) : Nat := x * m ^ k % 2 ^ 512 * m / 2 ^ 512

/-- The bytes of a message before the seal. -/
def encM (m : Inner) : Bytes := body m.1.sum ++ body m.1.ent ++ body m.1.tell ++ body m.1.give ++
  ids.flatMap (fun j => body (m.1.plain j) ++ body (m.1.kept j)) ++ m.2.flatMap fun x => x.2.map (· % 256)
end Threshold.Moulin
