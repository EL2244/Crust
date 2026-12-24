import Potluck.Spec.Protocol
/-!
# Simulating the threshold protocol from a single signer with presignatures

The simulator does not rewind, and programs no hash of FAEST′. It has three layers. The outer one answers for key
shares, seeds and pair keys. The middle one answers Round 1, and asks for the shares of a ticket only when a request is
complete. The inner one runs the real code on a dummy presignature, and patches the unseen coins when it may call `fin`.

The theorem does not rest on these programs being sensible. A reader need only check that they are efficient. Lists
and functions updated by `put` or `remask` stand for dictionaries that are changed in place, and tables of random
masks and pads stand for entries that are sampled when first read.
-/
namespace Faest
open Prog hiding pure bind
namespace Group
variable (G : Group)

def put {α β : Type} [DecidableEq α] (f : α → β) (x : α) (b : β) : α → β := fun y => if y = x then b else f y
def zeros {k : Nat} : Vector G.K k := Vector.replicate k 0
def noCoins : Coins G := ⟨G.zeros, G.zeros, 0, G.zeros⟩

/-! ## The interfaces between the layers -/

/-- Calls that pass through the middle layer. -/
inductive BaseQ (G : Group) where
  | ro (q : Query)
  | sign (msg : Bits) (rho : G.C.Key)
  | corrupt (i : G.Party)
  | presign (sid : Sid G) (given : Vector (Coins G) G.n)
  /-- the coins of `i` if it is corrupt (`noCoins` if there is no such session) -/
  | reveal (sid : Sid G) (i : G.Party)
  | round2 (sid : Sid G) (i : G.Party) (msg : Bits) (a : Vector G.K 7) (m : G.K)

abbrev BaseR : BaseQ G → Type
  | .ro .. => G.C.Ans
  | .sign .. => Option (Signature G.C.P)
  | .corrupt .. => Unit
  | .presign .. => Outcome G
  | .reveal .. => Option (Coins G)
  | .round2 .. => Reply G

inductive MidQ (G : Group) where
  | base (q : BaseQ G)
  /-- the mask that the corrupt party `i` shares with `j` -/
  | mask (r : Request G) (i j : G.Party)
  | round1 (sid : Sid G) (i : G.Party) (Q : G.Quorum) (msg : Bits)

abbrev MidApi : Sig := ⟨MidQ G, fun | .base q => G.BaseR q | .mask .. => G.Word | .round1 .. => Option G.Word⟩

inductive CoreQ (G : Group) where
  | base (q : BaseQ G)
  /-- whether the session exists and `i` is honest -/
  | ready (sid : Sid G) (i : G.Party)
  /-- every `sᵢ(μ)`, where `μ` is the digest of `msg` -/
  | release (sid : Sid G) (msg : Bits) (mu : G.C.Mu)

abbrev CoreApi : Sig := ⟨CoreQ G, fun | .base q => G.BaseR q | .ready .. => Bool | .release .. => G.Party → G.Word⟩

/-! ## The outer layer -/

structure Outer (G : Group) where
  corrupt : List G.Party := []
  table : G.Table := []
  maskTable : G.MaskTable := []
  seen : List (Sid G) := []
  seeds : List ((Sid G × G.Party) × G.Seed) := []
  /-- the sessions that passed step P2 -/
  live : List (Sid G) := []

/-- The corrupt parties' inputs do not change the interpolated triple. -/
def sharesOk (share : G.Party → G.Triple) (sid : Sid G) (corrupt : List G.Party) (shares : Vector G.Triple G.t) : Bool :=
  (G.interpolate sid.first fun p => if sid.first[p] ∈ corrupt then shares[p] else share sid.first[p]) =
    G.interpolate sid.first fun p => share sid.first[p]

/-- `share` is a sharing of a dummy key. -/
def outer (share : G.Party → G.Triple) (keys : G.PairKeys) : (q : Call G) → Outer G → Prog G.MidApi (G.Api.R q × Outer G)
  | .ro q, s => .query (.base (.ro q)) fun r => pure (r, s)
  | .sign msg rho, s => .query (.base (.sign msg rho)) fun r => pure (r, s)
  | .round1 sid i Q msg, s => .query (.round1 sid i Q msg) fun r => pure (r, s)
  | .round2 sid i msg a m, s => .query (.base (.round2 sid i msg a m)) fun r => pure (r, s)
  | .expand sid i κ, s =>
    if sid ∈ s.live ∧ i ∈ s.corrupt ∧ ((sid, i), κ) ∈ s.seeds then
      .query (.base (.reveal sid i)) fun c => pure (Option.getD c G.noCoins, s)
    else do
      let (c, tb) ← lazily G.randomCoins (sid, i, κ) s.table
      pure (c, { s with table := tb })
  | .mask r (i, j) key, s =>
    if i ≤ j ∧ key = G.pairKey keys i j ∧ (i ∈ s.corrupt ∨ j ∈ s.corrupt) then
      .query (.mask r (if i ∈ s.corrupt then i else j) (if i ∈ s.corrupt then j else i)) fun w => pure (w, s)
    else do
      let (w, tb) ← lazily (vec GF.random _) (r, (i, j), key) s.maskTable
      pure (w, { s with maskTable := tb })
  | .corrupt i, s =>
    if i ∈ s.corrupt ∨ G.f ≤ s.corrupt.length then pure (none, s) else
    .query (.base (.corrupt i)) fun _ =>
      pure (some ⟨share i, Vector.ofFn (G.pairKey keys i), s.seeds.filter fun e => e.1.2 = i⟩,
        { s with corrupt := i :: s.corrupt })
  | .presign sid shares coins, s =>
    if sid ∈ s.seen ∨ ¬ sid.wellFormed then pure (.refused, s) else do
    let hon := sid.signers.filter (· ∉ s.corrupt)
    let κ ← vec (bits _) G.n
    let s := { s with seen := sid :: s.seen, seeds := hon.map (fun i => ((sid, i), κ[i])) ++ s.seeds }
    if G.sharesOk share sid s.corrupt shares then
      .query (.base (.presign sid coins)) fun r => pure (r, { s with live := sid :: s.live })
    else
      let (_, tb) ← G.expandAll sid κ hon coins s.table
      pure (.badKey (← GF.random), { s with table := tb })

/-! ## The middle layer -/

/-- One request. Signer `i` answers with `value i` plus its masks; `value i` is zero until the true one is known. -/
structure Net (G : Group) where
  masks : G.Party × G.Party → G.Word
  value : G.Party → G.Word := fun _ => G.zeros
  /-- the corrupt parties whose masks the adversary has asked for -/
  exposed : List G.Party := []

structure Middle (G : Group) where
  votes : List (Vote G) := []
  nets : Request G → Option (Net G) := fun _ => none

def voted (votes : List (Vote G)) (r : Request G) (i : G.Party) : Bool := votes.any fun v => v.req = r ∧ v.party = i

/-- A member of the quorum that has neither answered nor been exposed. -/
def silent (votes : List (Vote G)) (exposed : List G.Party) (r : Request G) : Option G.Party :=
  (G.members r.Q).find? fun i => i ∉ exposed ∧ ¬ G.voted votes r i

def scaled (r : Request G) (i : G.Party) (w : G.Word) : G.Word := w.map (G.weight (G.members r.Q) i * ·)

def getNet {S : Sig} (s : Middle G) (r : Request G) : Prog S (Net G) :=
  match s.nets r with
  | some net => pure net
  | none => do
    let m ← vec (vec (vec GF.random _) G.n) G.n
    pure { masks := fun ij => m[ij.1][ij.2] }

/-- Change the values and keep the answers given so far, by changing the masks shared with the silent member `h`. -/
def remask (votes : List (Vote G)) (r : Request G) (h : G.Party) (old new : G.Party → G.Word)
    (masks : G.Party × G.Party → G.Word) (ij : G.Party × G.Party) : G.Word :=
  let i := if ij.1 = h then ij.2 else ij.1
  if ij = G.pair i h ∧ G.voted votes r i then G.plus (masks ij) (G.plus (old i) (new i)) else masks ij

/-- Go from `old` votes and `net` to `new` votes, `exposed` and `value`, or to the true values if that completes `r`. -/
def settle (r : Request G) (old new : List (Vote G)) (net : Net G) (exposed : List G.Party) (value : G.Party → G.Word) :
    Prog G.CoreApi (Net G) :=
  match G.silent old net.exposed r with
  | none => pure { net with exposed := exposed }
  | some h =>
    let next (value : G.Party → G.Word) : Net G := ⟨G.remask old r h net.value value net.masks, value, exposed⟩
    match G.silent new exposed r, new.find? (·.req = r) with
    | none, some v => .query (.release r.sid v.msg r.mu) fun w => pure (next fun i => G.scaled r i (w i))
    | _, _ => pure (next value)

def middle (pk : PK G.C.P) : (q : MidQ G) → Middle G → Prog G.CoreApi (G.MidApi.R q × Middle G)
  | .base q, s => .query (.base q) fun r => pure (r, s)
  | .mask r i j, s => .query (.base (.reveal r.sid i)) fun
    | none => pure (G.zeros, s)
    | some c => do
      let net ← G.getNet s r
      let net ← G.settle r s.votes s.votes net (i :: net.exposed) (put net.value i (G.scaled r i (G.eval c.s r.mu)))
      pure (net.masks (G.pair i j), { s with nets := put s.nets r (some net) })
  | .round1 sid i Q msg, s => .query (.ready sid i) fun (ready : Bool) =>
    if ¬ ready ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
    let mu ← (G.C.digest pk msg).lift fun q => ask (S := G.CoreApi) (.base (.ro q))
    if G.records && s.votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu then pure (none, s) else
    let r : Request G := ⟨sid, Q, mu⟩
    let votes := ⟨r, i, msg⟩ :: s.votes
    let net ← G.getNet s r
    let net ← G.settle r s.votes votes net net.exposed net.value
    pure (some ((((G.members Q).filter (· ≠ i)).map fun j => net.masks (G.pair i j)).foldr G.plus (net.value i)),
      ⟨votes, put s.nets r (some net)⟩)

/-! ## The inner layer -/

/-- `v + e · D` -/
def addMul {k : Nat} (v : Vector G.K k) (e : G.K) (D : Vector G.K k) : Vector G.K k :=
  Vector.ofFn fun j => v[j] + e * D[j]

/-- A polynomial that is 1 at 0 and vanishes on the corrupt parties, evaluated at party `i`. -/
def vanishing (corrupt : List G.Party) (i : G.Party) : G.K :=
  corrupt.foldr (fun o acc => (1 + G.point i * (G.point o).inverse) * acc) 1

/-- Change the honest signers' coins so that the same blob shares the ticket plus `D` and the nodes plus `nodes`. -/
def absorb (corrupt signers : List G.Party) (D : G.Ticket) (nodes : G.Nodes) (c : G.Party → Coins G) (i : G.Party) : Coins G :=
  let e := if i ∈ signers then G.vanishing corrupt i else 0
  { c i with s := G.addMul (c i).s e D, pad := G.addMul (c i).pad e nodes }

/-- The node keys that a signature contains, and zeros elsewhere. -/
def shownNodes : Option (Signature G.C.P) → G.Nodes
  | none => G.zeros
  | some σ => Vector.ofFn fun j => ⟨σ.nodes.getD ((G.C.revealed (σ.ch3.setWidth _)).idxOf (j.val + 1)) 0⟩

/-- The digest and the answer of `fin`, once it has been called. -/
abbrev Opened := Option (G.C.Mu × Vector G.K 7 × Option (Signature G.C.P))

structure Inner (G : Group) where
  corrupt : List G.Party := []
  /-- the number of each session's presignature -/
  index : List (Sid G × Nat) := []
  opened : Nat → G.Opened := fun _ => none
  coins : Nat → G.Party → Coins G := fun _ _ => G.noCoins

/-- Round 2, accepting only the pair `(a, μ)` of `fin`. -/
def reply (c : Coins G) (mu : G.C.Mu) (a : Vector G.K 7) (m : G.K) : G.Opened → Reply G
  | none => .badMac
  | some (mu', a', σ) =>
    if mu = mu' ∧ a = a' ∧ m = G.mac c a' mu' then σ.elim .noCounter fun σ => .pads (σ.ch3, σ.ctr) (G.select c.pad σ.ch3) else .badMac

def inner (pk : PK G.C.P) : (q : CoreQ G) → Inner G → Prog G.C.PreSig (G.CoreApi.R q × Inner G)
  | .base (.ro q), s => .query (.ro q) fun r => pure (r, s)
  | .base (.sign msg rho), s => .query (.sign msg rho) fun r => pure (r, s)
  | .base (.corrupt i), s => pure ((), if G.f ≤ s.corrupt.length then s else { s with corrupt := i :: s.corrupt })
  | .base (.presign sid given), s =>
    if (s.index.lookup sid).isSome then pure (.refused, s) else .query .pre fun pub => do
    let fresh ← vec G.randomCoins G.n
    let rs ← vec (vec GF.random _) _
    let rk ← vec (vec GF.random _) _
    let c (i : G.Party) := if i ∈ sid.signers ∧ i ∉ s.corrupt then fresh[i] else given[i]
    pure (.ok (G.blob sid ⟨pub, G.zeros, #[]⟩ (Vector.ofFn c) rs rk),
      { s with index := (sid, s.index.length) :: s.index, coins := put s.coins s.index.length c })
  | .base (.reveal sid i), s =>
    pure (if i ∈ s.corrupt then some ((s.index.lookup sid).elim G.noCoins (s.coins · i)) else none, s)
  | .base (.round2 sid i msg a m), s =>
    match s.index.lookup sid with
    | none => pure (.refused, s)
    | some j =>
      if i ∈ s.corrupt ∨ i ∉ sid.signers then pure (.refused, s) else do
      let mu ← (G.C.digest pk msg).lift fun q => ask (S := G.C.PreSig) (.ro q)
      pure (G.reply (s.coins j i) mu a m (s.opened j), s)
  | .ready sid i, s => pure ((s.index.lookup sid).isSome && i ∉ s.corrupt, s)
  | .release sid msg mu, s =>
    match s.index.lookup sid with
    | none => pure (fun _ => G.zeros, s)
    | some j => .query (.fin j msg) fun
      | none => pure (fun i => G.eval (s.coins j i).s mu, s)
      | some (a, σ) =>
        let D := G.plus (G.ticket a (.ofFn (s.coins j))) (G.ticket G.zeros (.ofFn (s.coins j)))
        let c := G.absorb s.corrupt sid.signers D (G.shownNodes σ) (s.coins j)
        pure (fun i => G.eval (c i).s mu, { s with opened := put s.opened j (some (mu, a, σ)), coins := put s.coins j c })

/-- Run a program against the three layers. -/
def simulated {α : Type} (pk : PK G.C.P) (A : Prog G.Api α) : Prog G.C.PreSig α := do
  let share ← G.deal 0
  let keys ← vec (vec (bits _) _) _
  let r ← ((A.simulate (G.outer share keys) {}).simulate (G.middle pk) {}).simulate (G.inner pk) {}
  pure r.1.1.1

end Group
end Faest
