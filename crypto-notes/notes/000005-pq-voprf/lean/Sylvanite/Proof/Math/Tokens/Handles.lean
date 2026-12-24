import Sylvanite.Proof.Math.Tokens.Pub
import Sylvanite.Proof.Math.Tokens.MachineMap
import Sylvanite.Proof.Math.Tokens.Ends
/-! The invariant that ties the game on byte strings to the game on handles. -/
namespace Sylvanite.Tok.Pub
open Client Vault

inductive Place
  | obj (n : ℕ) | wal (w : ℕ) | hdr (j : ℕ)

/-- The shared state, with the nonce, the authenticator and the holder of each handle. -/
structure Ctx where
  v : V
  refs : List Bytes
  wallets : ℕ → HW
  (f g : ℕ → Bytes)
  loc : ℕ → Place

abbrev HCred := Cred ℕ ℕ
abbrev hs (l : List HCred) : List ℕ := l.map (·.inp.nonce)

namespace Ctx
variable (Γ : Ctx) {pd : ℕ → Bytes}

def enc (x : HW) : Bytes := if x.version = 0 then [] else (x.map Γ.f Γ.g).bytes

structure Good (x : HCred) : Prop where
  auth : x.auth = x.inp.nonce
  lt : x.inp.nonce < Γ.v.live.length
  recs : ∃ ref ∈ Γ.refs, Γ.v.recs x.inp.nonce = some ⟨ref, x.ext, x.inp, Γ.g x.inp.nonce⟩ ∧ sha256 ref = x.inp.keyId
  kind : x.inp.kind < 2 ^ 16
  digest : x.inp.digest.length = 32
  ext : x.ext.length ≤ 256
  out : (Γ.g x.inp.nonce).length = num(digestBytes)
  ends : x.ends < 2 ^ 64

def Holds (p : Place) (i : ℕ) : Prop := Γ.loc i = p ∧ Γ.v.live[i]? = some true

structure WOk (x : HW) : Prop where
  top : x.version ≤ top
  len : x.held.length ≤ 1024
  zero : x.version = 0 → x.held = []
  good : ∀ c ∈ x.held, Γ.Good c

/-- `old` is an earlier state of the wallet `cur`. -/
def Snap (old cur : HW) : Prop := old.version < cur.version ∨ old = cur ∨ (cur.version = top ∧ cur.held = [])

/-- A pending write: `found` leaves the wallet and part of `got` enters it. -/
structure Swap (wal : ℕ) (old new : HW) (found got : List HCred) : Prop where
  old_ok : Γ.WOk old
  snap : Snap old (Γ.wallets wal)
  pos : 1 ≤ new.version ∧ new.version ≤ top
  up : old.version < new.version ∨ (new.version = top ∧ new.held = [])
  len : new.held.length ≤ 1024
  sub : (found ++ new.held).Subperm (old.held ++ got)

def KeyInv (m : Memory) (key : Option ℕ) : Prop :=
  m.loaded ≠ [] → ∃ k, key = some k ∧ Γ.v.refs[k]? = some (some m.loaded) ∧ m.loaded ∈ Γ.refs

def Got (n : ℕ) (got : List HCred) : Prop := (hs got).Nodup ∧ ∀ x ∈ got, Γ.Good x ∧ Γ.Holds (.obj n) x.inp.nonce

/-- The handles of a session in which `i` responses have been accepted. -/
structure Batch (n : ℕ) (c : Config (lib pd)) (p : Plan) (e : Entry) (ns : List ℕ) (i : ℕ) (opened : List ℕ) : Prop where
  len : ns.length = c.kind.outputs * c.count
  nodup : ns.Nodup
  own : ∀ h ∈ ns, Γ.Holds (.obj n) h
  ref : e.key ∈ Γ.refs
  signed : ∀ h ∈ ns.take (i * c.kind.outputs), Γ.Good ⟨inp c p e h, h, p.ext, p.till⟩
  fresh : ∀ h ∈ ns.drop (i * c.kind.outputs), Γ.v.recs h = none
  count : opened.length + i ≤ c.count
  sess : ∀ t j : ℕ, opened[t]? = some j → ∃ al, Γ.v.sess[j]? = some (⟨e.key, p.ext, inputs c p e ns (i + t), al⟩ : Sess)
  na : e.na < 2 ^ 64
end Ctx

def PlanOk (p : Plan) : Prop := p.digest.length = 32 ∧ p.ext.length ≤ 256 ∧ p.till < 2 ^ 64

def Fine (e : Entry) : Prop := e.key ≠ [] ∧ e.na < 2 ^ 64

/-- The actions that the adversary performs. -/
def Ext {N A W} : Action N A W → Prop
  | .read r | .swap r _ _ => r ≠ 2
  | .list | .get .. | .post .. | .seal _ | .check .. => True
  | _ => False

abbrev HAt (pd) := At (lib pd) ℕ ℕ
abbrev HNext (pd) := Next (lib pd) ℕ ℕ HW

variable {pd : ℕ → Bytes}

/-- What holds at each position, with the action under way. -/
def Ctx.AtOk (Γ : Ctx) (n wal : ℕ) (c : Config (lib pd)) (opened : List ℕ) (m : Memory) (a : Action ℕ ℕ HW) :
    HAt pd → Prop
  | .idle => a.ends = true ∧ ∀ x, a = .header x → Γ.Got n [x]
  | .dueRead p | .list p .. => Ext a ∧ PlanOk p ∧ opened = []
  | .dueSwap p => Ext a ∧ PlanOk p ∧ opened = [] ∧ ∀ e, p.key = some e → e.na < 2 ^ 64
  | .takeRead p => a = .readW ∧ PlanOk p ∧ opened = []
  | .takeSwap x => ∃ old new, a = .swapW old new ∧ Γ.Swap wal old new [x] []
  | .keyRead p e | .keyCheck p e _ | .keyGet p e _ => Ext a ∧ PlanOk p ∧ opened = [] ∧ m.loaded = [] ∧ Fine e
  | .keyOld p e _ => (∃ d, a = .validate e.key d ∨ a = .load e.key d) ∧ PlanOk p ∧ opened = [] ∧ m.loaded = [] ∧ Fine e
  | .keyNew p e _ _ => (∃ d, a = .validate e.key d) ∧ PlanOk p ∧ opened = [] ∧ m.loaded = [] ∧ Fine e
  | .keySeal p e _ _ | .keySwap p e | .beginRead p e _ | .beginSwap p e _ =>
      Ext a ∧ PlanOk p ∧ opened = [] ∧ m.loaded = e.key ∧ Fine e
  | .nonces p e => a = .random (c.kind.outputs * c.count) ∧ PlanOk p ∧ opened = [] ∧ m.loaded = e.key ∧ Fine e
  | .blind p e ns reqs => a = .blind (inputs c p e ns reqs.length) p.ext ∧ PlanOk p ∧ m.loaded = e.key ∧ Fine e ∧
      Γ.Batch n c p e ns 0 opened ∧ opened.length = reqs.length ∧ reqs.length < c.count
  | .post p e ns => Ext a ∧ PlanOk p ∧ Γ.Batch n c p e ns 0 opened
  | .finalize p e ns au _ i => (∃ r, a = .finalize r) ∧ PlanOk p ∧ au = ns.take (i * c.kind.outputs) ∧
      Γ.Batch n c p e ns i opened
  | .addRead _ got => a = .readW ∧ Γ.Got n got
  | .addSwap _ got => (∃ old new, a = .swapW old new ∧ Γ.Swap wal old new [] got) ∧ Γ.Got n got
  | .refundRead _ e _ | .refundSwap _ e _ => Ext a ∧ ∀ x, e = .show x → Γ.Got n [x]
  | .forgetRead => a = .readW
  | .forgetSwap => ∃ old new, a = .swapW old new ∧ Γ.Swap wal old new [] []

def Ctx.Loc (Γ : Ctx) (n wal : ℕ) (c : Config (lib pd)) (key : Option ℕ) (opened : List ℕ) (x : HNext pd) : Prop :=
  Γ.KeyInv x.1 key ∧ Γ.AtOk n wal c opened x.1 x.2.2 x.2.1

noncomputable def Ctx.real (Γ : Ctx) (x : HNext pd) : Next (lib pd) Bytes Bytes Bytes := x.map Γ.f Γ.g Γ.enc

/-- A change of the shared state that object `n` does not notice. -/
structure Keeps (n : ℕ) (Γ Γ' : Ctx) : Prop where
  good : ∀ x, Γ.Good x → Γ'.Good x ∧ Γ'.f x.inp.nonce = Γ.f x.inp.nonce ∧ Γ'.g x.inp.nonce = Γ.g x.inp.nonce
  own : ∀ i, Γ.Holds (.obj n) i → Γ'.Holds (.obj n) i ∧ Γ'.v.recs i = Γ.v.recs i ∧ Γ'.f i = Γ.f i ∧ Γ'.g i = Γ.g i
  vrefs : Γ.v.refs <+: Γ'.v.refs
  refs : Γ.refs ⊆ Γ'.refs
  sess : Γ.v.sess <+: Γ'.v.sess
  snap : ∀ w old, Ctx.Snap old (Γ.wallets w) → Ctx.Snap old (Γ'.wallets w)

/-- The shared state by itself. -/
structure Ctx.Ok (Γ : Ctx) : Prop where
  len : Γ.v.ν.length = Γ.v.live.length
  f : ∀ i < Γ.v.live.length, (Γ.f i).length = 32
  ν : ∀ i, Γ.v.live[i]? = some true → Γ.v.ν.getD i zero = Γ.f i
  recs : ∀ i, Γ.v.live.length ≤ i → Γ.v.recs i = none
  wal : ∀ w, Γ.WOk (Γ.wallets w) ∧ (hs (Γ.wallets w).held).Nodup ∧
    ∀ x ∈ (Γ.wallets w).held, Γ.Holds (.wal w) x.inp.nonce

end Sylvanite.Tok.Pub
