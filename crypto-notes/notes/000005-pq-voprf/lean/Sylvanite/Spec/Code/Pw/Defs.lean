import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Passwords.World
import Sylvanite.Gen.Pw.T.Gate
import Sylvanite.Gen.Pw.T.Host
import Sylvanite.Gen.Pw.T.Quota
import Sylvanite.Gen.Pw.T.Session
/-!
What it means that a function of code/pw computes a party of Spec/Passwords, and what is assumed
of the host and the stores.
-/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw

abbrev Bytes := List Byte
abbrev Str := Slice U8
abbrev Buf := alloc.vec.Vec U8
abbrev Res (α : Type) := core.result.Result α fail.Error
abbrev sV (s : Str) : Bytes := bytesV s.val
abbrev bV (v : Buf) : Bytes := bytesV v.val
/-- The bound on names, passwords, records and the strings that the host and the stores return. Messages between web
server and service may be longer (`long` in HardenPlay.lean). -/
abbrev Small (l : List U8) : Prop := l.length < 2 ^ 20

/-- `Host` is no error of the protocol. -/
def errV : fail.Error → Option Err
  | .Malformed => some .malformed
  | .Denied => some .denied
  | .Limited s => some (.limited s.val)
  | .UnknownKey => some .unknownKey
  | .Conflict => some .conflict
  | .BadServer => some .badServer
  | .Oprf => some .oprf
  | .Host => none

def resV {ρ α : Type} (v : ρ → α) : Res ρ → Option (Except Err α)
  | .Ok a => some (.ok (v a))
  | .Err e => (errV e).map .error

def stretchV (c : stretch.Stretch) : Stretch := ⟨c.kib.val, c.passes.val, c.lanes.val⟩
def shapeV (s : host.Shape) : Shape := ⟨s.verifiable, s.min_request.val, s.max_request.val, s.response.val⟩
def namedV {K : Type} (k : host.Named K) : Key K := (bV k.kref, k.key)
def keysV {K : Type} (l : List (host.Named K)) : List (Key K) := l.map namedV
def pendingV {S : Type} (p : session.Pending S) : Pending S := (p.state, p.len.val)
/-- The sessions that have not been used. -/
def sessionsV {S : Type} (l : List (Option (session.Pending S))) : List (Pending S) :=
  l.reduceOption.map pendingV
def rateV (r : quota.Rate) : Rate := ⟨r.burst.val, r.every_ms.val⟩
def ratesV (r : Array quota.Rate 2#usize) : Rate × Rate := (rateV (r.val[0]'(by simp)), rateV (r.val[1]'(by simp)))
def entriesV (l : List gate.Entry) : List (Bytes × Bytes) := l.map fun e => (bV e.id, bV e.response)

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type}

/-- Runs a program without coins against a host that answers each call and changes its state. -/
def exec (ans : ∀ q : Call K St SK, η → q.Ans × η) {α : Type} : Hon K St SK α → η → Option (α × η)
  | .pure a, h => some (a, h)
  | .query q k, h => exec ans (k (ans q h).1) (ans q h).2
  | .sample .., _ => none

/-- The host returns what `ans` says, and randomness and memory do not fail. -/
structure HostSpec (I : host.Host η K St SK) where
  ans : ∀ q : Call K St SK, η → q.Ans × η
  shape : Bytes → Option Shape
  block : ∀ s h, ans (.block s) h = (hashFn (domain ++ s), h)
  rand : ∀ h (n : Usize), n.val ≤ 256 →
    I.rand h n ⦃ r h' => ∃ v, r = .Ok v ∧ v.length = n.val ∧ (bV v, h') = ans (.rand n.val) h ⦄
  hard : ∀ h c (salt y : Str),
    I.hard h c salt y ⦃ r h' => ∃ v, r = .Ok v ∧ Small v.val ∧
      (bV v, h') = ans (.hard (stretchV c) (sV salt) (sV y)) h ⦄
  shapes : ∀ h (kref : Str),
    I.shape h kref ⦃ s => s.map shapeV = shape (sV kref) ∧ ∀ x ∈ s, x.response.val < 2 ^ 20 ⦄
  blind : ∀ h k (t x : Str),
    I.blind h k t x ⦃ r h' => (r.map (Prod.map bV id), h') = ans (.oprf (.blind k (sV t) (sV x))) h ∧
      ∀ o ∈ r, o.1.length < 2 ^ 20 ⦄
  finalize : ∀ h st (b : Str),
    I.finalize h st b ⦃ r h' => (r.map bV, h') = ans (.oprf (.finalize st (sV b))) h ∧ ∀ o ∈ r, Small o.val ⦄
  evaluate : ∀ h k (t b : Str),
    I.evaluate h k t b ⦃ r h' => (r.map bV, h') = ans (.oprf (.evaluate k (sV t) (sV b))) h ⦄

/-- The cache holds the answers `seen`. -/
def CacheSpec {C : Type} (I : gate.Cache C) (c : C) (seen : Bytes → Option Bytes) : Prop :=
  ∀ id : Str, I.get c id ⦃ o => o.map bV = seen (sV id) ∧ ∀ r ∈ o, Small r.val ⦄

/-- At the names that it serves, the quota table is a map, and writes do not fail. -/
structure TableSpec {T : Type} (I : quota.Table T) where
  view : T → Quota
  full : T → Bool
  serves : Bytes → Prop := fun _ => True
  read : ∀ t (id : Str), serves (sV id) → I.read t id ⦃ r t' =>
    (r.1.val[0]!.val, r.1.val[1]!.val) = view t (sV id) ∧ r.2 = full t ∧ view t' = view t ∧ full t' = full t ⦄
  write : ∀ t (id : Str) new c, serves (sV id) → I.write t id new c ⦃ r t' => r = .Ok () ∧ full t' = full t ∧
    view t' = if c then Function.update (view t) (sV id) (new.val[0]!.val, new.val[1]!.val) else view t ⦄

end Sylvanite.Impl.Pw
