import Coordinator.Iface
import CoordinatorProg.CoordinatorCode
import CoordinatorProg.Sift
import MoulinProg.LBytes
import MoulinProg.OMask
import MoulinProg.OShut
import MoulinProg.OAsm
/-! The stores of the coordinator of a phase. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
noncomputable section
variable (o : Ops) (s : Sheet)

/-- The n bytes from place y on are those of l, with zeros after its end. -/
def Pad (a : Vec) (y n : Nat) (l : Bytes) : Prop := ∀ t, t < n → rd a (y + t) = l.getD t 0
/-- One byte for each position, from place y on. -/
def Mk (a : Vec) (y : Nat) (L : Place → Prop) : Prop := ∀ u, u < s.S.length → rd a (y + u) = bit (L (s.at u))
def th2 : Y := pubH o (.view (s.th1 o) .nil)
structure Hd (hd : Vec) : Prop where
  size : hd.size = 512
  bnd : Bnd hd 256
  nums : rd hd 0 = 1 ∧ rd hd 1 = s.T ∧ rd hd 2 = s.f ∧ rd hd 3 = s.need ∧ rd hd 4 = s.S.length ∧ rd hd 5 = s.n ∧ rd hd 6 = phNo s.I
  codes : Has hd 8 (s.I.flatMap (le 2)) ∧ Shape s.I ∧ phNo s.I < 24
  ms : s.ms.length = 32 ∧ Has hd 16 s.ms
  ys : (slice hd 64 64).toList = bytesOf s.rid ∧ (slice hd 128 64).toList = bytesOf (s.th1 o) ∧ (slice hd 192 64).toList = bytesOf (th2 o s) ∧
    (slice hd 256 64).toList = bytesOf (s.mu o)
  place : ∀ u, u < s.S.length → rd hd (384 + u) = (s.at u).val
  ok : 1 ≤ s.f ∧ 2 * s.f < s.S.length ∧ s.S.length ≤ 128 ∧ 1 ≤ s.n ∧ s.n ≤ 3
  sorted : s.S.Pairwise (· < ·) ∧ ∀ i ∈ s.S, i.val < 128
/-- What the start fixes. -/
structure Fix (pub : Vec) : Prop where
  size : pub.size = 1048576
  hd : Hd o s (slice pub 0 512)
  pk : (slice pub 8192 1952).toList = s.k.pk
  w : ∀ j, j < s.n → Bnd (slice pub (12288 + 6144 * j) 6144) 256 ∧ Wd 4 (slice pub (12288 + 6144 * j) 6144) 0 1536 (s.w j)
  yp : ∀ j, j < 3 → (slice pub (32768 + 3840 * j) 3840).toList = encQ (tab 1280 (s.yp j))
variable (D : PhaseCoord)
structure St (st : Vec) : Prop where
  size : st.size = 16
  bnd : Bnd st 256
  nums : rd st 0 = D.chalIx ∧ rd st 1 = D.done.toNat ∧ rd st 2 = D.void.toNat ∧ rd st 3 = D.refused.toNat ∧ rd st 4 = D.over.toNat ∧
    rd st 5 = bit (D.sig ≠ []) ∧ rd st 6 = D.picks.length ∧ rd st 7 = min D.lates 9
  chalIx : D.chalIx ≤ 8 ∧ (D.chalIx < 6 → D.chalIx < 2 * s.n)
  known : (∀ k, k < 5 → rd st (8 + k) = (D.C k).isSome.toNat) ∧ ∀ k, 5 ≤ k → D.C k = none
def ptAt (u : Nat) : FP := if u = 0 then 0 else ptP (s.at (u - 1))
/-- List k stands in c from place y on. -/
def ListAt (k : Nat) (c : Vec) (y : Nat) : Prop := (∀ g, D.C k = some g → ∀ x, (g x).length = s.len k) ∧
  ∀ u, u ≤ s.S.length → Wd 8 c (y + 8 * s.len k * u) (s.len k) ((val D k (ptAt s u)).getD · 0)
def Lists (cb : Vec) : Prop := cb.size = 51600 ∧ Bnd cb 256 ∧ ∀ k, k < 5 → ListAt s D k cb (10320 * k)
def Picks (pc : Vec) : Prop := pc.size = 1536 ∧ Bnd pc 256 ∧ D.picks.length ≤ 6 ∧
  ∀ g, g < 6 → (slice pc (256 * g) 256).toList = encChal (D.picks.getD g 0) ∧ Tern (D.picks.getD g 0).coeff
def Best (A : Mat) (wt : Nat → Nat → Int) (ks : Vec) : Prop := ∀ t, t < 32 → (best32 A wt)[t]? = some (rd ks (2 * t) + 256 * rd ks (2 * t + 1))
/-- The rounded commitment of position j. -/
def wtOf (j : Nat) : Nat → Nat → Int := wShift (o.E.xa s.k.ρ) (s.w j) (o.H (gPt (val D 0 0) j))
def Offs (ks : Vec) : Prop := ks.size = 192 ∧ Bnd ks 256 ∧
  ((D.C 0).isSome → ∀ j, j < s.n → Best (o.E.xa s.k.ρ) (wtOf o s D j) (slice ks (64 * j) 64))
/-- The offsets stand once the challenges do. -/
def Cached (ks : Vec) : Prop := ks.size = 192 ∧ Bnd ks 256 ∧ (D.picks ≠ [] → (D.C 0).isSome ∧ Offs o s D ks)
def Sg (sig : Vec) : Prop := sig.size = 3309 ∧ (D.sig ≠ [] → sig.toList = D.sig)

variable (i : Place) (h : PartySlot)
/-- The first 32 bytes of a position. -/
structure Flags (a : Vec) : Prop where
  nums : rd a 0 = h.opn ∧ rd a 1 = h.out ∧ rd a 2 = h.last ∧ rd a 3 = h.lk ∧ rd a 4 = h.chk ∧ rd a 11 = h.keys.length
  bits : rd a 5 = h.named.toNat ∧ rd a 6 = h.late.toNat ∧ rd a 7 = h.ended.toNat ∧ rd a 8 = h.sent.toNat
  have' : rd a 9 = h.m1.isSome.toNat ∧ rd a 10 = h.sum.isSome.toNat ∧ rd a 12 = h.z.isSome.toNat
  ents : ∀ k, k < 5 → rd a (16 + k) = (h.ent k).isSome.toNat
def entAt (k : Nat) : Nat := if k < 2 then 2560 + 128 * k else 4096 + 30720 * (k - 2)
def cap (k : Nat) : Nat := if k < 2 then s.len k else s.part
structure Data (a : Vec) : Prop where
  size : a.size = 262144
  gave : Mk s a 128 (h.gave · = true)
  said : ∀ k, k < 6 → Mk s a (256 + 128 * k) (h.said k · = true)
  pass : ∀ j, j < 3 → Mk s a (1024 + 128 * j) (h.pass j · = true)
  sum : Pad a 2048 64 (h.sum.getD [])
  keys : ∀ c, c ≤ h.keys.length → Wd 8 a (2112 + 80 * c) 10 ((([] :: h.keys).getD c []).getD · 0)
  ent : ∀ k, k < 5 → Wd 8 a (entAt k) (cap s k) (((h.ent k).getD []).getD · 0)
  tags : ∀ k, k < 2 → Pad a (98304 + 4096 * k) (32 * (s.S.length - 1)) (h.tags k)
  tick : ∀ j, j < 3 → ∀ u, u < s.S.length → Pad a (106496 + 4096 * j + 32 * u) 32 (h.tick j (s.at u))
  m1 : Pad a 118784 (96 * (s.S.length - 1) + 109) (h.m1.getD [])
  z : Wd 8 a 131584 1280 ((h.z.getD []).getD · 0)
  m3 : Pad a 145920 78764 h.m3
/-- What the code needs of the values. -/
structure Ok : Prop where
  lk : h.lk < 64
  chk : h.opn = 5 ∨ h.out = 5 → h.chk < 3
  four : (h.opn = 4 → h.ent 2 = none) ∧ (h.ent 2 = none → h.m3 = [])
  own : h.gave i = false
  m1 : ∀ x, h.m1 = some x → x.length = 96 * (s.S.length - 1) + 109
  sum : ∀ x, h.sum = some x → x.length = 64
  keys : h.keys.length ≤ 3 ∧ ∀ x ∈ h.keys, x.length = 10
  ent : ∀ k e, h.ent k = some e → k < 5 ∧ e.length = cap s k
  z : ∀ e, h.z = some e → e.length = 1280
structure Sat (a : Vec) : Prop where
  bnd : Bnd a 256
  flags : Flags h a
  data : Data s h a
  ok : Ok s i h
def partySlotOf (sec : Vec) (u : Nat) : Vec := slice sec (262144 * u) 262144
def PartySlots (sec : Vec) : Prop :=
  sec.size = 33554432 ∧ Bnd sec 256 ∧ ∀ u, u < s.S.length → Sat s (s.at u) (D.partySlot (s.at u)) (partySlotOf sec u)
structure Whole (pub sec : Vec) : Prop where
  fix : Fix o s pub
  st : St s D (slice pub 512 16)
  pc : Picks D (slice pub 1024 1536)
  ks : Cached o s D (slice pub 2560 192)
  sig : Sg D (slice pub 4096 3309)
  cb : Lists s D (slice pub 65536 51600)
  partySlots : PartySlots s D sec
/-- The stores hold x. -/
def Keep : Option (Sheet × PhaseCoord) → Vec → Vec → Prop
  | none, pub, _ => pub.size = 1048576 ∧ rd pub 0 = 0
  | some x, pub, sec => Whole o x.1 x.2 pub sec
/-- The events of an entry: a commit of stores with Q, and the reply r. -/
def Ran (r : Bytes) (Q : Vec → Vec → Prop) (tr : Events) : Prop := ∃ a b : Vec, tr = [.commit (a.toList, b.toList), .reply r []] ∧ Q a b
/-- b stands in out from place y on, nothing before y has changed, zeros follow, and e is the end. -/
structure Put (old out : Vec) (y : Nat) (b : Bytes) (e : Nat) : Prop where
  size : out.size = old.size
  bnd : Bnd out 256
  has : Has out y b ∧ e = y + b.length
  keep : ∀ n, n < y → rd out n = rd old n
  zero : ∀ n, e ≤ n → rd out n = 0
/-- A buffer with zeros from place y on. -/
def Blank (a : Vec) (y : Nat) : Prop := a.size = 12288 ∧ Bnd a 256 ∧ ∀ n, y ≤ n → rd a n = 0
end
end Threshold.RPf
