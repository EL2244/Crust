import Coordinator.Pit
import MoulinProg.ODef
/-! What the join reads of the stores of ready holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

def online : List Entry := [.begin, .assist, .phase, .free]
/-- No call of a phase changes Q or gets an answer. -/
def Mute (o : Ops) (U : Setup) (Q : SP) : Prop := ∀ e ∈ online, ∀ inp msg, call o U Q e inp msg = still Q
/-- The store z of the living, ready process Q. -/
structure Lay (o : Ops) (U : Setup) (Q : SP) (z : Store) (rid : Y) (cs : List Common) (k : Key) : Prop where
  up : Q.hd.kind = .batch ∧ Q.cs = some cs ∧ cs.length = (U.par Q.hd).k + 9 ∧ Q.rid = some rid ∧ Q.hd.kh = some k ∧ Q.i ∈ (U.par Q.hd).S ∧
    Q.p.1 = Q.hd.desc ∧ Q.i = oldId Q.p.2
  pub : cut z.1 1 2592 = k.pk ∧ cut z.1 9216 128 = bytesOf rid ++ bytesOf Q.th ∧ cut z.1 8752 (z.1.getD 8743 0) = (U.par Q.hd).S.map (·.val) ∧
    ∀ a, a < 32 → cut z.1 (139552 + 8192 * a) 8192 = (tab 2048 fun m => le 4 (wFull (o.E.xa k.ρ) (U.par Q.hd) cs Q.wh a m).val).flatten
  valid : cut z.1 18464 ((U.par Q.hd).valid cs).length = (U.par Q.hd).valid cs
  codes : (∀ c, c < 1056 → z.1[17408 + c]? = some (if c ∈ Q.unused then 1 else if c ∈ Q.phases.flatMap (·.I) then 2 else 0)) ∧
    ∀ c ∈ Q.unused, 1024 ≤ c → c - 1024 < (U.par Q.hd).nph cs
  pk : ∀ j ∈ (U.par Q.hd).S, j ≠ Q.i → cut z.2 (1704 + 64 * j.val) 64 = Q.pk j
  priv : JPf.Priv o U Q rid
  alive : z.2[1568]? = some 1
  key : (∀ n, n < 3968 → num (cut z.2 (46760 + 8 * n) 8) = (Q.share.sec.p n).val) ∧
    ∀ n, n < 1792 → num (cut z.2 (78504 + 4 * n) 4) = (Q.share.sec.q n).val
  nonce : ∀ c ∈ Q.unused, c < 1024 →
    (∀ n, n < 256 → num (cut z.2 (155304 + 35904 * (c % 32) + 8 * n) 8) = ((uShare Q.out (Q.st.getD · 0) (c % 32)).coeff n).val) ∧
    ∀ n, n < 1792 → num (cut z.2 (1273512 + 15360 * (c % 32) + 4 * n) 4) = (Q.out.q (3840 * (c % 32) + n)).val
  seed : ∀ p, 1024 + p ∈ Q.unused → (∀ e, e < 10 → num (cut z.2 (1922472 + 80 * p + 8 * e) 8) = (Q.out.p (xb + 8192 * p + e)).val) ∧
    ∀ j t, j < 3 → ((U.par Q.hd).valid cs)[3 * p + j]? = some t → ∀ n, n < 246 →
      num (cut z.2 (1765032 + 1968 * t + 8 * n) 8) = (Q.out.p (base t + 4488 + n)).val
  shut : ∀ p, p < 24 → (∀ φ ∈ Q.phases, phNo φ.I = p → φ.over = true) →
    z.1.getD (18560 + p) 0 = 0 ∨ z.1[18433 + 256 * z.1.getD (18560 + p) 0]? = some 1
/-- Byte 0 is 4 at ready stores, and stays so while the process lives. -/
structure Laid (code : Entry → Lang.Proc) (Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop) : Prop where
  lay : ∀ W U o Q z, Rep W U o (some Q) z → z.1.head? = some 4 → Q.dead = false → ∃ rid cs k, Lay o U Q z rid cs k
  mute : ∀ W U o Q z, Rep W U o (some Q) z → z.1.head? ≠ some 4 → Mute o U Q
  dead : ∀ W U o x z, Rep W U o x z → z.1.head? = some 4 → z.2[1568]? = some 1 → ∃ Q, x = some Q ∧ Q.dead = false
  stays : ∀ W U O o, Tied O o → ∀ e ∈ online, ∀ inp msg Q z, IsBytes inp → IsBytes msg → Rep W U o (some Q) z → z.1.head? = some 4 →
    (call o U Q e inp msg).2.1.dead = false → ((stored (marks O (code e) [z.1, z.2, inp, msg, [], []])).getD z).1.head? = some 4

variable (c : Docket)
/-- The sheet in the bytes of c, with the key k. -/
def sheetOf (k : Key) : Sheet :=
  let f := c.seen.nat.getD 2601 0 - 192; let T := c.seen.nat.getD 2600 0
  { k := k, T := T, f := f, need := max (max T (2 * f + 1)) ((c.S.length + c.seen.nat.getD 2603 0 + 1) / 2), S := c.S.map (Fin.ofNat 256)
    rid := yAt c.seen.nat 2604, th := yAt c.seen.nat 2668, ms := c.req.nat.take 32, I := c.I, M := c.M.nat
    w := fun j m => nat (num (cut c.seen.nat (2732 + 8192 * j + 4 * m) 4)), yp := fun j n => c.yp (1792 * j + n) }
def Docket.Has (s : Sheet) : Prop := Reads s c.req.nat c.M.nat c.seen.nat (encQ (tab 5376 c.yp))
def Docket.hon (W : Num → Com) (i : Place) : Prop := Honest W (c.d, i.val)
/-- The store y answers as the process x; none stands for a store that gives empty answers only. -/
def Sat (R : Option SP → Store → Prop) (o : Ops) (U : Setup) (x : Option SP) (y : Option Store) : Prop := match x with
  | some Q => (U.par Q.hd).Ok ∧ ∃ z, y = some z ∧ R (some Q) z ∧ (Q.dead = false → z.1.head? = some 4)
  | none => ∀ z, y = some z → R none z ∨ ∃ Q, R (some Q) z ∧ Mute o U Q
/-- The stage st follows t. -/
structure Link (R : Option SP → Store → Prop) (R' : Option (Sheet × PhaseCoord) → Store → Prop) (o : Ops) (U : Setup) (s : Sheet)
    (st : Stage PartySlots) (t : Pit) : Prop where
  phaseCoord : R' (some (s, t.D)) st.phaseCoord
  same : st.told = t.told ∧ st.full ≤ t.full ∧ st.lates = t.lates ∧ t.kept = true ∧ st.flag = false
  queue : (∀ k, st.queue k = t.queue (s.at k)) ∧ ∀ i, (i ∉ s.S → t.queue i = []) ∧ ∀ a ∈ t.queue i,
    IsBytes a ∧ (a.head? = some 7 ∨ a.take 2 ∈ [[8, phNo s.I], [11, phNo s.I]])
  side : ∀ k, k < s.S.length → Sat R o U (t.P (s.at k)) (st.side k)
/-- The processes G k at the positions of c, when the play ends: living and ready, or none. -/
structure Cast (R : Option SP → Store → Prop) (o : Ops) (U : Setup) (w : World Store) (G : Nat → Option SP) : Prop where
  sat : ∀ k, Sat R o U (G k) (c.partySlots w k)
  up : ∀ k Q, G k = some Q → Q.dead = false ∧ SInv U Q ∧ Q.p = (c.d.val, Fin.ofNat 128 (c.who k).2) ∧ (c.who k).2 < 128 ∧
    ∀ j ∈ (U.par Q.hd).S, j.val < (U.com Q.hd.desc).N
  all : ∀ k z, c.partySlots w k = some z → z.1.head? = some 4 → z.2[1568]? = some 1 → ∃ Q, G k = some Q
def atPlace (s : Sheet) (G : Nat → Option SP) (i : Place) : Option SP := G (s.S.idxOf i)
end
end Threshold.Moulin.Out
