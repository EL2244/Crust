import LedgerRules.StaticMemoComplete
import LedgerRules.LiveEnd
/-! End to end, with the static memo: from Build's answer to the node's acceptance. -/
namespace LedgerRules.ChainCircuits
open Safe List
open Safe.Fam
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {ad : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
local notation "oK" => opsQuadK net chid pk Kp
local notation "H0" => Dial.h (v 0) P
local notation "FF" => famQ net chid pk Kp ad k
local notation "QQ" => Fam.at' FF (length ch)
local notation "GG" => upH H0 (Fam.h FF (length ch))
variable (net chid pk Kp ad ch) in
/-- the conclusion of whole_live: the plan lives, or a hash breaks on the listed calls -/
def LivesOr (X : List (Ub W4)) (B : List (Safe.Call W4)) (L : Nat → Lim) (Lb : LaneB W4) (Check : Nat → List W4 → Bytes → Bool)
    (xs : List (((W4 × W4) × W4) × Bytes × Bytes)) (s : St W4 (Win W4 × Ch W4) × Lb.S) (ks : Acct → PK W4) (nk : Nat → W4)
    (q : Req (Note W4) W4) (ck : W4) (p : Plan W4) (sig : Rows W4) (fee n : Nat) : Prop :=
  let X' := X ++ ownU ch.length (prove oK QQ GG (now FF ch) nk p sig fee n)
  let C := clear1 FF ch ++ (stmtC (o := oK) (FF).at' L ch ++ (B ++ versC ((FF).N ch.length).sc.core ks nk q ck p (now FF ch) sig fee n))
  let D := C ++ X'.flatMap (cl1 ad FF)
  (NC (oK).H (zero oK) B → LaneRun oK P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
  (NC (oK).H (zero oK) D → Safe.Knows oK (FF).at' L Check (xs.map (·.2.2)) ch (Ans oK X L)) →
  OrBreak Kp (fun c => lanesQuad pk c.1 c.2) (oK).H (zero oK) (clear2 FF ch) X' (cl2 FF) (OrBreak ByteBridge.hash (b3in net chid) (oK).H (zero oK) C X'
    (cl1 ad FF) ((∃ a ∈ D, (oK).H a.1 a.2 = oneQuad (val oK)) ∨ Lives net chid pk Kp ad k ch (L ch.length) Lb (Check ch.length) s nk p sig fee n))
theorem whole_payS {Ver X} (tr : Safe.AllTrue FF Ver X) {B} (hB : Tg B) {L} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN oK P H0 (FF).sch L Lb Check xs ch s) (wi : (QQ).Wide) (hm : (QQ).C ≤ (v ch.length).m)
    (wd : ∀ t < ch.length, (v t).p.room ≤ wideQuad P false (v ch.length).d) {Y : PS W4} {Au' full low live au vr x r p ys sig fee n c j q}
    (a : Y.req oK QQ full au vr x r = some (c, j, ys, q))
    (b : Y.build oK QQ Au' full low live au vr x r = some (p, ys)) (le : n ≤ ch.length)
    (ins : ∀ y ∈ r.ins, accept oK P H0 (now FF ch) (pakV oK au vr y.1.2) y.2 = true ∧ (∃ l ∈ (now FF ch).leaves.take n, y.2.cm oK ∈ l) ∧
      min (QQ).C r.ins.length * (P.x n - (now FF ch).born P (y.2.cm oK)) ≤ (v ch.length).R)
    (coin : r.ext.coin = 0 ∨ ∀ y ∈ Safe.bodies (ch.map (·.1)), y.coin ≠ r.ext.coin) (till : r.ext.till = 0 ∨ ch.length ≤ r.ext.till)
    (age : ch.length < (P.x n + 2) * P.E) (win : (QQ).win = 0 ∨ P.x n ≤ x + (QQ).win.toNat) (hfee : fee ≤ r.cap.toNat)
    (room : ch.length + 1 < 2 ^ P.dH)
    (hs : sig.map Row.shape = ((FF).Au ch.length).shape ∧ (QQ).ok (((FF).Au ch.length).met (val oK) p.au (p.q.msg oK QQ) sig) = true) :
    LivesOr net chid pk Kp ad k ch X B L Lb Check xs s (fun a => pakV oK au vr a.2) (fun j => (pakV oK au vr j).nk) { q with memo := p.q.hd.memo }
      (buildCk oK QQ live (fun a => pakV oK au vr a.2) x r.z r.lane q) p sig fee n := by
  obtain ⟨_, _, _, _, _, a', Bt, _, t, _⟩ := PS.build_built (rg := ∀ y ∈ r.ins, y.2.v ≤ P.MAX) ((FF).ok _) b (fun y m => by
    have := (ins y m).1
    simp only [accept, k.base.1.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1) id
  cases a.symm.trans a'
  obtain ⟨e1, _, e3, e4, _⟩ := PS.req_inv a
  rw [← e1] at ins Bt; rw [← e4] at coin till; rw [← e3] at hfee
  exact whole_live k tr hB h wi hm wd (q := { q with memo := p.q.hd.memo }) Bt.range le ins coin ⟨till, t⟩ age win hfee room hs
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.whole_payS
