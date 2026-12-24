import Coordinator.Stage
import Coordinator.Terms
import Fips.Use
/-! A phase with false holders: it ends with the outcome of the tests, and no honest holder is named. -/
namespace Threshold.Moulin.Out
open Skel hiding upd
open MM hiding upd
open E2E Fields Terms Classical
open Sig.Assemble (toq)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- The committee, the processes of the holders by position, the request (masks and items), M', the
public values of the batch as the coordinator has them, with the holders at the end, and the public parts of the nonces. -/
structure Docket where
  d : Num
  hs : List Nat
  (req M seen : Octets)
  yp : Nat → Fq
abbrev PartySlots := Nat → Option Lang.Store
/-- The batch in this store is ready, and its process lives. -/
def Up (a : Lang.Store) : Prop := a.1.head? = some 4 ∧ a.2[1568]? = some 1
variable (code : Entry → Lang.Proc) (m : Nat → Machine XQ Lang.Store) (R : Coordinator) (W : Num → Com) (c : Docket) (w : World Lang.Store) (X : List Nat)
namespace Docket
def I : List Nat := codesOf (c.req.nat.drop 32)
def S : List Nat := c.seen.nat.drop (2732 + 8192 * (nonces c.I).length)
def who (k : Nat) : Id := (c.d, c.S.getD k 128)
def partySlots (k : Nat) : Option Lang.Store := ((c.hs[k]?.bind (w.procs[·]?)).filter (·.who = c.who k)).map (·.store)
/-- Position k runs on the machine m k. Entry 7 is begin or assist by the second mask, 8 is phase, and 11 is free. A call on another entry or phase number counts as a fault. -/
def serve (x : PartySlots) (k : Nat) (a : Bytes) : Orc (Bytes × PartySlots × Bool) := match x k with
  | none => .ret ([], x, false)
  | some s => ((m k).exec (if a.head? = some 8 then .phase else if a.head? ≠ some 7 then .free
      else if (c.who k).2 ∈ asked a.tail then .begin else .assist) s ⟨a.tail, if a.head? = some 7 then c.M.nat else [], [], []⟩).map fun l =>
      (heard l, upd x k (some ((stored l).getD s)), wrong l ∨ a.head? ≠ some 7 ∧ a.take 2 ∉ [[8, phNo c.I], [11, phNo c.I]])
/-- The coordinator has the head of the committee, and pk, rid, th, the commitments of the nonces and the holders as in the public part of each ready store. -/
def Agreed : Prop := cut c.seen.nat 2592 12 = head W c.d ∧ ∀ k s, c.partySlots w k = some s → Up s → c.seen.nat =
  cut s.1 1 2592 ++ head W c.d ++ cut s.1 9216 128 ++ (nonces c.I).flatMap (fun a => cut s.1 (139552 + 8192 * a) 8192) ++ cut s.1 8752 (s.1.getD 8743 0)
/-- The positions L are enough to bind the request. -/
def Wide (L : List Nat) : Prop := let m := W c.d
  m.least ≤ L.length ∧ c.S.length + m.b ≤ 2 * L.length ∧ m.T ≤ (L.filter fun k => (c.who k).2 ∈ asked c.req.nat).length
/-- The start: the coordinator gets the values, the request is on its way to each holder, and all honest ones are good. -/
def opening {τ : Type} (y : τ) (x : Runner := Lang.Proc.events) : Orc (Bytes × Stage τ) := let n := min c.S.length 128
  Stage.run ⟨(.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0), y, fun k => if k < n then [7 :: c.req.nat] else [],
    (List.range n).filter fun k => Honest W (c.who k), w.flag, [], 0, 0⟩ R.open c.req.nat c.M.nat c.seen.nat (encQ (tab 5376 c.yp)) x
def stage (B : Player PartySlots) (x : Runner := Lang.Proc.events) : Orc (List Nat × Stage PartySlots) := (c.opening R W w (c.partySlots w) x).bind fun r =>
  B.via (move R (c.serve m) (min c.S.length 128) (fun k => Honest W (c.who k)) · · x) r.2
def play : Player PartySlots → Orc (List Nat × Stage PartySlots) := c.stage (fun _ => codeMachine code) R W w

/-- The values at 0 of the words of 8 and of 4 bytes at place y of the secret parts of the stores X, before the phase. -/
def at0 (p n : Nat) [FermatPrime p] (y : Nat) : Zp p :=
  interp (fun k => nat ((c.who k).2 + 1)) X (fun k => nat (num (cut ((c.partySlots w k).getD ([], [])).2 y n))) 0
def seed : List FP := tab 10 fun e => c.at0 w X P 8 (1922472 + 80 * phNo c.I + 8 * e)
def kits : List Nat := cut ((c.partySlots w (X.headD 0)).getD ([], [])).1 (18464 + 3 * phNo c.I) (nonces c.I).length
/-- The stores share x with its Γ, s_1 modulo q, the products u of the nonces of d with x, and the masks and cells of the kits of d. -/
def Shares (x : Nat → Int) (d : BatchDraw) : Prop :=
  Short x ∧ rowL.KeyTest x ∧ (∀ n, n < 3968 → c.at0 w X P 8 (46760 + 8 * n) = (keySec x).p n) ∧
  (∀ n, n < 1792 → c.at0 w X q 4 (78504 + 4 * n) = (x n : Fq)) ∧
  (∀ a ∈ nonces c.I, ∀ n, n < 256 → c.at0 w X P 8 (155304 + 35904 * a + 8 * n) =
    (Sig.sumTo 15 fun i => polyP (fun m => (d.nonce a m : FP)) 0 i * (polyP (fun m => (x m : FP)) 0 i).conj).coeff n) ∧
  ∀ t ∈ c.kits w X, ∀ s, s < 2 → (d.nonceKit t).r s < P ∧ c.at0 w X P 8 (1765032 + 1968 * t + 984 * s) = ((d.nonceKit t).kept s : FP) ∧
    ∀ j, j < 122 → c.at0 w X P 8 (1765040 + 1968 * t + 984 * s + 8 * j) = Sig.iv ((d.nonceKit t).cell s j)
/-- For place j: the shift, the rounded commitment, and the challenges at the 32 best offsets. -/
structure Spot where
  y : Y
  wt : Nat → Nat → Int
  pts : List Bytes
  cs : List (Sig.NP Int)
def spot (A : Mat) (μ : Y) (j : Nat) : Orc Spot := .ask (.shake256, gPt (c.seed w X) j, 0) fun y =>
  let wt := wShift A (fun m => nat (num (cut c.seen.nat (2732 + 8192 * j + 4 * m) 4))) y
  ((pickPts A μ wt).mapM fun u => (.ask (.shake256, u, 0) fun h => Fips.challenge ((bytesOf h).take 64) : Orc _)).map (⟨y, wt, pickPts A μ wt, ·⟩)
def Spot.pair (z : Spot) := if z.pts.Nodup then firstPair [] (z.cs.filter fun x => decide (rowL.Passes x)) else none
/-- **The outcome.** pk is the key of x. Without a pair at each place the report says 7, without a selected challenge 6, and else the
challenge g that the tests select. A signature stands if the tests of Assemble hold for y_1 + c s_1 + δ. -/
def Stands (A : Mat) (zs : List Spot) (told : Bytes) : Prop := ∃ x d, ∃ k : Key, c.Shares w X x d ∧ k.pk = c.seen.nat.take 2592 ∧ k.t = tOf A x ∧
  let g := match zs.mapM Spot.pair with
    | none => 7
    | some L => (selected x d (withKits c.I (c.kits w X) (flatP L))).getD 6
  told.head? = some g ∧ ∀ z u κ, g < 6 → zs[g / 2]? = some z → z.pair = some u → let ch := if g % 2 = 0 then u.1 else u.2
    (best32 A z.wt)[z.cs.idxOf ch]? = some κ → Tests A k z.wt κ ch (fun n => c.at0 w X q 4 (1273512 + 15360 * (nonces c.I).getD (g / 2) 0 + 4 * n) +
      (toq ch * polysQ x (n / 256)).coeff (n % 256) + c.yp (1792 * (g / 2) + n) + ((offs z.y n : Int) : Fq)) → told.drop 516 ≠ []
/-- If the store at position k was ready, it still is, and the item u outside the request is unused if it had the mark m. -/
def Spare (s : Stage PartySlots) (k u m : Nat) : Prop := ∀ a, c.partySlots w k = some a → Up a → ∃ b, s.side k = some b ∧ Up b ∧
  (u < 1056 → u ∉ c.I → a.1[17408 + u]? = some m → b.1[17408 + u]? = some 1)
/-- The store at position k has no open phase with the number of the request. -/
def Closed (s : Stage PartySlots) (k : Nat) : Prop :=
  ∃ b, s.side k = some b ∧ let t := b.1.getD (18560 + phNo c.I) 0; t = 0 ∨ b.1[18433 + 256 * t]? = some 1
end Docket

/-- A call has faulted, or a reported signature is refused; or no session was without a good party, the coordinator had the values of the
stores, and: an honest holder is named or has lost its batch or an item, the findings are cancelled (byte 3), a good holder counts as late, or the
phase is not over (byte 2) after nine deadlines; or the good holders have taken all calls, and: one that was sent its key lacks a nonce after
the challenge, or keeps open a phase that is over; or they are more than f, and an outcome is reported (byte 1) that is not that of the tests;
or they are a quorum for A, the phase is over or has had eight waves at which they had answered all calls (five if all holders are honest,
four if all are good), and the outcome is missing, a key that returns nonces, or the end if all are good. -/
def amiss (s : Stage PartySlots) : Orc Bool := do
  let pk := c.seen.nat.take 2592
  let A ← Fips.matA (pk.take 32)
  let μ : Y ← .ask (.shake256, (← hash .shake256 pk 64) ++ c.M.nat, 0) .ret
  let zs ← (List.range (min (nonces c.I).length 3)).mapM (c.spot w s.good A μ)
  let v ← Fips.verify pk c.M.nat (s.told.drop 516)
  let done := s.told.getD 1 0 ≠ 0; let over := s.told.getD 2 0 ≠ 0; let later := back c.I (s.told.headD 0)
  let all := s.good.length = c.S.length; let waves := if all then 4 else if ∀ k, k < c.S.length → Honest W (c.who k) then 5 else 8
  return decide (s.flag = true ∨ (s.told.drop 516 ≠ [] ∧ v ≠ some true) ∨ ¬ w.NoGood W ∧ c.Agreed W w ∧
    ((∃ k, k < 128 ∧ Honest W (c.who k) ∧ (s.Names k ∨ ∃ u, ¬ c.Spare w s k u 1)) ∨ s.told.getD 3 0 ≠ 0 ∨ (∃ k ∈ s.good, s.Late k) ∨
    (9 ≤ s.lates ∧ ¬ over) ∨ (∀ k ∈ s.good, s.queue k = []) ∧
      ((∃ k ∈ s.good, (s.Keyed k ∧ ∃ u ∈ later, ¬ c.Spare w s k u 0) ∨ over ∧ ¬ c.Closed s k) ∨
        ((W c.d).f < s.good.length ∧ done ∧ ¬ c.Stands w s.good A zs s.told) ∨
        c.Wide W s.good ∧ (over ∨ waves ≤ s.full) ∧ ¬ (done ∧ (later = [] ∨ ∀ k ∈ s.good, s.Keyed k) ∧ (all → over)))))
def failed (B : Player PartySlots) (x : Runner := Lang.Proc.events) : Orc Bool := (c.stage m R W w B x).bind fun r => amiss W c w r.2
def Finishes (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans Docket → (n k r g : Nat) → KemAdv) : Prop :=
  Bounded code red (failed (fun _ => codeMachine code) R)
end
end Threshold.Moulin.Out
