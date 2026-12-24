import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.OpenHalf
import Refine.MoulinMajorityFull.Proof.ReshareLate
import Refine.MoulinMajorityFull.Proof.SteerPure
import Refine.MoulinMajorityFull.Proof.Task
import Refine.MoulinMajorityFull.Proof.WireRounds
import MoulinMajority.Proof.FlowStBasic
open Moulin MoulinMajority
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof Finset MoulinMajority
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

def signingTo5 (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Common.Bytes) :
    PostCommit G (Option (List ℕ × (ℕ → Option Pick) × (ℕ → Option Digits))) := do
  let mu ← ask (.spend p.key p.A m); let image (τ : ℕ) := if τ ∈ ts then (p.image τ).getD 0 else 0
  let _ ← exchange { echo := t.parties }
  let (w, _) ← openBatched t i (0, 1536 * ts.length)
    (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))) 0 (.w p.A image)
  let wt (τ : ℕ) : Option Digits := (ts.idxOf? τ).map fun n => enc' 14 fun k => (w (1536 * n + k)).2 + image τ k
  let pick ← ask (.offsets t.row p.A mu wt)
  let c (τ : ℕ) : Option Chal := (pick τ).map (·.c); let live := ts.filter (c · ≠ none)
  if live = [] then pure none else do
  let v ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ => testShare t p.maskedKey ((c τ).getD 0) τ o)) (.testValue c)
  let gv (τ : ℕ) := (live.idxOf? τ).map fun n => (v n).1
  let acc ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ =>
    ∑ j ∈ range 120 with Admitted t.row ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1)) (.accept gv)
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  if taken = [] then pure none else pure (some (taken, pick, wt))

def w6 (taken : List ℕ) (c : ℕ → Option Chal) : PostCommit G Bool :=
  let z (o : OutputShares) (τ : ℕ) : Common.Vec 5 Common.Fq := fun k => (o (.nonce τ) k).2 + Common.scale ((c τ).getD 0) (fun k => (o .key k).2) k
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (z o τ)) } } fun _ _ => .fail

omit X in
theorem signingHere_eq (t : MoulinMajority.Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Common.Bytes) :
    signingHere t i p ts m = signingTo5 t i p ts m >>= fun
      | none => pure false
      | some (taken, pick, _) => w6 taken fun τ => (pick τ).map (·.c) := by
  simp only [signingHere, signingTo5, w6, PartySteps.st_bind_assoc]
  congr 1; funext mu; congr 1; funext u; congr 1; funext w; congr 1; funext pick
  split_ifs with h1
  · rfl
  · simp only [PartySteps.st_bind_assoc]
    congr 1; funext v; congr 1; funext acc
    split_ifs <;> rfl

abbrev OnlineU := (ℕ → Option Pick) × (ℕ → Option Digits) × Vals
def u0 : OnlineU := (fun _ => none, fun _ => none, 0)

omit X in
theorem cut_ofP_byAttempt (l : List ℕ) (f : ℕ → ℕ → Fp) : cut (l.length, 0) (ofP (byAttempt l 1 f)) = ofP (byAttempt l 1 f) := by
  funext k
  by_cases h : k < l.length
  · simp [cut, ofP, h]
  · have e : byAttempt l 1 f k = 0 := by simp [byAttempt, List.getElem?_eq_none (show l.length ≤ k by omega)]
    simp [cut, ofP, h, e]

structure OnlineLaws (I : open.Opener Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (At : ℕ → OnlineU → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (keep : OutputShares)
    (serve : (y : Ask) → StateT S Prg y.Ans) (member : Bool) (ts : List ℕ) : Prop where
  rel : ∀ k u x s, At k u x s → Rel x s
  w1 : ∀ x s fs dt, At 0 u0 x s → rounds.empty wire.Name.Signing = ok fs → dt.val = [alloc.vec.Vec.new U8] →
    LandsLate p keep line X.toTables (I.prepRunningInst.carry x fs dt) { echo := t.parties } s (line x)
      fun _ x' _ _ s' => At 1 u0 x' s'
  spend : ∀ s key A m l, exec X.toTables ((serve (.spend key A m)).run s).run l =
    (.ok (.ok (Fips.muOf X.H (key.pk A) m, s)), l)
  spreadList : ∀ x s (n : ℕ × ℕ) (xv : OutputShares → Vals) step (count : Usize) (points : secret.Secret (alloc.vec.Vec field.Fq)),
    At 1 u0 x s → count.val = 1536 * ts.length → n.2 = count.val → n.1 = 0 → (∃ A img, step = .w A img) →
    (if member then Audit.Tab IsQ points.val count.val (fun k => (cut n (xv keep) k).2) else points.val = []) →
    Meets X.toTables line endKind
      (open.spread_and_list field.Fq.Insts.Moulin_majority_fullOpenOpens I x (Array.make 2#usize [wire.Name.W, wire.Name.WListed] (by simp))
        points count) ((lateP p keep serve (openBatched t i n xv 0 step)).run s) (line x)
      fun r x' v => At 3 u0 x' v.2 ∧ ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods fqLaws vals.val ∧
        vals.val.map fqLaws.val = halfRow halfQ y.1 count.val
  picks : ∀ x s r A mu wt, At 3 u0 x s → ∃ s',
    At 3 (fun τ => if τ < 32 then (wt τ).elim none fun P => Steer.steerOf r X.H A mu P else none, wt, 0) x s' ∧
    ∀ l, exec X.toTables ((serve (.offsets r A mu wt)).run s).run l =
      (.ok (.ok ((fun τ => if τ < 32 then (wt τ).elim none fun P => Steer.steerOf r X.H A mu P else none), s')), l) ∧
    ∀ τ P j, τ < 32 → wt τ = some P →
      (.inl (.h (Common.take 48 (X.H (Proof.points r A mu P j)))) : Point) ∈ pointsAsked X.toTables ((serve (.offsets r A mu wt)).run s).run l
  gv : ∀ x s (xv : OutputShares → Vals) (pick : ℕ → Option Pick) (wt : ℕ → Option Digits) (count : Usize)
    (points : secret.Secret (alloc.vec.Vec field.Fp)) (more : alloc.vec.Vec U8),
    At 3 (pick, wt, 0) x s → Rust.bytes more.val = Here.picksOf (fun τ => (pick τ).map (·.c)) → (∀ τ, τ ∉ ts → pick τ = none) → ts.Nodup → (∀ τ ∈ ts, τ < 32) →
    count.val = (ts.filter fun τ => (pick τ).map (·.c) ≠ none).length → cut (count.val, 0) (xv keep) = xv keep →
    (if member then Audit.Tab IsP points.val count.val (fun k => (xv keep k).1) else points.val = []) →
    Meets X.toTables line endKind (open.list_named Moulin_majority_fullOpenOpens I x wire.Name.Gv more points count)
      ((lateP p keep serve (openChecked t i xv (.testValue fun τ => (pick τ).map (·.c)))).run s) (line x)
      fun r x' v => At 4 (pick, wt, 0) x' v.2 ∧ ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ Goods fpLaws vals.val ∧
        vals.val.map fpLaws.val = halfRow halfP y count.val
  acc : ∀ x s (xv : OutputShares → Vals) (gv : ℕ → Option Fp) (pick : ℕ → Option Pick) (wt : ℕ → Option Digits)
    (count : Usize) (points : secret.Secret (alloc.vec.Vec field.Fp)),
    At 4 (pick, wt, 0) x s → count.val = (ts.filter fun τ => (pick τ).map (·.c) ≠ none).length →
    cut (count.val, 0) (xv keep) = xv keep →
    (if member then Audit.Tab IsP points.val count.val (fun k => (xv keep k).1) else points.val = []) →
    Meets X.toTables line endKind (open.list Moulin_majority_fullOpenOpens I x wire.Name.Acc points count)
      ((lateP p keep serve (openChecked t i xv (.accept gv))).run s) (line x)
      fun r x' v => ∃ vals y, r = .Ok vals ∧ v.1 = .done y ∧ At 5 (pick, wt, y) x' v.2 ∧ Goods fpLaws vals.val ∧
        vals.val.map fpLaws.val = halfRow halfP y count.val

end Refine.MoulinMajorityFull.Online
