import LedgerRules.ExampleData
import LedgerRules.SafeSplit
import LedgerRules.LiveLaw
/-! Non-vacuity of bytes_end and bytes_end_unitwise (whole node): bytes through printer, parser and checkBytes, with lane0, a mint and an upgrade
    at height 3 (C 2 to 3, branch, rows 1 to 3, the lock switched on, one leaf to two lanes). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List Fam
set_option maxRecDepth 100000
variable (k : Kit W4)
def pB : Bool → Par | true => P0 | false => { PV with C := 3, branch := 2 }
def hB (b : Bool) : Hist := hGap (upP P0 (pB b)) true (if b then 1 else 3)
theorem okB : ∀ b, (upP P0 (pB b)).Ok | true => P0_ok | false => by constructor <;> first | exact fun _ => rfl | decide
def slotB : ∀ b {Hs}, Sound k.o (upP P0 (pB b)) Hs → Slot k.o (upP P0 (pB b)) Hs
  | true, _ => fun N => .plain N rfl | false, _ => lockSlot rfl
def kB (t : Nat) : Kit W4 := { k with P := upP P0 (pB (t < 3)), ok := okB _, two := true, hl := fun _ => rfl, slot := slotB k _ }
abbrev H0 := hGap P0 true 1
def FB : Fam k.o P0 H0 where
  p t := pB (t < 3)
  h t := hB (t < 3)
  Au _ := box
  N t := slotB k _ (hGap_sound k.o true (okB (t < 3)) _ k.ord k.num fun _ => rfl)
  nf t := by cases decide (t < 3) <;> rfl
  ok _ := okB _
def LB (t : Nat) : Lim := { two := 3 ≤ t }
structure Up where
  ch : List (Blk W4 × List (Mt W4)) := []
  X : List (Nat × Un W4) := []
  log : List (W4 × W4) := []
/-- Deposit; mint 40; three empty blocks; spend an output and the mint with a lock, in two cells of three. -/
def up : Option Up := do
  let pk (sd j : Nat) := (key k sd j).pk k.o P0
  let (p, s) ← Scn.plan (kB k 0) {} 1 (pay k [] [(pk 1 1, 60), (pk 1 2, 30)] (-100) 10 (pk 1 0) 2)
  let (b, s) ← s.prove (kB k 0) (hB true) (nks k 1) p 3
  let m : Note W4 := ⟨pk 1 2, mintPsi k.o 9, k.o.num 6, 40⟩
  let ch := replicate 3 ([], []) ++ [([], [(9, kOf (val k.o) m.rcm m.pk, m.v)]), ([b], [])]
  let (q, u) ← ((s.mine [b]).idle 4).plan (kB k 5) 1 (pay k [(1, ← p.dr.outs[0]?), (2, m)] [(pk 2 1, 70), (pk 1 0, 20)] 5 5 (pk 1 0) 0)
    (vs := [(k.o.num 8, ⟨[k.o.num 9, k.o.num 10], [0], [], []⟩)])
  let r ← ChainCircuits.prove k.o (kB k 5).P (hB false) (archS k.o P0 H0 (FB k).sch (ch.map (mb k.o))) (nks k 1) q [] 2 5
  pure ⟨([r.1], []) :: ch, (← steps (kB k 5) [] r.2).map (5, .inr ·) ++ ((s.mine [b]).lfs (kB k 0)).map (0, .inl ·), u.log⟩
variable (s : Up)
def unOk (t : Nat) (y : W4) : Un W4 → Bool
  | .inl e => !(LB t).two && e.item k.o == y && (e.tab k.o (kB k t).P).all (trueLog (kB k t) (upH H0 (hB (t < 3))) s.log)
  | .inr x => (LB t).two && x.1.item k.o == y && trueLog (kB k t) (upH H0 (hB (t < 3))) s.log x && match x.1 with | .d .. => false | _ => true
/-- the back end passes the items that were extracted -/
def chk (t : Nat) (its : List W4) (_ : Bytes) : Bool := its.all fun y => s.X.any fun x => x.1 == t && unOk k s t y x.2
def prt : List (Blk W4 × List (Mt W4)) → List Bytes
  | [] => [] | b :: r => printBlk (kB k r.length).P (b.1.map (·, [7])) b.2 :: prt r
def runBy : List (Blk W4 × List (Mt W4)) → Option (St W4 (H0.S W4) × (lane0 P0 : Lane W4).S)
  | [] => some (genesis k.o P0 H0, (lane0 P0 : Lane W4).init)
  | b :: ch => (runBy ch).bind fun st => match checkBytes (P0.re ((FB k).sch st.1.n).1) k.o (H0.re ((FB k).sch st.1.n).2) (LB st.1.n) (lane0 P0)
      (chk k s st.1.n) st (printBlk (kB k ch.length).P (b.1.map (·, [7])) b.2) with
    | .ok r => if r.2 = b then some r.1 else none | .error _ => none
def cl (x : Nat × Un W4) : List (Call W4) := x.2.calls ((FB k).N x.1).sc
def DB : List (Call W4) := (clear (o := k.o) (P := P0) (Hs := H0) (FB k).sch (fun t => ((FB k).N t).fileC) s.ch ++
  stmtC (o := k.o) (FB k).at' LB s.ch ++ []) ++ s.X.flatMap (cl k)
/-- the two call lists of bytes_end_unitwise: the design's calls and the history calls -/
def cl1 (x : Nat × Un W4) : List (Call W4) := x.2.calls ((FB k).N x.1).sc.core
def cl2 (x : Nat × Un W4) : List (Call W4) := x.2.slotC ((FB k).N x.1).sc
def DC : List (Call W4) := clear1 (FB k) s.ch ++ (stmtC (o := k.o) (FB k).at' LB s.ch ++ []) ++ s.X.flatMap (cl1 k)
def DH : List (Call W4) := clear2 (FB k) s.ch ++ s.X.flatMap (cl2 k)
/-- six blocks, one mint, cells and actions of the two bodies, the lane's counter at the end -/
def upOk (t : BT W4) : Bool := (runBy k s s.ch).any (·.2.2 == 130) && t.ok k (DB k s) && t.ok k (DC k s) && t.ok k (DH k s) &&
  s.ch.length == 6 && (mints s.ch).length == 1 &&
  (bodies (s.ch.map (·.1))).map (fun b => (b.As.length, b.n, b.branch)) == [(1, 2, 1), (2, 4, 2)]
variable {k s}
theorem runBy_ok {ch st} (h : runBy k s ch = some st) : Accepted k.o P0 H0 (FB k).sch LB (lane0 P0) (chk k s) (prt k ch) ch st := by
  induction ch generalizing st with
  | nil => cases h; exact .nil
  | cons b ch ih =>
    obtain ⟨s0, a, e⟩ := Option.bind_eq_some_iff.1 h
    split at e
    · next r q => obtain ⟨rfl, g⟩ := Option.ite_none_right_eq_some.1 e; cases g; exact .cons (ih a) q
    · cases e
theorem knows {xs ch} : Knows k.o (FB k).at' LB (chk k s) xs ch fun t y => ∃ e, (t, e) ∈ s.X ∧
    e.Ok k.o ((FB k).at' t) (upH H0 ((FB k).h t)) (· ∈ s.log) box (LB t).two y := fun ⟨t, _, _⟩ _ c y m => by
  obtain ⟨⟨_, e⟩, mx, q⟩ := any_eq_true.1 (all_eq_true.1 c y m)
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨rfl, q⟩ := q
  refine ⟨e, mx, ?_⟩
  cases e <;> simp only [unOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', all_eq_true] at q
  · exact ⟨q.1.1, q.1.2, fun x m => trueLog_ok _ _ (q.2 x m)⟩
  · exact ⟨q.1.1.1, q.1.1.2, trueLog_ok _ _ q.1.2, fun _ _ e => by simpa [e] using q.2⟩
theorem good_bytes {t} (h : upOk k s t = true) : (∃ st, Accepted k.o P0 H0 (FB k).sch LB (lane0 P0) (chk k s) (prt k s.ch) s.ch st) ∧
    WitS (FB k) (· ∈ s.log) (DB k s) s.ch ∧ WitClean (FB k) (· ∈ s.log) s.ch (DC k s) (DH k s) := by
  simp only [upOk, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨st, r, _⟩, n⟩, n1⟩, n2⟩, _⟩, _⟩, _⟩ := h
  exact ⟨⟨_, runBy_ok r⟩, (bytes_end P0_ok k.num [] (cl k) (runBy_ok r) (lane0_once P0_ok)
      (knows.imp fun _ _ ⟨e, m, g⟩ => ⟨_, m, e, g, Subset.refl _⟩)).of_nc (BT.nc n),
    ((bytes_end_unitwise P0_ok k.num [] (cl1 k) (cl2 k) (runBy_ok r) (lane0_once P0_ok)
      (knows.imp fun _ _ ⟨e, m, g⟩ => ⟨_, m, e, g, Subset.refl _, Subset.refl _⟩)).of_nc (BT.nc n2)).of_nc (BT.nc n1)⟩
def t4 : BT W4 := eval% BT.of kit4 (DB kit4 ((up kit4).getD {}))
theorem up_ok : upOk kit4 ((up kit4).getD {}) t4 = true := by decide +kernel
theorem bytes_up : type_of% (good_bytes up_ok) := good_bytes up_ok
-- the same premises under tagged BLAKE3 (an interpreted run, not a kernel proof); bytes a block, calls listed
#guard let k := kitB true; (up k).any fun s => upOk k s (BT.of k (DB k s))
#eval (up kit4).map fun s => ((prt kit4 s.ch).map (·.length), (DB kit4 s).length, s.X.map fun x => (cl kit4 x).length)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.bytes_up
