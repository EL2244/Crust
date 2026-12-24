import LedgerRules.SeedRecovery
import LedgerRules.StandardRows
import LedgerRules.EitherVersionEnd
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe TransparentLane LedgerRules.ChainCircuits.SingleDevice Safe.Fam
def dl (r : Nat) : Nat → Dial := fun _ => { p := .stdFour, d := 13, m := 8, R := 16384, r := r }
theorem up (r t) : upP Par.stdFour (dl r t).par = Par.stdFour := rfl
theorem dk (r) (h : r < 2 ^ 64) : DialOk Par.stdFour (dl r) := ⟨⟨stdFour_ok, by decide⟩, fun t => ⟨(up r t).symm ▸ stdFour_ok, h⟩⟩
def rowL (K : PS W4) (s : Signer) (r : Nat) (cc : Bool) : Branch W4 := { par := .stdFour, au := s, r, tmax := 16, cc, shares := false, memo := [(vsDf K, true)], pin := W4.z }
def tabL (K : PS W4) (s : Signer) (r : Nat) (cc : Bool) : Table W4 := ⟨[rowL K s r cc], ps1 K, 8⟩
theorem rowAt (net chid pk Kp K) (ct : (vsDf K).Sized) (ch) (h : ch.length + 1 < 2 ^ Par.stdFour.dH) :
    ∀ y ∈ [(Signer.recSig, 16), (.spread, 2)], ∀ hr, RowAt net chid pk Kp 4 (dk y.2 hr) ch (tabL K y.1 y.2 false) (rowL K y.1 y.2 false) (vsDf K) := by
  intro y m hr
  have ok : (tabL K y.1 y.2 false).ok = true := (std_rows_ok K y m).1
  have e : Fam.at' (famQ net chid pk Kp 4 (dk y.2 hr)) ch.length = Par.stdFour := rfl
  have law := PS.lawGap (net := net) (chid := chid) (pk := pk) (Kp := Kp) K
  refine ⟨⟨?_, rfl, rfl, rfl, ?_⟩, ⟨.head _, fun Z z _ => mem_singleton.1 z, ⟨law.xor, law.un, law.g, by show 2 < 128; decide⟩, ct, by show 3 + PS.wide _ ≤ _; simp [PS.wide, vsDf, Vs.s, psB]⟩, ?_, fun _ _ => by show Par.stdFour.room ≤ wideQuad _ false 13; decide, h⟩
  · rw [e]; simp [Table.at?, ok, Option.filter]; simp [tabL, rowL]
  · simp only [mem_cons, not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl
  · rw [e]; refine ⟨⟨by decide, by decide, by decide⟩, by show 4 ≤ 8; decide, rfl, by decide, by decide, by decide, ?_⟩
    simp only [mem_cons, not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> (show _ < _; simp [rowL])
/-- Sized is met (lengths only) -/
def K0 : PS W4 := ⟨2, 49, 8, 2, fun _ => replicate 49 W4.z, fun _ => true, fun _ x => (replicate 49 x, x), fun _ c => c.headD W4.z, fun x _ => x, fun _ => 0, fun _ _ => true⟩
theorem sized : (vsDf K0).Sized := ⟨fun _ _ _ _ => length_replicate, fun _ => ⟨length_replicate, rfl⟩⟩
/-- a row of the recursive design (.recSig) with cc on passes ok and live, and has no RowAt -/
theorem cc_ok (K) : (tabL K .recSig 16 true).ok = true ∧ (tabL K .recSig 16 true).live = true := by
  simp [tabL, rowL, Table.ok, Table.live, Branch.ok, tabOk, Table.dev, Table.tab, DefaultFormat.all, vsDf, Vs.s, psB, PS.wide]; decide
theorem cc_no {net chid pk Kp ad P v} (k : DialOk P v) (K ch T Y) : ¬ RowAt net chid pk Kp ad k ch T (rowL K .recSig 16 true) Y := fun a => nomatch a.row.2.2.2.2
/-- the age bound is under 1/32 of the chain's room -/
theorem age_gap : (16384 + 1) * Par.stdFour.E < 2 ^ Par.stdFour.dH / 32 := by decide
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.rowAt
#print axioms LedgerRules.ChainCircuits.DevicePress.cc_ok
#print axioms LedgerRules.ChainCircuits.DevicePress.note_give
#print axioms LedgerRules.ChainCircuits.DevicePress.seed_give
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.DevicePress List DefaultFormat Safe TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.Safe
def o := opsQuadK 1 (.ofNat 5) (.ofNat 6) (fun l => .ofNat (l.foldl (fun a x => (a * 1000003 + x.toNat + 7) ^ 3 % (2 ^ 250 - 207)) 3))
def nt : Prim := { id := 1 }
def KL (a : Nat) (s : W4) : W4 × W4 := (o.H 310 [s, .ofNat a], o.H 311 [s])
def ros (t n : Nat) (lz : W4) : Roster W4 :=
  let ms := ((range n).map fun i => (myLeaf o (KL 1) (acctSeed nt (i+1)) (.ofNat 257), i+1)).mergeSort fun a b => !(o.lt b.1.1 a.1.1)
  let R0 : Roster W4 := ⟨.ofNat 257, lz, .ofNat t, ms.map (·.1), []⟩
  { R0 with cs := ms.map fun m => myShare o (acctSeed nt m.2) R0 }
def main : IO Unit := do
  let P := Par.stdFour; let Y := vsDf K0; let c := cfNet nt 0 []
  let gv (T) (sd w a q) := give nt o T KL c (fun _ _ _ => false) sd w a 1 q
  let sweep (T r w cd en au vr j) (v cap : U) (tl : Nat) : String := Id.run do
    let m : Note W4 := ⟨(pakV o au vr j).pk o P, .ofNat 77, .ofNat 78, v⟩
    let a : PS.Ask W4 := ⟨[((0, j), m)], [], 0, cap, v - cap, { till := tl }, zero o, .ofNat 9⟩
    let some (p, ys) := DefaultFormat.build o P (quorum r 4) Y (fun _ => 0) (fun _ => true) au vr 2 a [] | "no build"
    let h := (meanC o P Y ys au vr (v - cap) p.q).eraseDups.map fun a => o.H a.1 a.2
    let g := gv T 1 w (.pay (sweepM o P au 2 tl cap v) none (names o 0 [m]).head?) (.press cd en ys p.q none)
    s!"v {v} cap {cap} tl {tl}: calls {h.length} NC {decide h.Nodup && h.all (· != zero o)} signs {g.isSome}"
  for (s, r) in [(Signer.recSig, 16), (.spread, 2)] do
    let T := tabL K0 s r false
    let some (.card (cd, en)) := gv T 1 .new (.see 8 [o.num 3]) (.one 3) | IO.println "no card"
    for (j, v, cap, tl) in [(3, 100, 5, 0), (3, 100, 100, 0), (3, 0, 0, 0), (2 ^ 96 + 1, 1, 0, 9000)] do
      IO.println s!"r {r} single {sweep T r (.idx 3) cd en (cd.avk o 4 (acctSeed nt 1)) (cd.view o (acctSeed nt 1)) j v cap tl}"
    for (t, n, lz) in [(2, 3, 0), (3, 4, 0), (16, 16, 0), (2, 3, 5)] do
      let R := ros t n (.ofNat lz); let au := (R.quo o).au o 4
      match gv T 1 .new (.see 9 [au, (val o).n R.t, o.num n]) (.join R none) with
      | some (.card (cd, en)) => IO.println s!"r {r} {t} of {n} {sweep T r (.avk au) cd en au (R.vr o) 3 100 5 0}"
      | _ => IO.println s!"r {r} {t} of {n} lz {lz}: no join"
#eval main
