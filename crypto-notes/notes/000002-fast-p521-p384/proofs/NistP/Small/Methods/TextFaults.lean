import NistP.Small.Methods.Table384
/-! # Controls: under a method the checks refuse texts with a fault, and curves of another method -/
namespace NistP.Small.Methods.C384
open Isa NistP.Word Isa.Word NistP.Edge NistP.SmallBase.Trace Text Text.C384

def faulty (m : ℕ) (l : List ℕ) (shown : Bool) (f : String × String × String) : Program :=
  C.Program.ofC (C.switches "gcc13 x86 skew0 optimised !__ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack)")
    ((Text.C384.units' ++ ("driver.c", caller (dump m) l [(1, 0)] "own" "0" shown) :: Text.C384.heads).map (fun x => if x.1 == f.1 then (x.1, x.2.replace f.2.1 f.2.2) else x) ++ C.system) 10
def same := ("", "a", "a")
def lanes := keyed ((List.range t).map (fun i => (i, width T i, ms.getD i [])) ++ [(t, 6 * 16, tabled 16), (t + 1, 6 * 8, tabled 8)] ++
  (List.range' (t + 2) others.length).map fun i => (i, width (T ++ E) i, means (T ++ E) scans [] judges' i))
def takes (m : ℕ) (P : Program) : Bool := passes (portableSurvey (dump m) (fun _ _ => hunt m) le lanes (pickTable inlined' (T ++ E) 0) (jobs.2 ++ others) [(P, 1, 0)] [] [])
def refused (m : ℕ) (f : String × String × String) : Bool :=
  let P := faulty m (head m) false f
  !P.funcs.isEmpty && P.funcs != (faulty m (head m) false same).funcs && !takes m P

/-- the text as it is passes with one, two and four tables; the head of another method does not. -/
#control heads_taken : [(1, 1), (6, 6), (9, 9), (1, 2), (6, 7), (9, 10), (9, 6)].map (fun (m, k) => takes m (faulty m (head k) false same)) = [true, true, true, false, false, false, false]

/-- the tables of the default method, a number not copied, copied in part or taken from another place, entries in another order or table, the program of the tables left out. -/
#control windows : [(1, "curve.c", "s->once && seed && c->windows_at", "s->once && seed && !c->windows_at"), (6, "curve.c", "    memcpy(SLOT_AT(m, T1), at - 27, 72);\n", ""),
    (9, "curve.c", "at - 18, 72", "at - 9, 72"), (9, "curve.c", "at - 9, 72", "at - 9, 8"), (6, "windows.c", "size - 1 - place / w.tables", "place / w.tables"), (9, "windows.c", "m = place % w.tables", "m = (place + 1) % w.tables"),
    (9, "windows.c", "made + 32 + place", "made + place"), (1, "windows.c", "fastp_write_once(c, memory, tables, made)", "fastp_write_once(c, memory, tables, made + 1)"),
    (1, "curve.c", "    execute(c, at, m, 0, 0, 0, 0);\n", "")].map (fun (m, f) => refused m f) = .replicate 9 true

/-- a byte of d is left in the work area. -/
#control left : [same, ("curve.c", "  return run(c, routine(c, TIMES) ? ECDH_BY", "  m->piece[0] = d[0];\n  return run(c, routine(c, TIMES) ? ECDH_BY")].map (fun f =>
    (faulty 6 (head 6) true f).funcs.isEmpty || leftPasses (faulty 6 (head 6) true f) (dump 6) ((unread (jobs.2 ++ others)).map (·.sum)) 1 0 fun _ => false) = [true, false]

end NistP.Small.Methods.C384
