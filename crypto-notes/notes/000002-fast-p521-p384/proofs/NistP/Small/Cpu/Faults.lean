import NistP.Small.Cpu.Crate
import NistP.Small.Cpu.CFaults
/-! # Injected faults in the crate as lowered -/
namespace NistP.Small.Cpu
open Isa NistP.Edge

def bits (l : List ℕ) : String := "c\"" ++ String.join (l.map fun b => s!"\\{if b < 16 then "0" else ""}{(String.ofList (Nat.toDigits 16 b)).toUpper}\\00\\00\\00") ++ "\""

def smallOk (t : String) (c : ℕ × ℕ × ℕ × ℕ × Bool × Fn) : Bool := equals (moving t c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1) (small c.2.2.1 c.2.2.2.1 c.2.2.2.2.1) c.2.2.2.2.2

/-- no test of OSXSAVE, AVX, ADX, a part of XCR0, IFMA, VBMI2 or the highest leaf; another leaf. -/
#control refused_detect :
    [(bits [27, 28], bits [28, 28]), (bits [27, 28], bits [27, 27]), (bits [3, 5, 8, 19], bits [3, 5, 8, 8]), (bits [1, 2, 5, 6, 7], bits [1, 2, 5, 6, 6]), (bits [17, 21, 30, 31], bits [17, 17, 30, 31]), (bits [6], bits [7]),
      ("icmp ult i32 %2, 7", "icmp ult i32 %2, 6"), ("(i32 7, i32 0)", "(i32 1, i32 0)"), ("(i32 7, i32 0)", "(i32 7, i32 1)")].all
        (fun e => (seeded smallX86 e.1 e.2).any fun t => !casesOk (asking t "@detect") ask (x86 0x137e3))

/-- another mask in only and prefer, another length in try_from, a drop that does not write, another field, another set of routines. -/
#control refused_small :
    (seeded smallX86 ", 4096" ", 4097").any (fun t => !equals (pairing t "@only") two (masked .and .or 4632)) && (seeded smallX86 "[ 26336," "[ 26337,").any (fun t => !equals (pairing t "@prefer") two preferred) &&
    (seeded smallX86 ", 96\n" ", 97\n").any (fun t => !smalls.all (smallOk t)) && (seeded smallX86 "call void @\"fastp::system::wipe" "; ").any (fun t => !smalls.all (smallOk t)) &&
    (seeded smallX86 ", 32\n" ", 64\n").any (fun t => !setsOk (asking t "@chosen" 384 [7, 13]) ask (onX86 384)) &&
    (seeded smallA64 ", 256\n" ", 8\n").any (fun t => !setsOk (asking t "@chosen" 384 [7, 18]) ask (onA64 384)) &&
    (seeded smallA64 ", 262144\n" ", 131072\n").any (fun t => !setsOk (asking t "@routines" 384 [7, 18]) ask ((fieldsA64 384).flatMap fun f => setsOf f.2 f.1)) &&
    (seeded smallX86 ", 512\n" ", 1024\n").any (fun t => !setsOk (asking t "@routines" 384 [7, 13]) ask ((fieldsX86 384).flatMap fun f => setsOf f.2 f.1))

/-- DIT or SB never, other bits of AT_HWCAP, LANES at another length of vectors, another part, AVX512 only with IFMA, MULX or IFMA only with one more bit; a drop without the barrier, or with the barrier before the zeros. -/
#control refused_found :
    [("i32 %dit, 264", "i32 %dit, 256"), ("i32 %sb, 16", "i32 %sb, 0"), ("i32 %sve, %sve2", "i32 %sve2, %sve2"), ("%hw, 22", "%hw, 23"), ("%hw2, 1", "%hw2, 2"), ("%hw, 24", "%hw, 25"), ("%hw, 11", "%hw, 12"),
      ("%_19, 16", "%_19, 32"), ("br i1 %3, label %bb9, label %bb10", "br i1 %3, label %bb9, label %bb9"), ("1090574560", "1090574561")].all (fun e => (seeded smallA64 e.1 e.2).any fun t => !othersOk (asking t "@detect") ask exact) &&
    (seeded smallX86 "zext i1 %avx512 to i8" "zext i1 %ifma to i8").any (fun t => casesOk (asking t "@detect") ask (x86 0x137e3) && !setsOk (asking t "@detect") ask [reported (12, [.avx512f, .avx]) 13]) &&
    (seeded smallX86 (bits [27, 28]) (bits [26, 28])).any (fun t => !setsOk (asking t "@detect") ask [reported (1, mulx) 13]) &&
    (let call := "  call void @\"fastp::arch::escape::<u8>\"(ptr noalias noundef nonnull align 1 %x.0, i64 noundef %x.1)\n"
     both.all fun t => (seeded t call "").any fun s => !equals (dropping s 48) (small 0 48 false) (zeros 48) &&
       (((s.splitOn "\n").find? (·.startsWith "define internal void @\"fastp::system::wipe::<u8>")).bind fun h => seeded s (h ++ "\nstart:\n") (h ++ "\nstart:\n" ++ call)).any fun r => !equals (dropping r 48) (small 0 48 false) (zeros 48))

/-- TUNED without the test of FMA, and AVX2 for another vendor. -/
#control refused_fused_crate : [("and i1 %fma, %_58", "and i1 %_58, %_58"), ("1752462657", "1752462658")].all fun e => (seeded smallX86 e.1 e.2).any fun t => !othersOk (asking t "@detect") ask fused

def peerOk (t : String) : Bool := equals (dropping t 48 6 (8 * Rust.peerRoom)) (small 0 (8 * Rust.peerRoom) true) (zeros Rust.peerRoom)
/-- a peer that is dropped without zeros, without the barrier, or with zeros but for the last word. -/
#control refused_peer : both.all fun t => peerOk t && [("  call void @\"fastp::system::wipe::<u64>", "  ; "), ("  call void @\"fastp::arch::escape::<u64>", "  ; "), ("  %0 = getelementptr inbounds nuw i64, ptr %x.0, i64 %x.1", "  %f = sub i64 %x.1, 1\n  %0 = getelementptr inbounds nuw i64, ptr %x.0, i64 %f")].all fun e => (seeded t e.1 e.2).any (!peerOk ·)

end NistP.Small.Cpu
