import NistP.Small.Rust.Mulx521
/-! # Controls: faults in the lowered text that the check of time refuses -/
namespace NistP.Small.Rust
open NistP.Edge

/-- Lines behind each line that begins with at -/
def seeded (at' lines : String) : String := "\n".intercalate ((x86.splitOn "\n").map fun l => if l.startsWith at' then l ++ "\n" ++ lines else l)
def byte (x : String) := s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = zext i8 %f1 to i64\n  %f3 = getelementptr i8, ptr %self, i64 %f2\n"
def leaks : List String := ["  %f4 = icmp eq i64 %f2, 0", "  %f4 = load i8, ptr %f3, align 1", "  call void @\"fastp::arch::prefetch_line\"(ptr %f3)", "  %f5 = and i64 %f2, 7\n  %f4 = lshr i64 255, %f5",
  "  %f4 = udiv i64 %f2, 3", "  %f5 = trunc i64 %f2 to i1\n  %f4 = select i1 %f5, i64 2, i64 3"]
def kept (x : String) := s!"  %f1 = alloca [8 x i8], align 8\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %f1, ptr align 1 {x}, i64 8, i1 false)"
def through (a n : ℕ) (t : String) := mulx521.passes 2 a n (mulx521.text 2 a n t)
/-- The calls end, and the check refuses them. -/
def caught (a n : ℕ) (t : String) := mulx521.ending 2 a n (mulx521.text 2 a n t) && !through a n t

/-- a comparison, an address, a prefetch, a count of a shift, a division or a choice that depends on d or k; copies of d, k, the digest or the shared secret
among the local objects, also where a later call takes their place; the public key, the point of ecdh and a digest of 66 bytes taken for secrets. The same lines on public bytes pass. -/
#control refused_time : ([(0, 0, "%d"), (1, 0, "%d"), (5, 0, "%d"), (2, 64, "%d"), (2, 64, "%k")].all (fun c =>
      through c.1 c.2.1 (seeded s!"  store ptr {c.2.2}, " (byte c.2.2)) && leaks.all (fun l => caught c.1 c.2.1 (seeded s!"  store ptr {c.2.2}, " (byte c.2.2 ++ l))) &&
        caught c.1 c.2.1 (seeded s!"  store ptr {c.2.2}, " (kept c.2.2)) && through c.1 c.2.1 (seeded s!"  store ptr {c.2.2}, " (kept "%self"))) &&
    leaks.all (fun l => through 0 0 (seeded "  store ptr %d, " (byte "%self" ++ l))) &&
    caught 1 0 ("\n".intercalate ((x86.splitOn "\n").map fun l => if (l.splitOn "::run\"(").length == 2 && l.endsWith " %shared, i64 noundef 66)" then l ++ "\n" ++ kept "%shared" else l)) &&
    (let t := (seeded "define internal void @\"<fastp::comb::Parameters>::digest_of" ("f0:\n" ++ kept "%digest.0" ++ "\n  br label %start")).replace
        "  %_7 = zext i8 %1 to i64\n  switch" "  %f9 = alloca [4096 x i8], align 8\n  %_7 = zext i8 %1 to i64\n  switch"
     caught 2 64 t && mulx521.passes 2 2 64 (mulx521.plain 2 2 64 t)) &&
    !mulx521.passes 2 0 0 (mulx521.text 2 0 0) (opens := false) && !mulx521.passes 2 1 0 (mulx521.text 2 1 0) (told := []) &&
    !mulx521.passes 2 2 66 (mulx521.text 2 2 66) (first := steadyFirst (mulx521.D 2) 2)) = true

end NistP.Small.Rust
