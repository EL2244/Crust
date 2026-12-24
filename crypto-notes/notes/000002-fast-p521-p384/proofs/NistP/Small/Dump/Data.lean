import NistP.Small.Check.Tape
import NistP.Kernel.Written
/-! # The dumps, written out -/
namespace NistP.Small.Dumps

written compiled avx2384 : Dump := .parse (include_str "avx2384.txt")
written compiled avx2521 : Dump := .parse (include_str "avx2521.txt")
written compiled ifma128384 : Dump := .parse (include_str "ifma128384.txt")
written compiled ifma128521 : Dump := .parse (include_str "ifma128521.txt")
written compiled ifma384 : Dump := .parse (include_str "ifma384.txt")
written compiled ifma521 : Dump := .parse (include_str "ifma521.txt")
written compiled mulx384 : Dump := .parse (include_str "mulx384.txt")
written compiled mulx521 : Dump := .parse (include_str "mulx521.txt")
written compiled neon384 : Dump := .parse (include_str "neon384.txt")
written compiled neon521 : Dump := .parse (include_str "neon521.txt")
written compiled portable384 : Dump := .parse (include_str "portable384.txt")
written compiled portable521 : Dump := .parse (include_str "portable521.txt")
written compiled sve384 : Dump := .parse (include_str "sve384.txt")
written compiled sve521 : Dump := .parse (include_str "sve521.txt")
written compiled words384 : Dump := .parse (include_str "words384.txt")

end NistP.Small.Dumps
