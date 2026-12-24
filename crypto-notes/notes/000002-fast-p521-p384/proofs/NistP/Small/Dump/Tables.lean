import NistP.Small.Witness
import NistP.Small.Dump.All
/-! # The tables of G that fastp_init made, in the words of each field, and their residues -/
namespace NistP.Small.Dumps
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

written avx2384_img : List Isa.W := (imageOf (include_str "avx2384.img")).1
written avx2384_pub : List Isa.W := (imageOf (include_str "avx2384.pub")).1
written avx2521_img : List Isa.W := (imageOf (include_str "avx2521.img")).1
written avx2521_pub : List Isa.W := (imageOf (include_str "avx2521.pub")).1
written ifma128384_img : List Isa.W := (imageOf (include_str "ifma128384.img")).1
written ifma128384_pub : List Isa.W := (imageOf (include_str "ifma128384.pub")).1
written ifma128521_img : List Isa.W := (imageOf (include_str "ifma128521.img")).1
written ifma128521_pub : List Isa.W := (imageOf (include_str "ifma128521.pub")).1
written ifma384_img : List Isa.W := (imageOf (include_str "ifma384.img")).1
written ifma384_pub : List Isa.W := (imageOf (include_str "ifma384.pub")).1
written ifma521_img : List Isa.W := (imageOf (include_str "ifma521.img")).1
written ifma521_pub : List Isa.W := (imageOf (include_str "ifma521.pub")).1
written mulx384_img : List Isa.W := (imageOf (include_str "mulx384.img")).1
written mulx384_pub : List Isa.W := (imageOf (include_str "mulx384.pub")).1
written mulx521_img : List Isa.W := (imageOf (include_str "mulx521.img")).1
written mulx521_pub : List Isa.W := (imageOf (include_str "mulx521.pub")).1
written neon384_img : List Isa.W := (imageOf (include_str "neon384.img")).1
written neon384_pub : List Isa.W := (imageOf (include_str "neon384.pub")).1
written neon521_img : List Isa.W := (imageOf (include_str "neon521.img")).1
written neon521_pub : List Isa.W := (imageOf (include_str "neon521.pub")).1
written portable384_img : List Isa.W := (imageOf (include_str "portable384.img")).1
written portable384_pub : List Isa.W := (imageOf (include_str "portable384.pub")).1
written portable521_img : List Isa.W := (imageOf (include_str "portable521.img")).1
written portable521_pub : List Isa.W := (imageOf (include_str "portable521.pub")).1
written sve384_img : List Isa.W := (imageOf (include_str "sve384.img")).1
written sve384_pub : List Isa.W := (imageOf (include_str "sve384.pub")).1
written sve521_img : List Isa.W := (imageOf (include_str "sve521.img")).1
written sve521_pub : List Isa.W := (imageOf (include_str "sve521.pub")).1
written words384_img : List Isa.W := (imageOf (include_str "words384.img")).1
written words384_pub : List Isa.W := (imageOf (include_str "words384.pub")).1
written residues_avx2384_img : List ℕ := (imageOf (include_str "avx2384.img")).2
written residues_avx2384_pub : List ℕ := (imageOf (include_str "avx2384.pub")).2
written residues_avx2521_img : List ℕ := (imageOf (include_str "avx2521.img")).2
written residues_avx2521_pub : List ℕ := (imageOf (include_str "avx2521.pub")).2
written residues_ifma128521_img : List ℕ := (imageOf (include_str "ifma128521.img")).2
written residues_mulx384_img : List ℕ := (imageOf (include_str "mulx384.img")).2
written residues_mulx384_pub : List ℕ := (imageOf (include_str "mulx384.pub")).2
written residues_neon384_img : List ℕ := (imageOf (include_str "neon384.img")).2
written residues_neon521_img : List ℕ := (imageOf (include_str "neon521.img")).2
written residues_portable384_img : List ℕ := (imageOf (include_str "portable384.img")).2
written residues_portable521_img : List ℕ := (imageOf (include_str "portable521.img")).2

end NistP.Small.Dumps
