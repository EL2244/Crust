import NistP.Read.Stage
/-! # The parser under `reading`: programs written by hand, and texts that it refuses -/
namespace PQ.Witness.Read
open NistP.Edge

def sum : List String := ["#include <stdint.h>\nuint64_t fastpq_f(uint64_t a) { ret", "urn a + 0x10; } // the pieces are joined\n"]
def sumProgram : Program := ⟨[("fastpq_f", ⟨1, 1, .ret (.bin .add ⟨64, false, true⟩ (.get 0) (.num 16))⟩)], []⟩
c_read sum_read "" sum sumProgram
def table : List String := ["static const struct { unsigned char a; short b[2]; } t = {1, {-2}};\nlong fastpq_f(void) { return t.b[1]; }\n"]
def tableProgram : Program :=
  ⟨[("fastpq_f", ⟨0, 0, .ret (.cast ⟨16, true, false⟩ ⟨64, true, false⟩ (.load 2 (.step 2 ⟨32, true, false⟩ (.narrow (.step 1 ⟨64, false, true⟩ (.glob 0) (.num 2)) (.num 4)) (.num 1))))⟩)],
   [(2, [.val 1 (.int 1), .pad 1, .val 2 (.int 65534), .val 2 (.int 0)])]⟩
c_read table_read "" table tableProgram
def named : List String := ["unsigned long fastpq_f(int a) { return a; }\n"]
def namedProgram : Program := ⟨[("fastpq_f", ⟨1, 1, .ret (.cast ⟨32, true, false⟩ ⟨64, false, true⟩ (.get 0))⟩)], []⟩
c_read named_read "narrow:b narrow:a" named namedProgram
def words : List String := ["typedef long int g(void);\nlong fastpq_f(void) { return sizeof(short unsigned int); }\nstatic g *const p = fastpq_f;\n"]
def wordsProgram : Program := ⟨[("fastpq_f", ⟨0, 0, .ret (.num 2)⟩)], [(8, [.val 8 (.fn "fastpq_f")])]⟩
c_read words_read "" words wordsProgram

/-- A declarator at the bound of its loop -/
def stars : List String := ["void fastpq_f(int ********************************p) {}\n"]
c_read stars_refused "" stars
/-- Nesting beyond the bound -/
def deep : List String := ["unsigned long fastpq_f(void) { return ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))); }\n"]
c_read deep_refused "" deep
/-- A result that depends on the order of evaluation -/
def order : List String := ["unsigned long fastpq_f(unsigned long a) { return a++ + a; }\n"]
c_read order_refused "" order
/-- A narrow parameter of an exported function -/
def narrow : List String := ["unsigned long fastpq_f(int a) { return a; }\n"]
c_read narrow_refused "" narrow
/-- A trigraph -/
def trigraph : List String := ["unsigned long fastpq_f(void) ??< return 1; }\n"]
c_read trigraph_refused "" trigraph
/-- A comment that does not end -/
def comment : List String := ["unsigned long fastpq_f(void) { return 1; } /*\n"]
c_read comment_refused "" comment
/-- A directive other than #include -/
def directive : List String := ["#define A 1\n"]
c_read directive_refused "" directive
/-- A text that ends in a function -/
def cut : List String := ["unsigned long fastpq_f(void) { return 1;\n"]
c_read cut_refused "" cut
/-- An object that changes between calls -/
def changing : List String := ["static unsigned long a = 1;\n"]
c_read changing_refused "" changing
/-- A last line without its end -/
def unended : List String := ["unsigned long fastpq_f(void) { return 1; }"]
c_read unended_refused "" unended
/-- An initialiser for a local object with padding -/
def padded : List String := ["typedef struct { unsigned char a; long b; } s;\nlong fastpq_f(void) { s x = {1, 2}; return x.b; }\n"]
c_read padded_refused "" padded
/-- A cast to a structure with a stricter alignment -/
def aligned : List String := ["typedef struct { short a; } s;\ntypedef struct { long a; } t;\nlong fastpq_f(s *p) { return ((t *)p)->a; }\n"]
c_read aligned_refused "" aligned

open NistP.Read in
/-- Operations on which no short text depends. -/
def facts : List Bool := [
  (digitsOf 1203).toList.map (·.toNat) == [49, 50, 48, 51],
  ((arrayOf [1, 2, 3, 4]).tree.set 0 5).toList == [5, 2, 3, 4],
  (arrayOf [arrayOf [1, 2], arrayOf [], arrayOf [3]]).flatten.toList == [1, 2, 3],
  !((({} : NistP.Read.Std.HashMap NistP.Read.String Nat).insert "a" 1).erase "a").contains "a",
  Id.run (forIn (Range.mk 2 5) [] fun i l => pure (.yield (i :: l))) == [4, 3, 2]]
theorem facts_hold : facts.all id = true := by decide +kernel

end PQ.Witness.Read
