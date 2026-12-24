/-! # The macros that compilers define, as far as the texts ask for them -/
namespace NistP.Edge.C

def anyTarget : List String :=
  ["__SIZEOF_INT128__=16", "!__cplusplus", "!_WIN32", "!__CYGWIN__", "__has_builtin", "__has_attribute", "__has_feature", "!__has_feature(memory_sanitizer)", "__has_attribute(zero_call_used_regs)",
   "__has_attribute(no_stack_protector)", "__GCC_ASM_FLAG_OUTPUTS__", "!__BMI2__", "__LP64__", "!__ARM_FEATURE_SVE", "!__ARM_FEATURE_SVE2", "!__ARM_FEATURE_BTI_DEFAULT"]
def optimised : List String := ["__OPTIMIZE__"]
def unoptimised : List String := ["!__OPTIMIZE__"]
def gcc13 : List String := ["__GNUC__=13", "!__clang__", "!__has_builtin(__builtin_addcll)", "!__has_builtin(__builtin_subcll)"]
def gcc14 : List String := ["__GNUC__=14", "!__clang__", "__has_builtin(__builtin_addcll)", "__has_builtin(__builtin_subcll)"]
def clang : List String := ["__GNUC__=4", "__clang__", "__has_builtin(__builtin_addcll)", "__has_builtin(__builtin_subcll)"]
def x86 : List String := ["__x86_64__", "__SSE2__", "!__aarch64__", "!__AARCH64EL__", "!__ARM_NEON", "!__AVX__", "!__AVX10_1__", "!__AVX512F__", "!__AVX512VL__"]
def x86Avx512 : List String := ["__x86_64__", "__SSE2__", "!__aarch64__", "!__ARM_NEON", "__AVX__", "!__AVX10_1__", "__AVX512F__", "__AVX512VL__"]
def aarch64 : List String := ["!__x86_64__", "!__SSE2__", "__aarch64__", "__AARCH64EL__", "__ARM_NEON", "__CHAR_UNSIGNED__", "!__AVX__", "!__AVX10_1__", "!__AVX512F__", "!__AVX512VL__"]

/-- A set of switches by its name, or one switch. -/
def switchesOf (s : String) : List String :=
  ([("gcc13", gcc13), ("gcc14", gcc14), ("clang", clang), ("x86", x86), ("x86Avx512", x86Avx512), ("aarch64", aarch64),
    ("optimised", optimised), ("unoptimised", unoptimised)].lookup s).getD [s]

/-- `"gcc13 x86 optimised FASTP_HIDE"` -/
def switches (s : String) : List String := anyTarget ++ ((s.splitOn " ").filter (· != "")).flatMap switchesOf

/-- The name under which a file is included. -/
def fileName (path : String) : String :=
  match (path.splitOn "/").reverse with
  | f :: "include" :: r => if r.head?.all (["Edge", ".", ".."].contains ·) then s!"<{f}>" else f
  | f :: _ => f
  | [] => path

end NistP.Edge.C
