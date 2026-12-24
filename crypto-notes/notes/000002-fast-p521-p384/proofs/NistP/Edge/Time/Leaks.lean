import NistP.Edge.Include
import NistP.Edge.Time.Met
/-! # `Quiet` refuses each kind of leak, by its definition and not by the checker -/
namespace NistP.Edge.Time.Leaks

def text (body : String) : Program := cProgram "gcc13 x86 optimised" [("t.c", "#include <stdint.h>\n#include <string.h>\n" ++
  "static void f2(uint64_t *o) { o[0] = 1; }\nstatic void f3(uint64_t *o) { o[0] = 1; }\nvoid f1(uint64_t *o, const uint64_t *s) { " ++ body ++ " }\n")]

def shows (P : Program) (b : UInt8) : Option (List Event) :=
  match run P zeros 100 "f1" (arguments P [16, 16] []) ⟨#[], memory P b [16, 16], []⟩ with
  | some (.ok _, s) => if s.vars == #[] then some s.seen else none
  | _ => none

/-- Two runs on the same pointers end and show different traces, or a run calls outside the text. -/
def leaks (P : Program) : Bool :=
  (arguments P [16, 16] []).all (·.before (memory P 0 [16, 16]).size) && (P.funcs.lookup "f1").isSome &&
  match shows P 0, shows P 7 with
  | some a, some b => a != b || a.any fun | .call g _ => (P.funcs.lookup g).isNone | _ => false
  | _, _ => false

theorem size (P : Program) (b : UInt8) (l) : (memory P b l).size = (memory P 0 l).size := by simp [memory]

theorem not_quiet {P : Program} (h : leaks P = true) : ¬ Quiet P zeros "f1" [] [] := fun ⟨shown, q⟩ => by
  simp only [leaks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨a, -⟩, h⟩ := h
  have one (b : UInt8) (s) (e : shows P b = some s) : s = shown (memory P 0 [16, 16]).size (publicArgs [] (arguments P [16, 16] [])) ∧
      ∀ g x, Event.call g x ∈ s → (P.funcs.lookup g).isSome ∨ g ∈ ([] : List String) := by
    unfold shows at e
    split at e
    · rename_i v t r
      obtain ⟨vars, m', seen⟩ := t
      split at e
      · rename_i c
        cases (by simpa using c : vars = #[])
        cases e
        rw [← size P b]
        exact q _ _ v m' _ (memory_loaded P b _) (by rw [size]; exact a) (runs_iff.2 ⟨_, r⟩)
      · cases e
    · cases e
  split at h
  · rename_i s t hs ht
    simp only [Bool.or_eq_true, bne_iff_ne, List.any_eq_true] at h
    rcases h with h | ⟨e, he, h⟩
    · exact h ((one 0 s hs).1.trans (one 7 t ht).1.symm)
    · split at h
      · rename_i g x
        have := (one 0 s hs).2 g x he
        rcases this with c | c
        · rw [Option.isNone_iff_eq_none.1 h] at c; cases c
        · cases c
      · cases h
  · cases h

def bodies : List String := [
  "if (s[0] & 1) o[0] = 1; else o[0] = 1;",
  "o[0] = s[0] ? 1 : 2;",
  "o[0] = s[0] && s[1];",
  "for (uint64_t i = s[0] & 3; i; i--) o[0] = 1;",
  "o[0] = s[s[0] & 1];",
  "o[s[0] & 1] = 0;",
  "(void)s[s[0] & 1];",
  "__builtin_prefetch(s + (s[0] & 1));",
  "o[0] = (uint64_t)1 << (s[0] & 63);",
  "o[0] = s[1] >> (s[0] & 63);",
  "o[0] = s[0] / 3;",
  "o[0] = 7 % (s[0] | 1);",
  "o[0] = s[0] < 5;",
  "o[0] = s[0] == 0;",
  "o[0] = !s[0];",
  "o[0] = (uint64_t)__builtin_ctzll(s[0] | 8);",
  "o[0] = (uint64_t)__builtin_clzll(s[0] | 8);",
  "memcpy(o, s, s[0] & 7);",
  "memcpy(o, s + (s[0] & 1), 8);",
  "memset(o, 0, s[0] & 7);",
  "uint8_t *p = (uint8_t *)__builtin_alloca((s[0] & 7) + 1); p[0] = 1;",
  "static void (*const t[2])(uint64_t *) = {f2, f3}; t[s[0] & 1](o);",
  "o[0] = (uint64_t)memcmp(s, s + 1, 8);"]

/-- STATUS: none of 23 sample functions is `Quiet`, in one reading (gcc13 x86 optimised). They have a branch, an address, a length, a shift count, a division, a comparison, a count of zeros, the size of an object or a callee that depends on memory, or a call outside the text. -/
theorem all : ∀ b ∈ bodies, ¬ Quiet (text b) zeros "f1" [] [] :=
  fun b h => not_quiet (List.all_eq_true.1 (by native_decide : (bodies.all fun b => leaks (text b)) = true) b h)

/-- A text that the parser refuses is not quiet either. -/
example : ¬ Quiet ⟨[], []⟩ (fun _ _ m => some (.unset, m)) "f1" [] [] := fun ⟨_, q⟩ => by
  have := (q [] #[] .unset #[] [.call "f1" []] (by intro g d h; simp at h) (by simp) (runs_iff.2 ⟨1, rfl⟩)).2 "f1" [] (by simp)
  simp at this

end NistP.Edge.Time.Leaks
