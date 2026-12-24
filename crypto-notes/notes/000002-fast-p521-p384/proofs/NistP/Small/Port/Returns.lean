import NistP.Small.Port.Clears
import NistP.Small.Rust.Returns
/-! # On the portable machine the call returns what its one run on secrets gave (driver, check and soundness; the statement is Returns.Returned) -/
namespace NistP.Small.Port
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Llvm NistP.Small.Returns

/-- A run on secrets ends in END 1 and is not END 1 alone; one with an output counts as such.  Its output and status are noted as Returns.noting does. -/
def notes : String := s!"uint64_t fastp_clears(const uint64_t *program) \{
  int pc = 0;
  while ((program[pc] & 255) != END) pc += (program[pc] & 255) == SCAN ? 2 : 1;
  return pc > 0 && (program[pc] >> 8 & 255) == 1;
}
void fastp_note(uint64_t *W, const uint8_t *out, uint64_t n, uint64_t status) \{
  uint8_t made[136] = \{0};
  for (uint64_t i = 0; i < n; i++) made[i] = out[i];
  for (int i = 0; i < 17; i++) W[{Returns.notes + 2} + i] = packed(made + 8 * i);
  W[{Returns.notes}]++, W[{Returns.notes + 1}] = status;
}\n"
/-- words::run, with the notes behind a run on secrets; what it returns, if not 0, is 1. -/
def noting (P : Program) : Program := ⟨P.funcs.flatMap fun g =>
  if g.1.startsWith "@\"fastp::words::run::" then
    let run := calls (g.1 ++ " itself") ((List.range 15).map .get)
    let note (status : ℕ) := Code.seq (calls "fastp_note" [Llvm.W, .ite (.get 14) (at' (.get 12) (.get 13)) (k 0), .get 14, k status]) (.ret (k (1 - status)))
    [(g.1 ++ " itself", g.2), (g.1, ⟨15, 15, .ite (.ite (.get 14) (k 1) (calls "fastp_clears" [at' (.get 2) (.get 3)])) (.ite run (note 0) (note 1)) (.ret run)⟩)]
  else [g], P.data⟩
def noted (D : Dump) (curve programs : List ℕ) (pad skew a n objects : ℕ) : String := Returns.showing (Rust.caller D curve programs pad skew a n false objects) (cells D a) ++ notes

def routes (a : ℕ) : List (List Bool) := if a = 1 then ecdhPaths else if a = 5 then [[true, true], [true, false], [false]] else [[true], [false]]
def returnsOk (P : Program) (D : Dump) (T : Table) (jobs : List Job) (a n : ℕ) : Bool := let u := Returns.entry D a n
  unitsOk P T jobs && (Text.spanned (fun π => (pathFn (pathEnv P rules (jobs.map (·.sum)) u π) u 1000000).filter (Returns.leafOk (cells D a) π)) (routes a) 0 0 (fun _ => true) 9 []).isSome

theorem returns {P D T jobs a n} (c : returnsOk P D T jobs a n = true) (Y) : Returned P Y D a n := by
  simp only [returnsOk, Bool.and_eq_true, Option.isSome_iff_exists] at c
  obtain ⟨F, t, -, hs⟩ := units_sound c.1
  obtain ⟨g, e⟩ := c.2
  obtain ⟨-, -, φ, h, -⟩ := spanned_sound (F := F) (Q := fun x y => (∀ m args, P.Loaded m → Sym.Ins m (Returns.entry D a n).objs (Returns.entry D a n).params args x →
      ((Returns.entry D a n).params.zip args).Pairwise (PairOk (Returns.entry D a n)) → Edge.Call P Y (Returns.entry D a n).name args m ((Returns.entry D a n).Gives m args y)) ∧ Agree (cells D a) y)
    (fun π g x e o => by
      obtain ⟨e, k⟩ := Option.filter_eq_some_iff.1 e
      refine ⟨fun m args ld I pw => pathFn_sound t rules_ok (hs Y) e ld I pw fun z hz => ?_, leaf_sound k o⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hi
      simpa [List.getD_eq_getElem?_getD, p] using o i _ q) _ _ _ e
  exact fun m args x ld I pw => ⟨φ x, (h x nofun).1 m args ld I pw, (h x nofun).2⟩

theorem returns_ways {P D T jobs a n} (U : Units P T jobs) (c : Walks P rules (jobs.map (·.sum)) (Returns.entry D a n) (fans 0 0 (fun _ => true) fun w => Returns.leafOk (cells D a) w.π w.fn)) (Y) : Returned P Y D a n := by
  obtain ⟨F, t, -, hs⟩ := U.world
  exact fans_call t (hs Y) c (R := fun _ y => Agree (cells D a) y) fun w k x o => leaf_sound k o

end NistP.Small.Port
