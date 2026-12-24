import NistP.Small.Across.Stand
import NistP.Small.Check.Prep
/-! # What stands for a machine while a writer of tables is checked -/
namespace NistP.Small.Across
variable [Paces]
open NistP.Edge

/-- The calls of the machine but END 1 alone are counted in W[22], and fastp_code is given their number. -/
def counter (symbol : String) : String := s!"int fastp_code(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t k);
int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *W) \{
  uint64_t k = W[22];
  if (program[0] != 256) W[22] = k + 1;
  return fastp_code(program, m, tables, in0, in1, out, k);
}\n"

/-- Call k: the words of fastp_piece k in the cells that are not kept.  PACE, unless it is free, has to be pace. -/
def piece (k : Nat) (r : Run) (free : List Nat) (pace : Nat) : Code :=
  .seq (demands r free) <| .seq (if free.contains 119 then .unset else must (.bin .eq u64 (word 1 119) (.num pace))) <|
  .scope 7 (.num (8 * (1 + memoryWords))) 8 <| .scope 8 (.num (8 * (1 + memoryWords))) 8 <| seqs (
    [.store 8 (at' 7 0) (calls "fastp_control" []), move 7 8 1 0 (8 * memoryWords), calls s!"fastp_piece{k}" [.get 7, .get 8]] ++
    (Text.spans (kept r free)).map (fun e => move 8 (8 * (1 + e.1)) 1 (8 * e.1) (8 * e.2)) ++ [move 1 0 8 8 (8 * memoryWords), .ret (.cast u64 i32 (word 8 0))])

/-- c; the loop around it ends a step of the executor. -/
def once (c : Code) : Code := .loop (.seq c .brk) .stop

/-- END 1 alone, on a memory that holds numbers. -/
def clean (r : Run) (free : List Nat) : Code := .seq (demands r free) <|
  .seq (seqs ((List.range (memoryWords / 64 + 1)).map fun j => once (seqs (((List.range' (64 * j) 64).filter (· < memoryWords)).map fun k => .seq (.cast u64 u64 (word 1 k)) (.load 1 (at' 1 (8 * k))))))) <|
  .seq (.fill (.get 1) (.num 0) (.num (8 * fieldAt))) (.ret (.num 0))

/-- The programs of comb i, each in the call of its number. -/
def pieces (D : Dump) (i : Nat) (free : List Nat) (pace : Nat) : Func :=
  ⟨7, 9, seqs (ifProgram [256] (clean (wipeRun D) free) ::
    (D.pieces i).zipIdx.map (fun x => .ite (.bin .eq u64 (.get 6) (.num x.2)) (ifProgram x.1.1 (piece x.2 (plain D x.1.1) free (Prep.paceAt pace x.2))) .unset) ++ [.stop])⟩

end NistP.Small.Across
