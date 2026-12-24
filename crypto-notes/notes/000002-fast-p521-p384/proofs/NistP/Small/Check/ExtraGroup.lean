import NistP.Small.Check.ExtraText
import NistP.Small.Check.ExtraRoom
import NistP.Small.Check.BatchGroup
/-! # One group of claims as text: the driver and its inputs (part of the statements) -/
namespace NistP.Small.Extra
open Text Expect.Batch

def roomWords := 36096
def spareAt := 8263

/-- Behind the tables: nine words for each number of a claim, two for its random bytes, the numbers of the eight spare claims, and what the room holds. -/
def group (D : Dump) (c : Case) : Form :=
  let (s, a, count) := (D.form.size, 72 + D.words 0, c.count)
  ⟨"grouped", s!"grouping(&c, &e, &w, claims, random, in + {a + 56 * count})",
    [("claims", 6 * s * count, (List.range (6 * count)).map fun k => (s * k, a + 9 * (c.source (k / 6) (k % 6) - 2000), s)), ("random", 16 * count, [(0, a + 54 * count, 16 * count)])],
    "own", 0, 0, D.words 0, 56 * count + 432 + roomWords, 26 :: (List.range' 50 12).filter fun i => i != 56 || D.form.bits == 521⟩

/-- Number q of claim i is input 2000 + 6i + q, its random bytes are 3000 + i; number q of spare claim v is 4000 + 6v + q; 30 and 31 are the start of G's public comb. -/
def groupGiven (D : Dump) (c : Case) : List Given :=
  let (s, a, L, count) := (D.form.size, 72 + D.words 0, D.form.limbs, c.count)
  let start := 72 + (D.comb 0).at'.getD (D.comb 0).shape.count 0
  ((List.range (6 * count)).filter fun k => c.source (k / 6) (k % 6) == 2000 + k).flatMap (fun k => Dump.bytesGiven (a + 9 * k) (2000 + k) s) ++
    (List.range count).flatMap (fun i => Dump.bytesGiven (a + 54 * count + 2 * i) (3000 + i) 16) ++ (List.range 48).flatMap (fun k => Dump.bytesGiven (a + 56 * count + 9 * k) (4000 + k) s) ++
    [.elem 0 (List.range' start L) 30, .elem 0 (List.range' (start + L) L) 31]

/-- Lays the spare claims into the last words of what fastp_extend writes, fills the room, and calls. -/
def grouping (D : Dump) (count : Nat) : String :=
  let s := D.form.size
  s!"static int grouping(fastp_curve *c, fastp_extra *e, fastp_work *w, const uint8_t *claims, const uint8_t *random, const uint64_t *in) \{
  fastp_room r;
  for (int i = 0; i < 8; i++) \{
    uint8_t b[400] = \{0};
    for (int q = 0; q < 6; q++) unpack(b + {s} * q, in + 9 * (6 * i + q), {s});
    for (int k = 0; k < 50; k++) e->opaque[{spareAt} + 50 * i + k] = packed(b + 8 * k);
  }
  copy(r.opaque, in + 432, {roomWords});
  return fastp_group((const curve *)c, e, w, &r, claims, random, {count});
}\n"

/-- The driver: grouping stands before the call that uses it. -/
def groupCaller (D : Dump) (head : List Nat) (c : Case) : String :=
  ((group D c).caller D head).replace "static int call(const uint64_t *in, uint64_t *out) {" (grouping D c.count ++ "static int call(const uint64_t *in, uint64_t *out) {")

end NistP.Small.Extra
