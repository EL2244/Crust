import NistP.Small.Extra.PlainClaims.Units384
import NistP.Small.Extra.PlainFaults
/-! # Controls: the checks over the portable machine refuse multiples and the calls that verify with a fault -/
namespace NistP.Small.Extra.PlainClaimsFaults
open Isa NistP.Word Isa.Word NistP.Edge Text C384 Plain384 Plain384.Claims PlainFaults

def D := portable384
def lanes := (List.range T.length).map (fun i => (i, width T i, ms.getD i [])) ++ more
/-- Call a, on every k-th of its paths -/
def passes (a : ℕ) (k : ℕ) (f : String × String) : Bool :=
  let G := if a = 10 then form D 10 2 "own" "point" else if a = 11 then multiplesForm D 2 32 else claimForm D a (if a = 12 then 32 else 0)
  let P := asserting (faulty "public.h" f.1 f.2 (G.caller D image.head!))
  if a = 10 then Text.passes (plainSurvey (hunting 0 3) le (keyed lanes) (pickTable inlined T 0) jobs.2 D [(P, G, spelt (D.consts true) 2, Extra.given D 10 2, false, [])] []) else
  let E := if a = 11 then multiplesTrees (D.consts true) 2 32 else claimTrees (D.consts true) (params384.gx, params384.gy) a (if a = 12 then 32 else 0)
  let means := keyed (lanes ++ U384.more ++ ourLanes 192 6 (entered D) T.length ++ [(shortAt U.length, 36, [shortLane params384.n])])
  unitsOk P U (further true T.length) && Text.passes (verifySurvey (seeking T.length) le means (pickTable inlined' U 0) (shortSum 192 (shortAt U.length) :: (jobs.2 ++ further true T.length).map (·.sum)) D P G E
    (plainGiven D (if a = 11 then multiplesGiven D 2 32 else claimGiven D a (if a = 12 then 32 else 0))) (((Expect.paths (E.tree false unit)).zipIdx.filter (·.2 % k == 0)).map (·.1)))
def refused (a : ℕ) (k : ℕ) (f : String × String) : Bool :=
  let P (f : String × String) := faulty "public.h" f.1 f.2 ""
  !(P f).funcs.isEmpty && (P f).funcs != (P ("a", "a")).funcs && !passes a k f

/-- the texts as they are pass. -/
#control passing : [(10, 1), (11, 1), (12, 29), (13, 19)].all (fun (a, k) => passes a k ("a", "a")) = true

/-- another power, the point not copied, no zeros after a failure. -/
#control powers : [("(uint8_t)(1 << k % 8)", "(uint8_t)(2 << k % 8)"), ("memmove(multiples, point, size);", ""), ("memset(multiples, 0, size * (size_t)count);", "")].all (refused 10 1) = true

/-- one point for all shares, the start not taken off, no second way. -/
#control several : [("multiples + 2 * c->size * j, first_share", "multiples, first_share"), ("fastp_add(SLOT_AT(m, T1), SLOT_AT(m, T1), ((const extra *)e)->ahead);", ""),
    ("is_zero(SLOT_AT(m, T3)) ? fastp_verify(storage, w, multiples, digest, length, signature) : compare(c, m)", "compare(c, m)")].all (refused 11 1) = true

/-- an odd point, scalars exchanged, the pair not checked, its size not checked. -/
#control even : [("even[67] = {2}", "even[67] = {3}"), ("point, R, k1, k2) == SAME", "point, R, k2, k1) == SAME"), ("if (!is_zero(off)) return 3;", ""), ("if (!under(a, power)) return 3;", "")].all (refused 12 29) = true

/-- no range, no sign, A for R, the wrong point that has grown, the last comparison with A. -/
#control claims : [("if (!under(k, c->constants + SLOT * N)) return 1;", ""), ("  opposite(c, k2);\n", ""), ("share(c, e, m, R, SHARES + 1)", "share(c, e, m, A, SHARES + 1)"), ("grown ? R : A", "grown ? A : R"),
    ("set_point(c, m, T0, R);\n  if (equal_to", "set_point(c, m, T0, A);\n  if (equal_to")].all (refused 13 19) = true

end NistP.Small.Extra.PlainClaimsFaults
