import RecursiveGate.HonestCodewords
import RecursiveGate.HonestLogExec
import WideChildText.WideVerifierText
/-! The honest prover's trees at a wide shape. -/
namespace RecursiveGate.HonestCodewords
open LedgerRules.BackendDecider hiding Sp Tr
open RecursiveVerifier.NodeText (Sp)
open RecursiveVerifier.NodeText.WideChildren (Lq)
/-- rows of tree 0 from the table, 212 words a block -/
def rdW (R : Nat) (w : ByteArray) (a i : Nat) : U := let l := 2 ^ (8 - R); w64 w w.size (8 * (212 * (i / l) + a * l + i % l))
variable (s : Sp) (P : Ws) (ky : Nat → LedgerRules.ChainCircuits.W4) (rr : Nat → Ws) (sd g : Ws) (As : Nat)
/-- length of the message under the first of these trees -/
def dm : List Lq → Nat | [] => 2 ^ s.kk * kk s | u :: r => 2 ^ u.R * dm r
def fold (R n k : Nat) (x : Ws) (f : Nat → Nat → F) : Fs := let c := eq (tab R (e3 x)); tab k fun i => sum n fun a => c[a]! * f a i
def tF (R : Nat) (M : Fs) (j i : Nat) : U := let y := M.getD (j / 3 + 2 ^ R * i) 0; if j % 3 = 0 then y.a else if j % 3 = 1 then y.b else y.c
/-- tree l: W rows t of dimension k, the index word -/
def trG (n d W k m l : Nat) (t : Nat → Nat → U) : Tr := ⟨n, d, m, ky, fun c => let r := RecursiveGate.par W fun a => encC P (tab k (t a)) c m 0 1
  tab (2 ^ m) fun y => tab (W + 1) fun j => if j < W then (r.getD j #[]).getD y 0 else (l * 2 ^ 40 + (c * 2 ^ m + y)).toUInt64⟩
/-- g meets the columns of the pinned tree T on the first As places -/
def gW (T : Tr) : Bool := let q := s.mm + s.mq; let W := 3 * 2 ^ s.kk; let L := tab (As / 2 ^ T.m + 1) T.ch; let G := tab (As / 2 ^ q + 1) fun c => encC P (tab (kk s + s.r) (g.getD · 0)) c q 0 1
  let Z := tab (As / 2 ^ q + 1) fun c => tab W fun i => encC P (tab (s.r + 1) fun j => kq (sd.getD (2 * j) 0) (kpw (sd.getD (2 * j + 1) 0) i)) c q 0 1
  As ≤ s.t1 * 2 ^ s.d1 && (List.range As).all fun X => (G.getD (X / 2 ^ q) #[]).getD (X % 2 ^ q) 0 = xsum W fun i => kq (((Z.getD (X / 2 ^ q) #[]).getD i #[]).getD (X % 2 ^ q) 0) (((L.getD (X / 2 ^ T.m) #[]).getD (X % 2 ^ T.m) #[]).getD i 0)
/-- the trees from l on, for the message M; the test -/
def trs : List Lq → Nat → Fs → List Tr × Bool
  | [], l, M => let T := trG P ky s.t1 s.d1 (3 * 2 ^ s.kk) (kk s) (s.mh + s.mm) l (tF s.kk M); ([T], gW s P sd g As T)
  | u :: r, l, M => let y := trs r (l + 1) (fold u.R (2 ^ u.R) (dm s r) (rr l) fun a i => M.getD (a + 2 ^ u.R * i) 0)
    (trG P ky u.t u.d (3 * 2 ^ u.R) (dm s r) u.m l (tF u.R M) :: y.1, u.t * 2 ^ u.d + 2 ^ u.m ≤ P.size && y.2)
def wd0 (u : Lq) : Sp := { s with t0 := u.t * 2 ^ u.d + 2 ^ u.m, d0 := 0 }
/-- all trees of a proof for the rows t; rr = row coins of each level -/
def trW (u : Lq) (r : List Lq) (t : Nat → Nat → U) : List Tr × Bool := let P := pts (wd0 s u); let y := trs s P ky rr sd g As r 1 (fold u.R s.R (dm s r) (rr 0) fun a i => kf (t a i))
  (trG P ky u.t u.d s.R (dm s r) u.m 0 t :: y.1, P.size ≤ 2 ^ 24 && y.2)
end RecursiveGate.HonestCodewords
