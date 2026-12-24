import ServiceJoin.KeylessGlueCheck
/-! The glue of hv, up, dv in the row forms of the service circuits, over any gate algebra. -/
namespace LedgerRules.ChainCircuits.Jn
open CompiledCircuits List LedgerRules.RecursiveRows CachedHistory
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (E : Nat → W4) (v : Vars W N B)
def unA (l t : N) (k : W) : W := A.H 1027 [A.n2 l t, k]
def sgA (l t : N) (k : W) : W := A.H 1028 [A.n2 l t, k]
def prA (p q : W) : W := A.H 1046 [p, q]
/-- hv: run j < 4 at o = 10 + 12 j (in, lo, be; l and x at o + 3), out at port j + 4; word 9 is 0 -/
def hvF (j : Nat) : W := let o := 10 + 12 * j; let h := sgA A (v.n (o+3)) (v.n 1) (v.w (10 + 12 * (j+4)))
  if j < 4 then A.sel (v.b o) (A.sel (v.b (o+3)) (prA A (sgA A (v.n (o+3)) (v.n o) (v.w o)) h) h) A.z else if j = 7 then v.w 9 else A.z
def hvK (j : Nat) : Ck × Chk W N B := let o := 10 + 12 * j; (.slot 2, .eqN (A.not (v.b (o+3))) (v.n (o+3)) (v.n o))
/-- up, slot at e: words u, key, key', v, p, q; numbers lo, te, lo', te'; bits keep, im, op, mg, ex, bn; path at e + 8 -/
def fA (e : Nat) (l t : N) (k : W) : W := A.Hb (v.b (e+3)) 1028 1027 [A.n2 l t, k]
def upK (e : Nat) : Cks W N B := let im := v.b (e+1); let op := v.b (e+2); let mg := v.b (e+3); let ex := v.b (e+4); let bn := v.b (e+5); let u := v.w e; let a := v.w (e+3); let p := v.w (e+4); let y := prA A p (v.w (e+5))
  [.isT op im, .isT ex im, .isT bn im, .eqW im (A.climb 1026 a (pth v (e+8) 8)) (v.w 3), .eqW op (fA A v e (v.n e) (v.n (e+1)) (v.w (e+1))) u, .eqW op (fA A v e (v.n (e+2)) (v.n (e+3)) (v.w (e+2))) a,
   .isT op (A.le (v.n (e+2)) (v.n (e+1))), .eqW (A.not mg) (v.w (e+1)) (v.w (e+2)), .eqW mg p u, .eqW mg (v.w (e+5)) a, .eqW ex p u, .eqW ex y a, .eqW bn p a, .eqW bn y u].map (.slot 3, ·)
def upO (i : Nat) : W := let e := 20 + 16 * i; let q := v.w (e+5)
  A.sel (v.b (e+5)) q (A.sel (v.b (e+4)) q (A.sel (v.b (e+2)) (fA A v e (v.n e) (v.n (e+3)) (A.sel (v.b (e+3)) (prA A (v.w (e+4)) q) (v.w (e+1)))) (A.sel (v.b (e+1)) (v.w (e+3)) (A.sel (v.b e) (v.w e) A.z))))
/-- registers of dv: lo, x, t; ka, L (in A: the leaf h1) -/
structure RgA (W N : Type) where
  (lo x t : N)
  (ka L : W)
def RgA.sel (b : B) (p q : RgA W N) : RgA W N := ⟨A.selN b p.lo q.lo, A.selN b p.x q.x, A.selN b p.t q.t, A.sel b p.ka q.ka, A.sel b p.L q.L⟩
def RgA.h1 (r : RgA W N) : W := sgA A r.x r.t r.L
def RgA.h2 (r : RgA W N) : W := unA A r.lo r.t r.ka
def RgA.vow (r : RgA W N) : W := prA A (r.h1 A) (r.h2 A)
def wkA (o : Nat) (r : RgA W N) : Nat → RgA W N
  | 0 => r
  | j+1 => let y := wkA o r j; { y with t := A.add y.t (A.bits [v.b (o+j)]), L := A.sel (v.b (o+j)) (A.H 1045 [A.H DomainTagNumber.fin [y.ka, A.n y.t], y.L]) y.L }
def foA (b : B) (a w : RgA W N) : RgA W N := { w with lo := A.selN b (A.selN (A.lt a.t w.lo) w.lo a.lo) w.lo, x := A.selN b a.x w.x, L := A.sel b (prA A a.L (w.h1 A)) w.L }
/-- lane at e: words leaf, ka, L; numbers lo, x, t; bits go, ld, lp, fo, wr; path at e + 5; steps from e + 16 -/
def ldA (e : Nat) : RgA W N := ⟨v.n e, v.n (e+1), v.n (e+2), v.w (e+1), v.w (e+2)⟩
def at_ (n i : Nat) : Nat := 20 + (n + 16) * i
/-- lane i: (set, A), B before its steps; number 9 is 1 -/
def inA (n : Nat) : Nat → (N × RgA W N) × RgA W N
  | 0 => ((A.cN 0, ⟨A.cN 0, A.cN 0, A.cN 0, A.z, A.z⟩), ldA v (at_ n 0))
  | i+1 => let y := inA n i; let s := foA A (v.b (at_ n i + 3)) y.1.2 (wkA A v (at_ n i + 16) y.2 n); let go := v.b (at_ n (i+1))
    ((A.selN go y.1.1 (v.n 9), RgA.sel A go y.1.2 { s with L := s.h1 A }), RgA.sel A go s (ldA v (at_ n (i+1))))
def mdA (n i : Nat) : RgA W N := wkA A v (at_ n i + 16) (inA A v n i).2 n
def enA (n i : Nat) : RgA W N := foA A (v.b (at_ n i + 3)) (inA A v n i).1.2 (mdA A v n i)
def dvT : W := A.sel (v.b 1) (cw A E 8) (v.w 6)
def dvK (n i : Nat) : Cks W N B := let e := at_ n i; let r := ldA v e; let a := (inA A v n i).1; let w := mdA A v n i; let fo := v.b (e+3)
  [.eqW (v.b (e+1)) (A.climb 1026 (A.sel (v.b (e+2)) (r.vow A) (r.h2 A)) (pth v (e+5) 8)) (dvT A E v), .eqN (A.not (v.b (e+1))) r.t r.lo, .isT A.tt (A.le r.x r.t),
   .eqN fo a.1 (v.n 9), .eqW fo a.2.ka w.ka, .isT fo (if i = 0 then A.tt else A.le a.2.x a.2.t)].map (.slot 4, ·)
def dvO (n i : Nat) : W := A.sel (v.b (at_ n i + 4)) ((enA A v n i).vow A) (v.w (at_ n i))
def pgA (f : Nat → W) : W := A.climb 1026 (fullA A f 3 0) (pth v 10 5)
end
variable (P : Par) (E : Nat → W4)
def hvR (n : Nat) : Rel Ck := ⟨fun A v => (.slot 0, .eqW A.tt (lfA A P v (v.w 4) n).2 (hsA A P v)) :: (.slot 0, .eqW A.tt (v.w 9) A.z) :: ((range 4).map (hvK A v) ++ (lfA A P v (v.w 4) n).1), fun _ v => v.w 0,
  fun A v => [A.H 1025 [v.w 4, hsA A P v, padA A E (fullA A (hvF A v) 3 0) 5], A.H 1042 (v.w 1 :: pws A v)]⟩
def upR : Rel Ck := ⟨fun A v => (.slot 11, .eqW A.tt (A.sel (v.b 2) A.z (A.sel (v.b 0) (v.w 2) (v.w 1))) (v.w 5)) :: (.slot 12, .eqW A.tt (pgA A v fun i => v.w (20 + 16 * i)) (dvT A E v)) ::
    (range 8).flatMap fun i => upK A v (20 + 16 * i), fun _ v => v.w 0, fun A v => [A.H 1025 [A.sel (v.b 1) (v.w 2) (v.w 4), v.w 2, pgA A v (upO A v)], crA A v 1, crA A v 4]⟩
def dvR (n : Nat) : Rel Ck := ⟨fun A v => (.slot 12, .eqW A.tt (pgA A v fun i => v.w (at_ n i)) (dvT A E v)) :: (.slot 0, .eqN A.tt (v.n 9) (A.cN 1)) :: (range 8).flatMap (dvK A E v n), fun _ v => v.w 0,
  fun A v => [A.H 1025 [A.sel (v.b 1) A.z (v.w 4), A.sel (v.b 1) A.z (v.w 5), pgA A v (dvO A v n)], crA A v 4]⟩
end LedgerRules.ChainCircuits.Jn
