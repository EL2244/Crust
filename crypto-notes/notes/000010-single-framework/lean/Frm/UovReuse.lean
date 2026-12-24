import Frm.UovMain
namespace Frm.Oil
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Std Frm.Key Arith

section key
variable {K Key Pk Sa Vn U V J Pt In : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
/-- The scheme with the fixed key k. -/
def fix (S : Oil K Key Pk Sa Vn U V J) (k : Key) : Oil K Key Pk Sa Vn U V J := { S with gen := .pure k }
/-- **Key by key**: one simulator, which does not depend on the key, serves every key. -/
theorem oil_realizes_key {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) {col} (hc : S.Inv col) (P : Pol Pt) (n : Nat) {uY : List (J → K)}
    (hY : uY ≠ []) (k : Key) :
    Realizes 0 (ideal ((S.mayo col).prog K) P 0 uY (stdSrc ((S.fix k).alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n))
      (simStd ((S.mayo col).prog K) P Sum.inr some n (Mayo.sim K)) (((S.fix k).alg Pt In).res P true uY) :=
  oil_realizes (S := S.fix k) ⟨h.quad, h.lin, h.vanish⟩ hc P n hY

/-- Load slot 0, run it on m and on m', and return the two last values. -/
def twice {O HX HY Pb : Type} (i : Pt) (W : List Pt) (m m' : In) : Prog (Qu Pt In Nat HX) (Ans Pt Pb In O HY) (Option (O × O)) :=
  .ask (.inl (.approve (i, m, none))) fun _ => .ask (.inl (.approve (i, m', none))) fun _ =>
  .ask (.inr (.inr (.inl (.give i)))) fun _ => .ask (.inr (.inr (.inl (.new 0 W)))) fun _ =>
  .ask (.inr (.inr (.inl (.hand 0 i)))) fun _ => .ask (.inr (.inl (.hold i 0))) fun _ => .ask (.inr (.inl (.hold i 1))) fun _ =>
  .ask (.inr (.inl (.bind 0 m))) fun _ => .ask (.inr (.inl (.opn 0 m))) fun _ => .ask (.inr (.inl (.opn 0 m))) fun a =>
  .ask (.inr (.inl (.bind 0 m'))) fun _ => .ask (.inr (.inl (.opn 0 m'))) fun _ => .ask (.inr (.inl (.opn 0 m'))) fun a' =>
  .ret (match a, a' with | .inr (.inl (.val (some o))), .inr (.inl (.val (some o'))) => some (o, o') | _, _ => none)
/-- The ideal execution with the key k and one slot that may serve many inputs. -/
noncomputable def reusable (S : Oil K Key Pk Sa Vn U V J) (In : Type) (col : Key → V → J → U) (P : Pol Pt) (uY : List (J → K)) (k : Key) :=
  ideal { (S.mayo col).prog K (In := In) with once := false } P 0 uY
    (stdSrc ((S.fix k).alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr 1)
def record (S : Oil K Key Pk Sa Vn U V J) (k : Key) : MX Sa (J → V) V Key := (0, 0, 0, k)
theorem twice_run {S : Oil K Key Pk Sa Vn U V J} (col) {P : Pol Pt} {i : Pt} {W : List Pt} (hW : P.ok W) (hi : i ∈ W)
    (hc : P.cor i = false) {m m' : In} (ne : m ≠ m') (uY : List (J → K)) (k : Key) (g) :
    ((twice i W m m').out (S.reusable In col P uY k).sys).E g =
    ((S.mayo col).slot K (S.record k)).E fun x => (unif uY).E fun t => (unif uY).E fun t' =>
      g (some ((0, x.2.2.1 + app x.2.1 t), (0, x.2.2.1 + app x.2.1 t'))) := by
  have s : P.Signed false [(i, m', none), (i, m, none)] m := ⟨W, hW, i, hi, hc, .inl (by simp)⟩
  have s' : P.Signed false [(i, m', none), (i, m, none)] m' := ⟨W, hW, i, hi, hc, .inl (by simp)⟩
  have ne' := ne.symm
  unfold reusable record
  generalize e : (S.mayo col).slot K = D
  simp [-Prod.exists, twice, Prog.out, ideal, Res.sys, Proto.on, Res.par, oracle, exec, wrap, Prog.run, Prog.map, Prog.bind, stdSrc, inL, inR,
    HP.prog, read1, Prg.name, put, Cache.keep, Cache.val, Dist.map, ESt.Ready, pubs, s, s', hc, hi, ne, ne', alg, fix, Mayo.prog, lazy,
    look]
  rfl
end key

end Frm.Oil
