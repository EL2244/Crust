import MoulinProg.OForm0
import MoulinProg.OKeep
import MoulinProg.OTests0
/-! What the messages of a phase read. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

/-- hd and the sizes. -/
structure HCtx (U : Setup) (P : SP) (hd sx : Vec) : Prop where
  par : Params (U.par P.hd) P.i hd
  ok : (U.par P.hd).Ok
  sorted : (U.par P.hd).places.Pairwise (· < ·)
  batch : P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).S
  room : outEnd (U.par P.hd) ≤ sx.size ∧ sx.size < 2 ^ 40 ∧ Bnd sx 256
/-- The keys, the share and the room at x. -/
structure FCtx (o : Ops) (U : Setup) (P : SP) (rid : Y) (hd sx ks : Vec) (x : Nat) : Prop extends HCtx U P hd sx where
  ks_ok : ks.size = 75040 ∧ Bnd ks 256
  free : outEnd (U.par P.hd) ≤ x ∧ x + 320000 ≤ sx.size
  share : P.share.Len (2944, 1280) ∧ W8 ks 46368 2944 P.share.sec.p ∧ W4 ks 69920 1280 P.share.sec.q
  pk : ∀ j ∈ (U.par P.hd).S, j ≠ P.i → pkAt ks j = P.pk j
  late : Has hd 480 (bytesOf rid) ∧ Priv o U P rid
variable {U : Setup} {P : SP} {hd sx : Vec}
theorem kitat_spec (c : HCtx U P hd sx) : j_kitat.Does O [] [hd] fun r _ => r = kitAt (U.par P.hd) := by
  have b := batch_places c.ok c.batch.1
  have sz := c.par.size
  have p5 := c.par.par.2.2.2.2.1
  vc_start
  vc
  omega
theorem extat_spec (c : HCtx U P hd sx) {n : Nat} (hn : n < 32) : j_extat.Does O [n] [hd] fun r _ => r = extAt (U.par P.hd) + 8 * xs (U.par P.hd) * n := by
  obtain ⟨b1, -, -, b4, -, b6, -⟩ := batch_places c.ok c.batch.1
  have sz := c.par.size
  have p5 := c.par.par.2.2.2.2.1
  have p7 := c.par.par.2.2.2.2.2.2.1
  have e : n * (80 + 480 * rd hd 7) = 8 * xs (U.par P.hd) * n := by rw [p7, Nat.mul_comm, xs]; congr 1; omega
  have l : 8 * xs (U.par P.hd) * n ≤ 8 * 7690 * 32 := Nat.mul_le_mul (by omega) (by omega)
  have l7 : rd hd 7 < 256 := c.par.bnd _
  vc_start
  vc
  omega
theorem HCtx.nums (c : HCtx U P hd sx) : rd hd 2 = P.i.val ∧ rd hd 3 = (P.at U).f ∧ rd hd 5 = P.hd.K ∧ rd hd 7 = (U.par P.hd).S.length ∧
    rd hd 10 = (U.par P.hd).S.idxOf P.i ∧ rd hd 10 < rd hd 7 ∧ rd hd 7 ≤ 128 ∧ 3 ≤ rd hd 7 ∧ 1 ≤ rd hd 3 ∧ rd hd 3 ≤ 63 ∧ rd hd 1 % 2 = 0 ∧
    (P.at U).G = (U.par P.hd).S ∧ (U.par P.hd).places.take (U.par P.hd).S.length = (U.par P.hd).S := by
  obtain ⟨p1, p2, p3, -, p5, -, p7, -, p10⟩ := c.par.par
  have hb := c.batch.1
  have g : (P.at U).G = (U.par P.hd).S ∧ (P.at U).f = (U.par P.hd).f := by simp [SP.at, hb]
  have x := (batch_places c.ok hb).2.2.2.2.2.1
  have i : (U.par P.hd).places.idxOf P.i = (U.par P.hd).S.idxOf P.i := by
    rw [Par.places, List.idxOf_append, if_pos c.batch.2]
  have l := List.idxOf_lt_length_of_mem c.batch.2
  have f1 := c.ok.f_pos
  have f2 := c.ok.f_le
  have s := c.ok.S_len
  unfold xs at x
  refine ⟨p2, p3.trans g.2.symm, p5, p7, p10.trans i, by omega, by omega, by omega, by omega, by omega, ?_, g.1, by simp [Par.places]⟩
  rw [p1, kindOf, show (U.par P.hd).kind = .batch from hb]
  dsimp only
  split <;> rfl
theorem HCtx.keep (c : HCtx U P hd sx) {sx' : Vec} (h : sx'.size = sx.size ∧ Bnd sx' 256) : HCtx U P hd sx' :=
  ⟨c.1, c.2, c.3, c.4, h.1 ▸ c.5.1, h.1 ▸ c.5.2.1, h.2⟩
theorem FCtx.keep {o : Ops} {rid : Y} {ks : Vec} {x : Nat} (c : FCtx o U P rid hd sx ks x) {sx' : Vec} (h : sx'.size = sx.size ∧ Bnd sx' 256) :
    FCtx o U P rid hd sx' ks x := ⟨c.toHCtx.keep h, c.ks_ok, ⟨c.free.1, h.1 ▸ c.free.2⟩, c.share, c.pk, c.late⟩
end Threshold.JPf
