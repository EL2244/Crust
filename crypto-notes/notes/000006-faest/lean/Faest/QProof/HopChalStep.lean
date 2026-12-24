import Faest.QProof.HopChalEv
import Faest.Proof.VoleCols
/-! The three resampling steps of one signature. -/
namespace Faest
open Prog hiding pure bind
namespace HC
variable {d : Nat} {C : Ctx}

def isT (t : Tag) (q : Query) : Bool := q.tag = t

theorem am_hash {t t' : Tag} (h : t' ≠ t) (i n) : (C.hash t' i n).AtMost (isT t) 0 := by
  have := atMost_ask (S := C.O) (p := isT t) ⟨t', i⟩
  rw [show isT t ⟨t', i⟩ = false by simp [isT, h]] at this
  exact this.map _
theorem nc_hash (t i n) : NoCoin (C.hash t i n) := fun _ => trivial

def Late (t : Tag) : Prop := t = .H21 ∨ t = .H22 ∨ t = .H23

theorem am_list {α β} {T : Query → Bool} {f : α → Prog C.O β} (h : ∀ x, (f x).AtMost T 0) (l) :
    (mapList f l).AtMost T 0 := by simpa using atMost_mapList (l := l) fun x _ => h x

theorem phD_atMost {t} (ht : Late t) (mu ivpre r) : (C.phD mu ivpre r).AtMost (isT t) 0 := by
  have n : ∀ t', t' = .H0 ∨ t' = .H1 ∨ t' = .H4 ∨ t' = .H5 → t' ≠ t := by
    rcases ht with rfl | rfl | rfl <;> rintro _ (rfl | rfl | rfl | rfl) <;> decide
  unfold Ctx.phD Ctx.ivUh Ctx.restR Ctx.hashComs Ctx.gatesReal Ctx.h5
  refine AtMost.bind (n := 0) (m := 0) (AtMost.bind (n := 0) (m := 0) (am_hash (n _ (by simp)) _ _)
    fun _ => AtMost.map ?_ _) fun _ => AtMost.bind (n := 0) (m := 0) (AtMost.bind (n := 0) (m := 0)
      (am_list (fun _ => am_hash (n _ (by simp)) _ _) _) fun _ => am_hash (n _ (by simp)) _ _) fun _ =>
      AtMost.map (am_list (fun _ => AtMost.bind (n := 0) (m := 0) (am_hash (n _ (by simp)) _ _) fun _ =>
        (am_hash (n _ (by simp)) _ _).map _) _) _
  unfold Ctx.uhash; split
  · trivial
  · exact am_hash (n _ (by simp)) _ _

theorem phD_noCoin (mu ivpre r) : NoCoin (C.phD mu ivpre r) := by
  unfold Ctx.phD Ctx.ivUh Ctx.restR Ctx.hashComs Ctx.gatesReal Ctx.h5
  refine NoCoin.bind ((nc_hash _ _ _).bind fun _ => NoCoin.bind ?_ fun _ => trivial) fun _ =>
    NoCoin.bind ((noCoin_mapList (fun _ => nc_hash _ _ _) _).bind fun _ => nc_hash _ _ _) fun _ =>
      (noCoin_mapList (fun _ => (nc_hash _ _ _).bind fun _ => (nc_hash _ _ _).bind fun _ => noCoin_pure _) _).bind
        fun _ => noCoin_pure _
  unfold Ctx.uhash; split
  · trivial
  · exact nc_hash _ _ _

def muOf (H : Fn C.P.M) (pk : PK C.P) (msg : Bits) : C.Mu := (H ⟨.H20, C.z0 pk msg⟩).setWidth _
def xOf (H : Fn C.P.M) (pk : PK C.P) (msg : Bits) (ω : BitVec 128 × C.Key) : C.Mu × Ctx.PhA C :=
  (muOf H pk msg, val H (C.phD (muOf H pk msg) ω.1 ω.2))

theorem ev_pA (H pk msg f) : (C.pA pk msg).ev H f = avg fun ω => f (xOf H pk msg ω) := by
  unfold Ctx.pA
  rw [avg_prod]
  simp only [ev_bind, Ctx.ev_hash, ev_bits, ev_noCoin (phD_noCoin _ _ _), ev_pure]
  rfl

theorem xOf_mix {t LT} (ht : Late t) (hT : ∀ x ∈ LT, isT t x = true) (B H pk msg ω) :
    xOf (C := C) (mix LT B H) pk msg ω = xOf B pk msg ω := by
  have : muOf (mix LT B H) pk msg = muOf B pk msg := by
    unfold muOf; rw [mix_off hT]; rcases ht with rfl | rfl | rfl <;> rfl
  unfold xOf; rw [this, val_agree (phD_atMost ht _ _ _) (mix_off hT B H)]

theorem val_phD (H : Fn C.P.M) (mu ivpre r) : ∃ iv uh com hs,
    iv = (H ⟨.H4, C.zH4 ivpre mu⟩).setWidth 128 ∧ uh = val H (C.uhash iv) ∧
    com = val H (C.hashComs ((C.leaves uh iv (C.fullKeys iv r)).map (·.map (·.2)))) ∧
    hs = val H (C.gatesReal iv ((C.g1PreOf r iv uh).u.setWidth _) (C.labels (C.g1PreOf r iv uh).Y).zipIdx) ∧
    val H (C.phD mu ivpre r) = C.mkD ivpre r iv uh com hs := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  unfold Ctx.phD Ctx.ivUh Ctx.restR
  simp only [val_bind]; rfl

theorem ev_rd (b q) (H : Fn C.P.M) (f) : (C.rd b q).ev H f =
    if b then avg fun a => f (a, [(q, a)]) else f (H q, []) := by
  unfold Ctx.rd; cases b
  · rfl
  · simp only [ite_true, ev_bind, ev_bits, ev_pure]

theorem ev_gr (b pt fuel ctr) (H : Fn C.P.M) (f) : (C.gr b pt fuel ctr).ev H f =
    if b then (C.sampleUntil fuel).ev H fun l => f (l, C.wl pt ctr l)
    else (C.readUntil pt fuel ctr).ev H fun l => f (l, []) := by
  unfold Ctx.gr; cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, ev_bind, ev_pure]

section
variable (k : C.Key) (pk : PK C.P) (msg : Bits) (s : C.Log)
  (K : Option Bits → C.Log → Fn C.P.M → QState d → Rat)

def Z (x : C.Mu × Ctx.PhA C) (a1 a2 : C.Ans) (l : List C.Ans) : Fn C.P.M → QState d → Rat :=
  K (C.outP k pk msg s x a1 a2 l).1 (C.outP k pk msg s x a1 a2 l).2

/-- The value from the grinding loop on: reads from `H`, earlier writes `w`. -/
noncomputable def V3 (b3 : Bool) (x : C.Mu × Ctx.PhA C) (a1 a2 : C.Ans) (w : Cache C.P.M) (H : Fn C.P.M)
    (ψ : QState d) : Rat :=
  (C.gr b3 (C.pt3 k pk x a2) (2 ^ 32) 0).ev H fun y => Z k pk msg s K x a1 a2 y.1 (wr w (wr y.2 H)) ψ
noncomputable def V2 (b2 b3 : Bool) (x : C.Mu × Ctx.PhA C) (a1 : C.Ans) (w : Cache C.P.M) (H : Fn C.P.M)
    (ψ : QState d) : Rat :=
  (C.rd b2 (C.pt2 k pk x a1)).ev H fun y => V3 k pk msg s K b3 x a1 y.1 (w ++ y.2) H ψ
noncomputable def V1 (b1 b2 b3 : Bool) (x : C.Mu × Ctx.PhA C) (H : Fn C.P.M) (ψ : QState d) : Rat :=
  (C.rd b1 (C.pt1 k pk x)).ev H fun y => V2 k pk msg s K b2 b3 x y.1 y.2 H ψ

theorem ev_sgn (b1 b2 b3) (H : Fn C.P.M) (ψ : QState d) :
    ((C.sgn b1 b2 b3 k pk msg s).ev H fun r => K r.1 r.2.1 (wr r.2.2 H) ψ) =
      avg fun ω => V1 k pk msg s K b1 b2 b3 (xOf H pk msg ω) H ψ := by
  unfold Ctx.sgn V1 V2 V3 Z
  simp only [ev_bind, ev_pA, ev_pure, wr_append]

variable {K} (hK : ∀ r s H, QF (K r s H))
include hK
theorem qf3 (b3 x a1 a2 w H) : QF (V3 k pk msg s K b3 x a1 a2 w H) := QF.ev _ _ fun _ => hK _ _ _
theorem qf2 (b2 b3 x a1 w H) : QF (V2 k pk msg s K b2 b3 x a1 w H) :=
  QF.ev _ _ fun _ => qf3 k pk msg s hK _ _ _ _ _ _
theorem qf1 (b1 b2 b3 x H) : QF (V1 k pk msg s K b1 b2 b3 x H) :=
  QF.ev _ _ fun _ => qf2 k pk msg s hK _ _ _ _ _ _
end

end HC
end Faest
