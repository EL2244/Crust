import Model.PE.OutK
import Model.AM.Defs
namespace E2E.AD
open Lean.Grind MM Fields Classical

def withC (R : Par) (C' : Id → Bool) : Par := { R with C := C' }
theorem addC_eq (R : Par) (i : Id) : R.addC i = withC R (upd R.C i true) := rfl
variable {R : Par} {C' : Id → Bool}
theorem wc_lst : (withC R C').lst = R.lst := rfl
theorem wc_stop : (withC R C').stop = R.stop := rfl
theorem wc_kind : (withC R C').kind = R.kind := rfl
theorem wc_keeps : (withC R C').keeps = R.keeps := rfl
theorem wc_Form : (withC R C').Form = R.Form := rfl
theorem wc_test : (withC R C').test = R.test := rfl
theorem wc_task : (withC R C').task = R.task := rfl
theorem wc_D : (withC R C').D = R.D := rfl
theorem wc_S : (withC R C').S = R.S := rfl
theorem wc_kap : (withC R C').kap = R.kap := rfl
theorem wc_places : (withC R C').places = R.places := rfl
theorem wc_wtP : (withC R C').wt ptP = R.wt ptP := rfl
theorem wc_wtQ : (withC R C').wt ptQ = R.wt ptQ := rfl
theorem wc_rounded : (withC R C').rounded = R.rounded := rfl
theorem wc_pDraw : (withC R C').pDraw = R.pDraw := rfl
theorem wc_live : (withC R C').live = R.live := rfl
theorem wc_pDeal : (withC R C').pDeal = R.pDeal := rfl
theorem wc_onS : (withC R C').onS = R.onS := rfl
theorem wc_onW : (withC R C').onW = R.onW := rfl
theorem wc_onQ : (withC R C').onQ = R.onQ := rfl
theorem wc_zAt : (withC R C').zAt = R.zAt := rfl
theorem wc_xAt : (withC R C').xAt = R.xAt := rfl
theorem wc_xsP : (withC R C').xsP = R.xsP := rfl
theorem wc_opening : (withC R C').opening = R.opening := rfl
theorem wc_gives : (withC R C').gives = R.gives := by
  funext v j tr; unfold Par.gives; simp only [wc_opening, wc_onS, wc_zAt, wc_live, wc_task]
theorem wc_rowP {F : Type} [Field F] : (withC R C').rowP (F := F) = R.rowP := rfl
theorem wc_foldTerm : (withC R C').foldTerm = R.foldTerm := rfl
theorem wc_gateP : (withC R C').gateP = R.gateP := rfl
theorem wc_candP : (withC R C').candP = R.candP := rfl
theorem wc_lay (cs : List Common) : ((withC R C').lay cs).P = (R.lay cs).P ∧ ((withC R C').lay cs).Φ = (R.lay cs).Φ ∧
    ((withC R C').lay cs).γ = (R.lay cs).γ ∧ ((withC R C').lay cs).ς = (R.lay cs).ς ∧ ((withC R C').lay cs).γ1 = (R.lay cs).γ1 ∧
    ((withC R C').lay cs).C.uval = (R.lay cs).C.uval ∧ ((withC R C').lay cs).ncA = (R.lay cs).ncA ∧
    ((withC R C').lay cs).tdA = (R.lay cs).tdA := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem wc_sendP : (withC R C').sendP = R.sendP := by
  funext v j tr; unfold Par.sendP
  rw [wc_D, wc_S]
  simp only [wc_lay, wc_pDeal, wc_onS, wc_onW, wc_onQ, wc_gives, wc_places, wc_wtP, wc_wtQ,
    wc_rounded, wc_xsP, wc_rowP, wc_xAt, wc_pDraw, wc_foldTerm, wc_gateP]
  simp only [wc_task]
  all_goals rfl
theorem wc_outP : (withC R C').outP = R.outP := by
  funext cs b u; unfold Par.outP
  rw [wc_candP]
  simp only [wc_lay, wc_live, wc_kap]
  rw [wc_task]; rfl
theorem wc_sendKB : (withC R C').sendKB = R.sendKB := rfl
theorem wc_sendR : (withC R C').sendR = R.sendR := rfl
theorem wc_send : (withC R C').send = R.send := by
  funext v key j tr; unfold Par.send; rw [wc_sendP, wc_sendKB, wc_sendR]; rfl
theorem wc_zp : (withC R C').zp = R.zp := rfl
theorem wc_pair : (withC R C').pair = R.pair := rfl
theorem wc_plc : (withC R C').plc = R.plc := rfl
theorem wc_K : (withC R C').K = R.K := rfl
theorem wc_shP : (withC R C').shP = R.shP := rfl
theorem wc_shQ : (withC R C').shQ = R.shQ := rfl
theorem wc_pk : (withC R C').pk = R.pk := rfl
theorem wc_outK : (withC R C').outK = R.outK := by
  funext cs s u; exact PE.outK_congr (by rw [wc_zp]) (by rw [wc_plc]) s u
theorem wc_out : (withC R C').out = R.out := by
  funext v j tr; unfold Par.out; rw [wc_outK, wc_shP, wc_shQ, wc_kind, wc_outP, wc_onW, wc_onQ]; rfl
theorem wc_conv : (withC R C').conv = R.conv := rfl
theorem wc_newTags : (withC R C').newTags = R.newTags := rfl
theorem wc_k : (withC R C').k = R.k := rfl
theorem wc_f : (withC R C').f = R.f := rfl
theorem wc_C : (withC R C').C = C' := rfl
theorem wc_cand : (withC R C').cand = R.cand := by
  rfl
theorem wc_prs : (withC R C').prs = R.prs := by
  funext cs a; unfold Par.prs; rw [wc_live, wc_pair]; rfl

end E2E.AD
