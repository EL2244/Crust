import LedgerRules.StreamingNode
import LedgerRules.NodeAsCore
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key List
variable [Stream] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W}
variable (o P em Hs low ar) in
def extN : Ext o P Hs := let c := coreN o P em Hs low ar
  { extV o P em Hs low ar with ask := c.ask }
theorem extN_core : coreX (extN o P em Hs low ar) = coreN o P em Hs low ar := rfl
theorem likeN (a : Faithful o P Hs ar) : Like (extN o P em Hs low ar) := have l := likeV (em := em) (low := low) a
  ⟨l.ar, l.chs, l.apply, l.moves, l.sign, l.wd⟩
theorem wireN (h : Wire (coreV o P em Hs low ar)) : Wire (coreN o P em Hs low ar) := h
theorem cl_ask0 {q} : ((coreV o P em Hs low ar).docAsk q).Cl Q := cl_dl.2 fun _ _ => cl_n
theorem dutyN0
    (D : Duty (coreV o P em Hs low ar) E Q) : Duty (coreN o P em Hs low ar) E Q :=
  { D with
    prove := fun _ k _ _ _ _ _ _ t _ a b p q r e => have u := D.prove _ k _ _ _ _ _ _ t _ a b p q r e; ⟨u.1, steps% u.2.1, u.2.2⟩
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e }
theorem sealN {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreN o P em Hs low ar) E Q O :=
  have V := sealV (em := em) h hv S
  have s := fun {k} => cl_S (k := k) h; have c := fun {ch} => chainS (low := low) (ar := ar) (ch := ch) h
  have md := fun {x τ} => madeK (E := E) (X := extN o P em Hs low ar) (x := x) (τ := τ)
  { V with
    made := fun x τ m => S.made _ τ (md m)
    prove := fun x τ dk _ _ _ _ co _ m q a b r e => have u := S.prove _ τ dk _ _ _ _ co _ (md m) q a (c b) (fun k m => s.1 (r k m)) e
      ⟨s.2 u.1, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q g s => have u := S.shown _ τ (md m) q g s; ⟨u.1, u.2.1, fun _ f d a => u.2.2 _ f d (c a)⟩
    steps := fun _ _ _ _ _ => nofun
    store := fun _ a => steps% (S.store _ (c a))
    ask := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨cl_dl.2 fun _ _ => cl_n, cl_nil⟩
    serve := fun _ _ _ _ _ _ e => nomatch e }
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extN)
variable [Stream] {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U}
def lvN : Lv (extN o P em Hs low (arch o P Hs)) := let L := lvV (o := o) (P := P) (em := em) (Hs := Hs) (low := low)
  { pk := id, emb := .v, embW := id, keys _ := [], like := Safe.X.likeN (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 := L.mk1, inv := @L.inv, wit := L.wit, sign := L.sign, few := L.few, agg := @L.agg, mk0 := L.mk0, again := L.again, goes := @L.goes }
end LedgerRules.ChainCircuits.Variants
