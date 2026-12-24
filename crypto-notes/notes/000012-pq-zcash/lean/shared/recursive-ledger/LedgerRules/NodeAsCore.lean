import LedgerRules.NodeCore
import LedgerRules.LikeCoreLaws
import LedgerRules.LikeProfileGames
/-! The node is a core like the design's: what it owes integrity, liveness and the closure games. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.Key List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U} {ar : List (Blk W) → Arch W (Hs.S W)}
  {Q : W → Prop} {E : Env W}
variable (o P em Hs low ar) in
def extV : Ext o P Hs := let c := coreV o P em Hs low ar
  { extS o P Hs low ar with apply := c.apply, claims := c.claims }
theorem extV_core : coreX (extV o P em Hs low ar) = coreV o P em Hs low ar := rfl
theorem appV {s b r} (h : (extV o P em Hs low ar).apply s b = some r) : Blk.pass o P em b = true ∧ (extS o P Hs low ar).apply s b = some r :=
  Option.ite_none_right_eq_some.1 h
theorem appV' {s b} (h : Blk.pass o P em b = true) : (extV o P em Hs low ar).apply s b = (extS o P Hs low ar).apply s b := if_pos h
theorem likeV (a : Faithful o P Hs ar) : Like (extV o P em Hs low ar) := have l := likeS (low := low) a
  ⟨l.ar, l.chs, fun h => l.apply (appV h).2, l.moves, l.sign, fun c L h => l.wd c L (appV h).2⟩
theorem wireV (h : Wire (coreS o P Hs low ar)) : Wire (coreV o P em Hs low ar) := h
theorem cl_no (z : Q (zero o)) : (dFact (noFact o P)).Cl Q := by
  unfold noFact dFact; cl_simp
  refine ⟨⟨z, z, z, z, z⟩, fun g m => ?_⟩
  cases eq_of_mem_replicate m; exact ⟨z, z⟩
theorem claimsV (z : Q (zero o)) {k} (a : ClFacts (c := coreS o P Hs low ar) Q ((coreS o P Hs low ar).claims k).1) :
    ClFacts (c := coreV o P em Hs low ar) Q ((coreV o P em Hs low ar).claims k).1 :=
  fun f m => (mem_ite m).elim (a f) fun m => mem_singleton.1 m ▸ cl_no z
theorem dutyV (z : Q (zero o)) (D : Duty (coreS o P Hs low ar) E Q) : Duty (coreV o P em Hs low ar) E Q :=
  { D with
    claims := fun k a => claimsV z (D.claims k a)
    prove := fun _ k _ _ _ _ _ _ t _ a b p q r e => have u := D.prove _ k _ _ _ _ _ _ t _ a b p q r e; ⟨u.1, steps% u.2.1, u.2.2⟩ }
theorem sealV {O} (h : Open o P Hs Q) (hv : P.vt.on = false) (S : Seal (coreAt o P Hs low ar) E Q O) : Seal (coreV o P em Hs low ar) E Q O :=
  have V := sealS h hv S
  have s := fun {k} => cl_S (k := k) h; have c := fun {ch} => chainS (low := low) (ar := ar) (ch := ch) h
  have md := fun {x τ} => madeK (E := E) (X := extV o P em Hs low ar) (x := x) (τ := τ)
  { V with
    made := fun x τ m => S.made _ τ (md m), claims := fun k a => claimsV h.z (V.claims k a)
    prove := fun x τ dk _ _ _ _ co _ m q a b r e => have u := S.prove _ τ dk _ _ _ _ co _ (md m) q a (c b) (fun k m => s.1 (r k m)) e
      ⟨s.2 u.1, steps% u.2.1, u.2.2⟩
    shown := fun x τ m q g s => have u := S.shown _ τ (md m) q g s; ⟨u.1, u.2.1, fun _ f d a => u.2.2 _ f d (c a)⟩
    steps := fun _ _ _ _ _ => nofun, store := fun _ a => steps% (S.store _ (c a)) }
end LedgerRules.Safe.X
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (coreX extS extV appV appV')
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {em : Bool} {Hs : Hist} {low : W → U}
theorem pass_nil : Blk.pass o P em [] = true := by simp [Blk.pass, Blk.sorted, rises]
theorem pass_one (y) : Blk.pass o P em [[y]] = true := by simp [Blk.pass, Blk.sorted, Pack.ids, rises]
theorem door_one (y) : Pack.door o P em [y] = true := by simp [Pack.door, Doc.sortOn]
def lvV : Lv (extV o P em Hs low (arch o P Hs)) := let L := lvS (o := o) (P := P) (Hs := Hs) (low := low)
  { pk := id, emb := .v, embW := id, keys _ := [], like := Safe.X.likeV (Safe.X.arch_faithful o P Hs), ar := rfl, txs _ := rfl
    mk1 := L.mk1, inv := @L.inv, wit := L.wit, sign := L.sign, few := L.few, agg := @L.agg
    mk0 ch := ⟨(L.mk0 ch).1, fun _ _ h => (appV' ((congrArg _ (L.mk0 ch).1).trans pass_nil)).trans ((L.mk0 ch).2 _ _ h)⟩
    again a h := (appV' (appV a).1).trans (L.again (appV a).2 h)
    goes := fun hP _ ch _ _ _ _ _ _ _ _ _ _ _ ss co tab ok h e eb pv hR nd sg fk ap => by
      obtain ⟨k, st, tb, fs, a, b, c, d, u, v⟩ := L.goes hP ss co tab ok h e eb pv hR nd sg fk ap
      have q : ((extV o P em Hs low (arch o P Hs)).claims k).1 = ((extS o P Hs low (arch o P Hs)).claims k).1 :=
        if_pos ((congrArg _ b).trans (door_one _))
      exact ⟨k, st, tb, fs, a, b, c, q ▸ d, (appV' ((congrArg _ ((L.mk1 ch ch k).1.trans (congrArg ([·]) b))).trans (pass_one _))).trans u, q ▸ v.1, v.2⟩ }
end LedgerRules.ChainCircuits.Variants
