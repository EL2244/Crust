import LedgerRules.ViewAggGame
import LedgerRules.TowerAggSize
/-! Game agg on bytes: the recursive view; the tower view up to 15 leaves. The 16-word clause is idle where the coalition writes any word. -/
namespace LedgerRules.ChainCircuits.Vw
open Safe List
variable {P : Par} {two cv em : Bool} {d m R : Nat}
theorem spQuad {W : Type} [DecidableEq W] {o : Ops W} (fam : Safe.Call W → Bool) (hf : ∀ rows vs, ∀ c ∈ fileW o P two vs ++ chkW o P d m rows, fam c = true) (L) :
    (∀ c, Sp L (chainC (hQuadAll o P two cv d m R) c) (chainC (hQuadCalls o P two cv d m R (L.filter fam)) c) (chainC (hQuadAll o P two cv d m R).core c)) ∧
    ∀ y, Sp L (witC (hQuadAll o P two cv d m R) y) (witC (hQuadCalls o P two cv d m R (L.filter fam)) y) (witC (hQuadAll o P two cv d m R).core y) :=
  have z : ∀ {a b : List (Safe.Call W)}, Sp L a b b := fun _ => rfl
  ⟨fun c => .app (.app z fun s => ite_eq_left fun _ q => mem_filter.2 ⟨s q, hf [] _ _ (mem_append_left _ q)⟩) z, fun y => by
    unfold witC; split
    · exact .app z (.app z fun s => ite_eq_left fun _ q => mem_filter.2 ⟨s q, hf _ [] _ (mem_append_right _ q)⟩)
    · exact z
    · exact z⟩
theorem sp_agg {W : Type} [DecidableEq W] {o : Ops W} {Hs} {Y : X.Ext o P Hs} (V : Variants.Lv Y) (w) {L} {a b c : SC o P Hs}
    (ch : ∀ x, Sp L (chainC a x) (chainC b x) (chainC c x)) (wt : ∀ y, Sp L (Y.wit a y) (Y.wit b y) (Y.wit c y)) :
    Sp L (Variants.aggAll w V a) (Variants.aggAll w V b) (Variants.aggAll w V c) :=
  .flat fun _ => .flat fun _ => .flat fun _ => .app (.app (.app (.app (.flat fun _ => ch _) (.flat wt)) (ch _)) (ch _)) fun _ => rfl
variable [Flo P (hQuad P two true d m R)] (net : UInt64) (chid pk : W4) (Kp : List U → W4) (h : P.QuadOk two true d m R) {E : Env W4} (ev : EnvOk (opsQuadK net chid pk Kp) E) {Q : W4 → Prop}
  (kn : Knows (opsQuadK net chid pk Kp) E Q) (mde : Mode)
include h ev kn
theorem agg_bytes {ms w} (r : run E (World.start (nodeC P (hQuad P two true d m R) em W4 (opsQuadK net chid pk Kp))) ms = some w) :
    let o := opsQuadK net chid pk Kp; let S := hQuadAll o P two true d m R; let cs := Variants.aggAll (X := kind P _ em _ o) w Variants.lvV
    let L := ((cs S).filter wfB).map fun c => lanesQuad pk c.1 c.2
    (∀ a ∈ L, ∀ b ∈ L, Kp a = Kp b → a = b) → (∀ a ∈ L, Kp a ≠ .z) → NC o.H (zero o) (cs S.core) → win mde E w .agg = false := fun i z nc =>
  have s := spQuad (cv := true) (R := R) wfB fun rows vs c q => (wfB_iff c).2 (slot_wf net chid pk Kp rows vs c q)
  aggQuad h ev (opsQuad_split net chid pk Kp h.ok) (nc_of_lanes net chid pk Kp (fun c q => (wfB_iff c).1 (mem_filter.1 q).2)
    (fun _ a _ b => i _ (mem_map_of_mem a) _ (mem_map_of_mem b)) fun _ a => z _ (mem_map_of_mem a)) r kn mde
    (sp_agg (Y := kind P _ em _ _) Variants.lvV w (s _).1 (s _).2 (Subset.refl _) ▸ nc)
theorem aggGap_bytes {ms w} (r : run E (World.start (node P (hQuad P two true d m R) em none W4 (opsQuadK net chid pk Kp))) ms = some w) :
    let o := opsQuadK net chid pk Kp; let S := hQuadAll o P two true d m R; let cs := Variants.aggAll (X := Nd.kind P _ em none _ o) w (Variants.lvV.prof none)
    let L := ((cs S).filter wfB).map fun c => lanesQuad pk c.1 c.2; let c := node P (hQuad P two true d m R) em none W4 o
    (∀ a ∈ L, ∀ b ∈ L, Kp a = Kp b → a = b) → (∀ a ∈ L, Kp a ≠ .z) → NC o.H (zero o) (cs S.core) →
    wonAgg (c := c) (fun k all => slim (c := c) E (c.docPack k) all || 15 < k.2.length) mde E w = false := fun i z nc =>
  have s := spQuad (cv := true) (R := R) wfB fun rows vs c q => (wfB_iff c).2 (slot_wf net chid pk Kp rows vs c q)
  have sp := opsQuad_split net chid pk Kp h.ok; have ho := ord_of ev.ord; have ⟨hl, hm, hw, _⟩ := hQuad_start h.start
  Variants.PartlessAgg.no_aggGap (N := slotQuad h ev sp (nc_of_lanes net chid pk Kp (fun c q => (wfB_iff c).1 (mem_filter.1 q).2)
    (fun _ a _ b => i _ (mem_map_of_mem a) _ (mem_map_of_mem b)) fun _ a => z _ (mem_map_of_mem a))) ev (hQuad_law _ h.ok hl d m R ho ev.num sp hm hw)
    (virtPub_empty h.live.vt) (hQuad_pub ..) (hQuad_sync (R := R) (d := d) (m := m) h.ok ho hl sp h.wid.2).kept.1 kn r
    ⟨(congrArg (NC _ _) (sp_agg (Y := Nd.kind P _ em none _ _) (Variants.lvV.prof none) w (s _).1 (s _).2 (Subset.refl _))).mpr nc, ev.num, h.ok⟩
end LedgerRules.ChainCircuits.Vw
#print axioms LedgerRules.ChainCircuits.Vw.agg_bytes
#print axioms LedgerRules.ChainCircuits.Vw.aggGap_bytes
