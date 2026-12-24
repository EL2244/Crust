import LedgerRules.CoreGame
import LedgerRules.GameMeaning
/-! The recursive design meets the laws Wire and PostLaw; its standard dials are inside Params. -/
namespace LedgerRules.ChainCircuits.Laws
variable {W : Type}
abbrev Inj (f : α → Doc W) : Prop := ∀ a b, f a = f b ↔ a = b
theorem dl_iff {f : α → Doc W} (h : Inj f) : Inj (dl f)
  | [], [] => by simp
  | [], _ :: _ => by simp [dl, Doc.list]
  | _ :: _, [] => by simp [dl, Doc.list]
  | a :: r, b :: s => by have := dl_iff h r s; simp only [dl] at this; simp [dl, Doc.list, h a b, this]
theorem ws : Inj (Doc.ws (W := W)) := dl_iff (f := Doc.w) fun _ _ => by simp
theorem opt {α} (a b : Option α) : a.toList = b.toList ↔ a = b := by cases a <;> cases b <;> simp
theorem n : Inj (dn (W := W)) := fun a b => by simp [dn, Int.natCast_inj, UInt64.toNat_inj]
theorem b : Inj (db (W := W)) := fun a b => by cases a <;> cases b <;> simp [db]
theorem ns : Inj (dl (dn (W := W))) := dl_iff n
theorem bs : Inj (dl (db (W := W))) := dl_iff b
local macro "inj" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [Doc.list, Doc.tup, Doc.cons.injEq, Doc.w.injEq, Doc.n.injEq, Int.natCast_inj, List.cons.injEq, Prod.mk.injEq,
    and_true, true_and, ws _ _, n _ _, b _ _, ns _ _, bs _ _, opt, $l,*] <;> grind))
theorem path : Inj (dPath (W := W)) := dl_iff fun (_, _) (_, _) => by inj []
theorem row : Inj (dRow (W := W)) := fun (.mk ..) (.mk ..) => by inj [dRow, path _ _, Row.mk.injEq]
theorem rows : Inj (dl (dRow (W := W))) := dl_iff row
theorem link : Inj (dLink (W := W)) := fun (.mk ..) (.mk ..) => by inj [dLink, Link.mk.injEq]
theorem pos : Inj (dPos (W := W)) := fun (.mk ..) (.mk ..) => by inj [dPos, path _ _, row _ _, Pos.mk.injEq]
theorem vw : Inj (dVW (W := W)) := fun (.mk ..) (.mk ..) => by inj [dVW, dl_iff pos _ _, link _ _, rows _ _, VWit.mk.injEq]
theorem lw : Inj (dLW (W := W)) := fun (.mk ..) (.mk ..) => by inj [dLW, path _ _, LWit.mk.injEq]
theorem wit : Inj (dWit (W := W))
  | .v .., .v .. => by inj [dWit, dl_iff lw _ _, vw _ _, Wit.v.injEq]
  | .s (.mk ..), .s (.mk ..) => by inj [dWit, rows _ _, Wit.s.injEq, SWit.mk.injEq]
  | .d, .d => by simp
  | .v .., .s .. | .v .., .d | .s .., .v .. | .s .., .d | .d, .v .. | .d, .s .. => by simp [dWit, Doc.tup]
theorem gs : Inj (dl fun g : Bool × W × W => Doc.cons (db g.1) (.ws [g.2.1, g.2.2])) := dl_iff fun (_, _, _) (_, _, _) => by inj []
theorem fact : Inj (dFact (W := W))
  | .v (.mk ..), .v (.mk ..) => by inj [dFact, gs _ _, Fact.v.injEq, VPub.mk.injEq]
  | .s (.mk ..), .s (.mk ..) => by inj [dFact, Fact.s.injEq, SPub.mk.injEq]
  | .d .., .d .. => by inj [dFact, Fact.d.injEq]
  | .v .., .s .. | .v .., .d .. | .s .., .v .. | .s .., .d .. | .d .., .v .. | .d .., .s .. => by simp [dFact, Doc.tup]
theorem note : Inj (dNote (W := W)) := fun (.mk ..) (.mk ..) => by inj [dNote, Note.mk.injEq]
theorem hd : Inj (dHd (W := W)) := fun (.mk ..) (.mk ..) => by inj [dHd, Hd.mk.injEq]
theorem prs : Inj (dl fun g : W × W => Doc.ws [g.1, g.2]) := dl_iff fun (_, _) (_, _) => by inj []
theorem body : Inj (dBody (W := W)) := fun (.mk ..) (.mk ..) => by inj [dBody, hd _ _, prs _ _, Body.mk.injEq]
theorem ent : Inj (dEnt (W := W)) := fun (_, _, _) (_, _, _) => by inj [dEnt, body _ _]
theorem pack : Inj (dPack (W := W)) := fun x y => by rw [← dl_iff ent x y]; exact ⟨Doc.set.inj, congrArg _⟩
theorem fr : Inj (Fr.doc (W := W)) := dl_iff (f := fun x : Option W => Doc.ws x.toList) fun _ _ => by inj []
theorem ancs : Inj (dl fun y : Nat × W => Doc.cons (.n y.1) (.w y.2)) := dl_iff fun (_, _) (_, _) => by inj []
theorem st {f : X → Doc W} (h : Inj f) : Inj (dSt f) := fun (.mk ..) (.mk ..) => by inj [dSt, fr _ _, ancs _ _, h _ _, St.mk.injEq]
theorem act : Inj (dAct (W := W)) := fun (.mk ..) (.mk ..) => by inj [dAct, note _ _, rows _ _, Act.mk.injEq]
theorem fees : Inj (dl fun f : W × W × U × U => Doc.list [.w f.1, .w f.2.1, dn f.2.2.1, dn f.2.2.2]) :=
  dl_iff fun (_, _, _, _) (_, _, _, _) => by inj []
theorem cons {a c : Doc W} {r s} : Doc.list (a :: r) = Doc.list (c :: s) ↔ a = c ∧ Doc.list r = Doc.list s := by simp [Doc.list]
theorem cell : Inj (dCell (W := W)) := fun (.mk ..) (.mk ..) => by
  simp only [dCell, cons, fees _ _]; inj [dl_iff act _ _, Cell.mk.injEq]
theorem conds : Inj (dl fun c : Cond W => Doc.list [.n c.j, .n c.i, dLink c.lk, .ws c.as, dNote c.nt, .w c.th]) :=
  dl_iff fun (.mk ..) (.mk ..) => by inj [link _ _, note _ _, Cond.mk.injEq]
theorem sreq : Inj (dSReq (W := W)) := fun (.mk ..) (.mk ..) => by
  simp only [dSReq, cons, conds _ _]; inj [hd _ _, dl_iff cell _ _, SReq.mk.injEq]
theorem hx : Inj (dHX (W := W)) := fun (_, _, _) (_, _, _) => by inj [dHX]
theorem acts : Inj (dl fun a : Option (Act W × W × HX W) => dl (fun y => Doc.list [dAct y.1, .w y.2.1, dHX y.2.2]) a.toList) :=
  dl_iff fun _ _ => (dl_iff (fun (_, _, _) (_, _, _) => by inj [act _ _, hx _ _]) _ _).trans (opt _ _)
theorem draft : Inj (dDraft (W := W)) := fun (.mk ..) (.mk ..) => by
  simp only [dDraft, cons, acts _ _]; inj [hd _ _, Draft.mk.injEq]
theorem plan : Inj (dPlan (W := W)) := fun (.mk ..) (.mk ..) => by
  inj [dPlan, draft _ _, sreq _ _, dl_iff (dl_iff hx) _ _, link _ _, Plan.mk.injEq]
theorem hGapdoc (P two K) : Inj ((hGap P two K).doc (W := W)) := fun (.mk ..) (.mk ..) => by
  show Doc.list [.ws _, .ws _, .ws _, Fr.doc _, Fr.doc _] = Doc.list [.ws _, .ws _, .ws _, Fr.doc _, Fr.doc _] ↔ Win.mk .. = Win.mk ..
  inj [fr _ _, Win.mk.injEq]
end Laws
open Laws
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W))

theorem core_wire (h : Inj (Hs.doc (W := W))) : Wire (coreAt o P Hs low ar) :=
  ⟨fun a b => (note a b).1, fun a b => (body a b).1, fun a b => (pack a b).1, fun a b e => (dl_iff pack a b).1 (Doc.set.inj e), fun a b => (st h a b).1,
   fun a b => (fact a b).1, fun (.mk ..) (.mk ..) e => by cases (ws _ _).1 e; rfl, fun a b => (plan a b).1, fun a b => (sreq a b).1,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun a b => (wit a b).1,
   fun (_, _) (_, _) e => Prod.ext (Doc.w.inj (Doc.cons.inj e).1) ((lw _ _).1 (Doc.cons.inj e).2), fun _ _ _ _ _ => rfl⟩
theorem design_wire (two K) : Wire (design P two K W o) := core_wire o P _ _ _ (hGapdoc P two K)

private theorem unlift_then {a l r ls} (h : unlift o P a [l] = some r) : unlift o P a (l :: ls) = unlift o P r ls := by
  simp only [unlift] at h ⊢; split at h
  · next c => cases h; rw [ite_eq_left c]
  · cases h
/-- for any dials and any switches -/
theorem core_post : PostLaw (coreAt o P Hs low ar) := by
  rintro ⟨a, l⟩ t f hR (hp : postF o P (a, l) (t.map (·.1)) = some f)
  match t, hR, hp with
  | [(.v x, w)], hR, hp =>
    have r : (R o P Hs box (.v x) w).isSome := hR _ (.head _)
    match w, r with
    | .v ls y, r =>
      have e := hp; simp only [List.map, postF] at e; split at e; rotate_left; · cases e
      next c =>
      cases e
      refine ⟨.v (l :: ls) y, [], congrArg (Option.map _) hp, ?_, nofun⟩
      show R o P Hs box (.v { x with anc := a }) (.v (l :: ls) y) = some []
      simp only [R, unlift_then o P c] at r ⊢
      cases u : unlift o P x.anc ls <;> simp only [u, Option.bind] at r ⊢
      · cases r
      · split at r
        · next k => exact ite_eq_left k
        · cases r
  | [], _, hp | [(.s _, _)], _, hp | [(.d .., _)], _, hp => cases hp
  | (g, _) :: _ :: _, _, hp => cases g <;> cases hp
theorem design_post (two K) : PostLaw (design P two K W o) := core_post o P _ _ _

/-- Standard dials: a window with lag 511; or sets closing 512 blocks early. -/
def Par.stdLag : Par := { lag := 511, L := 0 }
def Par.stdTwo : Par := { lag := 0, L := 512 }
theorem stdLag_ok : Par.stdLag.Ok := by constructor <;> first | (intro _; rfl) | decide
theorem stdTwo_ok : Par.stdTwo.Ok := by constructor <;> first | (intro _; rfl) | decide
omit [DecidableEq W] in
theorem params_at (c : Core W) {lag early kept e : Nat} (h1 : c.E = 4096) (h2 : c.bound = (144, 8)) (h3 : c.lag = lag) (h4 : c.early = early)
    (h5 : c.wait = 0) (h6 : c.kept = kept) (h7 : c.keep = none) (h8 : c.maxActs = 4095) (h9 : c.maxMemo = 32768)
    (h10 : c.maxValue = 2100000000000000) (h11 : c.maxEpoch = e) :
    (lag = 512 → early = 0 → kept = 2 → e = 4101 → Params c = true) ∧
    (lag = 1 → early = 512 → kept = 3 → e = 8202 → Params c = true) := by
  unfold Params life
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  constructor <;> rintro rfl rfl rfl rfl <;> decide
/-- 4,100 reads a position at E = 4,096 -/
theorem std_params : Params (design .stdLag false 12300 W o) = true :=
  (params_at _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl rfl rfl rfl
theorem stdTwo_params : Params (design .stdTwo true 12300 W o) = true :=
  (params_at _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2 rfl rfl rfl rfl
/-- the default wallet signs a last index: win = 2 -/
def Par.stdWin : Par := { Par.stdLag with win := 2 }
theorem stdWin_ok : Par.stdWin.Ok := by constructor <;> first | (intro _; rfl) | decide
omit [DecidableEq W] in
theorem params_win (c : Core W) {lag early kept e : Nat} (h1 : c.E = 4096) (h2 : c.bound = (144, 8)) (h3 : c.lag = lag) (h4 : c.early = early)
    (h5 : c.wait = 0) (h6 : c.kept = kept) (h7 : c.keep = some 2) (h8 : c.maxActs = 4095) (h9 : c.maxMemo = 32768)
    (h10 : c.maxValue = 2100000000000000) (h11 : c.maxEpoch = e) :
    (lag = 512 → early = 0 → kept = 2 → e = 4101 → Params c = true) ∧
    (lag = 1 → early = 512 → kept = 3 → e = 8202 → Params c = true) := by
  unfold Params life
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  constructor <;> rintro rfl rfl rfl rfl <;> decide
theorem stdWin_params : Params (design .stdWin false 12300 W o) = true :=
  (params_win _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl rfl rfl rfl
/-- The standard dials: C = 4, no output folded into an action (own = false), empty slot, a window with lag 511, win = 2 -/
def Par.stdFour : Par := { Par.stdWin with C := 4, own := false }
theorem stdFour_ok : Par.stdFour.Ok := by constructor <;> first | (intro _; rfl) | decide
theorem stdFour_start (K) : start .stdFour (hGap .stdFour false K) = true := by simp only [start, hGap]; decide
theorem stdFour_params : Params (design .stdFour false 16400 W o) = true :=
  (params_win _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1 rfl rfl rfl rfl
#print axioms stdFour_params
#print axioms design_wire
#print axioms design_post
#print axioms std_params
#print axioms stdTwo_params
#print axioms stdLag_ok
end LedgerRules.ChainCircuits
