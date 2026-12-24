import LedgerRules.KeptProfileGames
import LedgerRules.LiveVirtualSlot
/-! The node under the kept profile: any words and hash (class I and more). -/
namespace LedgerRules.ChainCircuits.KeptProfile
open Safe List
variable {P : Par} {two cv em : Bool} {d m R : Nat} {cap : Option Nat} {nr : Nat} {full : Bool}
variable (P two R em cap nr full) in
/-- the finder of game g on hGap -/
def calls (g : Game) (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (nodeEK P (hGap P two R) em cap nr full W o))) : List (Safe.Call W) :=
  match run E (World.start (nodeEK P (hGap P two R) em cap nr full W o)) ms with
  | none => []
  | some w => callsAt E ms w (hGapsc o P two R) g
set_option maxHeartbeats 800000 in
/-- 20 games for any words and hash, up to the finder (.all gives MeetsAll); the nine of class I are among them -/
theorem any_hash (hP : P.Ok) (pv : P.Live) (hC : Fit P nr) (hl : two = true → P.lag = 0) (mde) (g)
    (hg : g ∉ [Game.reprove, .refork, .bump, .pay, .key, .refee, .agg, .delegAll, .order, .syncList]) [Flo P (hGap P two R)] :
    MeetsK (nodeEK P (hGap P two R) em cap nr full) mde g (calls P two em R cap nr full g) := fun W _ o E _ ev kn ms w r nc => by
  simp only [calls, r] at nc
  have ho := ord_of ev.ord; have law := hGap_sound o two hP R ho ev.num hl
  let N : Slot o P (hGap P two R) := .plain (hGap_sound o two hP R ho ev.num hl) (by rw [pv.vt]; rfl)
  have c : Cx o P _ := ⟨nc, ev.num, hP⟩
  have du := duties_hGap (R := R) (ok := nfIn N (callsAt E ms w (hGapsc o P two R) g)) hP pv hl ho ev.num
  have vp : VirtPub o P := virtPub_empty pv.vt
  have i := run_inv r
  have cl := Variants.KeptProfileNode.run_wf kn du.pub vp hP law r
  let L := (Variants.lvEK (e := nr) (full := full) (o := o) (P := P) (em := em) (Hs := hGap P two R) (low := fun _ => 0)).prof cap
  cases g
  case faithful => exact Variants.no_faithful L hP law i
  case stateless => exact Variants.no_stateless (X := kind P _ em cap nr full W o)
  case prune => exact Variants.KeptProfileNode.run_prune L hP hC.1 _ du.prune du.pub vp kn r
  case canon => exact Variants.KeptProfileNode.no_canon ev i
  case deleg => exact Variants.KeptProfileNode.no_deleg kn du.pub vp hP law i cl
  case sync => exact Variants.KeptProfileNode.no_sync L kn du.pub du.sync ev _ du.decl vp ⟨pv.dI, hC.2⟩ pv.n pv.win c i cl (Subset.refl _)
  case spend | burn | receive | survive | roadblock =>
    exact Variants.live_X L _ du.decl pv.n pv.win ev c r (by decide) (fun q => absurd q (by decide)) (Subset.refl _)
  case reprove | refork | bump | pay | key | refee | agg | delegAll | order | syncList => exact absurd (by decide) hg
  all_goals exact X.no_win (X := kind P _ em cap nr full W o) (N := N) like c (Subset.refl _) i ev mde _ (by decide)
theorem class_one [Flo P (hGap P two R)] (hP : P.Ok) (pv : P.Live) (hC : Fit P nr) (hl : two = true → P.lag = 0) (mde) (g : Game) (h : g.classI = true) :
    MeetsAll (nodeEK P (hGap P two R) em cap nr full) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (calls P two em R cap nr full g W o E ms).map fun a => .h a.1 a.2 :=
  (any_hash (R := R) hP pv hC hl mde g (by revert h; cases g <;> decide)).all
end LedgerRules.ChainCircuits.KeptProfile
#print axioms LedgerRules.ChainCircuits.KeptProfile.class_one
