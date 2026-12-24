import Moulin.JStep
import SpongeJoin.JStepH
/-! What depends on ML-KEM or on the pad in Moulin/JStep, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {pad : Tbl}
  {Ω : Pt → Big} {w : World Lang.Store} {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u L : Lim}
section
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Tuned Ω E pad)
  (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w s t b gs fs u)
include hR hE hp h
theorem step_xof (p : XQ) : Follows code room Rep W hW E pad Ω w s t b u L (.xof p) := follows_xof h p
theorem step_make (p : Id) (hu : (u.add (.make p)).le L) : Follows code room Rep W hW E pad Ω w s t b u L (.make p) := follows_make hR h hp p hu
theorem step_claim (p : Id) (ek : Octets) : Follows code room Rep W hW E pad Ω w s t b u L (.claim p ek) := follows_claim h p ek
theorem step_copy (n : Nat) (kg : Bool) (hu : (u.add (.copy n kg)).le L) : Follows code room Rep W hW E pad Ω w s t b u L (.copy n kg) :=
  follows_copy h n kg hu
theorem step_start (p e other x y inp coins) (hu : (u.add (.start p e other x y inp coins)).le L) :
    Follows code room Rep W hW E pad Ω w s t b u L (.start p e other x y inp coins) := follows_start hR hE hp h p e other x y inp coins hu
theorem step_call (n e inp msg) (hu : (u.add (.call n e inp msg)).le L) :
    Follows code room Rep W hW E pad Ω w s t b u L (.call n e inp msg) := follows_call hR hE hp h n e inp msg hu
end
end Threshold.Moulin.Ora
