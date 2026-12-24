import LedgerRules.BuiltSlotArchive
import LedgerRules.PlainRunWords
/-! The built history slot for the active chain: the names that the proofs read. -/
/-- declares the namespace that the proofs on this slot open -/
theorem QuadSlotNames.LedgerRules.Criterion.here : True := trivial
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.ChainCircuits LedgerRules.BuiltQuadSlot LedgerRules.Priv LedgerRules.PassiveSlot
variable [Dm]
abbrev dx (P : Par) (two : Bool) (R : Nat) : Design := designQuad P two false Dm.d Dm.m R
abbrev StQuad (A : Type) := Win A × Ch A
abbrev mapWin {A B : Type} (f : A → B) := mapWinCh f
abbrev KP (P two R accts roles) := Play (dx P two R) accts roles
abbrev env {P two R accts roles} (p : KP P two R accts roles) := symEnv accts roles p.lt
abbrev acct {P two R accts roles} (p : KP P two R accts roles) (x : Term) : Option Acct := acctOf (dx P two R Term (symOps p.lt)) (env p) x
variable {W W' : Type} [DecidableEq W] [DecidableEq W']
def hGap_sound (o : Ops W) {P : Par} (two) (hP : P.Ok) (K) (ho : Gap.Ord o.lt) (hn : Safe.NumInj o)
    (hl : two = true → P.lag = 0) : ChainCircuits.Sound o P (hx P two K) := hQuad_sound o hP hl _ _ K ho hn (split_plain _ _)
theorem hGap_nat (P two K) : (hx P two K).Nat := hQuad_nat ..
theorem design_post (o : Ops W) (P two K) : PostLaw (dx P two K W o) := core_post o _ _ _ _
theorem design_wire (o : Ops W) (P two K) : Wire (dx P two K W o) := core_wire _ _ _ _ _ hQuad_doc
variable {o : Ops W} {o' : Ops W'} {f : W → W'} {P : Par}
theorem apply_nat (h : OH o o' f) (two K) (s : St W (StQuad W)) (b : Blk W) (ms : List W) :
    apply o' P (hx P two K) (mapSt f (mapWinCh f) s) (mapBlk f b) (ms.map f) = (apply o P (hx P two K) s b ms).map (mapSt f (mapWinCh f)) :=
  applyG_nat (H := hx P two K) h (mapWinCh f) (stepQd_nat h) (rootQuad_nat h) s b ms
theorem arch_nat (h : OH o o' f) (two K) (ch : List (Blk W)) : arch o' P (hx P two K) (ch.map (mapBlk f)) = ⟨mapSt f (mapWinCh f) (arch o P (hx P two K) ch).st,
    (arch o P (hx P two K) ch).leaves.map (·.map f), (arch o P (hx P two K) ch).views.map (mapV f), (arch o P (hx P two K) ch).ancs.map (mapAn f)⟩ :=
  archG_nat (H := hx P two K) h (mapWinCh f) (stepQd_nat h) (rootQuad_nat h) rfl ch
end LedgerRules.Criterion.ActiveSlot
