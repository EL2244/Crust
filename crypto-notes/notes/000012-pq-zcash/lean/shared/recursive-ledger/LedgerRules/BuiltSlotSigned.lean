import LedgerRules.BuiltSlotLaws
import LedgerRules.AllGames
/-! Either order with cc signed (nodeHE) on the built slot, 16 standard settings. -/
namespace LedgerRules.ChainCircuits.SignedBuilt
open Safe SortingForm Variants.CoreGames
abbrev D (s : Sw) (full : Bool) : Design := @nodeHE endOrd s.par (hB s.par s.two 13 8 16384) true full
variable (s : Sw) (mde : Mode) (full : Bool)
theorem sm : s.par.maxN < 32768 := by obtain ⟨_ | _, _, _, _⟩ := s <;> exact (by decide : 4095 < 32768)
/-- all 30 games (delegAll with the full job), every order -/
theorem games (g) (a : g = .delegAll → full = true) : Meets (D s full) mde g := LedgerRules.Solo.meets fun _ _ _ _ _ t r =>
  have h := s.quadOk true 16384; let ⟨law, dl, dp, pl⟩ := duties_blt h t
  @terms_B endOrd _ _ (hB s.par s.two 13 8 16384) _ _ _ (sm s) h.ok h.live (open_blt (nv s.ok)) _ _ _ _ _ t law dl dp pl (sync_blt h t).ended
    (fun _ _ => ⟨DomainTagNumber.fin, _, .inr (by decide), rfl⟩) r _ a
theorem laws (W : Type) [DecidableEq W] (o : Ops W) : Wire (D s full W o) ∧ PostLaw (D s full W o) ∧ Params (D s full W o) = true := letI := endOrd
  ⟨X.SignedPlans.wireB (core_wire o s.par (hB s.par s.two 13 8 16384) (fun _ => 0) (arch o _ _) (hQuad_doc (P := s.par) (two := s.two) (cv := true) (d := 13) (m := 8) (R := 16384))),
    fun _ _ _ => X.SignedPlans.post_B, (show Params (core symOps s.par (hQuad s.par s.two true 13 8 16384) fun _ => 0) = true by obtain ⟨_ | _, _ | _, _ | _, _ | _⟩ := s <;> decide +kernel :)⟩
/-- met: 29 games, without a disk -/
theorem met (g) (h : g ≠ .stateless) (a : g = .delegAll → full = true) : LedgerRules.Met (D s full) mde g :=
  ⟨(laws s full Term symOps).2.2, games s mde full g a, by cases g <;> first | trivial | exact games s mde full _ nofun⟩
def finder (W : Type) [DecidableEq W] (o : Ops W) (E : Env W) (ms : List (Move (D s full W o))) : List (Safe.Call W) := letI := endOrd
  match run E (World.start (D s full W o)) ms with | none => [] | some w => safeC E w (ghost E ms) (BuiltFileCheck.sB s.par s.two 13 8 16384 W o)
theorem class_one (g : Game) (h : g.classI = true) : MeetsAll (D s full) mde g 0 (2 ^ 256) 1 fun W _ o E ms => (finder s full W o E ms).map fun a => .h a.1 a.2 :=
  MeetsK.all (D := D s full) (calls := finder s full) fun W _ o E _ ev kn ms w r nc => by
    simp only [finder, r] at nc
    obtain ⟨⟨N, e⟩, law, dp, pl⟩ := BuiltFileCheck.owesB (s.quadOk true 16384) W o ev.num ev.ord
    rw [← e] at nc
    letI := endOrd
    exact one_B (N := N) (sm s) law dp pl (virtPub_empty s.ok.vt) ev kn r ⟨nc, ev.num, s.ok.ok⟩ h
end LedgerRules.ChainCircuits.SignedBuilt
#print axioms LedgerRules.ChainCircuits.SignedBuilt.met
#print axioms LedgerRules.ChainCircuits.SignedBuilt.laws
#print axioms LedgerRules.ChainCircuits.SignedBuilt.class_one
