import MoulinMajority.Counted.Proof.Combined.Over
import MoulinMajority.Counted.Proof.Coordinator.TopUp
open Cost MoulinMajority.Approvals MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Combined.Close
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Play Aim End)
open MoulinMajority.Counted.Cheaters (playPort dutyPort wiredPort gateBy noPlay noDuty onto₃ no_play no_duty duty_up gate_by stacked join_low)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {z : ℕ → Search G} {α I' Q' α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞}
  [Data Q'] [∀ x, Data (R' x)]

theorem above {H : Layer (Party G → Bytes) (Play.Reply (G := G)) Aim (Party G → Bytes) (Approvals.Reply (G := G)) (End G)}
    {F : Layer (Party G → Bytes) (Call.Reply (G := G)) α I' R' α'} {MH MG MS M₀ : Reduction} {N N' b β fH sH oH sG oG s₀ o₀ u u' : ℕ}
    {eH nH e n SH SG rE rT} {rα : _root_.Cost.Rep α} {rα' : _root_.Cost.Rep α'} {φ₀ φ₁ φ₂ : Fees} {f : LayerOutput G (End G) → α} {pf : Code}
    (CH : CertTo' E δ MH Play.isOra N H (playPort z b N ⟨fH, 0, 0, 0⟩) (ontoPort E (dutyPort β φ₂.up) 64 eH nH) SH hostKeys (sized b) hostKeys rE
      sH (fun _ => oH) fun _ => u)
    (CG : CertTo' E δ MG isOra N' (gateBy k id) (dutyPort β φ₂) (atop E (wiredPort β φ₁)) SG hostKeys rE hostKeys rT sG (fun _ => oG) fun _ => u')
    (hf : ∀ o w, rT o w → Ev E w (f o) rα pf 8)
    (CS : Cert' E δ MS ByteMove.isOra (spreadL G α) (wiredPort β φ₁) (atop E (callPort β φ₀)) (fun _ => any) hostKeys rα hostKeys rα 16
      (fun _ => o₀ + 16) fun _ => o₀)
    (hN : N < 2 ^ 290) (hN' : N' < 2 ^ 290) (hu : oG + 15 ≤ u) (hu' : o₀ + 16 ≤ u') : ∃ S₀, ∀ S (rI' : _root_.Cost.Rep I'),
    Cert' E δ M₀ Forgery.Call.isOra F (callPort β φ₀) (Port.low E R' (2 ^ 14) e n) S hostKeys rα rI' rα' s₀ (fun _ => o₀) (fun _ => 0) →
    Cert' E δ (onto₃ MH MG MS M₀ N N' pf) Play.isOra
      ((((limited' H Play.isOra N noPlay).comp (limited' (gateBy k f) isOra N' noDuty)).comp (spreadL G α)).comp F)
      (playPort z b N ⟨fH + lift + 63, 0, 0, 0⟩)
      (Port.low E R' (2 ^ 14) (Sum.elim (Sum.elim (Sum.elim eH Empty.elim) Empty.elim) e)
        (joint (joint (joint nH fun e => e.elim) fun e => e.elim) n))
      (twice' S₀ S) hostKeys (sized b) rI' rα' (sH + sG + s₀ + 700) (fun _ => oH + 50) fun _ => 0 := by
  have void (φ : Fees) : ∀ x v, Play.isOra x → ¬ (playPort z b N φ).call x (.inl v) := by
    rintro ((w | x) | a) v hx hc
    · cases hx
    · exact hc.2.1 hx
    · cases hx
  have A := Programs.counted (U := playPort z b N ⟨fH + lift, 0, 0, 0⟩) (d := noPlay) (fee := fun _ => fH) CH hN no_play fun _ => by
    simp only [playPort, lift]; omega
  have B₀ := gate_by (f := f) CG hf
  have B := Programs.counted (L := gateBy k f) (U := dutyPort β φ₂.up) (d := noDuty) (fee := (dutyPort β φ₂).fee) B₀ hN' no_duty (duty_up β φ₂)
  have tag {Q : Type} {R : Q → Type} {c : _root_.Cost.Rep Q} {r : (x : Q) → _root_.Cost.Rep (R x)} {o f} : Tagged (port c r o f) o := fun _ _ ⟨v, a, _, b⟩ => ⟨v, a, b⟩
  have C₁ := (stacked A (void φ₀) B (fits_marker tag) (by omega)).at join_onto
  have C₂ := (stacked C₁ (void φ₀) CS (fits_marker tag) (by omega)).at join_onto
  exact ⟨_, fun S rI' C => ((stacked C₂ (void φ₀) C fits_call le_rfl).at join_low).more (fee := fun _ => fH + lift + 63) (fun _ => by simp only [playPort]; omega) (by omega) fun _ => by omega⟩
end MoulinMajority.Counted.Combined.Close
