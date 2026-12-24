import MoulinHelped.Adaptive.Proof.Plain
import MoulinHelped.Adaptive.Proof.Packed
/-! # No message up to the commit point reads the pads of later steps -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j : Party G} {X : Scene G} {T T' : Table G}

/-- The tables agree but for the pads after the commit point. -/
def Off (T T' : Table G) : Prop := ∀ u, u ≠ .online → SameAt u T T'
namespace Off
variable (h : Off T T') (e : Party G → Fin 64 → Pair) (i : Party G)
include h
theorem deal (b : Bool) : SameAt (.point b) T T' ∧ SameAt (.deal b) T T' := ⟨h _ nofun, h _ nofun⟩
theorem pad (s : Finset (Party G)) {u : Use} (hu : u ≠ .online) :
    padOver i s (holds D X.crew X.d T' e i).streams u = padOver i s (holds D X.crew X.d T e i).streams u :=
  letI := Bad.of D; (h u hu).pad X.crew i s
theorem opening (s : Finset (Party G)) (n : Fin 32) :
    padOver i s (holds D X.crew X.d T' e i).streams (.opening n) = padOver i s (holds D X.crew X.d T e i).streams (.opening n) := h.pad e i s nofun
theorem mask (Q : Plan) : Q.nonceMask X.d.task i (holds D X.crew X.d T' e i) = Q.nonceMask X.d.task i (holds D X.crew X.d T e i) :=
  letI := Bad.of D; Stage.mask_congr h.deal X.crew Q X.d.task i
theorem share (Q : Plan) : Q.additiveShare X.d.task i (holds D X.crew X.d T' e i) = Q.additiveShare X.d.task i (holds D X.crew X.d T e i) := by
  funext n; simp only [Plan.additiveShare, Plan.weightedMask, h.mask e i, h.pad e i _ (u := .rounding) nofun]
theorem round (Q : Plan) : Q.roundingMessage X.d.task i (holds D X.crew X.d T' e i) = Q.roundingMessage X.d.task i (holds D X.crew X.d T e i) := by
  simp only [Plan.roundingMessage, Plan.roundedShare, Plan.weightedMask, h.mask e i, h.share e i, h.pad e i _ (u := .rounding) nofun]
  rfl
theorem audit (Q : Plan) (r : Broadcast G) : Q.audit X.d.task i (holds D X.crew X.d T' e i) r = Q.audit X.d.task i (holds D X.crew X.d T e i) r := by
  simp only [Plan.audit, h.mask e i]
  rfl
theorem padded (n len : ℕ) (x : ℕ → Moulin.Fp) :
    (holds D X.crew X.d T' e i).padded X.d.task i n len x = (holds D X.crew X.d T e i).padded X.d.task i n len x := by
  simp only [PartyState.padded, h.opening e i]
theorem out (H : Due D j X) : X.κ.out i (holds D X.crew X.d T' e i) = X.κ.out i (holds D X.crew X.d T e i) := by
  let := Bad.of D
  by_cases hk : X.d.task.slots = 0
  · obtain ⟨z, hz⟩ := shapes G X H.okD (H.plain hk) H.plan.2
    have p := points_same (D := D) (X := X) h.deal e e i
    funext x k
    simp only [hz.out, vals_same p, p]
  · rw [Scene.out_eq (H.packed hk), Scene.out_eq (H.packed hk), valsK_same (fun b => (h.deal b).1) e e, pointsK_same (fun b => (h.deal b).1) e e]
theorem speech (H : Due D j X) (n : ℕ) : speech D X.crew X.d T' e i n = speech D X.crew X.d T e i n := by
  let := Bad.of D
  by_cases hk : X.d.task.slots = 0
  · obtain ⟨len, m, z, ψ, A, -, -, -, say⟩ := Scene.forms H.okD (H.plain hk) H.plan.2 n
    have p := points_same (D := D) (X := X) h.deal e e i
    have en (b) : X.P.entry X.d.task i (holds D X.crew X.d T' e i) b = X.P.entry X.d.task i (holds D X.crew X.d T e i) b :=
      (h.deal b).1.entry (h.deal b).2 X.crew X.P X.d.task i
    simp only [speech_says H, say, vals_same p, p, en, h.padded e i, h.round e i, h.audit e i]
  have pts := pointsK_same (D := D) (X := X) (fun b => (h.deal b).1) e e i
  have vs := valsK_same (D := D) (X := X) (fun b => (h.deal b).1) e e i
  have cv := SameAt.covers X.crew X.d.task i (fun b => (h.deal b).1) (h.deal false).2
  have told : Packed.toldCovers X.d.task i (holds D X.crew X.d T' e i) = Packed.toldCovers X.d.task i (holds D X.crew X.d T e i) := cv.1
  have covers : Packed.covers X.d.task i (holds D X.crew X.d T' e i) = Packed.covers X.d.task i (holds D X.crew X.d T e i) := cv.2
  have en (b) : Packed.entry X.d.task i (holds D X.crew X.d T' e i) b = Packed.entry X.d.task i (holds D X.crew X.d T e i) b :=
    (h.deal b).1.entryK X.crew X.d.task i
  have ev : Packed.eval X.d.task i (holds D X.crew X.d T' e i) = Packed.eval X.d.task i (holds D X.crew X.d T e i) := by
    funext x; simp only [Packed.eval, pts]
  have sh (r n l) : Packed.covered X.d.task i r n l (holds D X.crew X.d T' e i) = Packed.covered X.d.task i r n l (holds D X.crew X.d T e i) := by
    simp only [Packed.covered, ev, covers]
  rw [speech_at H hk, speech_at H hk]
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := Packed.flight_cases n
  · rw [Packed.sentAt_one l]
  · simp only [Packed.sentAt_two, told, en]
  · simp only [Packed.sentAt_three, sh, h.round e i]
  · simp only [Packed.sentAt_show l l', sh, h.audit e i, h.padded e i, ev]
  · simp only [Packed.sentAt_eleven, sh]
  · simp only [Packed.sentAt_twelve, Packed.listSent, vs, pts]
  · simp only [Packed.sentAt_thirteen, Packed.sumSent, vs, h.opening e i]
  · simp only [Packed.sentAt_fourteen, Packed.listSent, vs]
  · simp only [Packed.sentAt_fifteen, Packed.sumSent, vs, h.opening e i]
  · simp only [Packed.sentAt_sixteen, Packed.listSent, vs]
  · simp only [Packed.sentAt_seventeen, Packed.listSent, Packed.gate, Packed.fitOf, vs, pts]
  · rw [Packed.sentAt_lock l]
theorem points (b : Bool) : letI := Bad.of D; X.points (T', e) b i = X.points (T, e) b i ∧ X.pointsK (T', e) b i = X.pointsK (T, e) b i := by
  let := Bad.of D
  rw [Scene.points, Scene.points, Scene.pointsK, Scene.pointsK]
  by_cases hi : i ∈ X.d.task.honest
  · rw [Scene.points_eq hi, Scene.points_eq hi, Scene.pointsK_eq hi, Scene.pointsK_eq hi, X.on_congr fun b => (h.deal b).1]
    exact ⟨(h.deal b).1.points (h.deal b).2 X.crew X.P X.d.task i, rfl⟩
  · simp only [Scene.holds, if_neg hi, and_self]
end Off
end MoulinHelped.Adaptive.Patch
