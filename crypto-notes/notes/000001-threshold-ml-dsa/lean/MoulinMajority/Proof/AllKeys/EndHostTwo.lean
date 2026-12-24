import MoulinMajority.Proof.AllKeys.EndHost
open Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {α β γ δ : Type} (C : Caps) (G : (z : Ora ⊕ Bytes) → OnBytes.Cells z)

def shownAt (k : KeyState) (ω : Omega) (A : Mat) (qm : Moulin.Proof.Quotient) : KeyState :=
  let Tz := opened A k.s qm
  { k with shown := some (qm, Tz), live := (if Lives (bits k.cls.row k.s) Tz then
    some (⟨rhoOf ω, A, high (Moulin.Proof.reduced Tz)⟩, Moulin.Proof.reduced Tz) else none) }

theorem avg_side_bind {τ : Type} (hb : (x : Ask) → τ → Prog Bytes (fun _ => Out) (x.Reply × τ)) (p : X α)
    (K : α → Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) γ) (m : τ) (f : γ × τ → δ) (F : δ → ℝ≥0∞) :
    avg (fixed G (f <$> ((p.via fun z => call (Sum.inr z)) >>= K).serve (Hop.under Ora.Ans hb) m)) F =
      avg (fixed (fun z => G (.inl z)) p) fun a => avg (fixed G ((K a).serve (Hop.under Ora.Ans hb) m)) (F ∘ f) := by
  rw [fixed_map, avg_map, serve_seq, fixed_bind, avg_bind]
  change avg (fixed G ((side p).serve (Hop.under Ora.Ans hb) m)) _ = _
  rw [fixed_side, avg_map]; rfl
theorem avg_ask_bind (c : Call) (K : c.Reply → Prog (Call ⊕ Empty) (Two Call.Reply Nothing) γ) (m : List KeyState)
    (f : γ × List KeyState → δ) (F : δ → ℝ≥0∞) :
    avg (fixed (rightOf G) (f <$> (Prog.ask (.inl c) K).serve (Hop.under Nothing (boxB C)) m)) F =
      avg (fixed (boxOf G) (boxB C c m)) fun r => avg (fixed (rightOf G) ((K r.1).serve (Hop.under Nothing (boxB C)) r.2)) (F ∘ f) := by
  rw [fixed_map, avg_map]
  change avg (fixed (rightOf G) (second (boxB C c m) >>= fun r => (K r.1).serve (Hop.under Nothing (boxB C)) r.2)) _ = _
  rw [fixed_bind, avg_bind, OneKey.fixed_second']; rfl
end MoulinMajority.AllKeys.End
