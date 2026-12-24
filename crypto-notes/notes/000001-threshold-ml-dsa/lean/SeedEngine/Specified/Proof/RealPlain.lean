import SeedEngine.Specified.Proof.RealBase
import SeedEngine.Keyed.Proof.Exposed
/-! Tools for the plain world of the honest parties in query form. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open Keyed.Proof (IsFix serve_abs_inv)
set_option linter.unusedSectionVars false

section General
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Two ways to answer calls need to agree only on the calls that the program makes. -/
theorem real_via_congr {o : Q → Bool} {g g' : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, o x = false → g x = g' x) {p : Prog Q R α}
    (h : p.Calls o 0) : p.via g = p.via g' := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih =>
    have n : o x = false := by simpa using h.1
    have h₂ (r) : (k r).Calls o 0 := by simpa using h.2 r
    show (g x).bind _ = (g' x).bind _
    rw [e x n]
    exact congrArg _ (funext fun r => ih r (h₂ r))

/-- Two hosts that agree on the states of an invariant serve a program alike. -/
theorem real_serve_congr {I : σ → Prop} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, I s → h x s = h' x s)
    (keep : ∀ x s, I s → Common.Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : I s) :
    p.serve h s = p.serve h' s :=
  (id_map _).symm.trans (serve_abs_inv id (fun x s i => (id_map _).trans (e x s i)) keep p hs)
end General

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {X : G.Profile} {C : Finset G.Sets} {α : Type}

/-- No party reads a stream before known streams are named. -/
theorem real_unread {s : G.Real} (hs : Keyed.Proof.Inv X s) (hk : ¬ s.known.isSome) (c : G.Call) :
    (asks X c s).Calls Sum.isRight 0 :=
  Keyed.Proof.asks_reads (fun _ => rfl) fun _ _ _ w => absurd (w.good hs).2.1 hk

theorem hopsLow_step {σ : Type} (k : HopsCode S σ) (fx : σ → σ) (g : S.long.Streams) {c : G.Call} (hc : ¬ IsFix c)
    (s : σ × Option S.long.Named) :
    hopsLow C k fx g (.run c) s = (fun o => (o.1, o.2, s.2)) <$> (k c s.1).via (hopsDown C g s.2) := by
  cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ hc

end SeedEngine.Specified.Proof
