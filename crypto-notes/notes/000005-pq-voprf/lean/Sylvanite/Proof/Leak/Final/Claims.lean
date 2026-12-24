import Sylvanite.Spec.Traced.Final.Claims
import Meta.Simulate
import Meta.Instrument
import Sylvanite.Proof.Leak.Final.Watch
import Sylvanite.Proof.Leak.Final.Matches
import Sylvanite.Spec.Leak.Data
import Sylvanite.Proof.Math.Leak.ExtraMain
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Proof.Math.Quantum.QLeak
/-! The claims for the API when the adversary sees the trace of every call. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk
variable [δ : Dict]

theorem complete_cases (cx P lo hi c twice) : ∀ v, (∃ f, complete cx P lo hi c twice v = pure f) ∨ v.weight ≠ 0 ∧
    ∃ (α : Type) (w : Cost.Code α) (g : Option α → Leak.Shown → Seen),
      complete cx P lo hi c twice v = g <$> askShort w (c * v.weight) := by
  have par : ∀ r (f : Array U8 num(digestBytes + 1)#usize → Asking Trace), (∀ q, ∃ (α : Type) (w : Cost.Code α) (g : Option α → Trace),
      f q = g <$> askShort w (c * 8)) → (∃ t, returned <$> parsed r f = pure t) ∨
      ∃ (α : Type) (w : Cost.Code α) (g : Option α → Leak.Shown → Seen), returned <$> parsed r f = g <$> askShort w (c * 8) := by
    intro r f h
    unfold parsed; split
    · obtain ⟨α, w, g, e⟩ := h ‹_›
      exact .inr ⟨α, w, _, by rw [e, Functor.map_map, Functor.map_map]⟩
    · exact .inl ⟨_, rfl⟩
  rintro (_ | _ | _ | _ | _ | (⟨pk, _ | r⟩ | _) | _ | _) <;> simp only [complete]
  any_goals exact .inl ⟨_, rfl⟩
  · split
    exacts [.inr ⟨nofun, _, _, _, rfl⟩, .inl ⟨_, rfl⟩]
  · rw [show c * (View.request _ _ _).weight = c from mul_one c]
    split
    · split
      exacts [.inr ⟨nofun, _, _, _, rfl⟩, .inl ⟨_, rfl⟩]
    · exact .inl ⟨_, rfl⟩
  · cases slice pk
    exacts [.inl ⟨_, rfl⟩, .inr ⟨nofun, _, _, _, Functor.map_map ..⟩]
  all_goals
    split
    exacts [(par _ _ fun _ => ⟨_, _, _, rfl⟩).imp id (⟨nofun, ·⟩), .inl ⟨_, rfl⟩]

theorem completeIn_cases (cx P lo hi c m) : ∀ v, (∃ f, completeIn cx P lo hi c m v = pure f) ∨ v.weight ≠ 0 ∧
    ∃ (α : Type) (w : Cost.Code α) (g : Option α → Leak.Shown → Seen),
      completeIn cx P lo hi c m v = g <$> askShort w (c * v.weight) := by
  have old := complete_cases cx P lo hi c m.twice
  rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> simp only [completeIn]
  · exact .inl ⟨_, rfl⟩
  · split
    exacts [.inr ⟨nofun, _, _, _, rfl⟩, .inl ⟨_, rfl⟩]
  · rw [show c * (View.request _ _ _).weight = c from mul_one c]
    split
    · split
      exacts [.inr ⟨nofun, _, _, _, rfl⟩, .inl ⟨_, rfl⟩]
    · exact .inl ⟨_, rfl⟩
  · split
    exacts [.inl ⟨_, rfl⟩, old _]
  · exact old _
  · exact old _
  · split
    exacts [old _, .inl ⟨_, rfl⟩]
  · split
    exacts [.inl ⟨_, rfl⟩, old _]

theorem completeIn_short (cx P lo hi c m v) : (completeIn cx P lo hi c m v).Cost (wLong (2 ^ 24)) 0 := by
  rcases completeIn_cases cx P lo hi c m v with ⟨f, e⟩ | ⟨-, α, w, g, e⟩ <;> rw [e]
  exacts [.pure .., (askShort_short w _).map _]

theorem completesIn (cx P lo hi c m) : Completes (completeIn cx P lo hi c m) c := by
  have one := completeIn_cases cx P lo hi c m
  refine ⟨fun H => ?_, fun v hv => (one v).resolve_right (by omega), fun v => ?_⟩
  · refine Classical.skolem.1 fun v => ?_
    rcases one v with ⟨f, e⟩ | ⟨-, α, w, g, e⟩ <;> rw [e]
    · exact ⟨f, rfl⟩
    · obtain ⟨a, h⟩ := askShort_det w (c * v.weight) H
      exact ⟨g a, (Comp.eval_map ..).trans ((congrArg _ h).trans (PMF.pure_map ..))⟩
  · rcases one v with ⟨f, e⟩ | ⟨h, α, w, g, e⟩ <;> rw [e]
    · exact .pure ..
    · exact (askShort_cost w _).map _

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx) (lo hi c : ℕ)

def TracedMatches : Prop := ∀ twice O, ∃ body, Nonempty ((@apiCalls O (.oracle O) cx.s.id twice).Matches
  (apiTraces O cx.s.id twice) D.specL (complete cx P lo hi c twice) O body)

def ModeMatches : Prop := ∀ (m : Mode) O, ∃ body, Nonempty ((@apiMode O (.oracle O) cx.s.id m).Matches
  (modeTraces (.oracle O) δ.d cx.s.id m) D.specL (completeIn cx P lo hi c m) O body)

theorem ModeMatches.refines {D : Data C (proofs C.hashes cl k)} {cx lo hi c} (h : ModeMatches D cx lo hi c) :
    TracedRefines D cx lo hi c := fun m O => (h m O).elim fun _ h => ⟨h.some.refines⟩

variable [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] (n : Numbers)

variable {D cx lo hi c n} (r : TracedRefines D cx lo hi c)
include r

theorem secureT (s : D.SecureL (D.specL.play D.good Rom) n) : SecureT D cx lo hi c n := fun m => by
  rw [tracedPlay, playMean_eq (r m)]; exact Secure.addLeak (completesIn ..) s

omit [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] in
theorem verifiableT (s : D.VerifiableL (D.specL.play D.good Rom) n) : VerifiableT D cx lo hi c n := fun m => by
  rw [tracedPlay, playMean_eq (r m)]; exact Verifiable.addLeak (completesIn ..) s

end Sylvanite.Impl.Code
