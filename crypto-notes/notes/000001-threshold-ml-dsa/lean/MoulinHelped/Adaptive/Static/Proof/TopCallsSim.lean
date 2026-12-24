-- Counterpart under static corruption: `MoulinHelped.Proof.TopCallsSim`.
import MoulinHelped.Adaptive.Static.Model.Claims
import MoulinHelped.Adaptive.Static.Proof.TopCallsState
open Common.Hop MoulinMajority MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open MoulinHelped.Adaptive.Fast.Top
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one calls_add calls_le calls_sample calls_via calls_call calls_each calls_pure)
variable {G : Setup} {α : Type}

theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)}
    {P : α → Prop} (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)
section
variable {e : Call → Bool} {A B : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha in
theorem calls_boxed {p : X α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls e (viaIdeal p) (A * n) :=
  calls_via h fun z => calls_call _ (by simpa using ha z)
include hb in
theorem calls_under (κ : ℕ) (x : IdealSigner.Step) : Law.Calls e (under κ x) B := calls_call _ (hb _ rfl)
end
theorem Fast.Top.tame_map {s : State G} (hs : s.Tame) (f : OnlineRun G → OnlineRun G) (hf : ∀ b, (f b).wait = b.wait) {s' : State G}
    (e : s'.runs = s.runs.map f) (w : s'.fast.waits = s.fast.waits) : s'.Tame := by
  refine ⟨fun a ha k hk => ?_, by rw [w]; exact hs.waits⟩
  rw [e] at ha
  obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha
  rw [hf] at hk
  exact hs.runs b hb' k hk
theorem Fast.Top.calls_retag (s : State G) (a : OnlineRun G) (k of : ℕ) (x : OutputShares → Vals) (sums : Vals) :
    Law.Calls (fun _ => true) (s.retag a k of x sums) 0 := by
  unfold State.retag
  dsimp only
  split
  · exact calls_pure _
  · exact calls_le (n := 0) (m := 0) (calls_sample _) (fun _ => calls_pure _) (by omega)
theorem Fast.Top.leaves_retag {s : State G} (hs : s.Tame) (a : OnlineRun G) (k of : ℕ) (x : OutputShares → Vals) (sums : Vals) :
    Leaves (fun s' : State G => s'.Tame) (s.retag a k of x sums) := by
  unfold State.retag
  dsimp only
  split
  · exact hs
  · exact leaves_bind (leaves_true _) fun _ _ => tame_map hs _ (fun b => by split <;> rfl) rfl rfl
theorem Fast.Top.calls_ideal (s : State G) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) :
    Law.Calls (fun _ => true) (State.ideal a f x s) 0 := by
  unfold State.ideal
  dsimp only
  split
  · exact calls_le (n := 0) (m := 0) (Law.calls_map.2 (calls_sample _)) (fun _ => calls_pure _) (by omega)
  · exact calls_pure _
theorem Fast.Top.leaves_ideal {s : State G} (hs : s.Tame) (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) :
    Leaves (fun y : Vals × State G => y.2.Tame) (State.ideal a f x s) := by
  unfold State.ideal
  dsimp only
  split
  · exact leaves_bind (leaves_true _) fun _ _ => ⟨hs.runs, hs.waits⟩
  · exact hs
section
variable {e : Call → Bool} {A B : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include hb in
theorem Fast.Top.calls_sim_calls (r : Row) (key : KeyInfo) (no : ℕ) (ts : List ℕ) (msg : Bytes) (tot : OutputShares) (x : Step) :
    Law.Calls e (Sim.calls r key no ts msg tot x) (if x.costly then 32 * B else 0) := by
  unfold Sim.calls
  refine Law.calls_map.2 (Law.calls_mono (calls_each (n := if x.costly then B else 0) fun τ => ?_) ?_)
  · cases x with
    | w A img =>
      show Law.Calls e _ B
      dsimp only; split; exacts [Law.calls_map.2 (calls_under hb _ _), trivial]
    | testValue c =>
      show Law.Calls e _ B
      dsimp only; cases c τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
    | accept g =>
      show Law.Calls e _ B
      dsimp only; cases g τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
    | other => exact True.intro
    | commit => exact True.intro
    | release _ => exact True.intro
    | tag k of y s => exact True.intro
  · cases x.costly <;> simp
include ha hb
theorem spends_before (r : OnlineRun G) (x : Step) (s : State G) (hs : s.Tame) :
    Law.Spends e (Sim.before r x s) (if x.costly then 32 * B else 0) fun s' _ => s'.Tame := by
  unfold Sim.before
  split
  · exact spends_of_both (calls_boxed ha (calls_retag ..)) (leaves_via (leaves_retag hs ..)) (by simp [Step.costly])
      fun _ _ h _ => h
  · dsimp only
    exact Law.spends_map.2 (Law.spends_of_calls (calls_sim_calls hb ..) le_rfl fun v m _ =>
      tame_map hs _ (fun b => by split <;> rfl) rfl rfl)
  · exact hs
theorem Fast.Top.spends_pad (r : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (hs : s.Tame) :
    Law.Spends e (Sim.pad r f x s) (if f.step.costly then 32 * B else 0) fun y _ => y.2.Tame := by
  unfold Sim.pad
  split
  · dsimp only
    have last (s' : State G) (h' : s'.Tame) (n : ℕ) : Law.Spends e (viaIdeal (State.ideal r f x s')) n fun y _ => y.2.Tame :=
      spends_of_both (calls_boxed ha (calls_ideal ..)) (leaves_via (leaves_ideal h' ..)) (by simp) fun _ _ h _ => h
    split
    · exact Law.spends_bind.2 (spends_of_both (P' := fun _ => True) (calls_sim_calls hb ..) (leaves_true _) le_rfl
        fun v m _ _ => last _ (by exact ⟨hs.runs, hs.waits⟩) m)
    · exact last _ (by exact ⟨hs.runs, hs.waits⟩) _
  · exact hs
end
end MoulinHelped.Adaptive
