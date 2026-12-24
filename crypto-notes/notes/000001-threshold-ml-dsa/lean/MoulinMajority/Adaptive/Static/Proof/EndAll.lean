-- Counterpart under static corruption: `MoulinMajority.Proof.EndAll`.
import Common.Hops.Proof.LawVal
import MoulinMajority.Adaptive.Static.Proof.EndFix
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem enter_kin (e : Entry G) (o : OutputShares) (h : Kin e.transcript.task e.party e.out o) :
    State.enter realHooks e = State.enter realHooks { e with out := o } := by
  obtain ⟨seat, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold Kin at h
  dsimp only at h ⊢
  split_ifs at h with hn hs
  · subst h
    rfl
  · cases t with
    | keygen ρ => exact (hn rfl).elim
    | batch S key K => exact (hn rfl).elim
    | reshare S key ρ =>
      change seat ∈ S at hs
      obtain ⟨h1, h2, h3⟩ := h
      funext s
      simp only [State.enter]
      congr 1
      congr 2
      funext x
      cases x <;> simp [hs, h1, h2, h3]
  · cases t with
    | keygen ρ => exact (hn rfl).elim
    | batch S key K => exact (hn rfl).elim
    | reshare S key ρ =>
      change seat ∉ S at hs
      funext s
      simp only [State.enter]
      congr 1
      congr 2
      funext x
      cases x <;> simp [hs, h]

theorem later_ok (g : Oracles) (last : α → State G → X Bool) : (later G g).Ok (paid g last) := by
  refine ⟨fun a s => ?_, ⟨fun s => rfl, fun a s hs => ?_, fun e s hs r hr => ?_, fun x s hs r hr => ?_⟩, fun e o s hk => ?_⟩
  · unfold paid
    split
    · exact zero_le_one
    · exact PMF.coe_le_one _ _
  · simp only [later] at hs
    simp only [paid, hs, if_true]
  · obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact hs
  · obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact hs
  · simp only [later]
    rw [enter_kin e o hk]

theorem val_embed {Q β σ τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (fin : β → σ → ℝ≥0∞) (fin' : β → τ → ℝ≥0∞) (e : σ → τ) (hh : ∀ x s, h' x (e s) = (h x s).map fun r => (r.1, e r.2))
    (hf : ∀ a s, fin' a (e s) = fin a s) (p : Prog Q R β) (s : σ) : val h' fin' p (e s) = val h fin p s := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret, hf]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rw [val_ask, val_ask, hh, avg_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem ends : Ends := by
  intro G α g last A _ _
  refine ⟨later_ok g last, ?_⟩
  rw [show (game last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G → X (x.Reply × GameState G)) (L : α → GameState G → X Bool),
    play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from
      fun _ _ => rfl]
  refine (fixed_run g _ (fun a (z : GameState G) => last a z.2) (A ()) GameState.init).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1, z.2, false)) (fun x z => ?_) (fun a z => ?_) (A ()) GameState.init).symm
  · simp only [step, host, fixed_map, StateT.run]
    rw [(fixHom_carries g).answer Task.plan x z.1]
    simp only [fixHom, PMF.map_comp]
    rfl
  · simp only [paid, Bool.false_eq_true, if_false]
end MoulinMajority.Adaptive
