import Seed.Statement.KeysSim
import Seed.Proof.EpochStill
/-! # What the simulated phase reads of the tails that the caller hands in -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {c : Core F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G] [Nonempty G]
  [Fintype I] [Fintype Tl] {a b : Finset F} {t t' : F → Tl → F} {e : c.Draws} {τ : c.State}
theorem clean_congr {j : F} (h : t' j = t j) : clean (w := at' c a t' b) τ j = clean (w := at' c a t b) τ j := by
  unfold clean
  cases τ.shift.tail with
  | none => rfl
  | some T => simp only [h]; rfl
/-- The lemma still, with the premise on the secret asked of rounds alone. -/
theorem still' (h : Calm τ) (x : c.Call) (hs : (∃ j y, x = .round j y) → τ.secret ≠ some none)
    (h0 : 0 ∉ c.base.committee) (ht : ∀ j ≠ 0, t' j = t j) (hx : ¬ Trig (w := at' c a t b) e τ x) (fl fr) :
    reply (w := at' c a t' b) (redraw e fl fr) τ false x = reply (w := at' c a t b) e τ false x ∧
      step (w := at' c a t' b) (redraw e fl fr) τ false x = step (w := at' c a t b) e τ false x := by
  cases x
  case round j y => exact still h _ (fun _ => hs ⟨j, y, rfl⟩) h0 ht hx fl fr
  case corrupt j =>
    refine ⟨rfl, ?_⟩
    simp only [step]
    split_ifs with h1 h2
    · rfl
    · rw [clean_congr (ht j fun d => h0 (d ▸ h2.1))]
    · rfl
  all_goals exact ⟨rfl, rfl⟩
theorem tail_read' (h : Calm τ) (x : c.Call) (hs : (∃ j y, x = .round j y) → τ.secret ≠ some none)
    (h3 : ∀ j, ((∃ i y, x = .round i y) ∧ (j = 0 ∨ j ∈ τ.exposed)) ∨
      (x = .corrupt j ∧ j ∉ τ.wiped ∧ j ∉ τ.exposed ∧ j ∉ a) → t' j = t j) :
    reply (w := at' c a t' b) e τ false x = reply (w := at' c a t b) e τ false x ∧
      step (w := at' c a t' b) e τ false x = step (w := at' c a t b) e τ false x := by
  cases x
  case round j y =>
    exact tail_read h _ (fun _ => hs ⟨j, y, rfl⟩) fun i hi => h3 i (.inl ⟨⟨j, y, rfl⟩, by
      rcases hi with d | d | ⟨d, -⟩
      exacts [.inl d, .inr d, nomatch d]⟩)
  case corrupt j =>
    refine ⟨rfl, ?_⟩
    by_cases hc : j ∈ τ.wiped ∪ τ.exposed ∪ a
    · simp only [step, if_pos hc]
    · simp only [step, if_neg hc, clean_congr (a := a) (b := b) (τ := τ)
        (h3 j (.inr ⟨rfl, fun d => hc (by simp [d]), fun d => hc (by simp [d]), fun d => hc (by simp [d])⟩))]
  all_goals exact ⟨rfl, rfl⟩
end Seed.Phase.Game

namespace Seed.KeysSim.Frame
open Classical Finset Common Seed.Keys Seed.Phase
variable {A : Kinds} {K G Col I Root R C Lb α : Type} {k f : ℕ} {w : Frame A K G Col I Root R k f C} [Fintype R]
  [Fintype Col] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] {σ : w.State Lb}
theorem taken_ne {x} (h : Taken σ x) : x ≠ .secret ∧ ((∃ j y, x = .round j y) → σ.keys.secret ≠ some none) := by
  cases x <;> first | exact h.elim | exact ⟨nofun, fun _ => h⟩ | exact ⟨nofun, nofun⟩
theorem calm_start : Game.Calm ({} : w.State Lb).keys := ⟨fun _ => ⟨rfl, fun _ => nofun⟩, nofun⟩
theorem calm_begin (h : Game.Calm σ.keys) (a b u) : Game.Calm (begin σ a b u).keys := by
  unfold begin
  split_ifs
  exacts [⟨fun _ => ⟨rfl, fun _ => nofun⟩, nofun⟩, h]
/-- Each call keeps Calm, which holds at the start. -/
theorem calm_host (hide : Bool) (d : w.Draws Lb) (h : Game.Calm σ.keys) (x : w.Call Lb) :
    Game.Calm (host hide d x σ).2.keys := by
  cases x with
  | begin a b u => exact calm_begin h a b u
  | «seal» x => exact h
  | keys T x =>
    simp only [host]
    split
    · split_ifs <;> first | exact h | exact Game.Calm.step' (w := w.game _) h x
    · exact h
theorem host_keys (d : w.Draws Lb) {a b u} (hn : σ.named = some (a, b, u)) (T) {x} (t : Taken σ x) :
    host true d (.keys T x) σ = (some (Game.reply (w := w.game (a, withTail T u d.2.2, b)) d.1 σ.keys false x),
      { σ with keys := Game.step (w := w.game (a, withTail T u d.2.2, b)) d.1 σ.keys false x }) := by
  simp only [host, hn]
  rw [if_pos t, ← hn]
theorem host_refused (hide) (d : w.Draws Lb) (T) {x} (t : ¬ Taken σ x) : host hide d (.keys T x) σ = (none, σ) := by
  simp only [host]
  split
  · exact if_neg t
  · rfl
/-- A round reads the tails at 0 and at exposed parties, a corruption at the party that it exposes, and no other call
reads them. -/
theorem host_tails (hide : Bool) (d : w.Draws Lb) (h : Game.Calm σ.keys) {T T' : Tails R} (x : w.keys.Call)
    (e : ∀ j, ((∃ i y, x = .round i y) ∧ (j = 0 ∨ j ∈ σ.keys.exposed)) ∨
      (x = .corrupt j ∧ j ∉ σ.keys.wiped ∧ j ∉ σ.keys.exposed ∧ ∀ n ∈ σ.named, j ∉ n.1) → T' j = T j) :
    host hide d (.keys T' x) σ = host hide d (.keys T x) σ := by
  simp only [host]
  split
  · rename_i a b u hn
    by_cases c : Taken σ x
    · have := Game.tail_read' (a := a) (b := b) (e := d.1) (t := if hide then withTail T u d.2.2 else T)
        (t' := if hide then withTail T' u d.2.2 else T') h x (taken_ne c).2 fun j hj => by
          have := e j (hj.imp_right fun y => ⟨y.1, y.2.1, y.2.2.1, fun n m => by
            cases hn.symm.trans m; exact y.2.2.2⟩)
          split_ifs
          · exact funext fun q => by simp only [withTail, this]
          · exact this
      rw [if_pos c, if_pos c]
      exact congrArg₂ (fun a b => (some a, ({ σ with keys := b } : w.State Lb))) this.1 this.2
    · rw [if_neg c, if_neg c]
  · rfl
end Seed.KeysSim.Frame
