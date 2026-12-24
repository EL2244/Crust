import Refine.FrazilRobust.Proof.Verifies.Course
import Refine.FrazilRobust.Proof.Basics
/-! # Each job ends on the task -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Tasks
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine.keys (Terms)
open Common (Bytes Vec)
open seed_engine.firm.claims (Roster)
variable {g : Group} {t : Terms} {B : SeedEngineFirm.Board} {R : Roster} {μ : Option Bytes} {β : Option (Course × Got)} {m : ℕ} {O : Office} {c : Course}
  {α γ : Type}

/-- Each value that a script gives meets P. -/
def Yields (x : Calling α) (P : α → Prop) : Prop := ∀ a, x.run = .ok (.ok a) → P a
namespace Yields
variable {P : γ → Prop}
theorem pure {a} (h : P a) : Yields (pure a) P := fun _ e => by cases ok_inj e; exact h
theorem bind {x : Calling α} {f : α → Calling γ} {Q : α → Prop} (hx : Yields x Q) (h : ∀ a, Q a → Yields (f a) P) : Yields (x >>= f) P := fun _ e => by
  obtain ⟨_, _, ⟨⟩⟩ | ⟨a, u, v⟩ := bind_ok e
  exact h a (hx a u) _ v
theorem skip {x : Calling α} {f : α → Calling γ} (h : ∀ a, Yields (f a) P) : Yields (x >>= f) P := bind (Q := fun _ => True) (fun _ _ => trivial) fun a _ => h a
theorem rich {x : Option γ} (h : ∀ a, x = some a → P a) : Yields (rich x) P := fun _ e => by
  obtain ⟨a, u, ⟨⟩⟩ := rich_ok e
  exact h _ u
theorem fold {f : γ → α → Calling γ} {s} {l : List α} (h : P s) (hf : ∀ s a, P s → Yields (f s a) P) : Yields (l.foldlM f s) P := by
  induction l generalizing s with
  | nil => exact pure h
  | cons a l ih => exact bind (hf s a h) fun _ k => ih k
end Yields

theorem elim {P : γ → Prop} {x : Option α} {a f} (h : P a) (k : ∀ b, P (f b)) : P (x.elim a f) := by cases x; exacts [h, k _]

/-- The list that accounts end is on μ. -/
def On (μ : Option Bytes) : Ending → Prop
  | .lanes c _ | .dispute c => μ = some c.mu
  | .batch .. => True
theorem on_iff {I a b e} : (∀ c ∈ lists (.trial I a b e), μ = some c.mu) ↔ On μ e := by cases e <;> simp [lists, On]

namespace At
section
variable (h : At g μ β m O)
include h
theorem ahead {U l} : At g μ β m (O.ahead U l) := fold h fun _ _ k => fold k fun _ _ k => k.owe
theorem file {request} : At g μ β m (O.file g t request) := by
  unfold Office.file
  cases SeedEngineFirm.spotOf .. with
  | none => exact h
  | some s => dsimp only [Option.bind]; cases SeedEngineFirm.entriesOf .. <;> exact h.same
theorem summon {l I e} (he : On μ e) : Fine g μ m (O.summon l I e) := h.ahead.send (on_iff.2 he)
theorem tested (hc : μ = some c.mu) {z U} : Yields (O.tested g t c z U) (Fine g μ m) := by
  refine .skip fun χ => ?_
  dsimp only
  split
  · rename_i y e
    exact .rich fun _ k => h.alone.erase.step (h.on y (h.beside ▸ (Option.filter_eq_some_iff.1 e).1)) k
  refine .pure ?_
  split
  · exact h.stop.decoded hc
  · exact iteInduction (motive := Fine g μ m) (fun _ => h.stop.dismiss) fun _ => h.stop.sendOn hc
theorem judged {e} (he : On μ e) {b cleared} : Yields (O.judged g t e b cleared) (Fine g μ m) := by
  cases e
  exacts [.pure h.lose, h.tested he, .pure h.dismiss]
theorem signedBy (hc : μ = some c.mu) {x j l ring u v got} : Fine g μ m (O.signedBy g B c x j l ring u v got) := by
  unfold Office.signedBy
  dsimp only
  split
  exacts [h.sendOn hc, h.dismiss]
theorem paired {x ring claims request got} : Yields (O.paired g t c x ring claims request got) (Fine g μ m) := by
  unfold Office.paired
  dsimp only
  split
  exacts [.pure h.dismiss, .skip fun _ => .pure (dismiss h.same)]
theorem sealed {x got} : Yields (O.sealed g t B x got) (Fine g μ m) := .skip fun _ => .pure (next (settle h.same))
theorem follow {w next} : Yields (O.follow g t w next) (Fine g μ m) := by
  unfold Office.follow
  dsimp only
  split
  · exact .pure h.lose
  split <;> refine .skip fun _ => .pure ?_
  · exact h.send nofun
  · refine send (β := β) ?_ nofun
    split
    exacts [h.ahead.file, h.ahead]
  · exact h.summon trivial
  · exact h.lose
  · exact At.next (owe h.same)
theorem answered {I accounts b e} (he : On μ e) {got} : Yields (O.answered g t I accounts b e got) (Fine g μ m) :=
  .bind (Q := fun x => At g μ β m x.1) (.fold h fun _ _ k => .skip fun _ => .pure k.same) fun _ k => .skip fun _ => k.judged he
theorem summed (hc : μ = some c.mu) {z got} : Yields (O.summed g t c z got) (Fine g μ m) := by
  unfold Office.summed
  dsimp only
  split
  exacts [h.tested hc, .skip fun _ => .pure (h.stop.summon hc)]
theorem request {o U got} : Yields (O.request g t o U got) (Fine g μ m) := by
  unfold Office.request
  dsimp only
  split <;> exact .skip fun _ => .pure (elim (next (settle h.same)) fun _ => h.draw.send nofun)
variable [X : Ext]
theorem proved {I e} (he : On μ e) {got} : Yields (O.proved g t R I e got) (Fine g μ m) := by
  refine iteInduction (motive := (Yields · (Fine g μ m))) (fun _ => judged h.same he) fun _ => .skip fun x => .skip fun _ => ?_
  dsimp only
  split
  exacts [judged h.same he, .pure (send h.same (on_iff.2 he))]
theorem sketched (hc : μ = some c.mu) {x got} : Yields (O.sketched g t R c x got) (Fine g μ m) := by
  refine .skip fun _ => iteInduction (motive := (Yields · (Fine g μ m))) (fun _ => h.proved (e := .dispute c) hc) fun _ => ?_
  exact .skip fun _ => .skip fun _ => .pure (elim h.dismiss fun _ => h.send (List.forall_mem_singleton.2 hc))
end

theorem gather (h : At g μ β m { O with work := .none }) (l) :
    ∃ β', At g μ β' m { (O.gather g l).1 with work := .none } ∧ β'.isSome = O.beside.isSome := by
  unfold Office.gather
  dsimp only
  split
  · exact ⟨β, h.same, congrArg _ h.beside.symm⟩
  rename_i x e
  exact ⟨some (x.1, _), ⟨rfl, h.task, rfl, by rintro _ ⟨⟩; exact h.on x (h.beside ▸ e), h.named⟩, by rw [e]; rfl⟩
/-- A list stands beside (Z1) only, so that a signature leaves none. -/
theorem go [Ext] (h : At g μ β m O) {w U} (hw : ∀ c ∈ lists w, μ = some c.mu) (f : FitWork g t U β.isSome w) (got) :
    Yields (O.go g t B R w got) (Fine g μ m) := by
  have alone (k : ¬ β.isSome) : At g μ none m O := Option.not_isSome_iff_eq_none.1 k ▸ h
  cases w with
  | none => exact .pure (h.idle nofun)
  | salts => exact h.request
  | batch => exact .skip fun _ => .skip fun _ => h.follow
  | list c => exact .rich fun _ => (alone f.2.2.2).step (hw c (.head _))
  | lanes c => exact h.summed (hw c (.head _))
  | places c => exact .pure ((alone f.2.2.2).placed (hw c (.head _)))
  | dispute c => exact h.sketched (hw c (.head _))
  | signs c => exact .pure (h.signedBy (hw c (.head _)))
  | pair c => exact h.paired
  | trial I a b e =>
    cases a
    exacts [h.proved (on_iff.1 hw), h.answered (on_iff.1 hw)]
  | exhibit => exact h.sealed
end At

end Refine.FrazilRobust.Proof.Tasks
