import Refine.Seed.Proof.BatchTop.Carries.Defs

/-! # What the wrapper learns of the oracles -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Block ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Wrap (ev Plain ev_bind ev_map ev_call ev_ite ev_pure)
open _root_.Refine.Seed.Session (Wide parties present)
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Host Scene Act active nameOf runOf frameOf countedOf
  context view catchUp recorded seedsIn joinsIn keyPair seedOf lift)
open _root_.Seed.Phase.Real (In DCall Peek serveD)

variable {st : setup.Setup} {G : Given st} {y y' y'' : Y G} {σ : Scene F (τ G)} {c c' : DCall (frame G).toCore Dig}

variable (y y') in
/-- The draws y' hold the answer of y to the call. -/
def Has : DCall (frame G).toCore Dig → Prop
  | .hash a => y'.2.2.1 a = y.2.2.1 a
  | .hashStream r κ i l k => y'.2.2.2.1 r κ i l k = y.2.2.2.1 r κ i l k
  | .hashWeigh r κ i x => y'.2.2.2.2 r κ i x = y.2.2.2.2 r κ i x
  | .peek (.dealt r i s) => y'.2.1.1 r i s = y.2.1.1 r i s ∧ y'.2.1.2 r i s = y.2.1.2 r i s
  | .peek (.keySeed a) => y'.1.2.1 a = y.1.2.1 a
  | .peek (.coins a) => y'.1.2.2 a = y.1.2.2 a
  | _ => True
/-- The call is no act. -/
def Still : DCall (frame G).toCore Dig → Prop | .act _ => False | _ => True
variable (y y' y'') in
def Keeps : Prop := ∀ c, Has y y' c → Has y y'' c
theorem Keeps.trans {y₃ : Y G} (h : Keeps y y' y'') (k : Keeps y y'' y₃) : Keeps y y' y₃ := fun c e => k c (h c e)

theorem dS_still (h : Still c) : (dS y c σ).2 = σ := by cases c <;> first | rfl | exact h.elim
theorem update_keeps {α β : Type} [DecidableEq α] {f g : α → β} {a b : α} (h : g b = f b) :
    Function.update g a (f a) b = f b := by
  by_cases e : b = a
  · subst e; exact Function.update_self ..
  · rw [Function.update_of_ne e]; exact h
theorem ite_keeps {α β : Type} {f : α → β} {a b : α} {v : β} [Decidable (b = a)] (h : v = f b) :
    (if b = a then f a else v) = f b := by
  split
  · subst_vars; rfl
  · exact h
theorem has_learned : Has y (learned y' c (dS y c σ).1) c := by
  rcases c with _ | (_ | _ | _ | _ | _) | _ | _ | _ <;> first
    | trivial
    | exact Function.update_self ..
    | exact if_pos rfl
    | exact ⟨if_pos rfl, if_pos rfl⟩
theorem keeps_learned : Keeps y y' (learned y' c (dS y c σ).1) := by
  intro c' h
  rcases c with _ | (⟨r, i, s⟩ | a | a | _ | _) | a | ⟨r, κ, i, l, k⟩ | ⟨r, κ, i, x⟩
  case act => exact h
  case seed => exact h
  case secret => exact h
  all_goals rcases c' with _ | (⟨r', i', s'⟩ | _ | _ | _ | _) | _ | ⟨r', κ', i', l', k'⟩ | ⟨r', κ', i', x'⟩
  case dealt.peek.dealt =>
    exact ⟨ite_keeps (f := fun u : _ × _ × _ => y.2.1.1 u.1 u.2.1 u.2.2) (a := (r, i, s)) (b := (r', i', s')) h.1,
      ite_keeps (f := fun u : _ × _ × _ => y.2.1.2 u.1 u.2.1 u.2.2) (a := (r, i, s)) (b := (r', i', s')) h.2⟩
  case keySeed.peek.keySeed => exact update_keeps (f := y.1.2.1) h
  case coins.peek.coins => exact update_keeps (f := y.1.2.2) h
  case hash.hash => exact update_keeps (f := y.2.2.1) h
  case hashStream.hashStream =>
    exact ite_keeps (f := fun u : _ × _ × _ × _ × _ => y.2.2.2.1 u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
      (a := (r, κ, i, l, k)) (b := (r', κ', i', l', k')) h
  case hashWeigh.hashWeigh =>
    exact ite_keeps (f := fun u : _ × _ × _ × _ => y.2.2.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2)
      (a := (r, κ, i, x)) (b := (r', κ', i', x')) h
  all_goals exact h

theorem ev_learn {l : List (DCall (frame G).toCore Dig)} (hl : ∀ c ∈ l, Still c) (y' : Y G) :
    ∃ y'', ev (dS y) (learn l y') σ = (y'', σ) ∧ Keeps y y' y'' ∧ ∀ c ∈ l, Has y y'' c := by
  induction l generalizing y' with
  | nil => exact ⟨y', rfl, fun _ => id, nofun⟩
  | cons c l ih =>
    obtain ⟨y'', e, k, h⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (learned y' c (dS y c σ).1)
    refine ⟨y'', ?_, keeps_learned.trans k, List.forall_mem_cons.2 ⟨k c has_learned, h⟩⟩
    unfold learn
    rw [ev_bind, ask, ev_call, dS_still (hl c List.mem_cons_self), e]
/-- Each pass learns the calls of the next stage. -/
theorem ev_settle {w : Y G → List (DCall (frame G).toCore Dig)} (hw : ∀ y', ∀ c ∈ w y', Still c) (P : ℕ → Y G → Prop)
    (hP : ∀ k y' y'', P k y' → Keeps y y' y'' → (∀ c ∈ w y', Has y y'' c) → P (k + 1) y'') (n k : ℕ) (y' : Y G)
    (h : P k y') : ∃ y'', ev (dS y) (settle w n y') σ = (y'', σ) ∧ P (k + n) y'' := by
  induction n generalizing k y' with
  | zero => exact ⟨y', rfl, h⟩
  | succ n ih =>
    obtain ⟨y₁, e, k1, h1⟩ := ev_learn (y := y) (σ := σ) (hw y') y'
    obtain ⟨y₂, e', h2⟩ := ih (k + 1) y₁ (hP k y' y₁ h k1 h1)
    refine ⟨y₂, ?_, by rwa [Nat.add_right_comm, Nat.add_assoc] at h2⟩
    unfold settle
    rw [ev_bind, e, e']
theorem plain_learn (l : List (DCall (frame G).toCore Dig)) (y' : Y G) : Plain (learn l y') := by
  induction l generalizing y' with
  | nil => trivial
  | cons c l ih => exact (Plain.call _).bind fun _ => ih _
theorem plain_settle (w : Y G → List (DCall (frame G).toCore Dig)) (n : ℕ) (y' : Y G) : Plain (settle w n y') := by
  induction n generalizing y' with
  | zero => trivial
  | succ n ih => exact (plain_learn _ _).bind fun _ => ih _

end Refine.Seed.BatchTop.Proof.Wrap
