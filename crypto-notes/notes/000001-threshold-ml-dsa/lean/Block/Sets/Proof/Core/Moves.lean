import Block.Proof.Core.Moves
import Block.Sets.Statement
import Block.Sets.Proof.Core.Base
import Block.Sets.Proof.Core.AlgebraTry
/-! # Calls that move one attempt -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open scoped ENNReal
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps} {J J' : Joint} {sid : ℕ} {a : Slot}

theorem lookup_name {β : Type} (l : List (BlockSigner.Name × β)) (no no' : BlockSigner.Name) (f : β → β) :
    (l.map fun b => if b.1 = no then (no, f b.2) else b).lookup no' = (l.lookup no').map fun x => if no' = no then f x else x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : no' = k
    · subst e; by_cases c : no' = no <;> simp [c]
    · by_cases c : k = no
      · subst c; simpa only [List.map_cons, if_true, List.lookup_cons, beq_eq_false_iff_ne.2 e] using ih
      · simpa only [List.map_cons, if_neg c, List.lookup_cons, beq_eq_false_iff_ne.2 e] using ih
theorem attempt_set (σ : BlockSigner.State) (no no' : ℕ) (j j' : Slot) (τ : IdealSigner.Attempt) :
    (σ.setAttempt (named no) j τ).attempt (named no') j' = (σ.attempt (named no') j').map fun x => if no' = no ∧ j' = j then τ else x := by
  refine (congrArg (Option.map _) (lookup_name σ.blocks (named no) (named no') (fun x => update x j τ))).trans ?_
  rw [BlockSigner.State.attempt, Option.map_map, Option.map_map]
  refine congrArg (Option.map · _) (funext fun x => ?_)
  by_cases e : no' = no <;> by_cases e' : j' = j <;> simp [e, e', named_inj]

/-- The joint state changes at one attempt: its stages, its notes but for `dw`, and the lists of messages. -/
structure Joint.Moves (J J' : Joint) (sid : ℕ) (a : Slot) : Prop where
  s : J'.s = J.s
  p : J.p.Moves J'.p sid a
  keying : J'.n.keying = J.n.keying
  ref : J'.n.ref = J.n.ref
  notes : ∀ sid' a', ¬ (sid' = sid ∧ a' = a) → J'.n.tries sid' a' = J.n.tries sid' a'
  dw : (J'.n.tries sid a).dw = (J.n.tries sid a).dw
  runs : J'.box.runs = J.box.runs
  published : J'.box.published = J.box.published
  key : J'.box.key = J.box.key
  drawn : J'.box.coins = J.box.coins
  files : J'.box.files = J.box.files
  blocks : J'.box.blocks.map Prod.fst = J.box.blocks.map Prod.fst
  attempt : ∃ z, ∀ no j, J'.box.attempt (named no) j = (J.box.attempt (named no) j).map fun x =>
    if no = sid ∧ j = a then { x with stage := z } else x
namespace Joint.Moves
variable (m : J.Moves J' sid a)
include m
theorem A : J'.A O = J.A O := by rw [Joint.A, m.p.key, Joint.A]
theorem held_other {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) : J'.held sid' a' = J.held sid' a' := by
  obtain ⟨z, e⟩ := m.attempt
  rw [Joint.held, e, Joint.held]
  congr 1
  exact Option.map_congr (g := id) (fun x _ => if_neg h) |>.trans (Option.map_id ▸ rfl)
theorem held_same (sid' : ℕ) (a' : Slot) : (J'.held sid' a').x = (J.held sid' a').x ∧ (J'.held sid' a').E = (J.held sid' a').E ∧
    (J'.held sid' a').r = (J.held sid' a').r ∧ (J'.held sid' a').y = (J.held sid' a').y := by
  obtain ⟨z, e⟩ := m.attempt
  rw [Joint.held, e, Joint.held]
  cases J.box.attempt (named sid') a' with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some x => simp only [Option.map_some, Option.getD_some]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem dw_same (sid' : ℕ) (a' : Slot) : (J'.n.tries sid' a').dw = (J.n.tries sid' a').dw := by
  by_cases c : sid' = sid ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := c; exact m.dw
  · rw [m.notes _ _ c]
theorem keys_other {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) : J'.keys sid' a' = J.keys sid' a' := by
  funext K
  have c : J'.Clean sid' a' = J.Clean sid' a' := by simp only [Joint.Clean, m.notes _ _ h, m.held_other h]
  rw [Joint.keys, Joint.keys, c, m.p.tries _ _ h, m.notes _ _ h]
theorem fits_other {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) (dw pub) : J'.Fits O sid' a' dw pub = J.Fits O sid' a' dw pub := by
  simp only [Joint.Fits, Joint.trueV, m.p.tries _ _ h, m.notes _ _ h, m.held_other h, m.A, m.p.key, m.s]
/-- The invariant lasts if the attempt fits and the lists of messages match. -/
theorem facts (F : J.Facts O Q) {old k pub d dw} (hb : J.p.batch sid = some (old, k, pub, .ready d dw))
    (fits : J'.Fits O sid a (dw a) (pub a))
    (log : J'.box.log.map Prod.fst = J'.p.signed ∧ (J'.box.log.length : ℝ≥0∞) + J'.p.unopened ≤ lines18.m * J'.p.count.2) :
    J'.Facts O Q := by
  have len : J'.box.blocks.length = J.box.blocks.length := by simpa using congrArg List.length m.blocks
  refine { short := m.s ▸ F.short, caps := m.p.count ▸ F.caps, published := by rw [m.p.made, m.published]; exact F.published
           single := by rw [m.p.keying]; exact F.single
           coins := by rw [m.drawn, m.p.coins]; exact F.coins
           files := by rw [m.files, m.p.batch]; exact F.files
           room := F.room
           blank := ?_, runs := ?_, gen := ?_, seeded := ?_, kept := ?_, key := ?_, blocks := ⟨?_, fun x hx => ?_⟩
           idle := fun sid' h a' => ?_, batch := fun sid' old' k' pub' st h => ?_, log := log }
  · rw [m.p.made, m.runs, m.published, m.key, m.p.key, m.p.count, m.p.keying]; exact F.blank
  · rw [m.runs, m.p.made, m.p.count, m.p.keying]; exact F.runs
  · rw [m.p.keying, m.keying, m.s, m.key, m.p.key]; exact F.gen
  · rw [m.p.keying, m.keying]; exact F.seeded
  · rw [m.p.keying, m.p.key]; exact F.kept
  · rw [m.p.key, m.key, m.s]; exact F.key
  · rw [len, m.p.count]; exact F.blocks.1
  · obtain ⟨y, hy, e⟩ := List.mem_map.1 (m.blocks ▸ List.mem_map_of_mem (f := Prod.fst) hx)
    rw [← e, m.p.batch]; exact F.blocks.2 y hy
  · rw [m.p.batch] at h
    rw [m.p.tries _ _ fun c => h _ _ _ _ _ (c.1 ▸ hb)]; exact F.idle sid' h a'
  · rw [m.p.batch] at h
    obtain ⟨h1, h2, h3, h4⟩ := F.batch sid' old' k' pub' st h
    refine ⟨by rw [Public.Kept, m.p.keying]; exact h1, fun a' => ?_, fun e a' => ?_, fun d' dw' e => ⟨m.ref ▸ (h4 d' dw' e).1, fun a' => ?_⟩⟩
    · obtain ⟨z, e⟩ := m.attempt; rw [e, Option.isSome_map]; exact h2 a'
    · rw [m.held_other fun c => by rw [c.1, hb, e] at h; cases h]; exact h3 e a'
    · by_cases c : sid' = sid ∧ a' = a
      · obtain ⟨rfl, rfl⟩ := c
        rw [hb, e] at h; cases h; exact fits
      · rw [m.fits_other c]; exact (h4 d' dw' e).2 a'
/-- The secrets agree if the noise changes at this attempt alone, and its keys agree as the new stage reads them. -/
theorem agree (χ : F) (ν : ℕ → Noise) (e : Noise) (K : Keys AttemptRow)
    (h : (⟨0, 0, 0, 0, 0, J.keys sid a (e.2.2 a)⟩ : Try).Same (J'.p.tries sid a) ⟨0, 0, 0, 0, 0, J'.keys sid a K⟩) :
    Agree J'.p (J.plus O χ (update ν sid e)) (J'.plus O χ (update ν sid (e.1, e.2.1, update e.2.2 a K))) := by
  have n1 (i) : (update ν sid (e.1, e.2.1, update e.2.2 a K) i).1 = (update ν sid e i).1 ∧
      (update ν sid (e.1, e.2.1, update e.2.2 a K) i).2.1 = (update ν sid e i).2.1 := by
    by_cases c : i = sid
    · subst c; simp only [update_self, and_self]
    · simp only [update_of_ne c, and_self]
  refine ⟨m.s.symm, fun i g _ => ?_, fun i g _ => ⟨?_, fun _ => (n1 i).2.symm, funext fun a' => (m.held_same i a').2.2.2.symm, fun a' => ?_⟩,
    fun i g _ => by rw [Joint.plus, Joint.plus]; dsimp only; rw [Joint.keying, Joint.keying, m.keying, m.s]⟩
  · have : J'.keying O χ i = J.keying O χ i := by funext Δ; rw [Joint.keying, Joint.keying, m.keying, m.s]
    show (J.keying O χ i _).Same g (J'.keying O χ i _)
    rw [this, (n1 i).1]; exact .rfl' ..
  · simp only [Joint.plus, Joint.batch, m.s, m.ref]
  · obtain ⟨h1, h2, h3, h4⟩ := m.held_same i a'
    refine ⟨h1.symm, h2.symm, h3.symm, by simp only [Joint.plus, Joint.batch, m.A, h4, m.dw_same], ?_⟩
    by_cases c : i = sid ∧ a' = a
    · obtain ⟨rfl, rfl⟩ := c
      simp only [Joint.plus, Joint.batch, update_self]; exact h.2.2.2.2
    · have n2 : (update ν sid (e.1, e.2.1, update e.2.2 a K) i).2.2 a' = (update ν sid e i).2.2 a' := by
        by_cases c' : i = sid
        · subst c'; simp only [update_self]; exact update_of_ne (fun e => c ⟨rfl, e⟩) ..
        · simp only [update_of_ne c']
      simp only [Joint.plus, Joint.batch, m.keys_other c, n2]
      split <;> simp
end Joint.Moves

end Block.Sets.Core
