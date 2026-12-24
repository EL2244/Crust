import MoulinUnaided.Proof.Core.Base
import MoulinUnaided.Proof.Core.AlgebraTry
/-! # Calls that move one attempt -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open scoped ENNReal
variable {O : Table} {Q : Caps} {J J' : Joint} {sid : ℕ} {a : Slot}

theorem block_inj {sid sid' : ℕ} {k k' : Size} {b b' : Fin 8} (h : block sid k b = block sid' k' b') : sid = sid' ∧ b = b' := by
  have := congrArg Prod.fst h
  simp only [block] at this
  exact ⟨by omega, Fin.ext (by omega)⟩
theorem lookup_map_if {κ β : Type} [BEq κ] [LawfulBEq κ] [DecidableEq κ] (l : List (κ × β)) (no no' : κ) (f : β → β) :
    (l.map fun b => if b.1 = no then (no, f b.2) else b).lookup no' = (l.lookup no').map fun x => if no' = no then f x else x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : k = no <;> by_cases e' : no' = k <;> simp_all [List.lookup_cons, beq_iff_eq, beq_eq_false_iff_ne.2]
theorem attempt_set (σ : IdealSigner.State) (no no' : IdealSigner.BlockId) (j j' : Fin 4) (τ : IdealSigner.Attempt) :
    (σ.setAttempt no j τ).attempt no' j' = (σ.attempt no' j').map fun x => if no' = no ∧ j' = j then τ else x := by
  refine (congrArg (Option.map _) (lookup_map_if σ.blocks no no' (fun x => update x j τ))).trans ?_
  rw [IdealSigner.State.attempt, Option.map_map, Option.map_map]
  refine congrArg (Option.map · _) (funext fun x => ?_)
  by_cases e : no' = no <;> by_cases e' : j' = j <;> simp [e, e']

/-- The public state changes at one attempt, and in the list of signed messages. -/
structure Public.Moves (p p' : Public) (sid : ℕ) (a : Slot) : Prop where
  key : p'.key = p.key
  made : p'.made = p.made
  count : p'.count = p.count
  keying : p'.keying = p.keying
  batch : p'.batch = p.batch
  tries : ∀ sid' a', ¬ (sid' = sid ∧ a' = a) → p'.tries sid' a' = p.tries sid' a'
theorem update_two {β : Type} (f : ℕ → Slot → β) (x : β) {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) :
    update f sid (update (f sid) a x) sid' a' = f sid' a' := by
  by_cases e : sid' = sid
  · subst e; rw [update_self, update_of_ne fun e => h ⟨rfl, e⟩]
  · rw [update_of_ne e]
theorem Public.moves_set (p : Public) (x : TryStage) (l : List Bytes) : p.Moves { p.setTry sid a x with signed := l } sid a :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ h => update_two _ _ h⟩
theorem Public.setTry_self (p : Public) (x : TryStage) : (p.setTry sid a x).tries sid a = x := by simp [Public.setTry]
theorem Notes.setTry_self (n : Notes) (x : TryNote) : (n.setTry sid a x).tries sid a = x := by simp [Notes.setTry]
/-- Agreement lasts when one attempt moves to a stage that reads no more keys. -/
theorem Agree.moves {p p' : Public} {u u' : Secrets} (h : Agree p u u') (m : p.Moves p' sid a)
    (e : (p.batch sid).isSome → ((u.batch sid).tries a).Same (p'.tries sid a) ((u'.batch sid).tries a)) : Agree p' u u' := by
  refine ⟨h.s, m.keying ▸ h.keying, fun sid' g hg => ?_, m.batch ▸ h.wide⟩
  rw [m.batch] at hg
  obtain ⟨h1, h2, h3, h4⟩ := h.batch sid' g hg
  refine ⟨h1, h2, h3, fun a' => ?_⟩
  by_cases c : sid' = sid ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := c; exact e (Option.isSome_of_mem hg)
  · rw [m.tries _ _ c]; exact h4 a'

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
  blocks : J'.box.blocks.map Prod.fst = J.box.blocks.map Prod.fst
  attempt : ∃ z, ∀ no j, J'.box.attempt no j = (J.box.attempt no j).map fun x =>
    if no = block sid (J.size sid) a.1 ∧ j = a.2 then { x with stage := z } else x
namespace Joint.Moves
variable (m : J.Moves J' sid a)
include m
theorem size (sid' : ℕ) : J'.size sid' = J.size sid' := by rw [Joint.size, m.p.batch, Joint.size]
theorem A : J'.A O = J.A O := by rw [Joint.A, m.p.key, Joint.A]
theorem held_other {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) : J'.held sid' a' = J.held sid' a' := by
  obtain ⟨z, e⟩ := m.attempt
  rw [Joint.held, m.size, e, Joint.held]
  congr 1
  refine Option.map_congr (g := id) (fun x _ => if_neg fun c => h ?_) |>.trans (Option.map_id ▸ rfl)
  exact ⟨(block_inj c.1).1, Prod.ext (block_inj c.1).2 c.2⟩
theorem held_same (sid' : ℕ) (a' : Slot) : (J'.held sid' a').x = (J.held sid' a').x ∧ (J'.held sid' a').E = (J.held sid' a').E ∧
    (J'.held sid' a').r = (J.held sid' a').r ∧ (J'.held sid' a').y = (J.held sid' a').y := by
  obtain ⟨z, e⟩ := m.attempt
  rw [Joint.held, m.size, e, Joint.held]
  cases J.box.attempt (block sid' (J.size sid') a'.1) a'.2 with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some x => simp only [Option.map_some, Option.getD_some]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem dw_same (sid' : ℕ) (a' : Slot) : (J'.n.tries sid' a').dw = (J.n.tries sid' a').dw := by
  by_cases c : sid' = sid ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := c; exact m.dw
  · rw [m.notes _ _ c]
theorem keys_other {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) : J'.keys sid' a' = J.keys sid' a' := by
  funext K
  have c : J'.Clean sid' a' = J.Clean sid' a' := by simp only [Joint.Clean, m.notes _ _ h, m.held_other h, m.size]
  rw [Joint.keys, Joint.keys, c, m.p.tries _ _ h, m.notes _ _ h]
theorem fits_other {sid' : ℕ} {a' : Slot} (h : ¬ (sid' = sid ∧ a' = a)) (dw pub) : J'.Fits O sid' a' dw pub = J.Fits O sid' a' dw pub := by
  simp only [Joint.Fits, Joint.trueV, m.p.tries _ _ h, m.notes _ _ h, m.held_other h, m.size, m.A, m.p.key, m.s]
/-- The invariant lasts if the attempt fits and the lists of messages match. -/
theorem facts (F : J.Facts O Q) {old k pub d dw} (hb : J.p.batch sid = some (old, k, pub, .ready d dw))
    (fits : J'.Fits O sid a (dw a) (pub a))
    (log : J'.box.log.map Prod.fst = J'.p.signed ∧ (J'.box.log.length : ℝ≥0∞) + J'.p.unopened ≤ 32 * J'.p.count.2) :
    J'.Facts O Q := by
  have len : J'.box.blocks.length = J.box.blocks.length := by simpa using congrArg List.length m.blocks
  refine { short := m.s ▸ F.short, caps := m.p.count ▸ F.caps, published := by rw [m.p.made, m.published]; exact F.published
           single := by rw [m.p.keying]; exact F.single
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

/-- The budget pays 1 when an open attempt ends. -/
theorem Public.Moves.budget {p p' : Public} (m : p.Moves p' sid a) (h : p.tries sid a ≠ .done ∧ p.tries sid a ≠ .fresh)
    (hs : p'.signed = p.signed) (hb : (p.batch sid).isSome)
    {c : ℝ≥0∞} (hc : c ≤ if p'.tries sid a = .done then 1 else 0) : budget Q p' + c ≤ budget Q p := by
  rw [Core.budget, Core.budget, m.made, m.count, m.keying, hs, add_assoc]
  refine add_le_add le_rfl ((tsum_le_of_at sid (d := 0) (fun j hj => ?_) ?_).trans_eq (add_zero _))
  · simp only [batchCredit, m.batch, m.tries j _ fun c => hj c.1]
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hb
    simp only [batchCredit, m.batch, hx, add_zero, add_assoc]
    refine add_le_add le_rfl ((add_le_add le_rfl hc).trans ?_)
    split_ifs with e
    · rw [← Nat.cast_add_one, Nat.cast_le]
      refine card_lt_card ⟨fun b hb => ?_, fun s => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hb ⊢
        rwa [m.tries _ _ fun c => hb.1 (by rw [c.2]; exact e)] at hb
      · simpa [e] using s (mem_filter.2 ⟨mem_univ a, h⟩)
    · rw [add_zero, Nat.cast_le]
      refine card_le_card fun b hb => ?_
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      by_cases c : b = a
      · rwa [c]
      · rwa [m.tries _ _ fun c' => c c'.2] at hb
/-- An attempt that opens takes its credit from the cap on attempts. -/
theorem Public.Moves.budget_open {p p' : Public} (m : p.Moves p' sid a) {msg} (hs : p'.signed = msg :: p.signed)
    (room : p.signed.length < Q.attempts) (hb : (p.batch sid).isSome) : Core.budget Q p' + 0 ≤ Core.budget Q p := by
  have u : ∑' j, batchCredit Q p' j + 0 ≤ ∑' j, batchCredit Q p j + 1 := tsum_le_of_at sid
    (fun j hj => by simp only [batchCredit, m.batch, m.tries j _ fun c => hj c.1]) (by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hb
      simp only [batchCredit, m.batch, hx, add_zero, add_assoc]
      refine add_le_add le_rfl ?_
      rw [← Nat.cast_add_one, Nat.cast_le]
      refine (card_le_card (t := insert a _) fun b hb => ?_).trans (card_insert_le ..)
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
      by_cases c : b = a
      · exact .inl c
      · exact .inr (by rwa [m.tries _ _ fun c' => c c'.2] at hb))
  rw [Core.budget, Core.budget, m.made, m.count, m.keying, hs, List.length_cons, add_assoc,
    show Q.attempts - p.signed.length = Q.attempts - (p.signed.length + 1) + 1 by omega]
  refine (add_le_add le_rfl u).trans (le_of_eq ?_)
  push_cast; ring
/-- The count of unopened attempts does not grow, and drops by 1 when an attempt is opened. -/
theorem Public.Moves.unopened {p p' : Public} (m : p.Moves p' sid a) (h : p'.tries sid a ≠ .fresh) (hb : (p.batch sid).isSome) :
    p'.unopened + (if p.tries sid a = .fresh then 1 else 0) ≤ p.unopened := by
  refine (tsum_le_of_at sid (d := 0) (fun j hj => ?_) ?_).trans_eq (add_zero _)
  · simp only [m.batch, m.tries j _ fun c => hj c.1]
  · simp only [m.batch, hb, if_true, add_zero]
    have sub : ({b | p'.tries sid b = .fresh} : Finset Slot) ⊆ ({b | p.tries sid b = .fresh} : Finset Slot) := fun b hb => by
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      rwa [m.tries _ _ fun c => h (by rw [← c.2]; exact hb)] at hb
    split_ifs with e
    · rw [← Nat.cast_add_one, Nat.cast_le]
      exact card_lt_card ⟨sub, fun s => h (mem_filter.1 (s (mem_filter.2 ⟨mem_univ a, e⟩))).2⟩
    · rw [add_zero, Nat.cast_le]; exact card_le_card sub
end MoulinUnaided.Core
