import KeyMoves.Proof.KeyedReal
import KeyMoves.Proof.ShiftTools
import KeyMoves.Proof.Born

/-! # Keys that are handed in during the game: the worlds between -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {σ α : Type}

/-- The worlds between: the code of the places runs on the true keys (`b = true`) or on zeros. -/
def midOn (D : Design T) (C : Picks T) (b own : Bool) (k : ℕ → T.V) := mid D C k (if b then k else 0) own
theorem midOn_hosts (b own : Bool) (k : ℕ → T.V) : Hosts (midOn D C b own k) := mid_hosts D C _ _ own
theorem mid_enrol (b own : Bool) (t : Pos T → Val T) (k k₀ : ℕ → T.V) (x : Act T) (z : State T × Named T) (r) (e : tabVal t (midOn D C b own k x z) = some r) :
    (r.2.1.births, if r.1.isSome then x.handed k₀ else k₀) = enrol D (z.1.births, k₀) x := by
  rw [midOn, mid, tabVal_host t _ (plain_midStep ..)] at e
  cases e
  generalize (if b then k else 0) = k₁
  cases hx : x.bears
  · have h := midStep_state D C k k₁ own t x z
    have : (((val t (step D C k₁ x z.1)).map (·.2)).getD z.1).births = z.1.births := by
      rcases e : val t (step D C k₁ x z.1) with _ | r
      exacts [rfl, step_births hx r (.of_val e)]
    rw [(handed_of (D := D) hx).1, (handed_of (k := k) hx).2, ite_self, ← this, ← h]
    cases val t (midStep D C k k₁ own x z) <;> rfl
  · have : midStep D C k k₁ own x z = (fun r => (r.1, r.2, z.2)) <$> step D C k₁ x z.1 := by
      cases x <;> first | rfl | simp [Act.bears] at hx
    rw [this, val_map]
    rcases e : val t (step D C k₁ x z.1) with _ | r
    · exact ((step_enrol k₀).2 t e).symm
    · exact (step_enrol k₀).1 r (.of_val e)
/-- The functionality reads born keys only. -/
theorem midStep_keys (hH : Injective D.H) {b own : Bool} {t : Pos T → Val T} {k k' k₀ x z tr} (h : Trace D C k₀ tr) (hs : z.1 ∈ tr)
    (e : x.bears = true ∨ Agree z.1.births k k') :
    val t (midStep D C k' (if b then k' else 0) own x z) = val t (midStep D C k (if b then k else 0) own x z) := by
  have e' : x.bears = true ∨ Agree z.1.births (if b then k' else 0) (if b then k else 0) := e.imp_right fun e g hg => by cases b <;> simp [e g hg]
  have same {c c' : Code T (List (Val T) × State T × Named T)} (m : Moves t t True id c c') : val t c' = val t c := m.out.trans (by simp)
  cases x
  case point p name =>
    exact same <| .same rfl fun ⟨K, j, G⟩ hm => .same rfl fun row hr => .pure fun _ => by
      rw [e.resolve_left (by simp [Act.bears]) _ (h.key_born hH hs (member_of hm).2 (.inl ⟨_, mem_of_lookup hr⟩))]; rfl
  case piece p kid U =>
    exact same <| .same rfl fun ⟨K, j, G⟩ hm => .same rfl fun w hw => .same rfl fun ⟨s, y⟩ _ => .same rfl fun now _ => .pure fun _ => by
      rw [e.resolve_left (by simp [Act.bears]) _ (h.key_born hH hs (member_of hm).2 (.inr ⟨_, _, hw⟩))]; rfl
  case stream => rfl
  case link => rfl
  all_goals simp only [midStep, step_keys e']
/-- Births do not read secrets or the table, so all worlds hold the same keys. -/
theorem keyed_mid (hH : Injective D.H) (b own : Bool) (t t' : Pos T → Val T) {xs ys : List (Act T)} (h : ys <:+ xs) :
    (stateAfter (keyed (midOn D C b own)) (({}, {}), 0) t ys).2 = keysAfter D C t' ys ∧
    (stateAfter (keyed (midOn D C b own)) (({}, {}), 0) t ys).1 = stateAfter (midOn D C b own (keysAfter D C t' xs)) ({}, {}) t ys ∧
    replies (keyed (midOn D C b own)) (({}, {}), 0) t ys = replies (midOn D C b own (keysAfter D C t' xs)) ({}, {}) t ys := by
  simp only [keysAfter_eq]
  refine ⟨congrArg Prod.snd (keyed_ledger (midOn_hosts b own) (·.1.births) t rfl (mid_enrol b own t) ys),
    keyed_fixed (midOn_hosts b own) (·.1.births) t rfl (mid_enrol b own t) (fun k k' x zs z hz e => ?_) h⟩
  obtain ⟨tr, htr⟩ := states_head D C (if b then k else 0) t zs
  simp only [midOn, mid, tabVal_host t _ (plain_midStep ..)]
  rw [midStep_keys hH (states_on D C _ t zs).trace (by rw [htr, hz, midOn, stateAfter_mid]; simp) e]
theorem midOn_ideal : midOn D C false true = ideal D C := by funext k; exact mid_ideal D C k

end KeyMoves
