import Block.Joined.Witness.Premises
/-! # A resharing passes the engine

The committees are those of `Joined.Witness.two`. Party 0 is corrupt and takes no part. The chance is shown to be positive and no more, and the
rounds after the final check are not played. -/
noncomputable section
namespace Block.Sizes
open Common Common.Threshold Moulin Finset Classical Function Block.Joined Block.Joined.Witness
open MoulinBlock.Engine MoulinBlock.Engine.Witness
open Block.Joined.Layout (coinOf opened)

/-- The parties 1 and 2 move the key to the parties 1, 2 and 3. -/
def move [Params] : Job two {0} 1 := ⟨.hand ({1, 2} : Finset (Fin 6)) 0 0 1⟩
/-- **An honest resharing on the engine is handed over.** A coordinator that relays all messages makes the session pass, and it is named and drawn. -/
def Moves : Prop := ∀ [Params] (Q : Caps) n (v : Entry), 0 < Q.resharings → 6 ≤ n →
  0 < chance 0 (rules n) (after Q two {0} 1).upper (fun _ _ => relays move (layout move) 9 v) fun _ w => let b := w.1.1.1.shared.1.1
    (b.drawn v.sid).isSome ∧ ∃ N, b.named v.sid = some (.reshare 0 ⟨v.key, two.com 0⟩ {1, 2} (two.com 1), N)

attribute [local irreducible] layout Block.Joined.handed
theorem moves : Moves := by
  intro _ Q n v hQ hn
  let K := rest Q two {0} 1
  have fit (ρ) (h : ρ < 2) : Fit (· ∈ ({0} : Finset ℕ)) (two.com ρ) := by
    rcases ρ with _ | _ | ρ
    · unfold Fit; simp only [Members.com, two]; refine ⟨le_rfl, by decide, by decide, ?_⟩
      convert (by decide : #(({0, 1, 2} : Finset ℕ).filter (· ∈ ({0} : Finset ℕ))) < 2) using 3; decide
    · unfold Fit; simp only [Members.com, two]; refine ⟨le_rfl, by decide, by decide, ?_⟩
      convert (by decide : #(({1, 2, 3} : Finset ℕ).filter (· ∈ ({0} : Finset ℕ))) < 2) using 3; decide
    · omega
  have ok : two.Ok {0} := ⟨by decide, fun ρ => if h : ρ < 2 then .inl (fit ρ h) else
    .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun j _ => by fin_cases j <;> simp [two] <;> omega), le_rfl, by show 2 ≤ 128; omega⟩⟩
  have ht : (move : Job two {0} 1).Ok := ⟨fun ρ h => by cases h; exact show 2 ≤ #(two.on 1) by decide, fun j h => mem_filter.2 ⟨mem_univ _, (mem_insert.1 h).elim (· ▸ rfl) fun e => mem_singleton.1 e ▸ rfl⟩,
    show 2 ≤ #({1, 2} : Finset (Fin 6)) by decide, one_ne_zero⟩
  let t : Task := .reshare 0 ⟨v.key, two.com 0⟩ {1, 2} (two.com 1)
  have tk : enrol Q false {0} .empty v.sid t =
      { Prep.empty with named := update Prep.empty.named v.sid (some (t, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (0, 1, 0) } :=
    congrArg (fun b : Prep => { b with coins := [] }) (if_pos ⟨rfl, ⟨fit 0 two_pos, show {1, 2} ⊆ (two.on 0).image two.card by decide, show 2 ≤ #({1, 2} : Finset ℕ) by decide, fit 1 one_lt_two⟩,
      ⟨Nat.zero_le _, hQ, Nat.zero_le _⟩, trivial⟩)
  refine MoulinBlock.Engine.Witness.relayed (U := (K.after layout).upper) (ρ := rules n) (n := 2) v (setup_ok ok) ht hn
    (disjoint_left.2 fun j hj c => by
      have c := (mem_filter.1 c).2
      rcases mem_union.1 hj with h | h
      · have h : j ∈ ({1, 2} : Finset (Fin 6)) := h
        revert h c; fin_cases j <;> simp [two]
      · have h : two.home j = 1 := (mem_filter.1 h).2
        revert h c; fin_cases j <;> simp [two]) (ruled K layout)
    (rules_ok fitting n move ht) (programs two {0} 1 move).1 (programs two {0} 1 move).2 one_pos
    (E := fun w => (w.1.1.1.shared.1.1.drawn v.sid).isSome ∧ ∃ N, w.1.1.1.shared.1.1.named v.sid = some (t, N)) (fun _ _ => id)
    (((K.law_step layout _ _).trans (K.law_pure _ _)).symm ▸ (PMF.mem_support_pure_iff ..).2 rfl) fun e he r hr => ?_
  have et : taskOf v.key (coinOf e.told) e.t = t := (congrArg (taskOf v.key _) he).trans
    (congrArg (Task.reshare 0 _ · _) (by decide : ({1, 2} : Finset (Fin 6)).image two.card = {1, 2}))
  have h1 := (K.law_step layout (K.handOver v e _) _).symm.trans (rfl : _ = distM 0 ((K.after layout).upper.enter v e _)) ▸ hr
  have h2 (w : K.St) (h : Takes Q false {0} w.1.1.shared.1.1 v.sid (taskOf v.key (coinOf e.told) e.t)) : K.handOver v e w =
      sample (Block.Joined.handed v (honestPart e)) >>= fun f => pure (some (),
        entered Q false {0} w.1 v.sid (taskOf v.key (coinOf e.told) e.t) (Live e.t (opened e.told)) f, w.2) :=
    (if_pos trivial).trans (congrArg _ (if_pos h))
  rw [h2 _ (by rw [et]; exact ⟨rfl, by erw [tk]; simp⟩)] at h1
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
  obtain ⟨f, -, hf⟩ := (PMF.mem_support_bind_iff ..).1 hy
  cases (PMF.mem_support_pure_iff ..).1 hf
  rw [et]
  exact ⟨by simp [entered], _, by simp only [entered]; erw [tk]; exact update_self ..⟩
end Block.Sizes
