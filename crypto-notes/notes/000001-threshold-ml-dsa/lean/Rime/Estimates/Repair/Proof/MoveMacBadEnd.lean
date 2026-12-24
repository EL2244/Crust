import Rime.Estimates.Repair.Proof.MoveMacBadChance
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G}

def Only (m : List Made) (U : Tab (V3 T)) : Prop := ∀ i, i ∉ m.map Made.input → U (.inl (macPt i)) = none
theorem count_cons (l : List (Input × Dig)) {i : Input} {is : List Input} (h : i ∉ is) :
    ((l.filter (·.1 = i)).map (·.2)).length + l.countP (·.1 ∈ is) = l.countP (·.1 ∈ i :: is) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.length_map, List.mem_cons] at ih
    by_cases a : e.1 = i
    · have b : e.1 ∉ is := a ▸ h
      simp only [List.filter_cons, List.countP_cons, List.length_map, List.mem_cons, a, h, decide_true, decide_false,
        if_true, true_or, List.length_cons, ← ih]
      simp; omega
    · by_cases b : e.1 ∈ is <;>
        simp only [List.filter_cons, List.countP_cons, List.length_map, List.mem_cons, a, b, decide_true, decide_false,
          if_true, false_or, ← ih] <;> (simp; try omega)
theorem tests_le (l : List (Input × Dig)) (is : List Input) (nd : is.Nodup) (U : Tab (V3 T))
    (new : ∀ i ∈ is, U (.inl (macPt i)) = none) :
    lazy law3 (tests (T := T) l is) U true ≤ l.countP (·.1 ∈ is) * unit512 := by
  induction is generalizing U with
  | nil => simp [tests, lazy_pure]
  | cons i is ih =>
    obtain ⟨ni, nd⟩ := List.nodup_cons.1 nd
    have key (v : Dig) (U' : Tab (V3 T)) (h : ∀ i', i' ≠ i → U' (.inl (macPt i')) = U (.inl (macPt i'))) :
        lazy law3 (if (i, v) ∈ l then pure true else tests (T := T) l is) U' true ≤
          indB (decide (v ∈ (l.filter (·.1 = i)).map (·.2))) + l.countP (·.1 ∈ is) * unit512 := by
      split_ifs with e
      · have : v ∈ (l.filter (·.1 = i)).map (·.2) := List.mem_map.2 ⟨(i, v), List.mem_filter.2 ⟨e, by simp⟩, rfl⟩
        exact (PMF.coe_le_one ..).trans (le_add_right (by simp only [indB, this, decide_true, if_true, le_refl]))
      · exact le_add_left (ih nd U' fun i' hi => (h i' fun q => ni (q ▸ hi)).trans (new i' (List.mem_cons_of_mem _ hi)))
    change lazy law3 (.ask (.inl (macPt i)) fun v : Dig => if (i, v) ∈ l then pure true else tests (T := T) l is) U true ≤ _
    have fin (μ : PMF Dig) (hμ : ∀ a, μ a ≤ unit512) : avg μ (fun v => indB (decide (v ∈ (l.filter (·.1 = i)).map (·.2))) +
        l.countP (·.1 ∈ is) * unit512) ≤ l.countP (·.1 ∈ i :: is) * unit512 := by
      rw [avg_add, avg_const, ← count_cons l ni, Nat.cast_add, add_mul]
      exact add_le_add (hit_le μ hμ _) le_rfl
    refine le_of_eq_of_le ((congrArg (· true) (lazy_ask_none (ν := law3) (z := .inl (macPt i)) _
      (new i List.mem_cons_self))).trans (bind_true _ _)) ?_
    refine le_trans (avg_le_avg fun v _ => ?_) (fin (law3 (T := T) (.inl (macPt i))) (law3_mac i))
    apply key
    exact fun i' n => upd_ne U _ fun q => n (macPt_inj (Sum.inl.inj q))
theorem opens_support (m : List Made) (gs : List Guess) (U : Tab (V3 T)) :
    ∀ r ∈ (lazyT law3 (opens (T := T) m gs) U).support,
      SameMacs U r.2 ∧ (∀ e ∈ r.1, e.1 ∉ m.map Made.input) ∧ r.1.length ≤ gs.length := by
  induction gs generalizing U with
  | nil =>
    intro r hr
    simp only [opens, lazyT_pure, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact ⟨fun _ => rfl, fun _ h => (by cases h), le_rfl⟩
  | cons u gs ih =>
    have key (i : Input) (U' : Tab (V3 T)) (e : SameMacs U U') : ∀ r ∈ (lazyT law3
        ((fun r => if i ∈ m.map Made.input then r else (i, u.b.2) :: r) <$> opens (T := T) m gs) U').support,
        SameMacs U r.2 ∧ (∀ e ∈ r.1, e.1 ∉ m.map Made.input) ∧ r.1.length ≤ (u :: gs).length := by
      intro r hr
      rw [lazyT_map] at hr
      obtain ⟨r₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨a, b, c⟩ := ih U' r₁ h₁
      refine ⟨e.trans a, ?_⟩
      dsimp only
      split_ifs with n
      · exact ⟨b, c.trans (Nat.le_succ _)⟩
      · exact ⟨fun e he => (List.mem_cons.1 he).elim (fun q => q ▸ n) (b e), Nat.succ_le_succ c⟩
    intro r hr
    change r ∈ (lazyT law3 (.ask (.inl (Spot.fresh u.k (.box u.b.2))) fun y : B (32 * G.width) =>
      (fun r => if (u.k, u.gid, u.j, xorBytes u.b.1 y.bytes ++ u.tail) ∈ m.map Made.input then r
        else ((u.k, u.gid, u.j, xorBytes u.b.1 y.bytes ++ u.tail), u.b.2) :: r) <$> opens (T := T) m gs) U).support at hr
    cases e : U (.inl (Spot.fresh u.k (.box u.b.2))) with
    | some y => rw [lazyT_ask_some _ e] at hr; exact key _ U (fun _ => rfl) r hr
    | none =>
      rw [lazyT_ask_none _ e] at hr
      obtain ⟨y, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact key _ _ (sameMacs_update (ne_macPt rfl) y) r hr
theorem bad_end (s : St T) (U : Tab (V3 T)) (h : Only s.1.1.made U) :
    lazy law3 (bad s) U true ≤ indB s.2.flag + s.2.guesses.length * unit512 := by
  unfold bad
  split_ifs with f
  · exact (PMF.coe_le_one ..).trans (le_add_right (by simp only [indB, f, if_true, le_refl]))
  rw [lazy_bind, bind_true]
  refine le_add_left ((avg_le_avg fun r hr => ?_).trans (avg_const _ _).le)
  obtain ⟨a, b, c⟩ := opens_support _ _ U r hr
  refine (tests_le _ _ (List.nodup_dedup _) _ fun i hi => ?_).trans ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hi)
    exact (a _).trans (h _ (b e he))
  · exact mul_le_mul_left (Nat.cast_le.2 (List.countP_le_length.trans c)) _
end Rime.Estimates.Repair.Moves.MacHop
