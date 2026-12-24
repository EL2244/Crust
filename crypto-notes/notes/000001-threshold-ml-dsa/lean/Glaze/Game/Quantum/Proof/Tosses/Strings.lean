import Glaze.Game.Quantum.Proof.Tosses.StringsLate
/-! # Totals as seeds stay hidden until the last opening -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Seeding
open Common hiding box
open Common.Hop Classical Function
open MoulinUnaided.EngineWire.Tosses (Plan Hash Call State)
open Sessions.Desks
open Common.Hop.Moment (rest)
open JointTest.Quantum.Proof (Forwards)
open scoped ENNReal
variable {P : Plan} {n : ℕ}

/-- A simulation that may read the number of marked calls that are left. -/
theorem val_le_count {Q σ τ : Type} {R : Q → Type} {o : Q → Bool} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : ℕ → σ → τ → Prop) (step : ∀ x k s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (o x).toNat ≤ k → Rel k s t →
      (∀ r s' t', Rel (k - (o x).toNat) s' t' → F (r, s') ≤ F' (r, t')) → mean (h x s) F ≤ mean (h' x t) F') (p : Prog Q R Bool) :
    ∀ k s t, Law.Calls o p k → Rel k s t → val h (good fun _ => True) p s ≤ val h' (good fun _ => True) p t := by
  induction p with
  | ret a => intro k s t _ _; rw [val_ret, val_ret]; exact le_rfl
  | draw q f ih => intro k s t c e; rw [val_draw, val_draw]; exact avg_le_avg fun b hb => ih b k s t (c b hb) e
  | ask x f ih => intro k s t c e; rw [val_ask, val_ask]; exact step x k s t _ _ c.1 e fun r s' t' e' => ih r _ s' t' (c.2 r) e'
/-- The handles below the counter hold what is written, and the steps that are left have handles. -/
structure Kept (k : ℕ) (u : (State P × ℕ) × Held P n) (z : State P) : Prop where
  (blank : u.1.1.crs = fun _ => none) (state : z = put u.1.1 (written u.2)) (room : u.1.2 + k ≤ n)
  (full : ∀ p ∈ u.2.1, p.1 < u.1.2 ∧ u.2.2 (.inr (.own p.1 ())) ≠ none) (new : ∀ h : Fin n, u.1.2 ≤ h → u.2.2 (.inr (.own h ())) = none)
theorem written_more {t : Held P n} {h : Fin n} (full : ∀ p ∈ t.1, p.1 ≠ h ∧ t.2 (.inr (.own p.1 ())) ≠ none) (m u) :
    written (t.1 ++ [(h, m)], update t.2 (.inr (.own h ())) (some u)) =
      if true ∧ written t m = none then update (written t) m (some u) else written t := by
  funext m'
  have old {m' p} (e : t.1.find? (fun p => p.2 = m' ∧ Any p.1 ()) = some p) : written t m' = t.2 (.inr (.own p.1 ())) ∧ written t m' ≠ none := by
    have : written t m' = t.2 (.inr (.own p.1 ())) := by rw [written, e]; rfl
    exact ⟨this, this ▸ (full p (List.mem_of_find?_eq_some e)).2⟩
  rw [written, List.find?_append]
  cases e : t.1.find? fun p => p.2 = m' ∧ Any p.1 () with
  | some p =>
    have ne := (full p (List.mem_of_find?_eq_some e)).1
    refine (update_of_ne (fun e => ne (by cases e; rfl)) ..).trans ((old e).1.symm.trans ?_)
    split_ifs with c
    exacts [(update_of_ne (fun e' : m' = m => (old e).2 (e' ▸ c.2)) ..).symm, rfl]
  | none =>
    have no : written t m' = none := by rw [written, e]; rfl
    by_cases c : m = m'
    · subst c
      rw [if_pos ⟨rfl, no⟩, update_self, Option.none_or, List.find?_cons_of_pos (by simp)]
      exact update_self ..
    · rw [Option.none_or, List.find?_cons_of_neg (by simpa using c)]
      split_ifs
      exacts [((update_of_ne (Ne.symm c) ..).trans no).symm, no.symm]
theorem late_step (g : (z : Bundle P ⊕ BoxCell P n) → Both P n z) (x : Call P) (k u z) (F : x.Ans × _ → ℝ≥0∞) (F' : x.Ans × State P → ℝ≥0∞)
    (left : (!isG x).toNat ≤ k) (r : Kept k u z) (le : ∀ a u z, Kept (k - (!isG x).toNat) u z → F (a, u) ≤ F' (a, z)) :
    mean (Common.under (desk g) counted x u) F ≤ mean (fixed (tableOf g) (staged (bundles P) true true x z)) F' := by
  obtain ⟨⟨z, c⟩, t⟩ := u
  obtain ⟨blank, rfl, room, full, new⟩ := r
  dsimp only at blank room full new
  have base := desk_base (g := g) fun p m => (full p m).2
  have a := alike_first blank (written t)
  rw [Common.under]
  dsimp only
  rcases counted_cases (n := n) x (z, c) with ⟨e, no⟩ | ⟨s, j, k', cm, h, rfl, v, sd, e⟩ <;> rw [e]
  · rw [← a.staged x (no (by cases hx : isG x <;> simp [hx] at left ⊢; omega)), ← via_staged, fixed_map, ← fixed_over, plainly, lawWith_map,
      lawWith_up base, mean_map, mean_map, mean_map, mean_map]
    exact mean_mono _ fun y hy => le _ _ _ ⟨(staged_crs hy).trans blank, rfl, by dsimp only; omega, full, new⟩
  dsimp only at v h
  have one : 1 ≤ k := left
  have room' : c + 1 + (k - 1) ≤ n := by omega
  have ne (p) (m : p ∈ t.1) : p.1 ≠ ⟨c, h⟩ := fun e => (full p m).1.ne (congrArg Fin.val e)
  rw [lawWith_map, mean_map, mean_map, mean_seeding base]
  simp only [staged, show (put z (written t)).vowed = z.vowed from rfl, v]
  rw [mean_settling _ true sd, ← a.pieces, ← via_pieces, ← fixed_over]
  refine mean_mono _ fun r _ => ?_
  by_cases l : Settles (shown z s j k' cm r 0) s k'
  swap
  · rw [if_neg l, if_neg (show ¬ Settles (shown (put z (written t)) s j k' cm r 0) s k' from l)]
    exact mean_mono _ fun pad _ => le _ _ _ ⟨blank, rfl, room', fun p m => ⟨Nat.lt_succ_of_lt (full p m).1, (full p m).2⟩,
      fun h' l => new h' (Nat.le_of_succ_le l)⟩
  rw [if_pos l, if_pos (show Settles (shown (put z (written t)) s j k' cm r 0) s k' from l)]
  refine mean_mono _ fun o _ => ?_
  rw [desk_name ne, mean_map]
  refine mean_mono _ fun m _ => mean_mono _ fun v _ => ?_
  dsimp only
  rw [desk_own (t := (t.1 ++ [((⟨c, h⟩ : Fin n), m)], t.2)) (new ⟨c, h⟩ le_rfl), mean_map, if_pos rfl]
  refine mean_mono _ fun u _ => le _ _ _ ⟨blank, ?_, room', fun p hp => ?_, fun h' l => ?_⟩
  · exact congrArg (put _) (written_more (fun p m => ⟨ne p m, (full p m).2⟩) m u).symm
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨Nat.lt_succ_of_lt (full p hp).1, fun e => (full p hp).2 ((update_of_ne (fun e => ne p hp (Keyed.Cell.own.inj (Sum.inr.inj e)).1) ..).symm.trans e)⟩
    · cases List.mem_singleton.1 hp
      exact ⟨Nat.lt_succ_self _, fun e => nomatch (update_self ..).symm.trans e⟩
  · exact (update_of_ne (fun e => by cases e; exact absurd l (Nat.not_succ_le_self _)) ..).trans (new h' (Nat.le_of_succ_le l))
theorem late_le [Countable P.V] [Countable P.U] {p : Prog (Call P) (Call.Ans P) Bool} (c : Law.Calls (!isG ·) p n) :
    won (bothLaw P n) (fun z l => (toBox z).serve (Hop.under (Bundle.Ans P) lately) l) (fun _ => True) (rest counted (fun _ => True) p (.init P, 0)) [] ≤
      won (Bundle.law P) (staged (bundles P) true true) (fun _ => True) p (.init P) := by
  refine (averages_kept' isOwn ..).le' ((averages_won ..).read embeds_below.reads) fun g => ((val_rest (desk g) ..).trans_le ?_)
  simp only [and_self]
  exact val_le_count Kept (late_step g) p n _ _ c ⟨rfl, rfl, by simp, by simp, fun _ _ => rfl⟩
end Glaze.Game.Quantum.Tossing.Seeding
namespace Glaze.Game.Quantum.Tossing
open Common Common.Hop Seeding
theorem strings : Strings := by
  intro P _ _ B v n b c μ
  have le : n ≤ 2 * (P.N + 1) * (n + 2) := by nlinarith
  have bs := bounds_routed b c le
  have := keys P.M (Fin n) Unit (fun _ => P.U) Any (fun _ => P.ν) n _ _ (fun _ => by simp) (by convert bs using 2; rename_i x; cases x <;> rfl)
  rw [early_eq, late_eq, routed, Sessions.Desks.through] at this
  simp only [Gains.under, max_self, zero_add, one_mul, Fintype.card_fin] at this
  unfold gameIn
  rw [Moment.chance_box, Moment.chance_box]
  exact (Real.sqrt_le_sqrt (ENNReal.toReal_mono Sessions.Desks.won_ne_top (early_le (n := n) _))).trans (this.trans (add_le_add
    (Real.sqrt_le_sqrt (add_le_add (ENNReal.toReal_mono Sessions.Desks.won_ne_top (late_le (c ()))) le_rfl)) le_rfl))
end Glaze.Game.Quantum.Tossing
