import Ml87.Glaze.Game.Proof.Sessions.StepsReal
import Ml87.Glaze.Game.Proof.Keys
-- A copy of `Glaze.Game.Proof.Sessions.Long` at the constants of ML-DSA-87.
/-! # Sessions: long entries are rare -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public)

/-- The calls other than a join. -/
def Inner.apart : Inner Γ → Prop | .act _ (.join ..) => False | _ => True
theorem note_long (w : Watch Γ) (s s' : Real Γ) (y : Inner Γ) (hy : y.apart) (v : y.Ans) (h : (w.note U s s' y v).stop = some .long) :
    w.stop = some .long := by
  have halt (c : Option (Cause Γ)) (hc : c ≠ some .long) (h : (w.halt c).stop = some .long) : w.stop = some .long := by
    rcases e : w.stop with _ | c' <;> simp_all [Watch.halt]
  rcases y with _ | z | _ | ⟨i, x⟩
  any_goals exact h
  · exact halt _ (by split_ifs <;> simp) h
  cases x
  case join => exact hy.elim
  any_goals exact h
  all_goals exact halt _ (by split_ifs <;> simp) h
theorem runs_hashes {ok : Op Γ → Prop} (h : ∀ x, ok (.hash x)) (pk m) :
    Runs ok (fun _ => True) (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := ⟨h _, fun _ => ⟨h _, fun _ => trivial⟩⟩
theorem runs_steer {ok : Op Γ → Prop} (h : ∀ x, ok (.hash x)) (t mu x) : Runs ok (fun _ => True) (steer (Γ := Γ) t k mu x) :=
  (Runs.each (P := fun _ _ => True) fun _ => by exact ⟨h _, fun _ => trivial⟩).bind fun _ _ =>
    (Runs.each (P := fun _ _ => True) fun _ => by exact ⟨h _, fun _ => trivial⟩).bind fun _ _ => Runs.pure trivial
/-- The operations that the steps Score, Prove and Answer use. -/
def Op.late : Op Γ → Prop | .join .. | .commit .. | .open .. => False | _ => True
/-- Score, Prove and Answer keep the ledger, or move one block to a stage after Reveal. -/
theorem control_late (i run) (x : In Γ) (hx : 5 ≤ kind (.step i run (.inr x) : Move (scheme Γ))) (l : Ledger Γ) :
    Runs Op.late (fun r => r.2 = l ∨ ∃ id b st, ∃ p ∈ l.pools id, r.2 = l.staged id p b st ∧ st ≠ .fresh ∧ ∀ cm, st ≠ .committed cm)
      (control k i run (.inr x) l) := by
  cases x with
  | join | ready | commit | reveal => simp [kind] at hx
  | score id b seeds =>
    simp only [control]
    split
    · rename_i p e
      split
      · refine (runs_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => Runs.ite (fun _ =>
          (runs_hashes (fun _ => trivial) ..).bind fun _ _ => Runs.bind (Runs.each (P := fun _ _ => True) fun n => ?_)
            fun _ _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩) fun _ => .inl rfl
        refine (runs_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ =>
          (runs_steer k (fun _ => trivial) ..).bind fun c _ => Runs.map ?_
        cases c
        · trivial
        · exact ⟨trivial, fun _ => trivial⟩
      · exact .inl rfl
    · exact .inl rfl
  | prove id b n os =>
    simp only [control]
    split
    · rename_i p e
      have used (st : Stage Γ) (h : st ≠ .fresh ∧ ∀ cm, st ≠ .committed cm) : l.staged id p b st = l ∨ ∃ id' b' st', ∃ p' ∈ l.pools id',
          l.staged id p b st = l.staged id' p' b' st' ∧ st' ≠ .fresh ∧ ∀ cm, st' ≠ .committed cm := .inr ⟨id, b, _, p, e, rfl, h⟩
      split
      · split
        · exact Runs.ite (fun _ => ⟨trivial, fun _ => Runs.ite (fun _ => used _ ⟨nofun, nofun⟩) fun _ => used _ ⟨nofun, nofun⟩⟩)
            fun _ => used _ ⟨nofun, nofun⟩
        · exact used _ ⟨nofun, nofun⟩
      · exact .inl rfl
    · exact .inl rfl
  | answer id b =>
    simp only [control]
    split
    · rename_i p e
      split
      · exact (runs_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => Runs.ite
          (fun _ => ⟨trivial, fun _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩⟩) fun _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩
      · exact .inl rfl
    · exact .inl rfl
/-- Only the step Join asks to join. -/
theorem control_apart (i run) (x : Command (types Γ) ⊕ In Γ) (hx : kind (.step i run x : Move (scheme Γ)) ≠ 2) (l : Ledger Γ) :
    Runs (fun y => (Inner.act i y).apart) (fun _ => True) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> trivial
  have late (h) := (control_late k i run x h l).mono (ok₂ := fun y => (Inner.act i y).apart) (P₂ := fun _ => True)
    (fun y h => by cases y <;> first | trivial | exact h.elim) fun _ _ => trivial
  cases x with
  | join => exact (hx rfl).elim
  | score | prove | answer => exact late (by simp [kind])
  | ready id =>
    simp only [control]
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
  | commit id b =>
    simp only [control]
    split
    · exact Runs.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
    · trivial
  | reveal id b cms sums =>
    simp only [control]
    split
    · exact Runs.ite (fun _ => (runs_hashes (fun _ => trivial) ..).bind fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
        fun _ => trivial
    · trivial
theorem joins_add (w : Log (scheme Γ)) (i run x o n) : joins (w.add (.step i run x o n)) =
    match x with | .inr (.join id _ B) => insert (id, B) (joins w) | _ => joins w := by
  rcases x with x | x
  · rfl
  · cases x <;> simp [joins, Log.add]
theorem ruling_apart (x : Move (scheme Γ)) (hx : kind x ≠ 2) (t : Top Γ) :
    Runs Inner.apart (fun r => joins r.2.1 = joins t.1) (ruling U Qa Qs k x t) := by
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨trivial, fun _ => rfl⟩
  · exact ⟨trivial, fun _ => rfl⟩
  · refine Runs.ite (fun _ => Runs.map (((control_apart k i run x hx _).via (ok' := Inner.apart)
      fun y hy => by exact ⟨hy, fun _ => trivial⟩).mono (fun _ h => h) fun r _ => ?_)) fun _ => rfl
    rw [joins_add]
    rcases x with x | x
    · rfl
    · cases x <;> first | rfl | exact (hx rfl).elim
  · exact rfl
  · exact Runs.ite (fun _ => ⟨trivial, fun _ => rfl⟩) fun _ => rfl

/-! ## The potential -/
/-- The entries that hidden parties may still draw, for the pools `J` that were asked for. -/
def credit (J : Finset (B32 × ℕ)) (z : Pools Γ) : ℕ :=
  #U.1ᶜ * (Qa - ∑ p ∈ J, p.2 * Γ.ρ.K) + ∑ p ∈ J, p.2 * Γ.ρ.K * #{i ∈ U.1ᶜ | ¬ joinedIn z p.1 i}
theorem credit_more (J) {z z' : Pools Γ} (h : More z z') : credit U Qa J z' ≤ credit U Qa J z := by
  unfold credit; gcongr with p _ i; exact h _ _
theorem credit_insert (J : Finset (B32 × ℕ)) (x) (z : Pools Γ) (h : ∑ p ∈ insert x J, p.2 * Γ.ρ.K ≤ Qa) :
    credit U Qa (insert x J) z ≤ credit U Qa J z := by
  by_cases e : x ∈ J
  · rw [insert_eq_of_mem e]
  simp only [credit, sum_insert e] at h ⊢
  have : #{i ∈ U.1ᶜ | ¬ joinedIn z x.1 i} ≤ #U.1ᶜ := card_filter_le ..
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h
  rw [hc, Nat.add_sub_cancel_left, show x.2 * Γ.ρ.K + ∑ p ∈ J, p.2 * Γ.ρ.K + c - ∑ p ∈ J, p.2 * Γ.ρ.K = x.2 * Γ.ρ.K + c by omega]
  nlinarith [Nat.mul_le_mul_left (x.2 * Γ.ρ.K) this]
theorem credit_join {J : Finset (B32 × ℕ)} {x} (hx : x ∈ J) {z z' : Pools Γ} (h : More z z') {i} (hi : i ∉ U.1)
    (h0 : ¬ joinedIn z x.1 i) (h1 : joinedIn z' x.1 i) : credit U Qa J z' + x.2 * Γ.ρ.K ≤ credit U Qa J z := by
  simp only [credit, ← add_sum_erase _ _ hx]
  have a : #{i ∈ U.1ᶜ | ¬ joinedIn z' x.1 i} + 1 ≤ #{i ∈ U.1ᶜ | ¬ joinedIn z x.1 i} :=
    card_lt_card ⟨fun l hl => mem_filter.2 ⟨(mem_filter.1 hl).1, fun e => (mem_filter.1 hl).2 (h _ _ e)⟩,
      fun s => (mem_filter.1 (s (mem_filter.2 ⟨mem_compl.2 hi, h0⟩))).2 h1⟩
  have b : ∑ p ∈ J.erase x, p.2 * Γ.ρ.K * #{i ∈ U.1ᶜ | ¬ joinedIn z' p.1 i} ≤
      ∑ p ∈ J.erase x, p.2 * Γ.ρ.K * #{i ∈ U.1ᶜ | ¬ joinedIn z p.1 i} := by gcongr with p _ i; exact h _ _
  nlinarith [Nat.mul_le_mul_left (x.2 * Γ.ρ.K) a]
theorem check_join (i id S B) (z : Pools Γ) : Runs (fun _ => False) (fun r => More z r.2 ∧ (r.1 = true → joinedIn r.2 id i) ∧
    (r.1 = false → joinedIn r.2 id i → joinedIn z id i)) (check (some i) (.join id S B) z) := by
  have more := runs_check (some i) (.join id S B) z
  unfold check at more ⊢
  rcases e : poolFor z (.join id S B) with _ | p <;> rw [e] at more
  · exact ⟨more, nofun, fun _ h => h⟩
  refine ⟨more, ?_⟩
  dsimp only
  split_ifs with c
  · exact ⟨fun _ => ⟨_, update_self .., mem_insert_self ..⟩, nofun⟩
  refine ⟨nofun, fun _ ⟨q, hq, hi⟩ => ?_⟩
  obtain rfl : p = q := by simpa [Ask.pool] using hq
  rcases e' : z id with _ | q <;> simp only [poolFor, e', Option.none_or, Option.some_or] at e
  · split_ifs at e; cases e; simp at hi
  · cases e; exact ⟨_, e', hi⟩
theorem each_long {α : Type} (p : PMF α) (E : α → Prop) {ℓ : ℝ≥0∞} (h : mean p (fun a => ind (E a)) ≤ ℓ) (n : ℕ) :
    mean (each n fun _ => p) (fun v => ind (∃ j, E (v j))) ≤ n * ℓ := by
  refine le_trans (mean_mono _ fun v _ => ind_mono fun ⟨j, e⟩ => ⟨j, mem_univ j, e⟩)
    ((mean_ind_exists_le univ _ fun j (v : Fin n → α) => E (v j)).trans ((sum_le_sum (g := fun _ => ℓ) fun j _ => ?_).trans (by simp)))
  rw [mean_each_update _ j]; simpa using h
variable {ℓ : ℝ≥0∞} (hl : ∀ κ, mean (listed κ) (fun p => ind ¬ p.1.Fits) ≤ ℓ)
include hl
/-- A join pays for its own entries. -/
theorem join_long (i id S B) (s : Real Γ) (T : Tab (Hashes Γ)) (h0 : ¬ joinedIn s.pools id i) :
    mean (lawWith (ro (laws Γ)) (real k (.act i (.join id S B)) s) T) (fun r => if joinedIn r.1.2.pools id i then ind (r.1.1 = false)
      else (B * Γ.ρ.K : ℕ) * ℓ) ≤ (B * Γ.ρ.K : ℕ) * ℓ := by
  simp only [real, operate, ask, mean_lawWith_map, serve_seq, serve_call, mean_lawWith_seq]
  refine mean_le _ fun u hu => ?_
  obtain ⟨-, yes, no⟩ := (check_join i id S B s.pools).result u hu
  rcases u with ⟨⟨_ | _, z⟩, T'⟩
  · simp only [Bool.false_eq_true, if_false, serve_pure, mean_lawWith_pure]
    rw [if_neg fun e => h0 (no rfl e)]
  simp only [if_true, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine le_trans (mean_mono _ fun d _ => ?_) (each_long _ _ (hl _) _)
  split_ifs with c
  · simp only [serve_seq, serve_call, serve_pure, mean_lawWith_seq, mean_lawWith_pure]
    refine mean_le _ fun v hv => ?_
    rw [if_pos ((runs_check (some i) (.enter id _) z).result v hv id i (yes rfl))]; simp
  · simp only [serve_pure, mean_lawWith_pure]
    rw [if_pos (yes rfl)]
    refine ind_mono fun _ => by_contra fun all => c fun n e he => ?_
    split_ifs at he with hn
    · cases he; exact by_contra fun f => all ⟨_, f⟩
    · cases he
/-- No move raises the potential in the mean. -/
theorem move_long (top : ℓ ≠ ⊤) (x : Move (scheme Γ)) (u : Top Γ × Seen Γ) :
    mean (under (watchHost U k) (ruling U Qa Qs k) x u) (fun r => ind (r.2.2.1.2.stop = some .long) +
      credit U Qa (joins r.2.1.1) r.2.2.1.1.pools * ℓ) ≤ ind (u.2.1.2.stop = some .long) + credit U Qa (joins u.1.1) u.2.1.1.pools * ℓ := by
  obtain ⟨t, ⟨s, w⟩, T⟩ := u
  rw [under, mean_map]
  by_cases hx : kind x = 2
  swap
  · refine mean_le _ fun r hr => ?_
    obtain ⟨e, more, stop⟩ := (ruling_apart U Qa Qs k x hx t).law
      (J := fun v : Seen Γ => More s.pools v.1.1.pools ∧ (v.1.2.stop = some .long → w.stop = some .long)) (fun y v hy hv r hr => by
        obtain ⟨h1, h2⟩ := mem_watchHost U k hr
        exact ⟨hv.1.trans ((real_more k y _).result _ h1), fun e => hv.2 (note_long U _ _ _ y hy _ (h2 ▸ e))⟩)
      ⟨More.refl _, fun h => h⟩ r hr
    dsimp only; rw [e]; gcongr
    exacts [ind_mono stop, credit_more U Qa _ more]
  obtain ⟨i, run, id, S, B, rfl⟩ : ∃ i run id S B, x = .step i run (.inr (.join id S B)) := by
    rcases x with _ | ⟨i, run, x | x⟩ | _ | _ <;> first | cases hx | cases x <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
  simp only [ruling]
  split_ifs with c
  swap
  · rw [mean_lawWith_pure]
  have cap := credit_insert U Qa _ _ s.pools c.2.1
  simp only [mean_lawWith_map, joins_add, control]
  split_ifs
  swap
  · rw [via_pure, mean_lawWith_pure]; gcongr
  have last (r : Bool × Seen Γ) (a b : Said Γ × Ledger Γ) (φ : Seen Γ → ℝ≥0∞) : mean (lawWith (watchHost U k)
      ((if r.1 then pure a else pure b : Code Γ _).via fun y => call (R := Inner.Ans) (.act i y)) r.2) (fun v => φ v.2) = φ r.2 := by
    split_ifs <;> exact mean_pure ..
  rw [op, via_bind, via_call, mean_lawWith_call_seq]
  refine le_trans (le_of_eq (mean_congr _ fun r _ => last r _ _ fun v => ind (v.1.2.stop = some .long) +
    credit U Qa (insert (id, B) (joins t.1)) v.1.1.pools * ℓ)) ?_
  rw [mean_watchHost]
  by_cases h0 : joinedIn s.pools id i
  · refine mean_le _ fun r hr => add_le_add (ind_mono fun e => ?_) (by gcongr; exact (credit_more U Qa _ ((real_more ..).result r hr)).trans cap)
    simpa [Watch.note, Watch.halt, h0] using e
  refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (B * Γ.ρ.K)) top)).1 ?_
  rw [← mean_add_const]
  refine le_trans (mean_mono _ fun r hr => ?_) ((mean_add _ (fun _ => _) _).trans_le
    (add_le_add (mean_const ..).le (join_long k hl i id S B s T h0)))
  have more := (real_more ..).result r hr
  dsimp only at more ⊢
  split_ifs with h1
  · have := (credit_join U Qa (mem_insert_self (id, B) _) more c.1 h0 h1).trans cap
    rw [add_assoc, ← add_mul, ← Nat.cast_add, add_right_comm]
    refine add_le_add ((ind_mono fun e => ?_).trans (ind_or_le ..)) (by gcongr)
    rcases e' : w.stop with _ | c' <;> simp_all [Watch.note, Watch.halt]
  · refine add_le_add_left (add_le_add (ind_mono fun e => ?_) (by gcongr; exact (credit_more U Qa _ more).trans cap)) _
    simpa [Watch.note, Watch.halt, h1] using e
omit hl

theorem long : Long := by
  intro Γ n U B fit
  obtain ⟨h0, h1, -⟩ := rows_sizes _ fit.row
  have pos := (fit.chances 0).ranges.2.2.2
  refine stopped_le U n B _ (by positivity) fun k d K => ?_
  have hl (κ) : mean (listed κ) (fun p => ind ¬ p.1.Fits) ≤ .ofReal n.long := by
    rw [← mean_map _ _ ind, mean_ind_true]; exact (fit.chances 0).long κ
  rw [outer, mean_lawWith_serve]
  refine le_trans (mean_mono _ fun r _ => le_self_add) ((mean_lawWith_le_potential (Ψ := fun u : Top Γ × Seen Γ =>
    ind (u.2.1.2.stop = some .long) + credit U n.Qa (joins u.1.1) u.2.1.1.pools * .ofReal n.long)
    (move_long U n.Qa n.Qs k hl ENNReal.ofReal_ne_top) _ _).trans (le_of_eq ?_))
  have none : joins (top₀ U k (d.estimate ∅)).1 = ∅ := by
    simp [joins, top₀, List.filterMap_map, Function.comp_def]
  rw [none, ind_neg (by simp only [watch₀]; split_ifs <;> simp), credit, card_compl_set U h0 h1]
  simp only [sum_empty, Nat.sub_zero, add_zero, zero_add]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  push_cast; ring

end Glaze.Game.Sess
