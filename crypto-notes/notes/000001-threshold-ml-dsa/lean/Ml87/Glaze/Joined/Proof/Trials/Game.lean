import Ml87.Glaze.Joined.Proof.Trials.Budget
import Ml87.Glaze.Joined.Proof.Trials.Steps
import Ml87.Glaze.Joined.Proof.Trials.Logs
-- A copy of `Glaze.Joined.Proof.Trials.Game` at the constants of ML-DSA-87.
/-! # The game with real trials against the game with ideal trials -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {τ τ' : Testing} {S : Session Γ} {K u : ℝ≥0∞}

/-! ## The board -/
/-- A party committed to whole directions. -/
def Whole (z : Board Γ) : Prop := ∀ r i y, z.bound r = some (some (some i, y)) → ∀ n, ∀ x ∈ y.leaf n, x.entry.d = 1
theorem whole_board {bad c} (x : Post Γ) {z : Board Γ} (h : Whole z) : ∀ r ∈ (board τ bad c x z).support, Whole r.2 := by
  have or {r : Node Γ} {v i y} (e : (z.bound r).or v = some (some (some i, y))) (hv : v = some (some (some i, y)) → ∀ n, ∀ x ∈ y.leaf n, x.entry.d = 1) :
      ∀ n, ∀ x ∈ y.leaf n, x.entry.d = 1 := by
    cases e' : z.bound r with
    | none => rw [e'] at e; exact hv e
    | some w => rw [e'] at e; exact h r i y (e'.trans e)
  intro r hr
  cases x with
  | commit id B κ ν e =>
    cases c with
    | none => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
    | some j =>
      obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      intro r i y e'
      dsimp only at e'
      split at e'
      · refine or e' fun q n x hx => ?_
        cases q
        obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 hx
        rfl
      · exact h r i y e'
  | bind id l x y' k =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    dsimp only
    split
    · next q =>
      intro r i y e'
      dsimp only at e'
      split at e'
      · subst q; exact or e' fun e => by obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; cases e
      · exact h r i y e'
    · exact h
  | accept id l x =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    intro r i y e'
    dsimp only at e'
    split at e'
    · exact or e' nofun
    · exact h r i y e'
  | prove r' s radius mine =>
    rw [board] at hr
    have note (t : Option Trial) : Whole (if t = none then z else { z with proved := update z.proved (r', s.shown) (some radius) }) := by split <;> exact h
    by_cases e : ∃ x, ∃ y : Sheet, z.bound r' = some (some (c, y)) ∧ (if ∃ i ∈ c, ¬ bad i then mine.elim y y.holding else y).Proves x s radius
    · rw [dif_pos e] at hr
      obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact note t
    · rw [dif_neg e] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact note _
  | verify => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  | proveKey => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; dsimp only; split <;> exact h
  | verifyKey => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
theorem whole_ideal {bad c} (x) {z : Ideal S} (h : Whole z.2) : ∀ r ∈ (ideal₂ τ S bad c x z).support, Whole r.2.2 := by
  intro r hr
  rcases x with x | x | x
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  · cases c with
    | none => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
    | some i => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact whole_board x h y hy
/-- The two rules differ by one test on each short direction. -/
def Close (K u : ℝ≥0∞) (τ τ' : Testing) : Prop := ∀ a : Fin 257 → ℤ, ∑ t, a t ^ 2 ≤ 4101 ^ 2 → Tested K u (τ a) (τ' a)
def marking : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ S.Net ⊕ Ask₂ Γ → Bool | .inr (.inr (.inr (.prove ..))) => true | _ => false
theorem near_ideal (close : Close K u τ τ') {bad i} (x) {z : Ideal S} (h : Whole z.2) :
    ideal₂ τ S bad (some i) x z = ideal₂ τ' S bad (some i) x z ∨ marking (.inr x) ∧ Tested K u (ideal₂ τ S bad (some i) x z) (ideal₂ τ' S bad (some i) x z) := by
  rcases x with x | x | x
  · exact .inl rfl
  · exact .inl rfl
  cases x <;> try exact .inl rfl
  rename_i r s radius mine
  by_cases good : ∃ j ∈ some i, ¬ bad j
  swap; · exact .inl (by simp only [ideal₂, board, if_neg good])
  simp only [ideal₂, board, if_pos good]
  split
  · next e =>
    refine .inr ⟨rfl, ?_⟩
    simp only [PMF.map_comp]
    refine (close _ ?_).map fun a b q => congrArg Prod.fst q
    obtain ⟨y, hy, pr⟩ := e.choose_spec
    have d : e.choose.entry.d = 1 := by
      have leaf := pr.1
      cases mine with
      | none => exact h r i y hy _ _ leaf
      | some v => obtain ⟨l, hl, e'⟩ := Option.map_eq_some_iff.1 leaf; rw [← e']; exact h r i y hy _ l hl
    simpa [d] using pr.2.1
  · exact .inl rfl

/-! ## The run -/
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qt : ℕ) (U : Finset Sid)
def total (g : Config (scheme₂ Γ τ S)) : ℕ := ∑ i ∈ univ \ C, spent U (g.state i).1.2.1
def Fine (g : Config (scheme₂ Γ τ S)) : Prop :=
  (∀ i, g.log.Corrupt i ↔ i ∈ C) ∧ ∑ p ∈ (asked g.log).toFinset, p.2.size ≤ Qa ∧ (∀ i ∉ C, Kept (asked g.log).toFinset (g.state i).1.2.1) ∧ Whole g.shared.2
variable {C Qa Qs Qt U}
theorem total_le (tests : Γ.Tests C Qa Qt) (pos : 0 < Qa) {g : Config (scheme₂ Γ τ S)} (h : Fine C Qa g) : total C U g ≤ Qt := by
  have card : #(univ \ C) = Γ.ρ.N - #C := by rw [card_univ_diff, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (Γ.ρ.N - #C) with z | p
  · rw [total, card_eq_zero.1 (card.trans z), sum_empty]; exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_left (c := (Γ.ρ.N - #C) * Qa) ?_ (Nat.mul_pos p pos)
  rw [total, mul_sum]
  refine (sum_le_card_nsmul _ _ (Qt * Qa) fun i hi => spent_le (h.2.2.1 i (mem_sdiff.1 hi).2) tests h.2.1).trans_eq ?_
  rw [card, smul_eq_mul]; ring
theorem Kept.mono {J J' : Finset (Sid × Order Γ)} {l : Ledger Γ} (h : Kept J l) (s : J ⊆ J') : Kept J' l := fun id p e => ⟨s (h id p e).1, (h id p e).2⟩

theorem move_good (hK : 1 ≤ K) (u0 : u ≠ 0) (u1 : u ≤ 1) (close : Close K u τ τ') (hU : ∀ id, id ∈ U) (tests : Γ.Tests C Qa Qt)
    {σ : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ)) (x : Move (scheme₂ Γ τ S)) {g : Config (scheme₂ Γ τ S)} (h : Fine C Qa g) (T : σ)
    {f f' : (x.Reply × Config (scheme₂ Γ τ S)) × σ → ℝ≥0∞} (hf : ∀ r, Fine C Qa r.1.2 → Good K u (Qt - total C U r.1.2) (f r) (f' r)) :
    Good K u (Qt - total C U g) (mean (lawWith E (twin τ Qa Qs x g) T) f) (mean (lawWith E (twin τ' Qa Qs x g) T) f') := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · have e (τ') : twin τ' Qa Qs (.oracle y) g = (·, g) <$> call y := rfl
    rw [e, e, mean_lawWith_map, mean_lawWith_map]
    exact Good.same _ fun r _ => hf ((r.1, g), r.2) h
  · simp only [twin]
    split
    swap; · simp only [mean_lawWith_pure]; exact hf ((none, g), T) h
    next ok =>
    have honest : i ∉ C := fun m => ok.1 ((h.1 i).2 m)
    set J := (asked (g.log.add (.step i run x (.inner .refused) []))).toFinset
    have same (y n) : (asked (g.log.add (.step i run x y n))).toFinset = J := by
      rcases x with x | x
      · rfl
      cases x <;> rfl
    have sub : (asked g.log).toFinset ⊆ J := fun p hp => List.mem_toFinset.2 (by
      obtain ⟨e, he, q⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp); exact List.mem_filterMap.2 ⟨e, .tail _ he, q⟩)
    have cap : ∑ p ∈ J, p.2.size ≤ Qa := by
      rcases x with x | x
      · exact h.2.1
      cases x <;> try exact h.2.1
      have := ok.2.1
      rw [allows_list] at this
      exact (congrArg (fun s : Finset (Sid × Order Γ) => ∑ p ∈ s, p.2.size) List.toFinset_cons).trans_le this.1
    obtain ⟨calls, leaves⟩ := step₂_both (i := i) (run := run) (late := S.late) (x := x) hU ((h.2.2.1 i honest).mono sub) fun id T B e => by
      subst e; exact List.mem_toFinset.2 (.head _)
    have keep (y) (z : Ideal S × σ) (hz : Whole z.1.2) : ∀ r ∈ (under E ((scheme₂ Γ τ S).link g.log.Corrupt i) y z).support, Whole r.2.1.2 := fun r hr => by
      obtain ⟨w, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      rcases y with y | y
      · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 h₁
        exact hz
      · exact whole_ideal y hz _ (mem_lawWith_sample.1 h₁).1
    have after (r) (hr : r ∈ (lawWith (under E ((scheme₂ Γ τ S).link g.log.Corrupt i)) ((scheme₂ Γ τ S).step i run x () (g.state i)) (g.shared, T)).support) :
        let g' : Config (scheme₂ Γ τ S) := ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), @update _ _ (fun a b => Classical.propDecidable (a = b)) g.state i r.1.2, r.2.1⟩
        Fine C Qa g' ∧ total C U g + cost₂ (g.state i).1.2.1 x ≤ total C U g' := by
      have kept := lawWith_leaves (Witness.leaves_map (P := fun r : (Said₂ Γ × List (Note (types Γ))) × State₂ Γ => Kept J r.2.1.2.1 ∧
        spent U (g.state i).1.2.1 + cost₂ (g.state i).1.2.1 x ≤ spent U r.2.1.2.1) _ _ (leaves_via leaves _)) _ r hr
      refine ⟨⟨fun j => ?_, (same ..).symm ▸ cap, fun j hj => ?_, lawWith_inv (Inv := fun z : Ideal S × σ => Whole z.1.2) keep _ h.2.2.2 r hr⟩, ?_⟩
      · rw [← h.1 j]; simp [Log.Corrupt, Log.add]
      · dsimp only
        rw [same]
        by_cases q : j = i
        · subst q; simpa only [update_self] using kept.1
        · rw [@update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _ q]; exact (h.2.2.1 j hj).mono sub
      · have mem : i ∈ univ \ C := mem_sdiff.2 ⟨mem_univ _, honest⟩
        simp only [total]
        rw [← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem, add_right_comm]
        exact add_le_add (by simpa only [update_self] using kept.2) (sum_congr rfl fun j hj => by rw [@update_of_ne _ _ (fun a b => Classical.propDecidable (a = b)) _ _ (ne_of_mem_erase hj)]).le
    simp only [mean_lawWith_sample, pure, mean_pure, mean_lawWith_seq, mean_lawWith_serve]
    refine (Good.run (o := marking) (Inv := fun z : Ideal S × σ => Whole z.1.2) (s := (g.shared, T)) (m := Qt - total C U g - cost₂ (g.state i).1.2.1 x) (k := cost₂ (g.state i).1.2.1 x) hK u0 u1 keep ?_ ?_ h.2.2.2 ?_).mono ?_
    · rintro (y | y) z hz
      · exact .inl rfl
      refine (near_ideal (bad := g.log.Corrupt) (i := i) close y hz).imp (fun e => ?_) fun e => ⟨e.1, ?_⟩
      · simp only [under, Scheme.link, e]
      · simp only [under, Scheme.link, lawWith_sample, PMF.map_comp]
        exact e.2.map fun a b q => Prod.ext (congrArg (·.1) q) (congrArg (·.2.1) q)
    · refine Prog.Calls.map ((Prog.Calls.via (k := 1) (fun y => ?_) calls).mono (one_mul _).le)
      rcases y with y | y | y
      · exact Prog.Calls.call_zero rfl _
      · exact Prog.Calls.call_zero rfl _
      · cases y <;> first | exact Prog.Calls.call_zero rfl _ | exact Prog.Calls.call_one _
    · intro r hr
      simp only [lawWith, mean_pure]
      exact (hf _ (after r hr).1).mono (by have := (after r hr).2; dsimp only at this ⊢; omega)
    · obtain z | ⟨one, pos⟩ := pending_pos (x := x) (h.2.2.1 i honest) h.2.1
      · omega
      · obtain ⟨r, hr⟩ := PMF.support_nonempty (lawWith (under E ((scheme₂ Γ τ S).link g.log.Corrupt i)) ((scheme₂ Γ τ S).step i run x () (g.state i)) (g.shared, T))
        have := (after r hr).2.trans (total_le tests pos (after r hr).1)
        omega
  · simp only [twin, Model.answer, model₂, Model.static, false_and, if_false, mean_lawWith_pure]
    exact hf ((none, g), T) h
  · simp only [twin, Model.answer]
    split
    · simp only [mean_lawWith_map, mean_lawWith_sample]
      exact Good.same _ fun r hr => hf ((some r.1, { g with shared := r.2 }), T) ⟨h.1, h.2.1, h.2.2.1, whole_ideal x h.2.2.2 r hr⟩
    · simp only [mean_lawWith_pure]; exact hf ((none, g), T) h

theorem run_good (hK : 1 ≤ K) (u0 : u ≠ 0) (u1 : u ≤ 1) (close : Close K u τ τ') (hU : ∀ id, id ∈ U) (tests : Γ.Tests C Qa Qt)
    {σ α : Type} (E : (x : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → σ → PMF (Hashes₂ Γ x × σ)) (A : Prog (Move (scheme₂ Γ τ S)) Move.Reply α) {g : Config (scheme₂ Γ τ S)} (h : Fine C Qa g) (T : σ)
    {F : (α × Config (scheme₂ Γ τ S)) × σ → ℝ≥0∞} (hF : ∀ r, F r ≤ 1) :
    Good K u (Qt - total C U g) (mean (lawWith E (A.serve (twin τ Qa Qs) g) T) F) (mean (lawWith E (A.serve (twin τ' Qa Qs) g) T) F) := by
  induction A generalizing g T with
  | ret a => exact Good.refl hK (mean_le_one _ hF) _
  | draw l k ih => simp only [Prog.serve, lawWith, mean_bind]; exact Good.same l fun b _ => ih b h T
  | ask x k ih =>
    simp only [Prog.serve, ← bind_eq, mean_lawWith_seq]
    exact move_good hK u0 u1 close hU tests E x h T fun r hr => ih r.1.1 hr r.2

/-- The two games, for each budget of drops. -/
theorem game_good (hK : 1 ≤ K) (u0 : u ≠ 0) (u1 : u ≤ 1) (close : Close K u τ τ') (n : Numbers) (tests : Γ.Tests C n.Qa Qt)
    (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) : Good K u Qt (.ofReal (advantage₂ n C A)) (.ofReal (advantage₂ (τ := τ') n C (recast A))) := by
  obtain ⟨U, hU⟩ : ∃ U : Finset Sid, ∀ id, id ∈ U := ⟨univ, mem_univ⟩
  have real : (model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) A = (scheme₂ Γ τ S).setup >>= fun x =>
      (A (x.1, fun i => if i ∈ C then some (x.2.1 i) else none)).serve (twin τ n.Qa n.Qs) ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩ >>= fun r =>
        (model₂ Γ τ S n.Qa n.Qs).unapproved 0 r.1 r.2 := by
    simp only [Model.game, Model.play, LawfulMonad.bind_assoc, funext₂ (twin_self (τ := τ) (S := S) n.Qa n.Qs)]
  suffices ∀ E : Env (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ), Good K u Qt (.ofReal (E.Pr ((model₂ Γ τ S n.Qa n.Qs).game C ((model₂ Γ τ S n.Qa n.Qs).unapproved 0) A)))
      (.ofReal (E.Pr ((model₂ Γ τ' S n.Qa n.Qs).game C ((model₂ Γ τ' S n.Qa n.Qs).unapproved 0) (recast A)))) from this (world₂ Γ).env
  intro E
  rw [Env.ofReal_pr, Env.ofReal_pr, Env.law_true, Env.law_true, game_twin, real]
  refine Good.same _ fun T _ => ?_
  rw [mean_lawWith_seq (p := (scheme₂ Γ τ S).setup), mean_lawWith_seq (p := (scheme₂ Γ τ S).setup)]
  refine Good.same _ fun x hx => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq (p := Prog.serve _ _ _)]
  have start : ∀ i, (x.1.2.1 i).1.2.1 = {} ∧ x.1.2.2.2 = {} := fun i =>
    lawWith_leaves (P := fun x : (types Γ).Pub × (Party Γ.ρ → State₂ Γ) × Ideal S => (x.2.1 i).1.2.1 = {} ∧ x.2.2.2 = {}) (fun _ _ _ _ => ⟨rfl, rfl⟩) T x hx
  refine (run_good (U := U) hK u0 u1 close hU tests _ _ ⟨fun i => ?_, ?_, fun i _ id p e => ?_, fun r i y e => ?_⟩ _ fun _ => mean_ind_le_one ..).mono (Nat.sub_le ..)
  · simp [Log.Corrupt]
  · rw [show asked _ = [] from List.filterMap_eq_nil_iff.2 fun e he => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; rfl]; exact Nat.zero_le _
  · rw [(start i).1] at e; cases e
  · rw [(start i).2] at e; cases e

end Glaze.Game.Joined.Trials
