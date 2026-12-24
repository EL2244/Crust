import Ml87.Glaze.Groups.Proof.Runs.Rounds
import Ml87.Glaze.Groups.Statement.Driver
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.DrivenTurns` for keys on small groups.
/-! # The honest run over a driven session: rounds along one path -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {Z α β σ : Type}

/-! ## Supports -/
theorem cpl_back {Rel : α → β → Prop} {p q} (c : Cpl Rel p q) {b} (hb : b ∈ q.support) : ∃ a ∈ p.support, Rel a b := by
  by_contra no
  have := c (fun a => ind (¬ Rel a b)) (fun y => ind (¬ y = b)) (fun _ => ind_le_one _) fun a y r => by
    by_cases e : y = b
    · rw [ind_neg (not_not.2 (e ▸ r))]; exact zero_le
    · rw [ind_pos e]; exact ind_le_one _
  replace this := (le_mean _ fun a ha => (ind_pos fun r => no ⟨a, ha, r⟩).ge).trans this
  rw [one_mul, add_zero, ← mean_ind_add_not q (· = b), mean_ind_eq] at this
  exact hb (le_zero_iff.1 (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)) (this.trans_eq (zero_add _).symm)))
theorem lawWith_mono {Q : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} (le : ∀ x s, (h x s).support ⊆ (h' x s).support) (p : Prog Q R α) (s) :
    (lawWith h p s).support ⊆ (lawWith h' p s).support := by
  induction p generalizing s with
  | ret a => exact subset_rfl
  | draw l k ih => exact fun r hr => (PMF.mem_support_bind_iff ..).2 (((PMF.mem_support_bind_iff ..).1 hr).imp fun b e => ⟨e.1, ih b s e.2⟩)
  | ask x k ih => exact fun r hr => (PMF.mem_support_bind_iff ..).2 (((PMF.mem_support_bind_iff ..).1 hr).imp fun b e => ⟨le _ _ e.1, ih _ _ e.2⟩)
theorem mem_loop {n : ℕ} (m : Fin n → StateT σ PMF β) (Rel : ℕ → σ → Prop) (Val : Fin n → β → Prop)
    (step : ∀ (i : Fin n) s, Rel i s → ∃ r ∈ (m i s).support, Val i r.1 ∧ Rel (i + 1) r.2) {s} (h : Rel 0 s) : ∃ r ∈ (each n m s).support, (∀ i, Val i (r.1 i)) ∧ Rel n r.2 := by
  induction n generalizing Rel s with
  | zero => exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, fun i => i.elim0, h⟩
  | succ n ih =>
    obtain ⟨r, hr, v, h⟩ := step 0 s h
    obtain ⟨y, hy, v', h⟩ := ih _ (fun k => Rel (k + 1)) (fun i => Val i.succ) (fun i => step i.succ) h
    exact ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩⟩, Fin.cases v v', h⟩
/-- A round, and the rest of the program on the values that it reads. -/
theorem round_mem {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {h : (x : Act 𝒮) → σ → PMF (x.Ans × σ)} {J : Job Γ} [Zero α] {x} {read : 𝒮.Out → Option α}
    {f : (Party Γ.ρ → α) → Lead 𝒮 β} {s : σ} {P : (Party Γ.ρ → Option 𝒮.Out) × σ → Prop} {o} (c : ∃ r ∈ (h (.round x) s).support, P r)
    (no : ∀ r s (i : J.S), P (r, s) → (r i).bind read ≠ none)
    (yes : ∀ r s v, P (r, s) → (∀ i : J.S, (r i).bind read = some (v i)) → ∃ s', (o, s') ∈ (lawWith h (f v).run s).support) :
    ∃ s', (o, s') ∈ (lawWith h (J.round x read >>= f).run s).support := by
  obtain ⟨r, hr, p⟩ := c
  obtain ⟨s', m⟩ := yes r.1 r.2 (fun i => ((r.1 i).bind read).getD 0) p fun i => by obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 (no _ _ i p); rw [e]; rfl
  exact ⟨s', run_round x read f s ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, by rwa [if_pos fun i hi => Option.isSome_iff_ne_none.2 (no _ _ ⟨i, hi⟩ p)]⟩⟩
theorem inTurn_same {ι : Type} {step : ι → σ → σ → Prop} {z} : ∀ {l : List ι}, (∀ i ∈ l, step i z z) → InTurn step l z z
  | [], _ => rfl
  | i :: _, h => ⟨z, h i List.mem_cons_self, inTurn_same fun j m => h j (List.mem_cons_of_mem _ m)⟩

/-! ## The session along the path -/
/-- The reply to a member with the shares `u`, and the session that gives it, with the state `z'`, where it can. -/
def said (u : ℕ → Quartet) : (y : Run Γ) → y.Ans | .take .. | .passed _ => some u | .seal .. | .open .. | .vouch .. => ()
def Teller.toward (T : Teller Γ Z) (u : ℕ → Quartet) (z' : Z) : Teller Γ Z :=
  { T with own i y z := if (said u y, z') ∈ (T.own i y z).support then .pure (said u y, z') else T.own i y z }
/-- The members in their order. -/
def inOrder (S : Finset (Party Γ.ρ)) : List (Party Γ.ρ) := (List.finRange _).filter (· ∈ S)
variable {T : Teller Γ Z} {g : Table₂ Γ} {R : Rig Γ Unit} {J : Job Γ} {os : Proofs Γ} {u : Party Γ.ρ → ℕ → Quartet} {z z' : Z} {step : Party Γ.ρ → Z → Z → Prop} {st : Seats Γ}
theorem move_toward {u x i s w} : (move₃ (T.toward u z') g R os x i s w).support ⊆ (move₃ T g R os x i s w).support := by
  have own (y z) : ((T.toward u z').own i y z).support ⊆ (T.own i y z).support := fun r hr => by
    simp only [Teller.toward] at hr
    split_ifs at hr with c
    exacts [(PMF.mem_support_pure_iff ..).1 hr ▸ c, hr]
  simp only [move₃, PMF.support_map]
  refine Set.image_mono (lawWith_mono ?_ _ _)
  rintro (y | y | y) ⟨⟨kp, o⟩, z, x⟩
  · exact subset_rfl
  · cases y with
    | take => simp only [low₃_take, PMF.support_map]; exact Set.image_mono (own ..)
    | _ => rw [low₃_run _ (by trivial), low₃_run _ (by trivial), PMF.support_map, PMF.support_map]; exact Set.image_mono (own ..)
  · cases y <;> exact subset_rfl
theorem low_toward {u i y kp} (later : Later₂ y) (h : (said u y, z') ∈ (T.own i y z).support) :
    low₃ (T.toward u z') g R os i (.inr (.inl y)) (kp, z, ()) = .pure (said u y, kp, z', ()) := by
  rw [low₃_run _ later, Teller.toward]
  exact (congrArg _ (if_pos h)).trans (PMF.pure_map ..)
/-- A round in which the session takes the steps of a path. -/
theorem upper_turns {x} (Post : J.S → Said₃ Γ → State₂ Γ × Kept → Prop)
    (one : ∀ i : J.S, ∃ r : Said₃ Γ × State₂ Γ × Kept, Post i r.1 r.2 ∧ ∀ z z', step i z z' → (r, z', ()) ∈ (move₃ T g R (heard os x) x i (st i) (z, ())).support)
    (h : InTurn step (inOrder J.S) z z') : ∃ r ∈ (upper T J.S g R (.round x) (os, st, z, ())).support,
      (∀ i : J.S, ∃ y, r.1 i = some y ∧ Post i (y, r.2.1 i) (r.2.2.1 i)) ∧ r.2.2.2 = (z', ()) := by
  choose r post one using one
  obtain ⟨y, hy, val, rest, new⟩ := mem_loop (stepBy (move₃ T g R (heard os x) x) J.S) (fun k w => InTurn step (((List.finRange _).drop k).filter (· ∈ J.S)) w.2.1 z' ∧
    ∀ j, w.1 j = if h : j ∈ J.S ∧ j < k then (r ⟨j, h.1⟩).2 else st j) (fun i y => ∀ h : i ∈ J.S, y = some (r ⟨i, h⟩).1) (s := (st, z, ())) (fun i w ⟨rest, old⟩ => by
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange, List.filter_cons, Fin.cast_mk, Fin.eta] at rest
      unfold stepBy
      split_ifs with hi
      · rw [if_pos (decide_eq_true hi)] at rest
        obtain ⟨y, hy, rest⟩ := rest
        rw [show w.1 i = st i by simpa using old i]
        refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, one ⟨i, hi⟩ _ _ hy, rfl⟩, fun _ => rfl, rest, fun j => ?_⟩
        by_cases c : j = i
        · subst c; simp [hi]
        · simp only [update_of_ne c, old j, show (j : ℕ) < i + 1 ↔ (j : ℕ) < i by omega]
      · rw [if_neg (by simpa using hi)] at rest
        refine ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, fun h => (hi h).elim, rest, fun j => ?_⟩
        by_cases c : j = i
        · subst c; simpa [hi] using old j
        · simp only [old j, show (j : ℕ) < i + 1 ↔ (j : ℕ) < i by omega]) ⟨h, fun j => by simp⟩
  rw [List.drop_of_length_le (by simp)] at rest
  refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, fun i => ⟨(r i).1.1, by simp only [val i i.2, Option.map_some], ?_⟩, Prod.ext rest.symm rfl⟩
  simpa only [val i i.2, Option.bind_some, new i, i.2, i.1.2, and_self, dif_pos] using post i
/-- The same, for steps with no draw and no proof. -/
theorem upper_pure {x} (Post : J.S → Said₂ Γ → State₂ Γ → Prop) (one : ∀ i : J.S, ∃ y s, Post i y s ∧ ∀ z z', step i z z' →
      move (low₃ (T.toward (u i) z') g R (heard os x)) x i (st i).1 (((st i).2, none), z, ()) = .pure ((y, s), ((st i).2, none), z', ()))
    (h : InTurn step (inOrder J.S) z z') : ∃ r ∈ (upper T J.S g R (.round x) (os, st, z, ())).support,
      (∀ i : J.S, ∃ y, r.1 i = some y ∧ Post i y (r.2.2.1 i).1 ∧ (r.2.2.1 i).2 = (st i).2) ∧ r.2.2.2 = (z', ()) :=
  upper_turns (fun i y s => Post i y.1 s.1 ∧ s.2 = (st i).2) (fun i => let ⟨y, s, p, e⟩ := one i
    ⟨((y, none), s, (st i).2), ⟨p, rfl⟩, fun z z' h => move_toward (by rw [move₃, e z z' h, PMF.pure_map]; exact (PMF.mem_support_pure_iff ..).2 rfl)⟩) h

end Glaze.Game.Joined.Run
