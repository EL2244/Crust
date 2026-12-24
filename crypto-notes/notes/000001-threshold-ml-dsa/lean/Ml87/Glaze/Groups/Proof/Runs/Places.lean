import Ml87.Glaze.Groups.Proof.Runs.Lazy
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Places` for keys on small groups.
/-! # The argument reads matrix and work under the name of the block, and a matrix is rarely read twice -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open scoped ENNReal
namespace Lazy
variable {Γ : Setting} {α β : Type} {κ : Kind}

section Calls
variable {Q δ : Type} {R : Q → Type} {P : Q → Prop}
theorem only_map {p : Prog Q R α} {f : α → β} (h : Only P p) : Only P (f <$> p) := only_bind h fun _ => trivial
theorem only_pure {a : α} : Only P (pure a : Prog Q R α) := trivial
theorem only_sample {p : PMF α} : Only P (sample p : Prog Q R α) := fun _ _ => trivial
theorem only_elim {o : Option α} {a : Prog Q R β} {f : α → Prog Q R β} (h : Only P a) (h' : ∀ x, Only P (f x)) : Only P (o.elim a f) := by cases o; exacts [h, h' _]
theorem only_grow {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only P (node l r)) (d x) : Only P (HashTree.grow node d x) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih => exact only_bind (ih _) fun _ => only_bind (ih _) fun _ => only_bind (h ..) fun _ => trivial
theorem only_climb {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only P (node l r)) (d p x s) : Only P (HashTree.climb node d p x s) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    cases s with
    | nil => trivial
    | cons y s => exact only_bind (ih ..) fun | none => trivial | some _ => only_map (by split_ifs <;> exact h ..)
theorem only_grind {W : ℕ} {ask : ℕ → Prog Q R (Fin (W + 1) × β)} (h : ∀ n, Only P (ask n)) : ∀ k n, Only P (grind ask k n)
  | 0, n => only_map (h n)
  | k + 1, n => only_bind (h n) fun _ => by split_ifs; exacts [trivial, only_grind h k _]
theorem only_trials {one : Prog Q R (Option β)} (h : Only P one) : ∀ left count, Only P (trials one left count)
  | 0, _ => trivial
  | left + 1, _ => only_bind h fun | none => only_trials h left _ | some _ => trivial
end Calls
attribute [local irreducible] HashTree.grow HashTree.climb each grind trials

/-- The block under whose name a point of matrix or work lies. -/
def placeOf : Ora₃ Γ → Option (Place Γ) | .matrix t => some (.block, t.name) | .points κ t .. | .finish κ t .. => some (κ, t.name) | _ => none
def At (n : Option (Place Γ)) (z : Ora₃ Γ) : Prop := placeOf z = none ∨ placeOf z = n
def IsMatrix : Ora₃ Γ → Prop | .matrix _ => True | _ => False
def probed : Probe Γ → Place Γ | .block _ r .. => (.block, r.1, r.2.1, r.2.2.1) | .key _ r _ => (.key, r.1, r.2.1, 0)
variable {P : Ora₃ Γ → Prop} {b : Name Γ} {n : Option (Place Γ)}
theorem only_ora {z : Ora₃ Γ} (h : P z) : Only P (ora₃ z) := ⟨h, fun _ => trivial⟩
theorem at_seal (x : Sealed κ) : Only (At n) (x.commit b) :=
  only_bind (only_loop fun _ => only_ora (.inl rfl)) fun _ => only_bind (only_grow (fun l r => only_ora (z := .fork l r) (.inl rfl)) _ _) fun _ =>
    only_bind (only_ora (.inl rfl)) fun _ => trivial
theorem at_commit (id i K B k e) : Only (At n) (commitPool (Γ := Γ) id i K B k e) :=
  only_bind (only_loop fun _ => only_bind only_sample fun x => only_bind (at_seal x) fun _ => only_bind (only_ora (.inl rfl)) fun _ =>
    only_bind (only_loop fun _ => only_bind only_sample fun _ => only_map (only_ora (.inl rfl))) fun _ =>
      only_bind (only_grow (fun l r => only_ora (z := .tree _ l r) (.inl rfl)) _ _) fun _ => only_bind (only_ora (.inl rfl)) fun _ => trivial) fun _ =>
    only_bind only_sample fun x => only_bind (at_seal x) fun _ => only_bind (only_ora (.inl rfl)) fun _ => trivial
theorem at_check (π : Proof κ) (s) : Only (At (some (κ, b))) (π.check b s) :=
  only_bind (only_ora (.inl rfl)) fun _ => only_bind (only_ora (.inl rfl)) fun _ => only_bind (only_ora (.inl rfl)) fun _ => only_bind (only_ora (.inr rfl)) fun _ =>
    only_bind (only_ora (.inr rfl)) fun _ => only_bind (only_loop fun _ => only_elim trivial fun _ => only_bind (only_ora (.inl rfl)) fun _ =>
      only_climb (fun l r => only_ora (z := .fork l r) (.inl rfl)) _ _ _ _) fun _ => trivial
theorem at_probe (p : Probe Γ) : Only (At (some (probed p))) p.code := by
  cases p
  · exact only_bind (only_ora (.inr rfl)) fun _ => only_bind (at_check ..) fun _ => only_bind (only_ora (.inl rfl)) fun _ =>
      only_bind (only_climb (fun l r => only_ora (z := .tree _ l r) (.inl rfl)) _ _ _ _) fun _ => only_bind (only_elim trivial fun _ => only_map (only_ora (.inl rfl))) fun _ => trivial
  · exact only_map (at_check ..)
theorem noDraw_probe (p : Probe Γ) : NoDraw p.code := by
  cases p
  exacts [noDraw_opening _ _ _ _, Hop.noDraw_map _ (noDraw_check _ _ _)]
theorem only_sealed (x : Sealed κ) (f : Front κ) (s) (h : ∀ z, At (some (κ, b)) z → ¬ IsMatrix z → P z) : Only P (x.prove f b s) :=
  only_bind (only_ora (h _ (.inl rfl) id)) fun _ => only_bind (only_grind (fun _ => only_ora (h _ (.inr rfl) id)) _ _) fun _ =>
    only_bind (only_grind (fun _ => only_ora (h _ (.inr rfl) id)) _ _) fun _ => trivial
variable (m : Made) (id : Sid) (i : Party Γ.ρ)
theorem at_prove (s : FullClaim Γ) (r) : Only (At (some (.block, id, i, s.n / m.K))) (m.prove id i s r) :=
  only_elim only_pure fun _ => only_elim only_pure fun _ => only_bind (only_trials (by
    unfold Page.trial
    exact only_bind only_sample fun _ => only_bind (only_ora (.inr rfl)) fun _ => only_bind only_sample fun _ => only_pure) _ _) fun _ =>
      only_elim only_pure fun _ => only_bind (only_sealed _ _ _ fun _ h _ => h) fun _ => only_pure
theorem only_proveKey (s) (h : ∀ z, At (some (.key, id, i, 0)) z → ¬ IsMatrix z → P z) : Only P (m.proveKey id i s) := by
  rw [Made.proveKey]
  split_ifs
  exacts [only_map (only_sealed _ _ _ h), trivial]

/-! ## A masked `y` that repeats -/
abbrev again : (z : Ora₃ Γ) → Table₃ Γ × Prop → PMF (z.Ans × Table₃ Γ × Prop) := fresh Ora₃.law IsMatrix
theorem hit_trials (spread : MaskSpread) (p : Page) (s o a) : ∀ left count (u : Table₃ Γ × Prop) (D : Finset (Fin 70 → Score)), ¬ u.2 →
    (∀ d ∉ D, u.1 (.matrix ⟨b, p.front.tree.top, p.front.test, .early s o.1 o.2 d⟩) = none) → #D + left ≤ 4096 →
    mean (lawWith again (trials (p.trial b s o a) left count) u) (fun r => ind r.2.2) ≤ left * (4096 * 2⁻¹ ^ 1100)
  | 0, _, u, _, calm, _, _ => by
    rw [trials, lawWith_pure, mean_pure, ind_neg calm]; exact zero_le
  | left + 1, count, u, D, calm, new, few => by
    let d (y : Fin 70 → ℤ) (j : Fin 70) : Score := y j - held p.sealed.col (spot (533 + j))
    have seen : mean testMask (fun y => ind (d y ∈ D)) ≤ 4096 * 2⁻¹ ^ 1100 := by
      refine (mean_mono _ fun y _ => (ind_mono fun h => ⟨_, h, fun j => (sub_add_cancel ..).symm⟩).trans
        (ind_exists_mem_le D fun v => ∀ j, (y j : Score) = v j + held p.sealed.col (spot (533 + j)))).trans ?_
      rw [mean_sum]
      refine (sum_le_card_nsmul _ _ _ fun v _ => spread.1 _).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast (by omega : #D ≤ 4096)) _
    rw [trials, Page.trial, LawfulMonad.bind_assoc, lawWith_sample_seq, mean_bind, Nat.cast_succ, add_mul, one_mul]
    refine (mean_le_add_bad (g' := fun _ => left * (4096 * 2⁻¹ ^ 1100)) (B := fun y => d y ∈ D) _ (fun _ => mean_ind_le_one ..) fun y _ out => ?_).trans
      (add_le_add (mean_const ..).le seen)
    rw [LawfulMonad.bind_assoc, lawWith_seq, ora₃, lawWith_call, again, fresh, if_neg fun c => c.2 (new _ out), ro_none _ (new _ out), PMF.map_comp, PMF.bind_map, mean_bind]
    refine mean_le _ fun G _ => ?_
    rw [Function.comp, Function.comp, LawfulMonad.bind_assoc, lawWith_sample_seq, mean_bind]
    refine mean_le _ fun c _ => ?_
    cases c
    · refine hit_trials spread p s o a left _ _ (insert (d y) D) calm (fun v hv => ?_) ((Nat.add_le_add_right (card_insert_le ..) _).trans (by omega))
      obtain ⟨ne, out⟩ := not_or.1 (mt mem_insert.2 hv)
      refine (@update_of_ne _ _ (_) _ _ (fun e => ne ?_) _ _).trans (new v out)
      simp only [Ora₃.matrix.injEq, Start.mk.injEq, Spoken.early, Spoken.mk.injEq, true_and, and_true] at e
      exact e
    · exact le_of_eq_of_le ((mean_pure ..).trans (ind_neg calm)) zero_le
theorem hit_prove (spread : MaskSpread) (s : FullClaim Γ) (r) {T : Table₃ Γ} (new : ∀ z, placeOf z = some (.block, id, i, s.n / m.K) → T z = none) :
    mean (lawWith again (m.prove id i s r) (T, False)) (fun r => ind r.2.2) ≤ (4096 : ℕ) * (4096 * 2⁻¹ ^ 1100) := by
  have calm : mean (lawWith again (pure none : Code₃ Γ (Option (Trial × Opening))) (T, False)) (fun r => ind r.2.2) ≤ (4096 : ℕ) * (4096 * 2⁻¹ ^ 1100) :=
    le_of_eq_of_le ((mean_pure ..).trans (ind_neg not_false)) zero_le
  unfold Made.prove
  dsimp only
  rcases m.page (s.n / m.K) with _ | p
  · exact calm
  rcases anyOf (Able Γ m.sheet s r) with _ | x
  · exact calm
  rw [Option.elim_some, Option.elim_some, lawWith_seq, mean_bind]
  refine le_trans (mean_mono _ fun a _ => mean_le _ fun c hc => ?_) (hit_trials spread p _ _ _ 4096 1 _ ∅ not_false (fun _ _ => new _ rfl) (by simp))
  rw [fresh_quiet (T := a.2.1) (f := a.2.2) (only_elim only_pure fun _ => only_bind (only_sealed _ _ _ fun _ _ h => h) fun _ => only_pure) hc]
end Lazy

end Glaze.Game.Joined.Run
