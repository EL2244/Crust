import Pingo.Game.Honest.RefusalsCalls

/-! # Pingo, an honest run: each step makes at most one call under the labels pool and content -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold Game.Engine
variable {Γ : Family} {α β ι : Type} {a b : Bool} {L : Layout Γ} {j : Place Γ}
attribute [local irreducible] Within every below

/-! ## The public steps -/
section Public
variable {x : Pool Γ} {m : Place Γ → Roots Γ} {tr : Dig} {k : Serial} {key : KeyOnly.Public}
theorem idle_roots (p g d) : Idle a b (roots L j p g d) := by
  unfold roots
  exact only_bind (only_every fun _ => only_ite (only_map (idle_act _)) (only_pure _)) fun _ => only_bind
    (only_below fun _ => only_ite (only_bind (only_below fun _ => idle_act _) fun _ =>
      only_bind (only_tree (idle_node _ _ _) _ _ _) fun _ => only_pure _) (only_pure _)) fun _ => only_pure _
theorem calls_pooling (y z) : Law.Calls (marks a b) (pooling L j y z) (costs a b (.inr y)).toNat := by
  unfold pooling
  split
  · exact calls_ite (calls_then (calls_call _) fun _ => only_bind (idle_act _) fun _ => only_pure _) (calls_pure ..)
  · exact calls_only (only_bind (idle_act _) fun _ => only_elim (only_pure _) fun _ => idle_roots ..) _
  · exact calls_only (only_ite (only_bind (idle_dig rfl) fun _ => only_bind (idle_act _) fun _ => only_pure _) (only_pure _)) _
  · exact calls_only (only_ite (only_bind (idle_dig rfl) fun _ => only_pure _) (only_pure _)) _
  · exact calls_pure ..
theorem idle_commit (y) : Idle a b (commit L j x tr k y) := by
  unfold commit
  exact only_bind (idle_act _) fun _ => only_bind (only_below fun _ => only_bind (idle_hash rfl) fun _ => idle_act _) fun _ => only_pure _
theorem calls_reveal (mu cm sum y) : Law.Calls (marks a b) (reveal L j x tr k mu cm sum y) b.toNat := by
  unfold reveal
  split
  · exact calls_then (calls_call _) fun _ => only_bind (only_every fun _ => only_ite (only_map (idle_act _)) (only_pure _))
      fun _ => only_pure _
  · exact calls_ite (calls_after (idle_dig rfl) fun _ => calls_then (calls_call _) fun _ => only_bind (idle_act _) fun _ => only_pure _)
      (calls_pure ..)
  · exact calls_pure ..
theorem idle_score (sd y ct mu cm sum) : Idle a b (score key L j x tr k sd y ct mu cm sum) := by
  unfold score
  exact only_bind (only_every fun _ => idle_dig rfl) fun _ => only_ite (only_bind (only_below fun _ =>
    only_bind (only_every fun _ => idle_hash rfl) fun _ => only_bind (idle_fips _) fun _ =>
      only_bind (idle_hash rfl) fun _ => only_elim (only_pure _) fun _ => only_map (idle_act _)) fun _ => only_pure _) (only_pure _)
theorem idle_proving (k' o y ct c own) : Idle a b (proving L j x tr k k' o y ct c own) := by
  unfold proving
  exact only_ite (only_bind (idle_hash rfl) fun _ => only_bind (idle_act _) fun _ => only_elim (only_pure _) fun _ =>
    only_bind (only_path (idle_node _ _ _) _ _ _ _) fun _ => only_pure _) (only_pure _)
theorem idle_checked (k' ct c o p π) : Idle a b (checked L j x m tr k k' ct c o p π) := by
  unfold checked
  exact only_bind (idle_dig rfl) fun _ => only_bind (only_climb (idle_node _ _ _) _ _ _) fun _ => only_bind (idle_hash rfl) fun _ =>
    only_bind (idle_on (only_bind (idle_first _) fun _ => only_bind (idle_levels ..) fun _ => only_bind (only_call rfl) fun _ =>
      only_pure _)) fun _ => only_pure _
theorem idle_answer (k' pick o π ct) : Idle a b (answer L j x m tr k k' pick o π ct) := by
  unfold answer
  exact only_ite (only_bind (idle_hash rfl) fun _ => only_bind (only_every fun _ => idle_checked ..) fun _ => only_ite
    (only_bind (idle_on (idle_view _)) fun _ => only_map (idle_act _)) (only_pure _)) (only_pure _)
theorem calls_blocking (ok y z) : Law.Calls (marks a b) (blocking key L j x m tr k ok y z) (costs a b (.inr y)).toNat := by
  unfold blocking
  split
  · exact calls_only (idle_commit _) _
  · exact calls_elim (calls_pure ..) fun _ => calls_ite (calls_after (idle_fips _) fun _ => calls_reveal ..) (calls_pure ..)
  · exact calls_only (idle_score ..) _
  · exact calls_only (only_elim (only_pure _) fun _ => idle_proving ..) _
  · exact calls_only (only_map (idle_answer ..)) _
  · exact calls_only (only_ite (only_map (idle_answer ..)) (only_pure _)) _
  · exact calls_pure ..
theorem calls_stage (ok y) (z : Stage Γ) : Law.Calls (marks a b) (z.step key ok L j y) (costs a b (.inr y)).toNat := by
  unfold Stage.step
  split
  · exact calls_pooling ..
  · exact calls_ite (calls_map (calls_blocking ..) _) (calls_pure ..)
  · exact calls_pure ..
end Public

/-! ## Machines, the game and the network -/
theorem calls_on (z : Ora Γ) : Law.Calls (marks a b) (onOracles (call z) : Code Γ _) (mark a b z).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem calls_step (s : State Γ) (i n x) : Law.Calls (marks a b) (s.step i n x) (costs a b x).toNat := by
  have vault A part L j {p : Acts Γ (Option (Said Γ) × Stage Γ)} {c} (h : Law.Calls (marks a b) p c) (v) :
      Law.Calls (marks a b) (p.serve (Vault.serve A part L j) v) c := calls_serve (fun x v => by
    cases x with
    | inl z => exact calls_map (calls_on z) _
    | inr x => exact calls_only (idle_vault ..) _) h v
  unfold State.step
  split
  · exact calls_pure ..
  · next L j p e =>
    refine calls_map (vault _ _ _ _ ?_ _) _
    unfold Desk.step at e
    split at e
    · split_ifs at e; cases e; exact calls_only (only_map (idle_act _)) _
    · cases e
    · next y => cases h : s.desk.pool n <;> rw [h] at e <;> cases e; exact calls_stage ..
    · cases e
theorem calls_answer (x : Move (scheme Γ)) (c : Config (scheme Γ)) :
    Law.Calls (mark a b) ((Model.static fun _ => Γ.row.f : Model (scheme Γ)).answer x c) (moves a b x).toNat := by
  cases x with
  | oracle z => exact calls_map (calls_call z) _
  | corrupt i => exact calls_pure ..
  | ideal who y => rw [Model.answer]; split_ifs <;> exact calls_pure ..
  | step i n y =>
    rw [Model.answer]
    refine calls_ite (calls_after (Within.sample _) fun _ => calls_then (calls_serve (fun x z => ?_) (calls_map (calls_step ..) _) _)
      fun _ => only_pure _) (calls_pure ..)
    cases x with
    | inl z => exact calls_map (calls_call z) _
    | inr x => exact calls_pure ..
theorem calls_obey (i : Party Γ) {p : Code Γ α} {n} (h : Law.Calls (marks a b) p n) :
    Law.Calls (moves a b) (Rounds.obey (S := scheme Γ) i p) n := by
  induction p generalizing n with
  | ret _ => exact calls_pure ..
  | draw l k ih => exact fun y hy => ih y (h y hy)
  | ask x k ih =>
    cases x with
    | inl z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr x => rw [Rounds.obey]; exact ⟨h.1, fun | some r => ih r (h.2 r) | none => calls_pure ..⟩
theorem calls_obeying (y : Move (scheme Γ)) (s : Kept Γ) : Law.Calls (moves a b) (obeying y s) (moves a b y).toNat := by
  cases y with
  | step i n y => exact calls_elim (calls_map (calls_call _) _) fun _ => calls_map (calls_obey i (calls_map (calls_step ..) _)) _
  | _ => exact calls_map (calls_call _) _

variable {J : Job Γ} {p : Public Γ.X}
/-- No move is marked. -/
abbrev Still (a b : Bool) (q : Net Γ α) : Prop := Only (moves a b · = false) q
theorem calls_needs {v : ι → Option β} {z : α} {k : (ι → β) → Net Γ α} {n} (h : ∀ u, Law.Calls (moves a b) (k u) n) :
    Law.Calls (moves a b) (needs v z k) n := by unfold needs; split_ifs; exacts [h _, calls_pure ..]
theorem still_needs {v : ι → Option β} {z : α} {k : (ι → β) → Net Γ α} (h : ∀ u, Still a b (k u)) : Still a b (needs v z k) := by
  unfold needs; split_ifs; exacts [h _, only_pure _]
theorem calls_round [Fintype ι] (n who x) (read : Said Γ → Option β) :
    Law.Calls (moves a b) (J.round (ι := ι) n who x read) (Fintype.card ι * (costs a b x).toNat) :=
  calls_every fun _ => calls_map (calls_call _) _
theorem still_round [Fintype ι] (n who) {x} (h : costs a b x = false) (read : Said Γ → Option β) :
    Still a b (J.round (ι := ι) n who x read) := only_every fun _ => only_map (only_call h)
theorem still_oracle {z : Other Γ} (h : mark a b (.other z) = false) : Still a b (oracle z) := only_call h
theorem still_standard (q : P α) : Still a b (standard (Γ := Γ) q) := (Within.any q).via fun y _ => still_oracle (z := .fips y) rfl
theorem still_resource (x : Ask Γ) : Still a b (resource x) := only_call rfl
theorem calls_pool : Law.Calls (moves a b) J.pool ((Γ.row.T + 1) * a.toNat) := by
  unfold Job.pool
  refine calls_after (still_round _ _ rfl _) fun _ => calls_needs fun _ => calls_mono (calls_bind (calls_round ..) fun _ =>
    calls_needs fun _ => calls_then (calls_call _) fun _ => only_bind (only_every fun _ => still_resource _) fun _ =>
    only_bind (still_resource _) fun _ => only_elim (only_pure _) fun _ => only_bind (still_round _ _ rfl _) fun _ => still_needs fun _ =>
    only_bind (still_round _ _ rfl _) fun _ => still_needs fun _ => only_bind (still_round _ _ rfl _) fun _ => still_needs fun _ =>
    only_bind (still_oracle rfl) fun _ => only_bind (still_oracle rfl) fun _ => only_pure _) ?_
  rw [Fintype.card_fin, add_one_mul]; rfl
theorem calls_block (few : Γ.row.active ≤ Γ.row.T) (x k) : Law.Calls (moves a b) (J.block p x k) ((Γ.row.T + 1) * b.toNat) := by
  unfold Job.block Job.opening Job.closing
  refine calls_then (calls_after (still_round _ _ rfl _) fun _ => calls_needs fun _ => calls_after (still_oracle rfl) fun _ =>
    calls_after (still_standard _) fun _ => calls_mono (calls_bind (calls_call _) fun _ => calls_bind (calls_round ..) fun _ =>
    calls_needs fun _ => calls_then (calls_round ..) fun _ => still_needs fun _ => only_bind (only_every fun _ => only_every fun _ =>
      only_ite (still_oracle rfl) (only_pure _)) fun _ => only_bind (still_round _ _ rfl _) fun _ => still_needs fun _ =>
    only_bind (only_below fun _ => only_bind (only_every fun _ => still_oracle rfl) fun _ => only_map (still_standard _)) fun _ =>
      only_pure _) ?_) fun _ => only_elim (only_pure _) fun _ => only_elim (only_pure _) fun _ =>
    only_bind (still_round _ _ rfl _) fun _ => still_needs fun _ => only_bind (still_round _ _ rfl _) fun _ => still_needs fun _ =>
    only_bind (only_call rfl) fun _ => only_bind (only_every fun _ => only_ite (still_oracle rfl) (only_pure _)) fun _ => only_pure _
  have c : Fintype.card {j // Γ.Active k j} = Γ.row.active := by
    rw [Fintype.card_subtype, show ({j | Γ.Active k j} : Finset _) = Γ.actives k from rfl, actives_eq J.j,
      card_image_of_injective _ (seat_inj few J.j k), card_univ, Fintype.card_fin]
  rw [Fintype.card_subtype_compl, c, Fintype.card_fin, Fintype.card_fin]
  show b.toNat + (_ * b.toNat + _ * b.toNat) ≤ _
  rw [← add_mul, Nat.sub_add_cancel few, add_one_mul, add_comm]
theorem calls_run (few : Γ.row.active ≤ Γ.row.T) (v) (c : Config (scheme Γ)) :
    Law.Calls (mark a b) ((J.network v).serve (Model.static fun _ => Γ.row.f : Model (scheme Γ)).answer c)
      ((Γ.row.T + 1) * (a.toNat + J.L.blocks * b.toNat)) := by
  have blocks x (l : List Serial) : Law.Calls (moves a b) (J.blocks v.1 x l) (l.length * ((Γ.row.T + 1) * b.toNat)) := by
    induction l with
    | nil => exact calls_pure ..
    | cons k l ih =>
      exact calls_mono (calls_bind (calls_block few x k) fun _ => calls_ite (calls_pure ..) (calls_map ih _))
        (by rw [List.length_cons, add_one_mul l.length, add_comm])
  refine calls_serve calls_answer (calls_serve calls_obeying (calls_mono (calls_bind calls_pool
    (m := J.numbers.length * ((Γ.row.T + 1) * b.toNat)) fun y => ?_) ?_) _) _
  · split
    · exact calls_after (still_round _ _ rfl _) fun _ => calls_map (blocks ..) _
    · exact calls_pure ..
  · rw [Job.numbers, List.length_ofFn, mul_add, mul_left_comm]
end Pingo.Honest
