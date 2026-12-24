import RimeCapped.Keygen.Witness.FinishClaim
import RimeCapped.Keygen.Proof.ShellFourBytes
import Common.Tools.Ring
import Common.Hops.Proof.LawVia
/-! # Results on a table, and the agreement of the parties -/
noncomputable section
namespace RimeCapped.Keygen.Finish
open Classical Finset Function Common Common.Hop Hops.Shell Hops.Shell.Four
variable {G : Setting} {T : Signer G} {α β ι : Type} {τ : (z : Ora T) → z.Ans}

theorem gives_eval {q : Y T α} (n : NoDraw q.run) {o} : Gives τ q o ↔ o = eval τ q.run := by
  rw [Gives, fixed_eval τ n, PMF.mem_support_pure_iff]
theorem gives_bind {q : Y T α} {f : α → Y T β} {o} (h : Gives τ (q >>= f) o) :
    (Gives τ q none ∧ o = none) ∨ ∃ a, Gives τ q (some a) ∧ Gives τ (f a) o := by
  rw [Gives, OptionT.run_bind, Option.elimM, fixed_bind] at h
  obtain ⟨x, a, b⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  cases x with
  | none => exact .inl ⟨a, (PMF.mem_support_pure_iff _ _).1 b⟩
  | some x => exact .inr ⟨x, a, b⟩
theorem gives_some {q : Y T α} {f : α → Y T β} {b} (h : Gives τ (q >>= f) (some b)) : ∃ a, Gives τ q (some a) ∧ Gives τ (f a) (some b) :=
  (gives_bind h).resolve_left fun e => nomatch e.2
theorem each_support : ∀ {n : ℕ} {f : Fin n → X T α} {v}, v ∈ (fixed τ (each n f)).support → ∀ i, v i ∈ (fixed τ (f i)).support
  | 0, _, _, _, i => i.elim0
  | n + 1, f, v, h, i => by
    rw [each, fixed_bind] at h
    obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    rw [fixed_bind] at h
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
    cases i using Fin.cases; exacts [ha, each_support hb _]
theorem gives_every {f : Party G → Y T α} {o} (h : Gives τ (every f) o) :
    (o = none ∧ ∃ i, Gives τ (f i) none) ∨ ∃ v, o = some v ∧ ∀ i, Gives τ (f i) (some (v i)) := by
  rw [Gives, every, OptionT.run_bind, Option.elimM, OptionT.run_lift, LawfulMonad.bind_assoc, fixed_bind] at h
  obtain ⟨x, a, b⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 b
  split_ifs with c
  · exact .inr ⟨_, rfl, fun i => by rw [Option.some_get]; exact each_support a i⟩
  · obtain ⟨i, c⟩ := not_forall.1 c
    exact .inl ⟨rfl, i, Option.not_isSome_iff_eq_none.1 c ▸ each_support a i⟩
theorem gives_all {f : Party G → Y T α} {v : Party G → α} (e : ∀ i o, Gives τ (f i) o → o = some (v i)) {o} (h : Gives τ (every f) o) : o = some v := by
  rcases gives_every h with ⟨-, i, a⟩ | ⟨w, rfl, a⟩
  · cases e i _ a
  · exact congrArg some (funext fun i => Option.some.inj (e i _ (a i)))
theorem gives_then {q : Y T α} {f : α → Y T β} {a o} (e : ∀ o, Gives τ q o → o = some a) (h : Gives τ (q >>= f) o) : Gives τ (f a) o := by
  rcases gives_bind h with ⟨x, -⟩ | ⟨b, x, y⟩
  · cases e _ x
  · cases e _ x; exact y

/-! ## Code with no draw -/
theorem nd_H (x : Point G) : NoDraw (H (T := T) x).run := fun _ => trivial
theorem nd_test (p : Prop) : NoDraw (test (T := T) p).run := by unfold test; split_ifs <;> trivial
theorem nd_tries (key sid C) : ∀ l seen, NoDraw (pieceTries (T := T) key sid C l seen).run
  | [], _ => trivial
  | _ :: l, _ => noDraw_optionBind (nd_H _) fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind (nd_H _) fun _ => by
    dsimp only; split_ifs; exacts [trivial, nd_tries key sid C l _]
theorem nd_piece (x sid C) : NoDraw (piece (T := T) x sid C).run := noDraw_optionBind (nd_H _) fun _ => nd_tries ..
theorem nd_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, NoDraw (f i).run) : NoDraw (all l f).run := noDraw_optionForM h
theorem nd_ite {c : Prop} [Decidable c] {p q : Y T α} (a : NoDraw p.run) (b : NoDraw q.run) : NoDraw (if c then p else q).run := by split_ifs <;> assumption
theorem nd_map {f : α → β} {p : Y T α} (a : NoDraw p.run) : NoDraw (f <$> p).run := noDraw_optionBind a fun _ => trivial
theorem nd_drop {p : Y T α} (a : NoDraw p.run) : NoDraw (discard p).run := nd_map a
theorem nd_need (o : Option α) : NoDraw (need (T := T) o).run := trivial
theorem nd_pure (a : α) : NoDraw (pure a : Y T α).run := trivial
theorem nd_fail : NoDraw (failure : Y T α).run := trivial
theorem nd_expand (x) : NoDraw (expandA (T := T) x).run := fun _ => trivial
theorem nd_elim {o : Option β} {p : Y T α} {f : β → Y T α} (a : NoDraw p.run) (b : ∀ x, NoDraw (f x).run) : NoDraw (o.elim p f).run := by
  cases o; exacts [a, b _]
theorem nd_load (P i x) : NoDraw (load (T := T) P i x).run := by
  simp only [load, keyId, pieceAt]
  repeat' first
    | with_reducible_and_instances first
      | exact nd_H _ | exact nd_test _ | exact nd_need _ | exact nd_pure _ | exact nd_fail | exact nd_expand _ 
      | refine noDraw_optionBind ?_ fun _ => ?_ | refine nd_all fun _ => ?_ | refine noDraw_optionMapM fun _ => ?_ | refine nd_ite ?_ ?_
      | refine nd_map ?_ | refine nd_elim ?_ fun _ => ?_
    | dsimp only | split
theorem nd_recover (p x i r) : NoDraw (recover (T := T) p x i r).run := by
  simp only [recover, check, unbox]
  repeat' first
    | with_reducible_and_instances first
      | exact nd_H _ | exact nd_test _ | exact nd_need _ | exact nd_pure _ | exact nd_fail | exact nd_expand _ | exact nd_load ..
      | refine noDraw_optionBind ?_ fun _ => ?_ | refine nd_all fun _ => ?_ | refine noDraw_optionMapM fun _ => ?_ | refine nd_ite ?_ ?_
      | refine nd_map ?_ | refine nd_elim ?_ fun _ => ?_
    | dsimp only | split
theorem nd_step (p x i a r) : NoDraw (Run.step (T := T) p x i a r).run := by
  cases a <;> cases r <;> simp only [Run.step, view, identitySign, dealSeeds, unbox, keyId] <;>
  repeat' first
    | with_reducible_and_instances first
      | exact nd_H _ | exact nd_test _ | exact nd_need _ | exact nd_pure _ | exact nd_fail | exact nd_expand _ | exact nd_load .. | exact nd_piece .. | exact nd_drop (nd_load ..)
      | refine noDraw_optionBind ?_ fun _ => ?_ | refine nd_all fun _ => ?_ | refine noDraw_optionMapM fun _ => ?_ | refine nd_ite ?_ ?_
      | refine nd_map ?_ | refine nd_elim ?_ fun _ => ?_
    | dsimp only | split | exact trivial

/-! ## Sets of all parties but one -/
variable {ρ : Row} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ}
theorem mem_parts (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem mem_held {C : PieceSet G} {i} : C ∈ held i ↔ i ∉ C.1 := by simp [held, mem_parts]
theorem eq_rest {C : PieceSet (setting S W)} {i} (n : i ∉ C.1) : C = rest S W i :=
  Subtype.ext (eq_of_subset_of_card_le (fun j a => by simpa [rest] using fun e : j = i => n (e ▸ a)) (by rw [C.2, (rest S W i).2]))
theorem lead_out {C : PieceSet G} {j} (h : dealer C = some j) : j ∉ C.1 := by simpa using List.find?_some h
theorem rest_inj : Injective (rest S W) := fun i j e => by
  by_contra n
  have : i ∈ (rest S W j).1 := by simpa [rest] using n
  rw [← e] at this; simp [rest] at this
theorem lead_some (i : Fin ρ.T) (C : PieceSet (setting S W)) : ∃ j, dealer C = some j := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ C.1 := by
    by_contra h; push Not at h
    have := C.2; rw [eq_univ_iff_forall.2 h, card_univ, Fintype.card_fin] at this; have := i.pos; change ρ.T = ρ.T - 1 at *; omega
  exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_finRange j, by simpa using hj⟩)
theorem lead_held {C : PieceSet (setting S W)} {i} (n : i ∉ C.1) : dealer C = some i := by
  obtain ⟨j, e⟩ := lead_some i C
  rw [e, rest_inj ((eq_rest (lead_out e)).symm.trans (eq_rest n))]

theorem agrees : Agrees := by
  intro ρ S W D τ p seed j₀ m h
  obtain ⟨_, -, h⟩ := gives_some h
  unfold rounds at h
  iterate 9 obtain ⟨_, -, h⟩ := gives_some h
  generalize RecoveryData.mk _ _ _ = r at h
  rcases gives_every h with ⟨⟨⟩, -⟩ | ⟨_, ⟨⟩, h⟩
  have one (i) : eval τ (check p r).run = some (m i).1 ∧ ∃ z, Loads τ r.publicValues i z (m i).2 := by
    have := ((gives_eval (nd_recover ..)).1 (h i)).symm
    simp only [recover, eval_optionBind, eval_optionPure] at this
    obtain ⟨g, a, b⟩ := Option.bind_eq_some_iff.1 this
    obtain ⟨z, -, b⟩ := Option.bind_eq_some_iff.1 b
    obtain ⟨y, c, b⟩ := Option.bind_eq_some_iff.1 b
    rw [← Option.some.inj b]; exact ⟨a, z, loads c⟩
  have k := (one j₀).1
  refine ⟨(m j₀).1, fun i => ⟨Option.some.inj ((one i).1.symm.trans k), (one i).2.choose_spec.seat⟩, ?_⟩
  simp only [check, eval_optionBind, eval_H, eval_test, eval_all, eval_expand, eval_optionPure, Option.bind_some, bind_test] at k
  split_ifs at k
  rw [← Option.some.inj k, image_sum]
  refine (sum_bijective (rest S W) ⟨rest_inj, fun C => ?_⟩ (by simp) fun i _ => ?_).symm
  · obtain ⟨j, e⟩ := lead_some j₀ C; exact ⟨j, (eq_rest (lead_out e)).symm⟩
  · exact (one i).2.choose_spec.image _ (mem_held.2 (by simp [rest]))
end RimeCapped.Keygen.Finish
