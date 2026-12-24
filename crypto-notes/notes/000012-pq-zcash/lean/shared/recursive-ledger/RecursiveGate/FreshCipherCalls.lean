import RecursiveGate.CipherLift
import RecursiveGate.HashedFirst
/-! Fresh in STEP's world: one ideal cipher, both ways, any Q; messages in the order in which the run completes them. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate.CipherLift
open TowerProofs TowerField Rows
open TowerProofs.BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step Wf wf_density own_wf
open ChildLayoutSteps (Cell)
open RecursiveVerifier.Tag (Wf)
open RecursiveVerifier.WholeMessageStep (Wi)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut Option.instDecidableEq
section
variable {Qy Ent α : Type} (I : Ideal Qy Ent) (H : Finset Ent → Ent → Prop)
/-- some answer is a hit for the log before it -/
def Late (ω : I.Ω) : OP Qy Ent α → Finset Ent → Prop
  | .ret _, _ => False
  | .ask q k, D => H D (I.ans ω q) ∨ Late ω (k (I.ans ω q)) (insert (I.ans ω q) D)
theorem late_le {b : Finset Ent → Qy → ℝ} (hb : ∀ D q, (#{ω ∈ I.con D | H D (I.ans ω q)} : ℝ) ≤ b D q * #(I.con D)) (p : OP Qy Ent α) (D) : (#{ω ∈ I.con D | Late I H ω p D} : ℝ) ≤ ∑ ω ∈ I.con D, I.cost b ω p D := by
  induction p generalizing D with
  | ret => exact le_of_eq ((Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun _ m => (mf.1 m).2))).trans (sum_eq_zero fun _ _ => rfl).symm)
  | ask q k ih =>
    simp only [Ideal.cost, sum_add_distrib, sum_const, nsmul_eq_mul]
    refine le_trans (b := (#{ω ∈ I.con D | H D (I.ans ω q)} : ℝ) + #{ω ∈ I.con D | Late I H ω (k (I.ans ω q)) (insert (I.ans ω q) D)}) ?_ (add_le_add ((hb D q).trans (mul_comm _ _).le) ?_)
    · rw [← Nat.cast_add]; refine Nat.cast_le.mpr ((card_le_card fun ω h => ?_).trans (card_union_le _ _)); have h := mf.1 h; exact mem_union.2 (h.2.imp (fun y => mf.2 ⟨h.1, y⟩) fun y => mf.2 ⟨h.1, y⟩)
    have mp : ∀ ω ∈ I.con D, I.ans ω q ∈ (I.con D).image (I.ans · q) := fun ω m => mem_image_of_mem _ m
    rw [← sum_fiberwise_of_maps_to mp, card_eq_sum_card_fiberwise (f := (I.ans · q)) (t := (I.con D).image (I.ans · q)) (fun ω m => mp ω (mem_filter.mp m).1), Nat.cast_sum]
    refine sum_le_sum fun e he => ?_
    obtain ⟨ω', -, rfl⟩ := mem_image.mp he
    rw [sum_congr rfl (g := fun ω => I.cost b ω (k (I.ans ω' q)) (insert (I.ans ω' q) D)) fun ω m => by rw [(mem_filter.mp m).2], I.fiber]
    refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) (ih _ _)
    rw [← I.fiber]; simp only [mem_filter] at m ⊢; exact ⟨⟨m.1.1, m.2⟩, m.2 ▸ m.1.2⟩
end
/-- the messages of the calls L (newest first), each at the call that completes it -/
noncomputable def WL : List (In × Cell) → List (Wi × Cell)
  | [] => []
  | n :: L => (W (insert n L.toFinset) \ W L.toFinset).toList ++ WL L
theorem mem_WL {e} : ∀ {L}, e ∈ WL L ↔ e ∈ W L.toFinset
  | [] => ⟨nofun, fun m => by simpa using mW.1 m⟩
  | n :: L => by
    rw [WL, List.mem_append, mem_WL, mem_toList, mem_sdiff, List.toFinset_cons]
    exact ⟨fun m => m.elim (·.1) fun m => have ⟨u, a, b, c⟩ := mW.1 m; mW.2 ⟨u, mem_insert_of_mem a, b.mono fun _ => mem_insert_of_mem, c⟩, fun m => or_iff_not_imp_right.2 fun y => ⟨m, y⟩⟩
def Hit (D : Finset (In × Cell)) (n : In × Cell) : Prop := (¬ sig.Col (· ∈ D) ∧ n ∉ D) ∧ (sig.dg n ∈ sig.L1 D n.1 ∨ ∃ x, IsNew (· ∈ D) n.1 x ∧ sig.dg n ∈ RecursiveVerifier.WholeMessageStep.sig.L1 (W D) x)
theorem fresh_app {l} (f : Fresh l) : ∀ u, (∀ e ∈ u, ∀ y ∈ u ++ l, ¬ RecursiveVerifier.WholeMessageStep.sig.W y.1 () (RecursiveVerifier.WholeMessageStep.dg e)) → Fresh (u ++ l)
  | [], _ => f
  | _ :: u, h => ⟨.inr (h _ (.head _)), fresh_app f u fun e a y b => h e (.tail _ a) y (.tail _ b)⟩
theorem no_late {α ω} (p : OP _ _ α) : ∀ L, ¬ sig.Col (· ∈ List.toFinset L) → Fresh (WL L) → ¬ Late bun.ideal Hit ω p L.toFinset → Fresh (WL (((p.calls (bun.ideal.ans ω)).map (·.2)).reverse ++ L)) := by
  induction p with
  | ret => exact fun _ _ f _ => f
  | ask q k i =>
    intro L c f h; rw [Late, not_or] at h; rw [OP.calls, List.map_cons, List.reverse_cons, List.append_assoc]; generalize bun.ideal.ans ω q = n at h ⊢
    by_cases m : n ∈ L.toFinset
    · exact i n (n :: L) (by rwa [List.toFinset_cons, insert_eq_of_mem m]) (by rwa [WL, insert_eq_of_mem m, Finset.sdiff_self, toList_empty]) (by rw [List.toFinset_cons]; exact h.2)
    have g := not_or.1 fun z => h.1 ⟨⟨c, m⟩, z⟩
    have s : ∀ e ∈ (W (insert n L.toFinset) \ W L.toFinset).toList, IsNew (· ∈ L.toFinset) n.1 e.1 ∧ e.2 = ou n := fun e a => have a := mem_sdiff.1 (mem_toList.1 a); ((W_ins g.1 e).1 a.1).resolve_right a.2
    refine i n (n :: L) (by rw [List.toFinset_cons]; exact mt (Sig.col_insert g.1) c) (fresh_app f _ fun e a y b w => g.2 ⟨_, (s e a).1, ?_⟩) (by rw [List.toFinset_cons]; exact h.2)
    rw [RecursiveVerifier.WholeMessageStep.dg, (s e a).2] at w
    exact (List.mem_append.1 b).elim (fun b => mem_union_left _ ((s y b).1.uniq c (s e a).1 ▸ w)) fun b => mem_union_right _ (mem_biUnion.2 ⟨y, mem_WL.1 b, mem_union_right _ w⟩)
-- In this upper bound, 2^-152 per query is the probability that a backward query returns a well-formed input, which has 152 fixed bits (wf_density). The proof counts that as a failure.
theorem hit_le (D q) (l : #D < 2 ^ 131) : (#{ω ∈ bun.ideal.con D | Hit D (bun.ideal.ans ω q)} : ℝ) ≤ (ρ * (1 / 2 ^ 152) + ρ * (2053 / 2 ^ 256) * #D) * #(bun.ideal.con D) := by
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 (zero_le_one.trans rho1)
  have k : ∀ C n, ¬ (D ⊆ C → ∃ n ∈ C, Hit D n) → (D ⊆ insert n C → ∃ u ∈ insert n C, Hit D u) → D ⊆ C ∧ Hit D n := fun C n h r => have s := (Classical.not_imp.1 h).1
    have ⟨_, a, b⟩ := r (s.trans (subset_insert _ _)); ⟨s, (mem_insert.1 a).elim (· ▸ b) fun a => (h fun _ => ⟨_, a, b⟩).elim⟩
  refine le_trans (Nat.cast_le.2 (card_le_card fun ω m => mf.2 ⟨(mf.1 m).1, fun _ => ⟨_, mem_insert_self _ _, (mf.1 m).2⟩⟩)) (bun.step (R := fun C => D ⊆ C → ∃ n ∈ C, Hit D n) (by positivity) (by positivity) ro.1 rp.1 rp.2 (fun C z h => ?_) (fun C _ y _ h => ?_) D q l fun h => have ⟨_, a, b⟩ := h Subset.rfl; b.1.2 a)
  · by_cases c : sig.Col (· ∈ D); exact le_trans (Nat.cast_le.2 (card_le_card (t := ∅) fun x r => ((k C _ h (mf.1 r).2).2.1.1 c).elim)) (by rw [card_empty, Nat.cast_zero]; positivity)
    have a : (#(sig.L1 D z ∪ RecursiveVerifier.WholeMessageStep.sig.L1 (W D) (epsilon (IsNew (· ∈ D) z))) : ℝ) ≤ 2051 + 2053 * #C := by
      have := Sig.L1_card wt.hw wt.h0 D z; have := Sig.L1_card RecursiveVerifier.WholeMessageStep.wt.hw RecursiveVerifier.WholeMessageStep.wt.h0 (W D) (epsilon (IsNew (· ∈ D) z)); have := W_card c; have := card_le_card (Classical.not_imp.1 h).1
      exact_mod_cast (card_union_le _ _).trans (by omega)
    refine le_trans (Nat.cast_le.2 (card_le_card fun x m => mf.2 ⟨mem_univ _, ?_⟩)) ((Sig.hit_card wt.hp z _).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right a (by positivity)).trans (by rw [add_mul]; exact add_le_add (by norm_num) (le_of_eq (by ring)))) (by positivity)))
    exact mem_union.2 ((k C _ h (mf.1 m).2).2.2.imp_right fun ⟨y, u, v⟩ => (u.uniq c (epsilon_spec ⟨y, u⟩)) ▸ v)
  · refine le_trans (Nat.cast_le.2 (card_le_card fun x m => mf.2 ⟨mem_univ _, ?_⟩)) (RecursiveVerifier.Tag.Lay.wf_density.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by have := zero_le_one.trans rho1; positivity)) (by positivity)))
    obtain ⟨f, c, -, b⟩ := (mf.1 m).2; obtain ⟨s, -, b⟩ := k C _ h b
    have : Wf (bun.own (_, x)).1.ct := by_contra fun g => b.elim (fun u => by
      simp only [Sig.L1, Sig.forb, if_neg g, Option.elim_some, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
      obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e (s me) (Option.some.inj b); cases u) fun ⟨_, u, _⟩ => g u.2.wf
    unfold bun own at this; dsimp only at this; split at this <;> exact this
abbrev Adv := OP (In ⊕ {k // bun.Real k} × Out) (In × Cell)
/-- the messages of a run, newest first -/
noncomputable def seen {α} (A : Adv α) (ω : bun.ideal.Ω) : List (Wi × Cell) := WL ((A.calls (bun.ideal.ans ω)).map (·.2)).reverse
/-- as a set this is STEP's message log -/
theorem mem_seen {α} (A : Adv α) (ω e) : e ∈ seen A ω ↔ e ∈ W (bun.ideal.log ω A ∅) := by
  have : ∀ L : List _, (((A.calls (bun.ideal.ans ω)).map (·.2)).reverse ++ L).toFinset = bun.ideal.log ω A L.toFinset := by
    induction A with | ret => exact fun _ => rfl | ask q k i => intro L; rw [OP.calls, List.map_cons, List.reverse_cons, List.append_assoc, i, List.singleton_append, List.toFinset_cons]; rfl
  rw [seen, mem_WL, ← List.append_nil (List.reverse _), this]; rfl
/-- No digest comes late, any Q -/
theorem fresh_time {α} (A : Adv α) {Q : ℕ} (a : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) : bun.ideal.PrC ∅ (fun ω => ¬ Fresh (seen A ω)) ≤ ρ * (Q / 2 ^ 152 + 2053 / 2 ^ 256 * (Q ^ 2 / 2)) := by
  have r1 := zero_le_one.trans rho1
  rcases le_total Q (2 ^ 131) with q | q; swap
  · have : (2 ^ 131 : ℝ) ≤ Q := by exact_mod_cast q
    exact (div_le_one_of_le₀ (Nat.cast_le.2 (card_le_card fun _ m => (mf.1 m).1)) (by positivity)).trans (one_le_mul_of_one_le_of_one_le rho1 (le_add_of_nonneg_of_le (by positivity) (le_trans (by norm_num) (show (2053 / 2 ^ 256 : ℝ) * ((2 ^ 131) ^ 2 / 2) ≤ _ by gcongr))))
  have h := late_le bun.ideal Hit (b := fun D _ => if #D < 2 ^ 131 then ρ * (1 / 2 ^ 152) + ρ * (2053 / 2 ^ 256) * #D else 1) (fun D q => by
    split; exact hit_le D q ‹_›
    rw [one_mul]; exact Nat.cast_le.mpr (card_filter_le _ _)) A ∅
  refine (bun.ideal.PrC_mono fun ω _ n => by_contra fun y => n (by have := no_late A [] (by simp [Sig.Col]) trivial y; rwa [List.append_nil] at this)).trans (div_le_of_le_mul₀ (by positivity) (by positivity) (le_trans (by convert h) ?_))
  rw [mul_comm _ (#_ : ℝ), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun ω _ => (bun.ideal.cost_affine (by positivity) (M := 2 ^ 131) (fun D q l => (if_pos l).le) ω A ∅ (by simpa using (a ω).trans q)).trans ?_
  have q : ((A.calls (bun.ideal.ans ω)).length : ℝ) ≤ Q := by exact_mod_cast a ω
  generalize (A.calls (bun.ideal.ans ω)).length = n at q; have n0 : (0 : ℝ) ≤ n := by positivity
  rw [card_empty, Nat.cast_zero, mul_zero, add_zero, mul_add, mul_left_comm, mul_assoc, mul_one_div]; gcongr; nlinarith
#print axioms fresh_time
end RecursiveGate.CipherLift
