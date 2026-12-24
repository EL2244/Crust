import Flurry.Proof.TagAct
import Common.MLDSA
import Common.Basic
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
import Common.Laws
/-! # The hooks of based, with and without the tests on the history -/
noncomputable section
open Common
namespace Flurry.Tag
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {A : Mat} {giv : Given G} {b : Prop}

theorem calm_h (x : GIn G) : Calm (Holds giv) (up (own (.g x)) : MidAct G _) := .own _ fun _ => trivial
theorem calm_deal (m : Mem G) (i j grp a c d) : Calm (Holds giv) (byPair m i j (.deal grp a c d) : MidAct G _) :=
  .byPair _ _ _ _ fun _ _ => trivial
theorem calm_mask (m : Mem G) (i j kid β a c) : Calm (Holds giv) (byPair m i j (.mask kid β a c) : MidAct G _) :=
  .byPair _ _ _ _ fun _ _ => trivial
theorem calm_H (x : GIn G) : Calm (Holds giv) ((based A b).callG x) := fun K l i =>
  (Sim.call (z := Sum.inr (Own.g x)) (P := fun _ l => Holds giv K l) fun _ => i.cons trivial).map _ fun v _ h => by
    show Holds giv ((mark x v).elim K fun d => (based A b).note (.inl x) d K) _
    cases mark x v <;> exact h
theorem calm_fips (y : Bytes) : Calm (Holds giv) (liftM ((based (G := G) A b).callH y) : MidAct G _) := fun K l i => by
  rw [lift_run]
  exact ((Sim.call (z := Sum.inl y) (P := fun _ l => Holds giv K l) fun _ => i.cons trivial).map
    (P' := fun r l => Holds giv r.2 l) _ fun _ _ h => h).map _ fun _ _ h => h
theorem calm_mu (pk msg : Bytes) : Calm (Holds giv) (liftM (muOf (based (G := G) A b).callH pk msg) : MidAct G _) := by
  unfold muOf
  simp only [liftM, monadLift_bind, monadLift_pure]
  exact (calm_fips _).bind fun _ => (calm_fips _).bind fun _ => .pure _
theorem calm_pads (S : Finset (Party G)) (st sd d) : Calm (Holds giv) ((based A b).pads S st sd d) :=
  .each fun _ => .ite _ (fun _ => (calm_H _).bind fun _ => (Calm.test _).bind fun _ => .pure _) fun _ => .pure _
theorem calm_turns (k : Key G) : Calm (Holds giv) ((based A b).turns k) := (calm_H _).map _
theorem calm_spins (ct : Request G) : Calm (Holds giv) ((based A b).spins ct) := (calm_H _).map _
theorem calm_shut (m : Mem G) (st x v) : Calm (Holds giv) (shut m st x v) := by
  unfold shut
  refine (Calm.sample _).bind fun _ => (calm_h _).bind fun _ => Calm.bind (Calm.keeps ?_) fun _ => .pure _
  exact fun _ _ h => h
theorem calm_base (m : Mem G) (k g sum) : Calm (Holds giv) (baseOf m k g sum : MidAct G _) := by
  unfold baseOf
  exact Calm.bind (.each fun _ => .ite _ (fun _ => calm_deal _ _ _ _ _ _ _) fun _ => .pure _) fun _ => .pure _
theorem calm_offer (m : Mem G) (grp i) : Calm (Holds giv) ((based A b).offer m grp i) := by
  dsimp only [based, logs]
  exact (Calm.sample _).bind fun _ => (calm_shut _ _ _ _).bind fun _ =>
    Calm.bind (.each fun _ => calm_deal _ _ _ _ _ _ _) fun _ => .pure _
theorem calm_open (m : Mem G) (o k) : Calm (Holds giv) ((based A b).open m o k) := Calm.get.bind fun _ => .pure _
theorem calm_commit (m : Mem G) (k) : Calm (Holds giv) ((based A b).commit m k) :=
  (Calm.sample _).bind fun _ => calm_shut _ _ _ _
theorem calm_reveal (m : Mem G) (τ k a ct) : Calm (Holds giv) ((based A b).reveal m τ k a ct) := Calm.get.bind fun _ => .pure _
theorem calm_answer (m : Mem G) (τ k a ct g c β) : Calm (Holds giv) ((based A b).answer m τ k a ct g c β) := by
  dsimp only [based, masksBy, turnsOf]
  refine Calm.bind (.each fun _ => .ite _ (fun _ => calm_mask _ _ _ _ _ _ _) fun _ => .pure _) fun _ => ?_
  refine Calm.bind ((calm_h _).map _) fun _ => ?_
  exact Calm.bind (.each fun _ => .ite _ (fun _ => calm_deal _ _ _ _ _ _ _) fun _ => .pure _) fun _ =>
    Calm.get.bind fun _ => .pure _
/-- A call by pair at a point that the history holds after it. -/
theorem reads_pair (m : Mem G) (i j : Party G) (x : Paired G) {giv' : Given G} {Pre : Mid G → List (Pt G) → Prop}
    (h : ∀ K l, Pre K l → Holds giv' K l ∧ Known K giv' (.inr (.hidden (min i j) (max i j) x))) :
    ASim 0 Pre (byPair m i j x : MidAct G _) (byPair m i j x) fun _ => Holds giv' := by
  unfold byPair
  split_ifs
  exacts [reads _ fun K l i => ⟨(h K l i).1, trivial⟩, reads _ h]
theorem known_keep {K : Mid G} {i : Party G} {l grp r ds F} :
    Known K giv (.inr (.hidden (min i i) (max i i) (.keep l grp r ds F))) ↔ (i, grp, r, ds, F) ∈ K.kept := by
  rw [min_self]; rfl
theorem calm_keep (m : Mem G) (κ k r g sum) : Calm (Holds giv) ((based A b).keep m κ k r g sum) := by
  dsimp only [based]
  refine (calm_base _ _ _ _).bind fun v => ?_
  refine ASim.bind (n := 0) (m := 0) (Mid := fun _ K l => Holds giv K l ∧ (k.i, k.grp, r, k.ds, v) ∈ K.kept)
    (fun K l i => ?_) (fun _ => reads_pair m k.i k.i (.keep k.i k.grp r k.ds v) fun _ _ i => ⟨i.1, known_keep.2 i.2⟩)
    fun _ _ i => i.1
  rw [modify_run]
  exact .ret ⟨Holds.mono i (List.subset_cons_self ..) fun _ h => h, List.mem_cons_self⟩
theorem sim_give (m : Mem G) (k j x) : ASim 0 (Holds giv) ((based A b).give m k j x) ((based A b).give m k j x)
    fun a K l => a ≠ none ∧ Holds ((k.kid, k.i, j, x) :: giv) K l := fun K l i => by
  dsimp only [based, hiddenKeys, logs]
  unfold byPair
  have i' : Holds ((k.kid, k.i, j, x) :: giv) K l := i.mono (fun _ h => h) (List.subset_cons_self ..)
  split_ifs
  · exact (Sim.call (P := fun _ l => Holds _ K l) fun _ => i'.cons (z := .inr (.g _)) trivial).map _ fun _ _ h => ⟨by simp, h⟩
  · exact (Sim.call (P := fun _ l => Holds _ K l) fun _ => i'.cons List.mem_cons_self).map _ fun _ _ h => ⟨by simp, h⟩
theorem tag_mass (v : Tag) : mean (unif Tag) (fun w => ind (w = v)) ≤ 1 / 2 ^ 256 := by
  rw [mean_ind_eq, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div]
  norm_num
theorem sim_take (m : Mem G) (k j x tag) :
    Stays 1 (Holds m.given) ((based A False).take m k j x tag) ((based A True).take m k j x tag) := fun K l i => by
  dsimp only [based]
  unfold byPair
  rw [act_run_bind, act_run_bind]
  split_ifs with c
  · refine Sim.upTo (n := 0) (.ask _ _ _ fun v => ?_) zero_le_one
    simp only [c, not_true, false_imp_iff, imp_true_iff]
    exact .ret (i.cons trivial)
  · by_cases e : (k.kid, j, k.i, x) ∈ m.given
    · refine Sim.upTo (n := 0) (.ask _ _ _ fun v => ?_) zero_le_one
      simp only [e, imp_true_iff]
      exact .ret (i.cons e)
    · simp only [e, c, not_false_iff, imp_false, not_true, and_false, and_true]
      refine .test (n := 0) _ _ (.ret (some False, K)) (.ret (some False, K)) (· = tag) (fun h => e (i _ h)) (tag_mass tag)
        (fun v h => ?_) (.ret i)
      show Prog.ret (some (v = tag), K) = _
      rw [eq_false h]
theorem get_bind_run {α : Type} (f : Mid G → MidAct G α) (K : Mid G) : (get >>= f).run K = (f K).run K := by
  rw [act_run_bind]; rfl
theorem ask_run {α : Type} (z : Own G) (f : z.Ans → MidAct G α) (K : Mid G) :
    (up (own z) >>= f).run K = .ask (.inr z) fun u => (f u).run K := by rw [act_run_bind]; rfl
theorem fail_run {α : Type} {p : Prop} (h : ¬ p) (f : Unit → MidAct G α) (K : Mid G) :
    (test p >>= f).run K = .ret (none, K) := by rw [act_run_bind, test_run, if_neg h]; rfl
theorem sim_enter (m : Mem G) (κ k r g sum v) (hk : k.i ∉ G.C) :
    Stays 1 (Holds giv) ((based A False).enter m κ k r g sum v) ((based A True).enter m κ k r g sum v) := by
  dsimp only [based]
  refine Stays.bind (n := 0) (m := 1) (calm_base _ _ _ _) fun w K l i => ?_
  have rest : Calm (Holds giv) (do
      modify fun K : Mid G => { K with base := update K.base κ w }; up (sample (unif Dig)) : MidAct G Dig) :=
    Calm.bind (Calm.keeps fun _ _ h => h) fun _ => .sample _
  unfold byPair
  rw [if_neg hk, get_bind_run, get_bind_run, ask_run, ask_run]
  generalize (do modify fun K : Mid G => { K with base := update K.base κ w }; up (sample (unif Dig)) : MidAct G Dig) = q at rest
  by_cases e : (k.i, k.grp, r, k.ds, w) ∈ K.kept
  · simp only [e, imp_true_iff]
    exact Sim.upTo (n := 0) (.ask _ _ _ fun u => (Calm.bind (Calm.test _) fun _ => rest) K _
      (i.cons (z := .inr (.hidden _ _ (.keep k.i k.grp r k.ds w))) (known_keep.2 e))) zero_le_one
  · rw [show (fun u : Tag => ((test ((True → (k.i, k.grp, r, k.ds, w) ∈ K.kept) ∧ u = v) >>= fun _ => q).run K)) =
      fun _ => .ret (none, K) from funext fun _ => fail_run (fun h => e (h.1 trivial)) _ _]
    exact .test (n := 0) _ _ (.ret (none, K)) _ (· = v) (fun h => e (known_keep.1 (i _ h))) (tag_mass v)
      (fun u h => fail_run (fun h' => h h'.2) _ _) (.ret i)
end Flurry.Tag
