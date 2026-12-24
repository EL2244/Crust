import QuorumLock.Proof.Hiding.Guarded
/-! # Adversaries that open a lock from two rows

For `D = 2`, two honest rows of one combination give a key. `opener` collects them for one message, and `crossOpener` for two
messages that may differ. -/
open Finset
open scoped BigOperators ENNReal Classical
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

/-- The ideal game with another rule `lk` for what a lock leaks. -/
noncomputable def idealStepWith (lk : (P.Honest → Option (P.Msg × P.Payload)) → P.Msg → P.Honest → Option P.Payload) (c : Coins P)
    (st : IdealState P) : Query P → Answer P × IdealState P
  | .lock s i g p =>
    if st.2.Accepts s i then
      ((c.step st.2 (.lock s i g (lk (Function.update (st.1 s) i (some (g, p))) g))).1,
        (Function.update st.1 s (Function.update (st.1 s) i (some (g, p))),
          (c.step st.2 (.lock s i g (lk (Function.update (st.1 s) i (some (g, p))) g))).2))
    else ({}, st)
  | q => ((c.step st.2 (q.toSim fun _ => none)).1, (st.1, (c.step st.2 (q.toSim fun _ => none)).2))

theorem idealStepWith_leak (c : Coins P) : idealStepWith leakOf c = idealStep c := by
  funext st q; cases q <;> rfl

/-- The key of `i0`, interpolated from the rows of `i0` and `i1`, when the known part is 0. -/
noncomputable def keyOf (i0 i1 : P.Honest) (r0 r1 : P.F → P.F) : P.F :=
  P.Z 0 * (P.x i1.1 / (P.x i1.1 - P.x i0.1) * (r0 (P.x i0.1) / P.Z (P.x i0.1)) -
    P.x i0.1 / (P.x i1.1 - P.x i0.1) * (r1 (P.x i0.1) / P.Z (P.x i1.1)))

/-- Deals two slots, has `i0` lock in both and `i1` lock the same message in `s`, computes the key of `i0` in `s`, and accepts
if the ciphertext opens to the payload `p`. -/
noncomputable def opener (s s' : P.Slot) (g : P.Msg) (i0 i1 : P.Honest) (p p' : P.Payload) : Alg (Query P) (Answer P) Bool :=
  .ask (.deal s 0) fun _ => .ask (.deal s' 0) fun _ => .ask (.lock s' i0 g p') fun _ =>
    .ask (.lock s i0 g p) fun a0 => .ask (.lock s i1 g p') fun a1 =>
      match a0.vote, a1.vote with
      | some v0, some v1 => .ask (.lockHash (s, g, v0.salt, i0.1, .inr (.inr ()), keyOf i0 i1 v0.row v1.row)) fun a =>
          .ret (decide (v0.ct - a.out = p))
      | _, _ => .ret false

theorem Zh_ne (j : P.Honest) : P.Z (P.x j.1) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hc h => j.2 (P.x_inj (sub_eq_zero.1 h) ▸ hc)

section two
variable (hD : P.D = 2) {i0 i1 : P.Honest} (hi : i0 ≠ i1)
include hD hi

theorem pow_comb (l : Fin P.D) : (0 : P.F) ^ (l : ℕ) = P.x i1.1 / (P.x i1.1 - P.x i0.1) * P.x i0.1 ^ (l : ℕ) -
    P.x i0.1 / (P.x i1.1 - P.x i0.1) * P.x i1.1 ^ (l : ℕ) := by
  have hx : P.x i1.1 - P.x i0.1 ≠ 0 := fun h => hi (Subtype.ext (P.x_inj (sub_eq_zero.1 h))).symm
  have hl : (l : ℕ) = 0 ∨ (l : ℕ) = 1 := by have := l.2; omega
  rcases hl with h | h <;> rw [h] <;> field_simp <;> ring

theorem keyOf_eq (φ : P.Free) (h : Fin P.K → P.F) :
    keyOf i0 i1 (fun b => P.combined 0 φ h (P.x i0.1) b) (fun b => P.combined 0 φ h (P.x i1.1) b) = P.combined 0 φ h 0 (P.x i0.1) := by
  have e : ∀ a, P.combined 0 φ h a (P.x i0.1) = P.Z a * ∑ k, ∑ l, ∑ τ,
      mult h k * P.Z (P.x i0.1) * φ k l τ * P.x i0.1 ^ (τ : ℕ) * a ^ (l : ℕ) := fun a => by
    simp only [Params.combined, Params.Phi, Pi.zero_apply, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [keyOf, e, mul_div_cancel_left₀ _ (Zh_ne _)]
  simp only [pow_comb hD hi, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem det_two (H : P.Slot × P.Msg → Fin P.K → P.F) (s : P.Slot) (g : P.Msg) (votes : P.Honest → Option P.Msg)
    (h0 : votes i0 = some g) (h1 : votes i1 = some g) : Determined H votes s g (.inr (.inr ())) := by
  right
  have e : behind (P := P) (H (s, g)) (.inr (.inr ())) =
      (P.x i1.1 / (P.x i1.1 - P.x i0.1)) • tensor (D := P.D) (mult (H (s, g))) (P.x i0.1) -
        (P.x i0.1 / (P.x i1.1 - P.x i0.1)) • tensor (D := P.D) (mult (H (s, g))) (P.x i1.1) := by
    funext k l
    simp only [behind, tensor, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_comb hD hi l]; ring
  unfold InSpan
  rw [e]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, g, h0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i1, g, h1, rfl⟩))

omit hi in
theorem undet_one (H : P.Slot × P.Msg → Fin P.K → P.F) (s : P.Slot) (g : P.Msg) (i : P.Honest) :
    ¬ Determined H (Function.update (fun _ => none) i (some g)) s g (.inr (.inr ())) := by
  rintro (⟨j, -, e⟩ | h)
  · cases e
  · have hs : {v | ∃ j g', Function.update (fun _ : P.Honest => (none : Option P.Msg)) i (some g) j = some g' ∧
        v = rowAt (D := P.D) (fun g' => H (s, g')) g' (P.x j.1)} ⊆ {tensor (D := P.D) (mult (H (s, g))) (P.x i.1)} := by
      rintro v ⟨j, g', hj, rfl⟩
      by_cases e : j = i
      · subst e; simp at hj; subst hj; rfl
      · simp [e] at hj
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (Submodule.span_mono hs h)
    have a0 := congrFun (congrFun ha 0) ⟨0, by omega⟩
    have a1 := congrFun (congrFun ha 0) ⟨1, by omega⟩
    simp [behind, tensor, mult] at a0 a1
    rcases a1 with h | h
    · rw [h] at a0; exact zero_ne_one a0
    · exact P.x_ne _ h

variable {s s' : P.Slot} (hs : s ≠ s') (g : P.Msg) (p p' : P.Payload)
include hs

theorem open_real (w : World P) : runWith w.step (opener s s' g i0 i1 p p') {} = true := by
  simp [opener, runWith, World.step, hs, hs.symm, hi.symm, keyOf_eq hD hi, World.hashed, Params.val]

theorem open_ideal (lk : (P.Honest → Option (P.Msg × P.Payload)) → P.Msg → P.Honest → Option P.Payload) (c : Coins P) :
    runWith (idealStepWith lk c) (opener s s' g i0 i1 p p') IdealState.init = decide
      (((lk (Function.update (Function.update (fun _ => none) i0 (some (g, p))) i1 (some (g, p'))) g i0).or
        (lk (Function.update (fun _ => none) i0 (some (g, p))) g i0)).getD 0 = p) := by
  have hu := undet_one hD c.H s g i0
  have hvs : ∀ x : P.Msg × P.Salt × (P.Kind → Bool), (fun j => (Function.update (fun _ : P.Honest => none) i0 (some x) j).map
      (·.1)) = Function.update (fun _ => none) i0 (some x.1) := fun x => by
    funext j; by_cases e : j = i0
    · subst e; simp
    · simp [e]
  have hv : ∀ (σ : SimState P) (s : P.Slot), σ.votes s = fun j => (σ.voted s j).map (·.1) := fun _ _ => rfl
  simp only [opener, runWith, idealStepWith, Query.toSim, Coins.step, IdealState.init, SimState.Accepts, hv, hvs, if_true, ne_eq,
    Function.update_self, Function.update_of_ne hs, Function.update_of_ne hs.symm, Function.update_of_ne hi,
    Function.update_of_ne hi.symm, reduceCtorEq, not_false_eq_true, and_self, Option.map_none, hu, decide_true,
    keyOf_eq hD hi]
  rw [dif_pos ⟨i0.2, 0, _, rfl, rfl, by simp [hu], rfl,
    det_two hD hi _ _ _ _ (by simp [hi]) (by simp)⟩]
  simp
end two

noncomputable def treeNoLeak (B : Alg (Query P) (Answer P) Bool) : ℝ≥0∞ :=
  Ex (unif (P.Slot → P.Free)) fun φ => Ex (unif (P.Slot × P.Msg → Fin P.K → P.F)) fun H =>
    Ex (unif (P.Input → P.Salt × P.Payload)) fun T => Ex (unif (P.Label → P.Salt × P.Payload)) fun e =>
      ind (runWith (idealStepWith (fun _ _ _ => none) ⟨φ, H, T, e⟩) B IdealState.init = true)

theorem open_probs (hD : P.D = 2) {i0 i1 : P.Honest} (hi : i0 ≠ i1) {s s' : P.Slot} (hs : s ≠ s') (g : P.Msg) (p p' : P.Payload)
    (hp : p ≠ 0) : treeReal (opener s s' g i0 i1 p p') = 1 ∧ treeIdeal (opener s s' g i0 i1 p p') = 1 ∧
      treeNoLeak (opener s s' g i0 i1 p p') = 0 := by
  have hf : Full (Function.update (Function.update (fun _ : P.Honest => none) i0 (some (g, p))) i1 (some (g, p'))) g := by
    unfold Full
    rw [hD, ← Finset.card_pair hi]
    refine Finset.card_le_card fun j hj => ?_
    rcases Finset.mem_insert.1 hj with rfl | hj
    · simp [hi]
    · simp [Finset.mem_singleton.1 hj]
  refine ⟨?_, ?_, ?_⟩
  · simp [treeReal, open_real hD hi hs]
  · have : ∀ c : Coins P, runWith (idealStep c) (opener s s' g i0 i1 p p') (fun _ _ => none, {}) = true := fun c => by
      rw [← idealStepWith_leak]
      refine (open_ideal hD hi hs g p p' leakOf c).trans ?_
      simp [leakOf, hi, hf]
    simp [treeIdeal, this]
  · simp [treeNoLeak, open_ideal hD hi hs, Ne.symm hp]

theorem open_bound (s s' : P.Slot) (g : P.Msg) (i0 i1 : P.Honest) (p p' : P.Payload) :
    (opener s s' g i0 i1 p p').Bound (fun q => Query.HashCall q ∨ Query.MultCall q) 4 := by
  refine Alg.bound_ask_not (by simp [Query.HashCall, Query.MultCall]) fun _ => Alg.bound_ask_not (by simp [Query.HashCall, Query.MultCall]) fun _ =>
    Alg.bound_ask_succ fun _ => Alg.bound_ask_succ fun a0 => Alg.bound_ask_succ fun a1 => ?_
  split
  · exact Alg.bound_ask_succ fun _ => Alg.bound_ret _ _ _
  · exact Alg.bound_ret _ _ _

/-- Deals one slot, has `i0` lock `g` and `i1` lock `g'`, interpolates the two rows as if they belonged together, and accepts if
the ciphertext of `i0` opens to the payload `p`. -/
noncomputable def crossOpener (s : P.Slot) (g g' : P.Msg) (i0 i1 : P.Honest) (p : P.Payload) :
    Alg (Query P) (Answer P) Bool :=
  .ask (.deal s 0) fun _ => .ask (.lock s i0 g p) fun a0 => .ask (.lock s i1 g' p) fun a1 =>
    match a0.vote, a1.vote with
    | some v0, some v1 => .ask (.lockHash (s, g, v0.salt, i0.1, .inr (.inr ()), keyOf i0 i1 v0.row v1.row)) fun a =>
        .ret (decide (v0.ct - a.out = p))
    | _, _ => .ret false

theorem cross_run (hD : P.D = 2) {i0 i1 : P.Honest} (hi : i0 ≠ i1) (s : P.Slot) (g g' : P.Msg) (p : P.Payload)
    (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (w : World P) (h : w.H (s, g') = w.H (s, g)) :
    runWith w.step (swapTree π (crossOpener s g g' i0 i1 p)) {} = decide (π s i0 g p = p) := by
  simp [crossOpener, swapTree, Query.swap, runWith, World.step, hi.symm, h, keyOf_eq hD hi, World.hashed, Params.val]

theorem swapTree_id : ∀ B : Alg (Query P) (Answer P) Bool, swapTree (fun _ _ _ p => p) B = B
  | .ret _ => rfl
  | .ask q k => by cases q <;> simp only [swapTree, Query.swap, swapTree_id]

theorem cross_bound (c : Query P → Prop) (n0 n1 n2 : ℕ) (s : P.Slot) (g g' : P.Msg) (i0 i1 : P.Honest) (p : P.Payload)
    (hd : ¬ c (.deal s 0)) (h0 : c (.lock s i0 g p) → 1 ≤ n0) (h1 : c (.lock s i1 g' p) → 1 ≤ n1)
    (h2 : ∀ x, c (.lockHash x) → 1 ≤ n2) : (crossOpener s g g' i0 i1 p).Bound c (n0 + n1 + n2) := by
  have one : ∀ (x : Query P) (k : Answer P → Alg (Query P) (Answer P) Bool) (n m : ℕ), (c x → 1 ≤ n) →
      (∀ a, (k a).Bound c m) → (Alg.ask x k).Bound c (n + m) := fun x k n m hx hk => by
    by_cases e : c x
    · exact (Alg.bound_ask_succ hk).mono (by have := hx e; omega)
    · exact Alg.bound_ask_not e fun a => (hk a).mono (by omega)
  refine Alg.bound_ask_not hd fun _ => ?_
  rw [add_assoc]
  refine one _ _ _ _ h0 fun a0 => one _ _ _ _ h1 fun a1 => ?_
  split
  · exact one _ _ n2 0 (h2 _) fun _ => Alg.bound_ret _ _ _
  · exact Alg.bound_ret _ _ _

/-- A tree with a Boolean result, as a tree that claims that the result is true. -/
def claims {I O : Type} (B : Alg I O Bool) : Alg I O Prop := B.bind fun b => .ret (b = true)

theorem decided_claims {I O : Type} : ∀ B : Alg I O Bool, (claims B).decided = B
  | .ret b => by simp [claims, Alg.decided, Alg.bind]
  | .ask i k => congrArg (Alg.ask i) (funext fun o => decided_claims (k o))

theorem calls_claims {I O : Type} (c : I → Bool) (B : Alg I O Bool) (n : ℕ) (h : B.Bound (fun i => c i = true) n) :
    (claims B).toProg.Calls c n :=
  calls_toProg c _ n (Alg.Bound.bind (m := 0) (fun _ => Alg.bound_ret _ _ _) h)

/-- The ideal game with a simulator that never gets a payload. -/
noncomputable def idealNoLeak (P : Params) : Common.Env (Query P) fun _ => Answer P :=
  drawThen (Coins.draw P) IdealState.init (idealStepWith fun _ _ _ => none)

theorem law_idealNoLeak (A : Alg (Query P) (Answer P) Prop) :
    (idealNoLeak P).law A.toProg True = treeNoLeak A.decided := by
  rw [idealNoLeak, law_drawThen, Ex_coins]; rfl

theorem cross_probs (hD : P.D = 2) {i0 i1 : P.Honest} (hi : i0 ≠ i1) (s : P.Slot) (g g' : P.Msg) (p : P.Payload)
    (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (hπ : π s i0 g p ≠ p)
    (h : ∀ H : P.Slot × P.Msg → Fin P.K → P.F, H (s, g') = H (s, g)) :
    (real P).Pr (claims (crossOpener s g g' i0 i1 p)).toProg = 1 ∧
      (swapped P π).Pr (claims (crossOpener s g g' i0 i1 p)).toProg = 0 := by
  unfold Common.Env.Pr
  rw [law_real, law_swapped, decided_claims, ← swapTree_id (crossOpener s g g' i0 i1 p), treeReal]
  simp only [cross_run hD hi s g g' p _ ⟨_, _, _, _⟩ (h _)]
  rw [swapTree_id, treeReal]
  simp [cross_run hD hi s g g' p _ ⟨_, _, _, _⟩ (h _), hπ]

theorem not_full (hD : P.D = 2) (pv : P.Honest → Option (P.Msg × P.Payload)) (g : P.Msg) (i : P.Honest)
    (h : ∀ j, j ≠ i → (pv j).map (·.1) ≠ some g) : ¬ Full pv g := fun hf => by
  have : (univ.filter fun j => (pv j).map (·.1) = some g) ⊆ {i} := fun j hj => by
    by_contra e; exact h j (by simpa using e) (mem_filter.1 hj).2
  have := Finset.card_le_card this
  unfold Full at hf
  simp only [card_singleton] at this
  omega

theorem cross_guarded (hD : P.D = 2) {i0 i1 : P.Honest} (hi : i0 ≠ i1) (s : P.Slot) {g g' : P.Msg} (hg : g ≠ g')
    (p : P.Payload) (π : P.Slot → P.Honest → P.Msg → P.Payload → P.Payload) (b : Bool)
    (h : ∀ H : P.Slot × P.Msg → Fin P.K → P.F, H (s, g') = H (s, g)) :
    (guarded P π b).Pr (claims (crossOpener s g g' i0 i1 p)).toProg = if (if b then π s i0 g p else p) = p then 1 else 0 := by
  have n0 := not_full hD (Function.update (fun _ => none) i0 (some (g, p))) g i0 fun j hj => by simp [hj]
  have n1 := not_full hD (Function.update (Function.update (fun _ => none) i0 (some (g, p))) i1 (some (g', p))) g' i1
    fun j hj => by by_cases e : j = i0 <;> simp [hj, e, hg, hi]
  have run : ∀ w : World P, runWith w.step (guardTree π b (crossOpener s g g' i0 i1 p) fun _ _ => none) {} =
      decide ((if b then π s i0 g p else p) = p) := fun w => by
    simp [crossOpener, guardTree, runWith, World.step, n0, n1, hi.symm, h w.H, keyOf_eq hD hi, World.hashed, Params.val]
  unfold Common.Env.Pr
  rw [law_guarded, decided_claims, treeReal]
  simp only [run, Ex_const]
  generalize (if b then π s i0 g p else p) = y
  split_ifs <;> simp [*]

end QuorumLock
