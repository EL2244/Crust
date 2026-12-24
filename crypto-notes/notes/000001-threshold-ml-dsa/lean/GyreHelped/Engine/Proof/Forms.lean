import GyreHelped.Engine.Proof.OneKey
import GyreHelped.Engine.Proof.KeyTrue
import GyreHelped.Engine.Proof.Basic
/-! # The dealings of key generation are well formed, but for luck

An honest helper accepts `ρ`'s sealed list only on the entry of every honest helper, made on one view. That view passes the test
of form at each honest helper: the coin's list, the coin `δ`, an echo, and the list of combinations, whose columns fit their
degrees, take each honest helper's combination at its point, and meet the lane test. So every coordinate of the combination at
`δ` is well formed on the honest helpers. With no luck, `δ` lies outside the coins that let a value that is not well formed pass, so
each holder's key value and the sum of the blinds are well formed on the honest helpers. -/
noncomputable section
namespace GyreHelped.Engine.Forms
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## The list of combinations -/

/-- A place in a list of blocks of equal length. -/
theorem flatMap_getElem? {α β : Type} (g : α → List β) {m : ℕ} (hg : ∀ a, (g a).length = m) {e : ℕ} (he : e < m) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), (l.flatMap g)[m * i + e]? = (g l[i])[e]?
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _ => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hg]; omega)]
    simp
  | a :: l, i + 1, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hg, Nat.mul_succ]; omega), hg,
      show m * (i + 1) + e - m = m * i + e by rw [Nat.mul_succ]; omega, flatMap_getElem? g hg he l i (by simpa using hi)]
    simp
/-- The length of a list of blocks of equal length. -/
theorem length_flatMap {α β : Type} (g : α → List β) {m : ℕ} (hg : ∀ a, (g a).length = m) :
    ∀ l : List α, (l.flatMap g).length = m * l.length
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.length_append, hg, length_flatMap g hg l, List.length_cons, Nat.mul_succ]; omega

section List
variable {S : Type} [AddCommGroup S] [Module Fq S] {N M ℓ d : ℕ}
/-- The values that the test of form opens after the coin `δ`: the share combination, then each level's. -/
def formList (h : ℕ) (levels : List ℕ) (F : Key.Forms S N M ℓ d) (δ : Ext Fq) : List (S × ℕ) :=
  (List.ofFn (F.shareComb δ)).map (·, h) ++ levels.flatMap fun l => (List.ofFn (F.levelComb l δ)).map (·, l + h - 1)
variable {h : ℕ} {levels : List ℕ} (F : Key.Forms S N M ℓ d) (δ : Ext Fq)
theorem formList_length : (formList h levels F δ).length = 16 + 16 * levels.length := by
  unfold formList
  rw [List.length_append, length_flatMap _ (m := 16) (fun l => by simp)]
  simp
theorem formList_share (e : Fin 16) : (formList h levels F δ).getD e (0, 0) = (F.shareComb δ e, h) := by
  unfold formList
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_map, List.getElem?_ofFn]
  simp
theorem formList_level (i : ℕ) (hi : i < levels.length) (e : Fin 16) :
    (formList h levels F δ).getD (16 + 16 * i + e) (0, 0) = (F.levelComb levels[i] δ e, levels[i] + h - 1) := by
  unfold formList
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, List.length_ofFn]
  rw [show 16 + 16 * i + e.val - 16 = 16 * i + e.val by omega, flatMap_getElem? _ (m := 16) (fun l => by simp) e.2 levels i hi,
    List.getElem?_map, List.getElem?_ofFn]
  simp
/-- A dealt key value at its place in the order of the values. -/
theorem flat_at (x : Fin N → Fin ℓ → Fin d → S) (i : Fin N) (e : Fin ℓ) (c : Fin d) :
    Key.flat x (finProdFinEquiv (finProdFinEquiv (i, e), c)).val = x i e c := by
  unfold Key.flat
  rw [dif_pos (finProdFinEquiv (finProdFinEquiv (i, e), c)).2]
  simp only [Fin.eta, Equiv.symm_apply_apply]
end List

/-! ## The test of form in the rest of key generation -/

section Rest
variable {S : Type} [AddCommGroup S] [Module Fq S] {L : Layer.LockField} {sl : Key.Slots L} {N M h : ℕ} {levels : List ℕ}
  {E : Rho → Mat} {pub : (Fin 1 → Fq) →ₗ[Fq] S} {F : Key.Forms S N M L.ℓ sl.d} {τ₂ τ₂' : ℕ → S} {o : Key.Out1 S}
/-- A run of the rest past the test of form read sixteen coin polynomials and met the lane test. -/
theorem rest_passed {c f : List Fq[X]} {δ : Ext Fq} {U : List (Input 1)}
    (hr : (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run (.listed c :: .coin δ :: .echoed :: .listed f :: U) ≠ .stop) :
    c.length = 16 ∧ Key.LaneTest levels f := by
  unfold Key.rest Key.formPlan at hr
  simp only [Shape.run_cons, Plan.after] at hr
  split_ifs at hr with h1
  swap
  · simp only [Plan.after] at hr
    exact absurd (Shape.run_stop U) hr
  simp only [Plan.after] at hr
  refine ⟨by simpa using h1, ?_⟩
  split_ifs at hr with h2 h3
  · exact h3
  · exact absurd (Shape.run_stop U) hr
  · exact absurd (Shape.run_stop U) hr
/-- After the coin's list, the rest stands at the coin of the test of form. -/
theorem rest_coin {c : List Fq[X]} (hc : c.length = 16) :
    ∃ k, (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run [.listed c] = .coin .form k := by
  unfold Key.rest Key.formPlan
  simp only [Shape.run_cons, Plan.after]
  rw [if_pos (by simpa using hc)]
  exact ⟨_, rfl⟩
/-- After the coin and the echo, the rest stands at the list of combinations. -/
theorem rest_list {c : List Fq[X]} (hc : c.length = 16) (δ : Ext Fq) :
    ∃ k, (Key.rest sl N M h levels E pub F τ₂ τ₂' (some o)).run [.listed c, .coin δ, .echoed] =
      .list (formList h levels F δ) k := by
  unfold Key.rest Key.formPlan
  simp only [Shape.run_cons, Plan.after]
  rw [if_pos (by simpa using hc)]
  exact ⟨_, rfl⟩
end Rest

/-! ## The test of form in the game -/

section Game
variable {p : Setup} {L : Layer.LockField} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}

/-- After batch 1 has passed on `W₁`, a helper's key generation runs the rest. -/
theorem keyAt_rest {y : Proc p 1} {b : Fin p.M} (hp : y.party = .inl b) {V W₁ : List (Input 1)} {o : Key.Out1 Fq}
    (ho : (keyBatch1 ω y b V).run W₁ = .pass (some o)) (h3 : 3 ≤ takesIn V) (U : List (Input 1)) :
    y.keyAt E sl ω (.dealt :: .taken :: (W₁ ++ U)) =
      (Key.rest sl p.N p.M p.h p.levels E (pubAt b) (y.forms sl ω (.dealt :: .taken :: (W₁ ++ U)))
        (y.held ω (.inr ()) (.dealt :: .taken :: (W₁ ++ U)) 3).1 (y.held ω (.inr ()) (.dealt :: .taken :: (W₁ ++ U)) 4).1
        (some o)).run U := by
  have h2 := OneKey.keyBatch1_takes ho
  have h3' : 3 ≤ takesIn (Input.dealt :: .taken :: (W₁ ++ U)) := by
    have := takesIn_mono (List.prefix_append W₁ U)
    rw [takesIn_head]; omega
  rw [OneKey.keyBatch1_congr y b h3 h3'] at ho
  unfold Proc.keyAt Proc.keyPlan
  rw [hp]
  dsimp only
  unfold Key.plan
  rw [Shape.run_cons, Shape.run_cons]
  simp only [Plan.after]
  rw [Shape.run_append, Plan.run_bind_of_ne_stop _ _ _ (by
    change (keyBatch1 ω y b (.dealt :: .taken :: (W₁ ++ U))).run W₁ ≠ .stop
    rw [ho]; simp)]
  change (((keyBatch1 ω y b (.dealt :: .taken :: (W₁ ++ U))).run W₁).bind _).run U = _
  rw [ho]
  rfl

/-- A helper's forms, once it has taken them, are those at its whole view. -/
theorem forms_prefix (y : Proc p 1) {V W : List (Input 1)} (h : 0 < takesIn V) (h' : 0 < takesIn W) :
    y.forms sl ω V = y.forms sl ω W := by
  unfold Proc.forms
  split
  · rw [if_pos h, if_pos h']
  · rfl

/-- Where a key generation that stands at a sealed list has passed the test of form. -/
theorem sealed_split {y : Proc p 1} {b : Fin p.M} (hp : y.party = .inl b) {V : List (Input 1)} {w : List (Fq × ℕ)}
    {k : List Fq[X] → Plan 1 Fq (KeyOut p L sl)} (h : y.keyAt E sl ω V = .sealed w k) :
    ∃ W₁ o c δ f U, (keyBatch1 ω y b V).run W₁ = .pass (some o) ∧ 3 ≤ takesIn V ∧
      V = .dealt :: .taken :: (W₁ ++ .listed c :: .coin δ :: .echoed :: .listed f :: U) ∧
      (U = [] ∨ ∃ pr, U = [.sealed pr]) ∧ c.length = 16 ∧ Key.LaneTest p.levels f := by
  obtain ⟨W₁, U, o, hV, ho, hr⟩ := OneKey.keyAt_split hp h (Or.inl ⟨_, _, rfl⟩)
  have h3 : 3 ≤ takesIn V := by
    have := OneKey.keyBatch1_takes ho
    have := takesIn_mono (List.prefix_append W₁ U)
    rw [hV, takesIn_head]; omega
  obtain ⟨c, δ, f, ⟨rfl, -⟩ | ⟨pr, rfl, -⟩⟩ := OneKey.rest_sealed hr
  · exact ⟨W₁, o, c, δ, f, [], ho, h3, hV, Or.inl rfl, rest_passed (U := []) (by rw [hr]; simp)⟩
  · exact ⟨W₁, o, c, δ, f, [.sealed pr], ho, h3, hV, Or.inr ⟨pr, rfl⟩, rest_passed (U := [.sealed pr]) (by rw [hr]; simp)⟩

/-- One view has one test of form before its sealed lists. -/
theorem split_unique {W₁ W₂ U₁ U₂ : List (Input 1)} {c₁ c₂ f₁ f₂ : List Fq[X]} {δ₁ δ₂ : Ext Fq}
    (h : W₁ ++ .listed c₁ :: .coin δ₁ :: .echoed :: .listed f₁ :: U₁ = W₂ ++ .listed c₂ :: .coin δ₂ :: .echoed :: .listed f₂ :: U₂)
    (h₁ : U₁ = [] ∨ ∃ pr, U₁ = [.sealed pr]) (h₂ : U₂ = [] ∨ ∃ pr, U₂ = [.sealed pr]) :
    W₁ = W₂ ∧ c₁ = c₂ ∧ δ₁ = δ₂ ∧ f₁ = f₂ := by
  have hl := congrArg List.getLast? h
  rcases h₁ with rfl | ⟨p₁, rfl⟩ <;> rcases h₂ with rfl | ⟨p₂, rfl⟩
  · obtain ⟨e1, e2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, Input.listed.injEq, Input.coin.injEq] at e2
    exact ⟨e1, e2.1, e2.2.1, e2.2.2.2.1⟩
  · simp at hl
  · simp at hl
  · obtain ⟨e1, e2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, Input.listed.injEq, Input.coin.injEq] at e2
    exact ⟨e1, e2.1, e2.2.1, e2.2.2.2.1⟩

/-- **The test of form on the view of an accepted `ρ`.** The accepting helper read the coin `δ` of the test of form after a view
whose lists are true, and every coordinate of the combination at `δ` is well formed on the honest helpers. -/
theorem test_passed (hp : p.Ok) (hb : Basic E sl ω s) {r : Run p} (h : RhoAccepted s r) :
    ∃ a x V δ k, a ∉ p.Ch ∧ s.keyProc (.inl a) r = some x ∧ V ++ [.coin δ] <+: x.view ∧ x.keyAt E sl ω V = .coin .form k ∧
      ListsTrue (fun b => (s.keyProc (.inl b) r).map fun y => y.keyAt E sl ω) V ∧
      ∀ e, Key.Formed p.h p.levels p.honest
        (fun b => (keyForms sl ω s r b).shareComb δ e, fun l b => (keyForms sl ω s r b).levelComb l δ e) := by
  obtain ⟨a, x, V, ps, ha, hx, hV⟩ := h
  obtain ⟨v, k, hxs, -, -, hall⟩ := OneKey.sealed_true hp hb hx hV
  have hVx : V <+: x.view := (List.prefix_append _ _).trans hV
  obtain ⟨W₁, o, c, δ, f, U, ho, h3, hVe, hU, hc, hL⟩ := sealed_split (OneKey.keyProc_party hx).1 hxs
  -- the view before the list of combinations
  have hT : .dealt :: .taken :: (W₁ ++ [.listed c, .coin δ, .echoed]) ++ [.listed f] <+: V := by
    rw [hVe]; exact ⟨U, by simp⟩
  -- each honest helper accepted the list of combinations on its own values
  have hlist : ∀ b, b ∉ p.Ch → ∃ Ls, Opens b (formList p.h p.levels (keyForms sl ω s r b) δ) Ls ∧
      f = polysOf p.M (16 + 16 * p.levels.length) Ls := by
    intro b hbh
    obtain ⟨y, w, k', hy, hVy, hys, -⟩ := hall b hbh
    obtain ⟨W₂, o₂, c₂, δ₂, f₂, U₂, ho₂, -, hVe₂, hU₂, -, -⟩ := sealed_split (OneKey.keyProc_party hy).1 hys
    have e := hVe.symm.trans hVe₂
    simp only [List.cons.injEq, true_and] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := split_unique e hU hU₂
    obtain ⟨v', k'', Ls, h1, hO, hf⟩ := hb.keyListed r b y _ f hy (hT.trans hVy)
    rw [keyAt_rest (OneKey.keyProc_party hy).1 ho₂ h3] at h1
    obtain ⟨k₃, hk₃⟩ := rest_list (sl := sl) (N := p.N) (M := p.M) (h := p.h) (levels := p.levels) (E := E) (pub := pubAt b)
      (F := y.forms sl ω (.dealt :: .taken :: (W₁ ++ [.listed c, .coin δ, .echoed])))
      (τ₂ := (y.held ω (.inr ()) (.dealt :: .taken :: (W₁ ++ [.listed c, .coin δ, .echoed])) 3).1)
      (τ₂' := (y.held ω (.inr ()) (.dealt :: .taken :: (W₁ ++ [.listed c, .coin δ, .echoed])) 4).1) (o := o₂) hc δ
    rw [hk₃] at h1
    obtain ⟨rfl, -⟩ := Plan.list.inj h1
    have hF : keyForms sl ω s r b = y.forms sl ω (.dealt :: .taken :: (W₁ ++ [.listed c, .coin δ, .echoed])) := by
      unfold keyForms
      rw [hy, Option.map_some, Option.getD_some]
      exact forms_prefix y (by have := takesIn_mono hVy; omega) (by rw [takesIn_head]; omega)
    rw [hF]
    exact ⟨Ls, hO, by rw [hf, formList_length]⟩
  -- the coin, and the lists before it
  obtain ⟨kc, hkc⟩ := rest_coin (sl := sl) (N := p.N) (M := p.M) (h := p.h) (levels := p.levels) (E := E) (pub := pubAt a)
    (F := x.forms sl ω (.dealt :: .taken :: (W₁ ++ [.listed c])))
    (τ₂ := (x.held ω (.inr ()) (.dealt :: .taken :: (W₁ ++ [.listed c])) 3).1)
    (τ₂' := (x.held ω (.inr ()) (.dealt :: .taken :: (W₁ ++ [.listed c])) 4).1) (o := o) hc
  have hE : .dealt :: .taken :: (W₁ ++ [.listed c]) ++ [.coin δ] ++ [.echoed] <+: x.view :=
    List.IsPrefix.trans ⟨[.listed f], by simp⟩ (hT.trans hVx)
  refine ⟨a, x, .dealt :: .taken :: (W₁ ++ [.listed c]), δ, kc, ha, hx, (List.prefix_append _ _).trans hE,
    by rw [keyAt_rest (OneKey.keyProc_party hx).1 ho h3, hkc],
    (hb.keyFacts hx).listsTrue hp hE (List.prefix_append _ _), fun e => ?_⟩
  -- the columns of the list
  have hM := OneKey.h_lt_M hp
  have col : ∀ i < 16 + 16 * p.levels.length, ∀ d < p.M,
      (∀ b, ((formList p.h p.levels (keyForms sl ω s r b) δ).getD i (0, 0)).2 = d) →
      (f.getD i 0).natDegree ≤ d ∧ ∀ b ∈ p.honest,
        (f.getD i 0).eval (helperPt b) = ((formList p.h p.levels (keyForms sl ω s r b) δ).getD i (0, 0)).1 := by
    intro i hi d hd hdeg
    refine ⟨?_, fun b hbh => ?_⟩
    · obtain ⟨Ls, hO, hf⟩ := hlist a ha
      have hfit := hO.2.2 i (by rw [formList_length]; exact hi)
      rw [hdeg a] at hfit
      rw [hf, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi)]
      simp only [polysOf, List.getElem_map, List.getElem_range]
      exact throughPts_natDegree_le hp.helperPt_injective hd hfit
    · obtain ⟨Ls, hO, hf⟩ := hlist b (Setup.mem_honest.1 hbh)
      have hi' : i < (formList p.h p.levels (keyForms sl ω s r b) δ).length := by rw [formList_length]; exact hi
      rw [hf, polysOf_eval hp.helperPt_injective Ls hi b, hO.2.1, List.getD_eq_getElem _ _ (by simpa using hi'),
        List.getD_eq_getElem _ _ hi', List.getElem_map]
  obtain ⟨d1, v1⟩ := col e (by omega) p.h (by omega) fun b => by rw [formList_share]
  refine ⟨f.getD e 0, d1, fun b hbh => by rw [v1 b hbh, formList_share], fun l hl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have hlM := (hp.2.2.2.2.2.2.1 _ hl).2
  obtain ⟨d2, v2⟩ := col (16 + 16 * i + e) (by omega) (p.levels[i] + p.h - 1) (by omega)
    fun b => by rw [formList_level _ _ i hi]
  refine ⟨f.getD (16 + 16 * i + e) 0, d2, fun b hbh => by rw [v2 b hbh, formList_level _ _ i hi], fun t ht => ?_⟩
  exact hL e e.2 i hi t (by rw [List.getD_eq_getElem _ _ hi]; exact ht)

/-- **The dealings of a run whose `ρ` an honest helper accepted are well formed on the honest helpers, but for luck.** -/
theorem formsTrue (hp : p.Ok) (hb : Basic E sl ω s) (hl : ¬ Lucky E sl ω s) (r : Run p) (h : RhoAccepted s r) :
    FormsTrue sl ω s r := by
  obtain ⟨a, x, V, δ, k, ha, hx, hV, hk, hT, hF⟩ := test_passed hp hb h
  have hbad : δ ∉ formBad sl (keyForms sl ω s r) := fun hδ =>
    hl (Or.inr ⟨r, a, x, V, δ, .form, k, ha, hx, hV, hk, hT, by unfold keyBad; rw [if_pos rfl]; exact hδ⟩)
  unfold formBad at hbad
  dsimp only at hbad
  split_ifs at hbad with hc
  · refine absurd ?_ hbad
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro e
    convert hF e using 1
    ext <;> simp [combine, Ext.scale, Key.Forms.shareComb, Key.Forms.levelComb, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  push_neg at hc
  refine ⟨fun i e c => ?_, hc.2⟩
  have := hc.1 _ (finProdFinEquiv (finProdFinEquiv (i, e), c)).2
  simpa only [flat_at] using this

/-- The same in a reached state. -/
theorem formsTrue_of_reached (hp : p.Ok) {H : Bytes → Out} (hr : Reached H E sl ω s) (hl : ¬ Lucky E sl ω s) :
    ∀ r, RhoAccepted s r → FormsTrue sl ω s r := formsTrue hp hr.basic hl
end Game
end GyreHelped.Engine.Forms
