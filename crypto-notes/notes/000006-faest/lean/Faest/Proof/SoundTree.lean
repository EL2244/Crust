import Faest.Proof.SoundDefs
namespace Faest
namespace Ctx
variable {C : Ctx}

/-- The truncated `H₁` answer recorded in a cache. -/
def h1v (C : Ctx) (c : Cache C.P.M) (x : Bits) : Option C.Mu :=
  (c.lookup ⟨.H1, x⟩).map (·.setWidth (2 * C.P.lam))

theorem evalIn_h1 (c : Cache C.P.M) (x : Bits) :
    evalIn c (C.hash .H1 x (2 * C.P.lam)) = C.h1v c x := by
  unfold hash h1v
  rw [evalIn_bind, evalIn_ask]
  cases c.lookup ⟨.H1, x⟩ <;> rfl

theorem isTree_iff {c : Cache C.P.M} {com T} : C.IsTree c com T ↔ C.ShapeC T ∧
    ∃ hs : List C.Mu, hs.length = C.P.tau ∧
      (∀ i, i < C.P.tau → C.h1v c (bitsL (T.getD i [])) = some (hs.getD i 0)) ∧
      C.h1v c (bitsL hs) = some com := by
  unfold IsTree hashComs
  refine and_congr_right fun hS => ?_
  rw [evalIn_bind_eq_some]
  refine exists_congr fun hs => ?_
  rw [evalIn_mapList, evalIn_h1, ← and_assoc]
  refine and_congr_left fun _ => ?_
  simp only [evalIn_h1]
  have hT := hS.1
  constructor
  · intro h
    have hl : hs.length = C.P.tau := by simpa [hT] using (congrArg List.length h).symm
    refine ⟨hl, fun i hi => ?_⟩
    have := congrArg (·[i]?) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hT ▸ hi),
      List.getElem?_eq_getElem (hl ▸ hi)] using this
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl, hT])
    intro i h1 h2
    have hi : i < C.P.tau := by simpa [hT] using h1
    have := h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hT ▸ hi),
      List.getElem?_eq_getElem (hl ▸ hi)] using this

theorem h1v_inj {c : Cache C.P.M} (hn : NoColl .H1 (2 * C.P.lam) c) {x y v}
    (hx : C.h1v c x = some v) (hy : C.h1v c y = some v) : x = y := by
  unfold h1v at hx hy
  obtain ⟨a, ha, ha'⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.1 hy
  have := hn _ (mem_of_lookup ha) _ (mem_of_lookup hb) rfl rfl (ha'.trans hb'.symm)
  exact congrArg Query.inp this

theorem h1v_cons_ne {c : Cache C.P.M} {q : Query} {a x} (h : (⟨.H1, x⟩ : Query) ≠ q) :
    C.h1v ((q, a) :: c) x = C.h1v c x := by unfold h1v; rw [lookup_cons_ne h]

theorem h1v_cons_self (c : Cache C.P.M) (a x) :
    C.h1v ((⟨.H1, x⟩, a) :: c) x = some (a.setWidth _) := by unfold h1v; rw [lookup_cons_self]; rfl

theorem h1v_cons_ne' {c : Cache C.P.M} {a x y} (h : y ≠ x) :
    C.h1v ((⟨.H1, x⟩, a) :: c) y = C.h1v c y :=
  h1v_cons_ne fun e => h (congrArg Query.inp e)

theorem IsTree.ext {c c' : Cache C.P.M} {com T} (h : C.IsTree c com T) (he : Ext c c') : C.IsTree c' com T :=
  ⟨h.1, (evalIn_ext he h.2).1⟩

set_option linter.unusedVariables false in
theorem IsTree.unique (hP : ParamsOK C.P) {c : Cache C.P.M} (hn : NoColl .H1 (2 * C.P.lam) c) {com T T'}
    (h : C.IsTree c com T) (h' : C.IsTree c com T') : T = T' := by
  obtain ⟨hS, hs, hl, hi, hr⟩ := isTree_iff.1 h
  obtain ⟨hS', hs', hl', hi', hr'⟩ := isTree_iff.1 h'
  obtain rfl : hs = hs' := bitsL_inj (hl.trans hl'.symm) (h1v_inj hn hr hr')
  apply List.ext_getElem (hS.1.trans hS'.1.symm)
  intro i h1 h2
  have ht : i < C.P.tau := hS.1 ▸ h1
  have := bitsL_inj ((hS.2 i ht).trans (hS'.2 i ht).symm) (h1v_inj hn (hi i ht) (hi' i ht))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

theorem IsTree.of_cons {c : Cache C.P.M} {q a com T} (hq : q.tag ≠ .H1) (h : C.IsTree ((q, a) :: c) com T) :
    C.IsTree c com T := by
  have e : ∀ x, C.h1v ((q, a) :: c) x = C.h1v c x := fun x =>
    h1v_cons_ne fun e => hq (by rw [← e])
  rw [isTree_iff] at h ⊢
  simpa only [e] using h

/-- At most one truncated answer to a new `H₁` query completes a tree for `com`. -/
theorem late_unique (hP : ParamsOK C.P) {c : Cache C.P.M} (hn : NoColl .H1 (2 * C.P.lam) c) {x com a a'}
    (h0 : ¬ C.HasTree c com) (h : C.HasTree ((⟨.H1, x⟩, a) :: c) com)
    (h' : C.HasTree ((⟨.H1, x⟩, a') :: c) com) :
    a.setWidth (2 * C.P.lam) = a'.setWidth (2 * C.P.lam) := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  obtain ⟨hS, hs, hl, hi, hr⟩ := isTree_iff.1 h
  obtain ⟨hS', hs', hl', hi', hr'⟩ := isTree_iff.1 h'
  by_cases hx : x.length = C.P.tau * (2 * C.P.lam)
  · have leaf : ∀ {T : List (List C.Com)}, C.ShapeC T → ∀ i, i < C.P.tau → bitsL (T.getD i []) ≠ x := by
      intro T hS i ht e
      have := congrArg List.length e
      rw [bitsL_length, hS.2 i ht, hx] at this
      exact hP.com_ne i ht (by rw [Nat.mul_comm, this, Nat.mul_comm])
    have root : ∀ {T : List (List C.Com)} {b} {hs : List C.Mu}, C.ShapeC T → hs.length = C.P.tau →
        (∀ i, i < C.P.tau → C.h1v ((⟨.H1, x⟩, b) :: c) (bitsL (T.getD i [])) = some (hs.getD i 0)) →
        C.h1v ((⟨.H1, x⟩, b) :: c) (bitsL hs) = some com → b.setWidth (2 * C.P.lam) = com := by
      intro T b hs hS hl hi hr
      by_cases e : bitsL hs = x
      · rw [e, h1v_cons_self] at hr; exact Option.some.inj hr
      · rw [h1v_cons_ne' e] at hr
        exact absurd ⟨T, isTree_iff.2 ⟨hS, hs, hl, fun i ht => by
          rw [← hi i ht, h1v_cons_ne' (leaf hS i ht)], hr⟩⟩ h0
    rw [root hS hl hi hr, root hS' hl' hi' hr']
  · have rne : ∀ {hs : List C.Mu}, hs.length = C.P.tau → bitsL hs ≠ x := by
      intro hs hl e; apply hx; rw [← e, bitsL_length, hl]
    rw [h1v_cons_ne' (rne hl)] at hr
    rw [h1v_cons_ne' (rne hl')] at hr'
    obtain rfl : hs = hs' := bitsL_inj (hl.trans hl'.symm) (h1v_inj hn hr hr')
    apply Classical.byContradiction; intro hne
    apply h0
    let g : Nat → List C.Com := fun i => if bitsL (T.getD i []) = x then T'.getD i [] else T.getD i []
    have hg : ∀ i, i < C.P.tau → ((List.range C.P.tau).map g).getD i [] = g i := fun i ht => by
      simp [List.getD_eq_getElem?_getD, ht]
    refine ⟨(List.range C.P.tau).map g, isTree_iff.2 ⟨⟨by simp, fun i ht => ?_⟩, hs, hl, fun i ht => ?_, hr⟩⟩
    · rw [hg i ht]; simp only [g]; split
      · exact hS'.2 i ht
      · exact hS.2 i ht
    · rw [hg i ht]; simp only [g]; split
      · rename_i e
        have h1 := hi i ht
        have h2 := hi' i ht
        rw [e, h1v_cons_self] at h1
        by_cases e' : bitsL (T'.getD i []) = x
        · rw [e', h1v_cons_self] at h2
          exact absurd (Option.some.inj (h1.trans h2.symm)) hne
        · rwa [h1v_cons_ne' e'] at h2
      · rename_i e
        have h1 := hi i ht
        rwa [h1v_cons_ne' e] at h1

set_option linter.unusedVariables false in
theorem late_bound (hP : ParamsOK C.P) {c : Cache C.P.M} (hk : KeysNodup c) {q : Query} (ht : q.tag = .H1)
    (hq : c.lookup q = none) :
    avg (fun a => ind (C.Late q a c)) ≤ count .H21 c / 2 ^ (2 * C.P.lam) := by
  obtain ⟨t, x⟩ := q
  obtain rfl : t = .H1 := ht
  let P : Query × C.Ans → C.Ans → Prop := fun e a => NoColl .H1 (2 * C.P.lam) c ∧
    ∃ z : Z1 C, e.1.inp = z.bits ∧ ¬ C.HasTree c z.com ∧ C.HasTree ((⟨.H1, x⟩, a) :: c) z.com
  have hM : 2 * C.P.lam ≤ C.P.M := by unfold Params.M; omega
  have h1 : avg (fun a => ind (C.Late ⟨.H1, x⟩ a c)) ≤
      avg (fun a => ind (∃ e ∈ c.filter (fun e => decide (e.1.tag = .H21)), P e a)) :=
    avg_mono fun a => ind_mono fun ⟨hn, z, ⟨a1, hm⟩, h2, h3⟩ =>
      ⟨_, List.mem_filter.2 ⟨hm, by simp⟩, hn, z, rfl, h2, h3⟩
  have h2 := avg_ind_exists_le_mul (c.filter (fun e => decide (e.1.tag = .H21))) P
    (ε := 1 / 2 ^ (2 * C.P.lam)) fun e _ => by
      by_cases hex : ∃ a0, P e a0
      · obtain ⟨a0, hn, z0, e0, n0, t0⟩ := hex
        rw [← avg_ind_setWidth_eq hM (a0.setWidth _)]
        refine avg_mono fun a => ind_mono fun ⟨_, z, ez, _, tz⟩ => ?_
        have hc : z.com = z0.com := (z1_inj (ez.symm.trans e0)).2.1
        rw [hc] at tz
        exact late_unique hP hn n0 tz t0
      · rw [← avg_ind_setWidth_eq hM 0]
        exact avg_mono fun a => ind_mono fun h => absurd ⟨a, h⟩ hex
  refine Rat.le_trans h1 (Rat.le_trans h2 ?_)
  rw [count, List.countP_eq_length_filter, Rat.div_def, Rat.div_def, Rat.one_mul]
  exact Rat.le_refl

end Ctx
end Faest
