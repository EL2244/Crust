import GyreHelped.Engine.Proof.Luck.MassBatch
import GyreHelped.Engine.Proof.LowDegree
import GyreHelped.Engine.Proof.Check.Sound
/-! # A control for the check: a helper that does not test its own point

A helper accepts a list only if its own entry is the point that it sent (`Opens`). This file runs the check with that test
removed (`OpensNoOwn`), on a small batch that shows one product `x y + l` of its random sharings (`small`).

* **The control** (`no_own_point`). A coordinator alone, with no corrupt helper, answers the show with any lanes and every list
  with zeros. Zeros fit every degree, and at the last opening they meet the test `f(ρ) g(ρ) = H(ρ)`. So every helper passes, on
  one common view, whatever it holds and whatever the coins are, unless the fold's coin falls on one of three nodes. With lanes
  that are not those of `x y + l`, a false show passes (`false_show_passes`), and no bad sets of coins can mend this: the
  soundness of the check fails once its premise on the lists is removed (`sound_needs_lists`).
* **The twin** (`with_own_point`). With the test, the lists of zeros are refused by each helper with a point that is not zero
  (`zeros_refused`), and every list that the honest helpers accept is the true one (`lists_true`). So the same batch passes a
  false show only on a bad coin, within the check's budget, and off those coins some honest helper refuses a list of the
  coordinator's view (`zeroView_refused`). -/
noncomputable section
namespace GyreHelped.Engine.OwnPoint
open Classical Finset Function Common Polynomial

variable {p : Setup} {κ : ℕ} {S α : Type}

/-! ## The test of a list, with and without the helper's own point -/

/-- The test of a list without the helper's own point: `M` lists of the right length, and each column fitting its degree. -/
def OpensNoOwn (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) : Prop :=
  (∀ a, (Ls a).length = v.length) ∧ ∀ i < v.length, FitsOn univ (v.getD i (0, 0)).2 fun a => (Ls a).getD i 0
/-- The game's test is this one with the helper's own point. -/
theorem opens_iff (j : Fin p.M) (v : List (Fq × ℕ)) (Ls : Fin p.M → List Fq) :
    Opens j v Ls ↔ OpensNoOwn v Ls ∧ Ls j = v.map (·.1) :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
/-- The polynomials that a helper reads from lists that pass the test `test`, as its step reads them. -/
def Reads (test : List (Fq × ℕ) → (Fin p.M → List Fq) → Prop) (v : List (Fq × ℕ)) (ps : List Fq[X]) : Prop :=
  ∃ Ls, test v Ls ∧ ps = polysOf p.M v.length Ls

/-- Without the helper's own point, the points of any polynomials of the listed degrees pass, whatever the helper sent. -/
theorem opensNoOwn_any (v : List (Fq × ℕ)) (P : ℕ → Fq[X]) (hP : ∀ i < v.length, (P i).natDegree ≤ (v.getD i (0, 0)).2) :
    OpensNoOwn (p := p) v fun a => (List.range v.length).map fun i => (P i).eval (helperPt a) := by
  refine ⟨fun a => by simp, fun i hi => ⟨P i, hP i hi, fun a _ => ?_⟩⟩
  dsimp only
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
/-- Lists of zeros. -/
def zeros (n : ℕ) : Fin p.M → List Fq := fun _ => List.replicate n 0
theorem opensNoOwn_zeros (v : List (Fq × ℕ)) : OpensNoOwn (p := p) v (zeros v.length) :=
  ⟨fun _ => by simp [zeros], fun i _ => ⟨0, by simp, fun a _ => by
    simp [zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl⟩⟩
theorem polysOf_zeros (n : ℕ) : polysOf p.M n (zeros n) = List.replicate n 0 := by
  refine List.ext_getElem (by simp [polysOf]) fun i h₁ h₂ => ?_
  have hi : i < n := by simpa using h₂
  simp [polysOf, zeros, throughPts, List.getD_eq_getElem?_getD, List.getElem?_replicate, hi]
theorem reads_zeros (v : List (Fq × ℕ)) : Reads (p := p) OpensNoOwn v (List.replicate v.length 0) :=
  ⟨zeros v.length, opensNoOwn_zeros v, (polysOf_zeros _).symm⟩
/-- With the test, a helper with a point that is not zero refuses the lists of zeros. -/
theorem zeros_refused (j : Fin p.M) {v : List (Fq × ℕ)} (hv : ∃ x ∈ v, x.1 ≠ 0) : ¬ Opens j v (zeros v.length) := by
  rintro ⟨-, h, -⟩
  obtain ⟨x, hx, h0⟩ := hv
  have : x.1 ∈ zeros (p := p) v.length j := h ▸ List.mem_map_of_mem hx
  exact h0 (List.eq_of_mem_replicate this)

/-! ## Views whose lists pass a test -/

/-- Along the view, each list comes at a list of the plan and passes `ok`. -/
def Accepts (ok : List (S × ℕ) → List Fq[X] → Prop) : Plan κ S α → List (Input κ) → Prop
  | _, [] => True
  | c, e :: V => (∀ ps, e = .listed ps → ∃ v k, c = .list v k ∧ ok v ps) ∧ Accepts ok (c.after e) V
theorem Accepts.at {ok : List (S × ℕ) → List Fq[X] → Prop} {c : Plan κ S α} {V V₀ : List (Input κ)} {ps : List Fq[X]}
    (h : Accepts ok c V) (hV : V₀ ++ [.listed ps] <+: V) : ∃ v k, c.run V₀ = .list v k ∧ ok v ps := by
  induction V₀ generalizing c V with
  | nil =>
    obtain ⟨U, rfl⟩ := hV
    exact h.1 ps rfl
  | cons e V₀ ih =>
    obtain ⟨U, rfl⟩ := hV
    exact ih h.2 ⟨U, by simp⟩
/-- The plan passes with `a` along the view, and each list of the view passes `ok`. -/
def Goes (ok : List (S × ℕ) → List Fq[X] → Prop) (c : Plan κ S α) (V : List (Input κ)) (a : α) : Prop :=
  Accepts ok c V ∧ c.run V = .pass a

section Goes
variable {ok : List (S × ℕ) → List Fq[X] → Prop} {V : List (Input κ)} {a : α}
theorem goes_pass : Goes (κ := κ) ok (.pass a) [] a := ⟨trivial, rfl⟩
theorem goes_step {c : Plan κ S α} {e : Input κ} (he : ∀ ps, e ≠ .listed ps) (h : Goes ok (c.after e) V a) :
    Goes ok c (e :: V) a := ⟨⟨fun ps h' => (he ps h').elim, h.1⟩, h.2⟩
theorem goes_deal {r n : ℕ} {k : Plan κ S α} (h : Goes ok k V a) : Goes ok (.deal r n k) (.dealt :: V) a :=
  goes_step (by simp) h
theorem goes_take {k : Plan κ S α} (h : Goes ok k V a) : Goes ok (.take k) (.taken :: V) a := goes_step (by simp) h
theorem goes_echo {k : Plan κ S α} (h : Goes ok k V a) : Goes ok (.echo k) (.echoed :: V) a := goes_step (by simp) h
theorem goes_coin {t : Tag} {k : Ext Fq → Plan κ S α} {r : Ext Fq} (h : Goes ok (k r) V a) :
    Goes ok (.coin t k) (.coin r :: V) a := goes_step (by simp) h
theorem goes_show {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} {o : List (Fin κ → Fq)}
    (hl : o.length = v.length) (h : Goes ok (k o) V a) : Goes ok (.show v k) (.shown o :: V) a :=
  goes_step (by simp) (by simpa only [Plan.after, if_pos hl] using h)
theorem goes_zeros (hz : ∀ v, ok v (List.replicate v.length 0)) {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} {n : ℕ}
    (hl : n = v.length) (h : Goes ok (k (List.replicate n 0)) V a) :
    Goes ok (.list v k) (.listed (List.replicate n 0) :: V) a := by
  subst hl
  have e : (Plan.list v k).after (.listed (List.replicate v.length 0)) = k (List.replicate v.length 0) := by
    simp [Plan.after]
  refine ⟨⟨fun ps h' => ⟨v, k, rfl, ?_⟩, e ▸ h.1⟩, (show ((Plan.list v k).after _).run V = _ from e ▸ h.2)⟩
  cases h'
  exact hz v
end Goes

/-! ## The small batch -/

variable [AddCommGroup S] [Module Fq S]

/-- The program: one show of `x y + l` on its three random sharings, with the opened lanes as its result. -/
def oneShow (τ : ℕ → S) : Circ κ S (List (Fin κ → Fq)) := .ask [⟨[(τ 0, τ 1)], τ 2⟩] .ret
/-- The batch of that program, on the tapes `τ` and `τ'`. -/
def small (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (τ τ' : ℕ → S) : Plan g.κ S (List (Fin g.κ → Fq)) :=
  batch g pub 3 1 τ τ' (oneShow τ)
/-- The inputs up to the joining coin: the lanes `o` for the show, and zeros for the coin's list. -/
def toJoin (o : Fin κ → Fq) : List (Input κ) :=
  [.dealt, .taken, .shown [o], .dealt, .echoed, .taken, .echoed, .listed (List.replicate (coinShares κ) 0)]
/-- The inputs from the joining coin to the fold's coin: zeros for the fold's shows and for the coin's list. -/
def toFold : List (Input κ) := [.shown (List.replicate 32 0), .echoed, .listed (List.replicate (coinShares κ) 0)]
/-- The coordinator's view for every helper: the lanes `o`, zeros in every list, and the coins `γ`, `ρ` and `δ`. -/
def zeroView (o : Fin κ → Fq) (γ ρ δ : Ext Fq) : List (Input κ) :=
  toJoin o ++ .coin γ :: (toFold ++ [.coin ρ, .echoed, .coin δ, .listed (List.replicate 64 0), .echoed])

section Path
variable {g : Geometry} {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {ok : List (S × ℕ) → List Fq[X] → Prop}
  (hz : ∀ v, ok v (List.replicate v.length 0)) {V : List (Input g.κ)} {a : α}

theorem laneExt_zeros (n o : ℕ) (s : Fin κ) : laneExt (List.replicate n (0 : Fq[X])) o s = 0 := by
  funext c
  simp only [laneExt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp
include hz

theorem goes_lastOpen {n i : ℕ} {τ τ' : ℕ → S} {F G H : Ext S} {k : Plan g.κ S α} {δ : Ext Fq} (h : Goes ok k V a) :
    Goes ok (lastOpen g n τ τ' i F G H k) (.echoed :: .coin δ :: .listed (List.replicate 64 0) :: .echoed :: V) a := by
  unfold lastOpen
  refine goes_echo (goes_coin (goes_zeros hz (by simp) ?_))
  rw [if_pos fun s => by
    rw [laneExt_zeros, laneExt_zeros, laneExt_zeros]; funext c; simp [Ext.mul, Ext.act]]
  exact goes_echo h

theorem goes_fold {τ' : ℕ → S} {f i : ℕ} {A B z : Ext S} {u v : ℕ → Ext S}
    {k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} {ρ : Ext Fq} (hρ : ¬ IsNode 0 3 ρ)
    (h : ∀ i' u' v' z', Goes ok (k i' ρ u' v' z') V a) :
    Goes ok (fold g pub τ' f 1 0 A B i 1 u v z k) (toFold ++ .coin ρ :: V) a := by
  unfold fold
  refine goes_show (by simp [List.range', List.filter]) ?_
  refine goes_echo ?_
  unfold coinPlan
  refine goes_zeros hz (by simp) (goes_coin ?_)
  rw [if_neg hρ]
  exact h _ _ _ _

/-- Every helper passes on the coordinator's view, whatever it holds, if the lists of zeros pass its test. -/
theorem goes_small (τ τ' : ℕ → S) (o : Fin g.κ → Fq) (γ δ : Ext Fq) {ρ : Ext Fq} (hρ : ¬ IsNode 0 3 ρ) :
    Goes ok (small g pub τ τ') (zeroView o γ ρ δ) [o] := by
  unfold small batch
  rw [if_neg (by norm_num)]
  refine goes_deal (goes_take (goes_show rfl ?_))
  show Goes ok (check g pub 3 τ τ' [(⟨[(τ 0, τ 1)], τ 2⟩, o)] (.pass [o])) _ _
  unfold check
  dsimp only
  rw [if_neg (by norm_num)]
  refine goes_deal (goes_echo (goes_take (goes_echo ?_)))
  unfold coinPlan
  refine goes_zeros hz (by simp) (goes_coin ?_)
  show Goes ok (folds g pub τ' _ 0 (coinShares g.κ) 1 _ _ _) _ _
  rw [folds, if_neg (by norm_num)]
  exact goes_fold hz hρ fun _ _ _ _ => goes_lastOpen hz goes_pass
end Path

/-! ## The control -/

/-- Helper `j`'s plan of the small batch, on its points `τ` and `τ'` of the tapes. -/
def atHelper (p : Setup) (j : Fin p.M) (τ τ' : ℕ → Fq) : Plan p.κ Fq (List (Fin p.κ → Fq)) :=
  small p.toGeometry (pubAt j) τ τ'

/-- **No own-point test.** Whatever the helpers hold, whatever lanes `o` the coordinator names for the show, and whatever the
coins are, with the fold's coin off its three nodes: every helper accepts each list of the one view `zeroView` and passes with
the lanes `o`. No helper is corrupt, and since the view is common, each echo passes. -/
theorem no_own_point (p : Setup) (τ τ' : Fin p.M → ℕ → Fq) (o : Fin p.κ → Fq) (γ δ : Ext Fq) {ρ : Ext Fq}
    (hρ : ¬ IsNode 0 3 ρ) (j : Fin p.M) :
    Goes (Reads (p := p) OpensNoOwn) (atHelper p j (τ j) (τ' j)) (zeroView o γ ρ δ) [o] :=
  goes_small (g := p.toGeometry) reads_zeros (τ j) (τ' j) o γ δ hρ

/-- **A false show passes.** Let the helpers hold the points of any polynomials. There are lanes other than those of `x y + l`
with which every helper passes, for all coins with the fold's coin off its nodes. -/
theorem false_show_passes (hp : p.Ok) (τ τ' : ℕ → Fq[X]) : ∃ o : Fin p.κ → Fq, o ≠ toLanes p.κ (τ 0 * τ 1 + τ 2) ∧
    ∀ (γ δ ρ : Ext Fq), ¬ IsNode 0 3 ρ → ∀ j, Goes (Reads (p := p) OpensNoOwn)
      (atHelper p j (fun i => (τ i).eval (helperPt j)) fun i => (τ' i).eval (helperPt j)) (zeroView o γ ρ δ) [o] := by
  refine ⟨toLanes p.κ (τ 0 * τ 1 + τ 2) + 1, fun h => ?_, fun γ δ ρ hρ j =>
    no_own_point p (fun j i => (τ i).eval (helperPt j)) (fun j i => (τ' i).eval (helperPt j)) _ γ δ hρ j⟩
  have := congrFun h ⟨0, hp.1.1⟩
  simp at this

/-- The soundness of the check (`Check.Sound`) with its premise on the lists removed. -/
def SoundWithoutLists : Prop :=
  ∀ (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type} (c : Circ g.κ (Fin g.κ → Fq) α),
  ∃ bad : List (Input g.κ) → Finset (Ext Fq),
    (∀ V, #(bad V) ≤ ((batch g LinearMap.id n nC τ τ' c).run V).budget (showCount V)) ∧
    ∀ V a, (batch g LinearMap.id n nC τ τ' c).run V = .pass a →
      (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) → a = c.run.2

theorem budget_le (c : Plan κ S α) (s : ℕ) : c.budget s ≤ s + 32 := by
  unfold Plan.budget; split <;> omega
theorem exists_outside (B : Finset (Ext Fq)) (hB : #B ≤ 100) : ∃ r, r ∉ B := by
  have hc : Fintype.card (Ext Fq) = q ^ 16 := by simp [ZMod.card]
  by_contra h
  push_neg at h
  have := card_le_card (fun r _ => h r : (univ : Finset (Ext Fq)) ⊆ B)
  rw [card_univ, hc] at this
  exact absurd (this.trans hB) (by norm_num [q])
theorem snoc_prefix_cons {β : Type} {V₀ l : List β} {e b : β} :
    V₀ ++ [e] <+: b :: l ↔ (V₀ = [] ∧ e = b) ∨ ∃ V₁, V₀ = b :: V₁ ∧ V₁ ++ [e] <+: l := by
  cases V₀ with
  | nil => simp [List.cons_prefix_cons]
  | cons c V₁ => simp [List.cons_prefix_cons]
/-- The coins of the coordinator's view, each with the inputs before it. -/
theorem coins_zeroView {o : Fin κ → Fq} {γ ρ δ r : Ext Fq} {V₀ : List (Input κ)}
    (h : V₀ ++ [.coin r] <+: zeroView o γ ρ δ) :
    (V₀ = toJoin o ∧ r = γ) ∨ (V₀ = toJoin o ++ .coin γ :: toFold ∧ r = ρ) ∨
      (V₀ = toJoin o ++ .coin γ :: (toFold ++ [.coin ρ, .echoed]) ∧ r = δ) := by
  simp only [zeroView, toJoin, toFold, List.cons_append, List.nil_append, snoc_prefix_cons, reduceCtorEq, and_false,
    false_or, Input.coin.injEq, List.prefix_nil, List.append_eq_nil_iff, List.cons_ne_self, exists_false, or_false] at h ⊢
  rcases h with ⟨_, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, ⟨rfl, rfl⟩ |
    ⟨_, rfl, _, rfl, _, rfl, _, rfl, ⟨rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl, rfl⟩⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

/-- **Soundness needs true lists.** No bad sets within the check's budget stop the false show on lists of zeros. -/
theorem sound_needs_lists : ¬ SoundWithoutLists := by
  intro h
  obtain ⟨bad, hcard, hpass⟩ := h ⟨1, 0, 1⟩ 3 1 0 0 (oneShow 0)
  have hb : ∀ V, showCount V ≤ 33 → #(bad V) ≤ 65 := fun V hV => (hcard V).trans ((budget_le _ _).trans (by omega))
  let o : Fin 1 → Fq := 1
  obtain ⟨γ, hγ⟩ := exists_outside (bad (toJoin o)) ((hb _ (by simp [showCount, toJoin])).trans (by omega))
  obtain ⟨ρ, hρ⟩ := exists_outside (bad (toJoin o ++ .coin γ :: toFold) ∪ (range 3).image fun j : ℕ => Ext.of (j : Fq))
    ((card_union_le _ _).trans (add_le_add (hb _ (by simp [showCount, toJoin, toFold])) card_image_le) |>.trans (by simp))
  obtain ⟨δ, hδ⟩ := exists_outside (bad (toJoin o ++ .coin γ :: (toFold ++ [.coin ρ, .echoed])))
    ((hb _ (by simp [showCount, toJoin, toFold])).trans (by omega))
  rw [mem_union, not_or] at hρ
  have hn : ¬ IsNode 0 3 ρ := fun ⟨j, hj, e⟩ => hρ.2 (mem_image.2 ⟨j, by simpa using hj, e.symm⟩)
  have hgo := goes_small (g := ⟨1, 0, 1⟩) (pub := LinearMap.id) (ok := fun _ _ => True) (fun _ => trivial) 0 0 o γ δ hn
  have := hpass _ _ hgo.2 fun V₀ r hV => by
    rcases coins_zeroView hV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hγ, hρ.1, hδ]
  simp [oneShow, Circ.run, Show.value, o] at this

/-! ## The twin -/

theorem small_map (g : Geometry) {S' : Type} [AddCommGroup S'] [Module Fq S'] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (f : S →ₗ[Fq] S')
    (τ τ' : ℕ → S) : (small g pub τ τ').map f id = small g (f ∘ₗ pub) (f ∘ τ) (f ∘ τ') :=
  Check.natural g pub f id 3 1 τ τ' (oneShow τ)

/-- On tapes of degree at most `D₀`, each list of the small batch on polynomials opens polynomials of degree at most `D₀`. -/
theorem small_list_low (hp : p.Ok) {τ τ' : ℕ → Fq[X]} (h0 : ∀ i, (τ i).natDegree ≤ p.D₀) (h1 : ∀ i, (τ' i).natDegree ≤ p.D₀)
    {V : List (Input p.κ)} {v : List (Fq[X] × ℕ)} {k : List Fq[X] → Plan p.κ Fq[X] (List (Fin p.κ → Fq))}
    (hv : (small p.toGeometry (lanePoly p.κ) τ τ').run V = .list v k) : ∀ e ∈ v, e.1.natDegree ≤ p.D₀ := by
  have hκ : p.κ - 1 < p.D₀ + 1 := by unfold Geometry.D₀; omega
  have e1 := small_map p.toGeometry (lanePoly p.κ) (highCoeffs (p.D₀ + 1)) τ τ'
  have z0 : highCoeffs (p.D₀ + 1) ∘ₗ lanePoly p.κ = 0 :=
    LinearMap.ext fun w => highCoeffs_eq_zero_of (lt_of_le_of_lt (lanePoly_natDegree_le w) hκ)
  have z1 : highCoeffs (p.D₀ + 1) ∘ τ = 0 := funext fun i => highCoeffs_eq_zero_of (Nat.lt_succ_of_le (h0 i))
  have z2 : highCoeffs (p.D₀ + 1) ∘ τ' = 0 := funext fun i => highCoeffs_eq_zero_of (Nat.lt_succ_of_le (h1 i))
  rw [z0, z1, z2] at e1
  have e2 := small_map p.toGeometry (0 : (Fin p.κ → Fq) →ₗ[Fq] PUnit) (0 : PUnit →ₗ[Fq] (ℕ → Fq)) 0 0
  have z3 : (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ₗ (0 : (Fin p.κ → Fq) →ₗ[Fq] PUnit) = 0 := LinearMap.comp_zero _
  have z4 : (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ (0 : ℕ → PUnit) = 0 := funext fun _ => rfl
  rw [z3, z4] at e2
  have e3 := congrArg (fun c => Plan.run c V) (e1.trans e2.symm)
  simp only [Plan.run_map, hv] at e3
  obtain ⟨v₀, k₀, -, hv₀, -⟩ := Plan.map_eq_list e3.symm
  intro e he
  have hm : (Prod.map (highCoeffs (p.D₀ + 1)) id e) ∈ v₀.map (Prod.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)) id) := by
    rw [← hv₀]
    exact List.mem_map_of_mem he
  obtain ⟨u, -, hu⟩ := List.mem_map.1 hm
  have : highCoeffs (p.D₀ + 1) e.1 = 0 := by
    have := congrArg Prod.fst hu
    simp only [Prod.map_fst, LinearMap.zero_apply] at this
    exact this.symm
  exact Nat.le_of_lt_succ (natDegree_lt_of_highCoeffs (Nat.succ_pos _) this)

/-- **The own-point test gives true lists.** Let a list open polynomials of degree at most `D₀` at degree `D₀`. If every honest
helper reads the polynomials `ps` from lists that pass its test, then `ps` are those polynomials, so their lanes are true. -/
theorem lists_true (hp : p.Ok) {w : List (Fq[X] × ℕ)} (hw : ∀ e ∈ w, e.1.natDegree ≤ p.D₀ ∧ e.2 = p.D₀) {ps : List Fq[X]}
    (h : ∀ b, b ∉ p.Ch → Reads (Opens b) (w.map (Prod.map (evalAt (helperPt b)) id)) ps) :
    ps = w.map (·.1) ∧ LanesOf (w.map (Prod.map (toLanes p.κ) id)) ps := by
  have hd := hp.D₀_lt_honest
  have hM : p.D₀ < p.M := hd.trans_le ((card_le_univ _).trans (by simp))
  have deg : ∀ b : Fin p.M, ∀ x ∈ w.map (Prod.map (evalAt (helperPt b)) id), x.2 = p.D₀ := fun b x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (hw e he).2
  have e : ps = w.map (·.1) := by
    refine Luck.through_unique hp hd (v := fun b => w.map (Prod.map (evalAt (helperPt b)) id))
      (fun b _ x hx => (deg b x hx).le) (fun b hb => ?_) fun b _ => ⟨by simp, fun i hi => ?_⟩
    · obtain ⟨Ls, ho, rfl⟩ := h b hb
      exact Luck.through_of_opens_mass hp ho fun x hx => (deg b x hx).symm ▸ hM
    · have hi' : i < w.length := by simpa using hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_map]
      exact ⟨((hw _ (List.getElem_mem hi')).2).symm ▸ (hw _ (List.getElem_mem hi')).1, rfl⟩
  refine ⟨e, by simp [e], fun i hi s => ?_⟩
  have hi' : i < w.length := by simpa using hi
  rw [e, List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_map]
  rfl

/-- **With the own-point test.** Let the helpers hold the points of polynomials of degree at most `D₀`. There are bad sets of coins
within the check's budget such that, on any view whose lists every honest helper accepts by the game's test and whose coins are
not bad, an honest helper passes only with the true lanes of `x y + l`. -/
theorem with_own_point (hp : p.Ok) {τ τ' : ℕ → Fq[X]} (h0 : ∀ i, (τ i).natDegree ≤ p.D₀) (h1 : ∀ i, (τ' i).natDegree ≤ p.D₀) :
    ∃ bad : List (Input p.κ) → Finset (Ext Fq),
      (∀ V, #(bad V) ≤ ((small p.toGeometry LinearMap.id (toLanes p.κ ∘ τ) (toLanes p.κ ∘ τ')).run V).budget (showCount V)) ∧
      ∀ V a j, j ∉ p.Ch →
        (atHelper p j (fun i => (τ i).eval (helperPt j)) fun i => (τ' i).eval (helperPt j)).run V = .pass a →
        (∀ b, b ∉ p.Ch → Accepts (Reads (Opens b))
          (atHelper p b (fun i => (τ i).eval (helperPt b)) fun i => (τ' i).eval (helperPt b)) V) →
        (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) → a = [toLanes p.κ (τ 0 * τ 1 + τ 2)] := by
  obtain ⟨bad, hcard, hsound⟩ := Check.sound p.toGeometry 3 1 (toLanes p.κ ∘ τ) (toLanes p.κ ∘ τ') (oneShow (toLanes p.κ ∘ τ))
  refine ⟨bad, hcard, fun V a j hj hpass hacc hcoin => ?_⟩
  have hκ : p.κ ≤ q := by
    obtain ⟨⟨-, h2, h3, h4⟩, -⟩ := hp
    have : 1024 ≤ q := by norm_num [q]
    unfold Geometry.D₀ at h3; omega
  have eb : ∀ b : Fin p.M, atHelper p b (fun i => (τ i).eval (helperPt b)) (fun i => (τ' i).eval (helperPt b)) =
      (small p.toGeometry (lanePoly p.κ) τ τ').map (evalAt (helperPt b)) id := fun b =>
    (small_map p.toGeometry (lanePoly p.κ) (evalAt (helperPt b)) τ τ').symm
  have el : batch p.toGeometry LinearMap.id 3 1 (toLanes p.κ ∘ τ) (toLanes p.κ ∘ τ') (oneShow (toLanes p.κ ∘ τ)) =
      (small p.toGeometry (lanePoly p.κ) τ τ').map (toLanes p.κ) id := by
    rw [small_map, toLanes_comp_lanePoly hκ]; rfl
  rw [eb, Plan.run_map] at hpass
  obtain ⟨a', hP, ea⟩ := Plan.map_eq_pass hpass
  obtain rfl : a = a' := ea
  have := (hsound V a (by rw [el, Plan.run_map, hP]; rfl) (fun V₀ ps hV => ?_) hcoin).1
  · rw [this]
    simp [oneShow, Circ.run, Show.value]
    funext s; simp
  · obtain ⟨v, k, hv, -⟩ := (hacc j hj).at hV
    rw [eb, Plan.run_map] at hv
    obtain ⟨w, k₀, hw, -, -⟩ := Plan.map_eq_list hv
    rw [el, Plan.run_map, hw]
    refine (lists_true hp (fun e he => ⟨small_list_low hp h0 h1 hw e he, Shape.batch_list_degree _ _ _ _ _ _ _ hw e he⟩)
      fun b hb => ?_).2
    obtain ⟨v', k', hv', hr⟩ := (hacc b hb).at hV
    rw [eb, Plan.run_map, hw] at hv'
    cases hv'
    exact hr

/-- **The coordinator's view is refused.** With the test, off the bad coins, some honest helper refuses a list of the view that
carries false lanes. -/
theorem zeroView_refused (hp : p.Ok) {τ τ' : ℕ → Fq[X]} (h0 : ∀ i, (τ i).natDegree ≤ p.D₀) (h1 : ∀ i, (τ' i).natDegree ≤ p.D₀) :
    ∃ bad : List (Input p.κ) → Finset (Ext Fq),
      (∀ V, #(bad V) ≤ ((small p.toGeometry LinearMap.id (toLanes p.κ ∘ τ) (toLanes p.κ ∘ τ')).run V).budget (showCount V)) ∧
      ∀ (o : Fin p.κ → Fq) (γ δ ρ : Ext Fq), o ≠ toLanes p.κ (τ 0 * τ 1 + τ 2) → ¬ IsNode 0 3 ρ →
        (∀ V₀ r, V₀ ++ [.coin r] <+: zeroView o γ ρ δ → r ∉ bad V₀) →
        ∃ b, b ∉ p.Ch ∧ ¬ Accepts (Reads (Opens b))
          (atHelper p b (fun i => (τ i).eval (helperPt b)) fun i => (τ' i).eval (helperPt b)) (zeroView o γ ρ δ) := by
  obtain ⟨bad, hcard, h⟩ := with_own_point hp h0 h1
  refine ⟨bad, hcard, fun o γ δ ρ ho hρ hcoin => ?_⟩
  obtain ⟨j, hj⟩ := Luck.honest_exists hp
  by_contra hno
  push_neg at hno
  have := h _ _ j hj (no_own_point p (fun j i => (τ i).eval (helperPt j)) (fun j i => (τ' i).eval (helperPt j)) o γ δ hρ j).2
    hno hcoin
  exact ho (List.singleton_injective this)
end GyreHelped.Engine.OwnPoint
