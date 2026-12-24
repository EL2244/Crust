import Gyre.Async.Proof.Model.DealingTrue

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck.Deal

open Gyre.Async.Dealing

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P) {s : Sid P A} {i : ℕ} {H : Header P A}

def family (s : Sid P A) (i : ℕ) (H : Header P A) (S : List ℕ) (y : ℕ) : Val → A :=
  fun v => c.I.interp S (fun l => c.boundPt s i H l v) y

theorem passer_ends {l : ℕ} (hl : l ∈ c.passers s i H) :
    (∀ k < 3, c.evalAt s.f (H.shown.getD k []) l =
      (c.forms s i H.prev H.N H.roots H.masked k).ev (c.boundPt s i H l)) ∧
    (H.shown.getD 0 []).headD 0 * (H.shown.getD 1 []).headD 0 = (H.shown.getD 2 []).headD 0 := by
  have hp := (List.mem_filter.1 hl).2
  unfold Ctx.rebuilds Ctx.pass at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  exact ⟨fun k hk => (hp.1.2 k hk).2, hp.2⟩

theorem passer_le (hr : c.committeeOk s.committee = true) {l : ℕ} (hl : l ∈ c.passers s i H) : l ≤ c.I.N :=
  le_N hr (members_bounds (passer_spec hl).1).2

theorem family_isPoly {S : List ℕ} (hlen : S.length = s.f + 1) (v : Val) :
    IsPoly K s.f fun y => family c s i H S y v :=
  (interp_isPoly c.I S fun l => c.boundPt s i H l v).mono (by omega)

theorem family_node (hr : c.committeeOk s.committee = true) {S : List ℕ} (hnd : S.Nodup)
    (hS : ∀ l ∈ S, l ∈ c.passers s i H) {l : ℕ} (hl : l ∈ S) : family c s i H S l = c.boundPt s i H l :=
  funext fun v => interp_node c.I hnd (fun l hl => passer_le c hr (hS l hl)) (fun l => c.boundPt s i H l v) hl

theorem family_ends (hr : c.committeeOk s.committee = true) {S : List ℕ} (hnd : S.Nodup) (hlen : S.length = s.f + 1)
    (hS : ∀ l ∈ S, l ∈ c.passers s i H) {k : ℕ} (hk : k < 3) (y : ℕ) :
    (c.forms s i H.prev H.N H.roots H.masked k).ev (family c s i H S y) = c.evalAt s.f (H.shown.getD k []) y := by
  have h := isPoly_ext c.I
    (form_isPoly (c.forms s i H.prev H.N H.roots H.masked k) (fun v y => family c s i H S y v)
      (family_isPoly c hlen))
    (evalAt_isPoly (c := c) s.f (H.shown.getD k [])) hnd (fun l hl => passer_le c hr (hS l hl)) (by omega)
    fun l hl => by
      rw [(passer_ends c (hS l hl)).1 k hk, ← family_node c hr hnd hS hl]
  exact congrFun h y

theorem evalAt_zero (hr : c.committeeOk s.committee = true) (g : List A) : c.evalAt s.f g 0 = g.headD 0 := by
  unfold Ctx.evalAt
  rw [interp_node c.I List.nodup_range (fun l hl => by have := List.mem_range.1 hl; have := f_le_N hr; omega) _
    (List.mem_range.2 (Nat.succ_pos _))]
  cases g <;> simp

theorem family_meets (hr : c.committeeOk s.committee = true) {S : List ℕ} (hnd : S.Nodup) (hlen : S.length = s.f + 1)
    (hS : ∀ l ∈ S, l ∈ c.passers s i H) :
    (c.forms s i H.prev H.N H.roots H.masked 0).ev (family c s i H S 0) *
        (c.forms s i H.prev H.N H.roots H.masked 1).ev (family c s i H S 0) =
      (c.forms s i H.prev H.N H.roots H.masked 2).ev (family c s i H S 0) := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (by omega : 0 < S.length)
  rw [family_ends c hr hnd hlen hS (by omega), family_ends c hr hnd hlen hS (by omega),
    family_ends c hr hnd hlen hS (by omega), evalAt_zero c hr, evalAt_zero c hr, evalAt_zero c hr]
  exact (passer_ends c (hS l hl)).2

def trueItem (s : Sid P A) (i : ℕ) (H : Header P A) (S : List ℕ) (x : ℕ) : Val → A :=
  fun v => family c s i H S x v - c.stream s H.b i x [Ctx.hashedKey s H x] (.point v)

def FreedLeaf (s : Sid P A) (i : ℕ) (H : Header P A) (W : ℕ → A →ₗ[K] A) (S : List ℕ) (x h : ℕ) : Prop :=
  ∃ lf, Ctx.leafAt s H x h = some lf ∧ lf.frag.length = (c.cols s H.prev).length ∧
    lf.frag ≠ c.slice s H.prev (trueItem c s i H S x) h ∧
    Ctx.weighCols W lf.frag = Ctx.weighCols W (c.slice s H.prev (trueItem c s i H S x) h)

def FreedTotal (s : Sid P A) (i : ℕ) (H : Header P A) (W : ℕ → A →ₗ[K] A) (ψ : ℕ → A) (S : List ℕ) (x : ℕ) : Prop :=
  ∃ tot, c.totalAt s i H x = some tot ∧ tot ≠ c.total W s H.prev (trueItem c s i H S x) ∧
    weighted ψ tot = weighted ψ (c.total W s H.prev (trueItem c s i H S x))

theorem passer_pass {l : ℕ} (hl : l ∈ c.passers s i H) :
    c.pass s i H l (c.boundKey s H l) (c.itemFrom s i H l (Ctx.headLeaves s H l)) = true :=
  (List.mem_filter.1 hl).2

theorem family_sigma (hr : c.committeeOk s.committee = true) {S : List ℕ} (hnd : S.Nodup) (hlen : S.length = s.f + 1)
    (hS : ∀ l ∈ S, l ∈ c.passers s i H) (y : ℕ) :
    c.score s i H (c.total (c.weighs s i H) s H.prev (family c s i H S y)) = c.evalAt s.f (H.shown.getD 3 []) y := by
  have h := isPoly_ext c.I
    (score_isPoly (c := c) (s := s) (prev := H.prev) (c.coefW s i H.prev H.N H.roots) (c.weighs s i H)
      (fun v y => family c s i H S y v) (family_isPoly c hlen))
    (evalAt_isPoly (c := c) s.f (H.shown.getD 3 [])) hnd (fun l hl => passer_le c hr (hS l hl)) (by omega)
    fun l hl => by
      obtain ⟨ht, -, ha⟩ := totalOk_spec (pass_total (passer_pass c (hS l hl))).1
      obtain ⟨-, tot, h1, h2⟩ := agree_spec ha
      obtain rfl := Option.some.inj (ht.symm.trans h1)
      rw [← h2, add_comm, Ctx.score, Ctx.score, ← Slices.weighted_total_add]
      exact congrArg (fun x => weighted _ (c.total _ s H.prev x)) (family_node c hr hnd hS hl)
  exact congrFun h y

theorem false_leaf (hr : c.committeeOk s.committee = true) {S : List ℕ} (hnd : S.Nodup) (hlen : S.length = s.f + 1)
    (hS : ∀ l ∈ S, l ∈ c.passers s i H) {x h : ℕ} {lf : Leaf P A} (hok : c.leafOk Faults.none s i H x h lf = true)
    (ha : c.agree s i H x (Ctx.hashedKey s H x) = true) (hne : lf.frag ≠ c.slice s H.prev (trueItem c s i H S x) h) :
    FreedLeaf c s i H (c.weighs s i H) S x h ∨
      FreedTotal c s i H (c.weighs s i H) (c.coefW s i H.prev H.N H.roots) S x := by
  obtain ⟨hsl, tot, h1, h2⟩ := leafOk_total hok
  obtain ⟨-, tot', h3, h4⟩ := agree_spec ha
  obtain rfl := Option.some.inj (h1.symm.trans h3)
  by_cases e : tot = c.total (c.weighs s i H) s H.prev (trueItem c s i H S x)
  · refine .inl ⟨lf, (leafOk_spec hok).2.2.2.1, ?_, hne, by rw [h2, e, Slices.weighCols_slice]⟩
    simp only [Ctx.sliceOk, Bool.and_eq_true, decide_eq_true_eq] at hsl
    exact hsl.1
  · refine .inr ⟨tot, h1, e, ?_⟩
    have e2 : family c s i H S x =
        trueItem c s i H S x + fun v => c.stream s H.b i x [Ctx.hashedKey s H x] (.point v) :=
      funext fun v => (sub_add_cancel _ _).symm
    rw [← family_sigma c hr hnd hlen hS x, e2] at h4
    simp only [Ctx.score, Slices.weighted_total_add] at h4
    exact add_right_cancel h4

theorem lucky_set (hr : c.committeeOk s.committee = true) {Bl : List ℕ} (hnd : Bl.Nodup)
    (hB : s.f + 1 ≤ (Bl.filter fun l => decide (l ∈ c.passers s i H)).length) (hL : c.Lucky s i H) :
    ∃ S ∈ Bl.sublistsLen (s.f + 1), (∀ l ∈ S, l ∈ c.passers s i H) ∧
      (¬ c.Claims s i H.prev (family c s i H S 0) ∨ ∃ x ∈ s.members, x ≠ i ∧
        ((∃ h ∈ s.members, FreedLeaf c s i H (c.weighs s i H) S x h) ∨
          FreedTotal c s i H (c.weighs s i H) (c.coefW s i H.prev H.N H.roots) S x)) := by
  set S := (Bl.filter fun l => decide (l ∈ c.passers s i H)).take (s.f + 1) with hSdef
  have hsub : S.Sublist Bl := (List.take_sublist _ _).trans List.filter_sublist
  have hlen : S.length = s.f + 1 := by rw [hSdef, List.length_take]; omega
  have hS : ∀ l ∈ S, l ∈ c.passers s i H := fun l hl => by
    simpa using (List.mem_filter.1 (List.mem_of_mem_take hl)).2
  have hSnd : S.Nodup := hnd.sublist hsub
  refine ⟨S, List.mem_sublistsLen.2 ⟨hsub, hlen⟩, hS, ?_⟩
  by_contra hall
  rw [not_or, not_not] at hall
  obtain ⟨hcl, hon⟩ := hall
  have tight : ∀ x h lf, c.leafOk Faults.none s i H x h lf = true → c.agree s i H x (Ctx.hashedKey s H x) = true →
      lf.frag = c.slice s H.prev (trueItem c s i H S x) h := fun x h lf hok ha => by
    by_contra hne
    obtain ⟨hx, hxi, hh, -⟩ := leafOk_spec hok
    exact hon ⟨x, hx, hxi, (false_leaf c hr hSnd hlen hS hok ha hne).imp_left fun k => ⟨h, hh, k⟩⟩
  have hpt : ∀ l ∈ c.passers s i H, ∀ v ∈ c.layout s H.prev, c.boundPt s i H l v = family c s i H S l v := by
    intro l hl v hv
    have hp := passer_pass c hl
    have hm : s.f + 1 ≤ s.members.length := hL.1.trans_le (List.length_filter_le _ _)
    have e := Slices.slice_ext c s H.prev hr members_nodup (fun h hh => members_bounds hh) hm
      (fun h hh => tight l h _ (pass_leaf hp hh).1 (hashedKey_of_pass hp ▸ (pass_leaf hp hh).2)) hv
    rw [trueItem, ← hashedKey_of_pass hp] at e
    rw [Ctx.boundPt, Ctx.ptFrom, e]
    exact add_sub_cancel _ _
  have htrue : ∀ v ∈ c.layout s H.prev, ∀ y, c.truePt s y i H v = family c s i H S y v := by
    intro v hv y
    unfold Ctx.truePt
    rw [interp_congr c.I (v' := fun l => family c s i H S l v) fun l hl => hpt l (List.mem_of_mem_take hl) v hv]
    refine interp_of_isPoly c.I ((passers_nodup _).sublist (List.take_sublist _ _))
      (fun l hl => passer_le c hr (List.mem_of_mem_take hl)) (family_isPoly c hlen v) ?_ y
    rw [List.length_take]
    have := hL.1
    omega
  rcases hL.2 with ⟨l, hl, v, hv, hne⟩ | hc | ⟨l, h, lf, hok, ha, hne⟩
  · exact hne ((hpt l hl v hv).trans (htrue v hv l).symm)
  · exact hc (claims_congr (fun v hv => (htrue v hv 0).symm) hcl)
  · exact hne ((tight l h lf hok ha).trans
      (Slices.slice_congr c s H.prev (fun v hv => by rw [trueItem, htrue v hv]) h))

def positionPart (s : Sid P A) (H : Header P A) : Header P A := ⟨H.prev, H.N, H.roots.take s.n, [], []⟩

theorem rootOf_positionPart {l : ℕ} (hl : l ∈ s.members) : Ctx.rootOf (positionPart s H) l = Ctx.rootOf H l := by
  have := members_bounds hl
  simp only [Ctx.rootOf, positionPart, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

theorem family_positionPart {S : List ℕ} (hS : ∀ l ∈ S, l ∈ s.members) :
    family c s i (positionPart s H) S = family c s i H S := by
  funext y v
  refine congrFun (interp_congr c.I fun l hl => ?_) y
  simp only [Ctx.boundPt, Ctx.boundKey, Ctx.headLeaves, rootOf_positionPart (hS l hl)]
  rfl

theorem freedLeaf_positionPart {W : ℕ → A →ₗ[K] A} {S : List ℕ} (hS : ∀ l ∈ S, l ∈ s.members) {x h : ℕ}
    (hx : x ∈ s.members) : FreedLeaf c s i (positionPart s H) W S x h ↔ FreedLeaf c s i H W S x h := by
  have e : trueItem c s i (positionPart s H) S x = trueItem c s i H S x := by
    funext v
    simp only [trueItem, family_positionPart c hS, Ctx.hashedKey, rootOf_positionPart hx]
    rfl
  simp only [FreedLeaf, e, Ctx.leafAt, rootOf_positionPart hx]
  rfl

def lowest (s : Sid P A) (C : List ℕ) : List ℕ :=
  (s.members.filter fun l => decide (l ∉ C)).take (s.f + 1 + s.m - s.t)

theorem lowest_sublist (C : List ℕ) : (lowest s C).Sublist s.members :=
  (List.take_sublist _ _).trans List.filter_sublist

theorem not_mem_lowest {C : List ℕ} (hi : i ∈ C) : i ∉ lowest s C := fun h => by
  simpa [hi] using (List.mem_filter.1 (List.mem_of_mem_take h)).2

def setCount (s : Sid P A) : ℕ := Nat.choose (s.f + 1 + s.m - s.t) (s.f + 1)

theorem sets_lowest (C : List ℕ) : ((lowest s C).sublistsLen (s.f + 1)).length ≤ setCount s := by
  rw [List.length_sublistsLen]
  exact Nat.choose_le_choose _ (by rw [lowest, List.length_take]; exact min_le_left _ _)

theorem passers_lowest {C a : List ℕ} (p : ℕ → Bool) (ht : 2 * s.f + 1 ≤ s.t) (hC : C.length ≤ s.f)
    (hnd : a.Nodup) (ham : ∀ j ∈ a, j ∈ s.members) (hat : s.t ≤ a.length) (hp : ∀ j ∈ a, j ∉ C → p j = true) :
    s.f + 1 ≤ ((lowest s C).filter p).length := by
  have hin : (s.members.filter fun l => !decide (l ∉ C)).length ≤ C.length :=
    (List.subperm_of_subset (members_nodup.filter _) fun l hl => by
      simpa using (List.mem_filter.1 hl).2).length_le
  have hsplit := List.length_eq_length_filter_add (l := s.members) fun l => decide (l ∉ C)
  have htm : a.length ≤ s.members.length := (List.subperm_of_subset hnd ham).length_le
  have hlen : (lowest s C).length = s.f + 1 + s.m - s.t := by
    rw [lowest, List.length_take]
    change min (s.f + 1 + s.members.length - s.t) _ = s.f + 1 + s.members.length - s.t
    omega
  have hnd2 : (((lowest s C).filter fun l => !p l) ++ a).Nodup := by
    refine List.nodup_append.2 ⟨(members_nodup.sublist (lowest_sublist C)).filter _, hnd, fun x hx y hy e => ?_⟩
    subst e
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
    have hxC : x ∉ C := fun h => not_mem_lowest h h1
    simp [hp x hy hxC] at h2
  have hle := (List.subperm_of_subset hnd2 (l₂ := s.members) fun l hl => by
    rcases List.mem_append.1 hl with h | h
    · exact (lowest_sublist C).subset (List.mem_filter.1 h).1
    · exact ham l h).length_le
  have hsplit2 := List.length_eq_length_filter_add (l := lowest s C) p
  rw [List.length_append] at hle
  change _ = s.f + 1 + s.members.length - s.t at hlen
  omega

end Gyre.Async.Luck.Deal
