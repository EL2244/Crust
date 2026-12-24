import Seed.Proof.PhaseFamily
import Seed.Proof.PhaseSplit
/-! # True squares and true roots -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

/-- What holds when m is the first to follow T goes under the premise on X. -/
structure Settled (z : w.Draws) (σ : w.State) (m : Member F w.τ) : Prop where
  through : Through σ m (family σ m)
  squares : m.squares = some (w.squaresOf (family σ m 0))
  quorum : Quorum σ (nameOf w.plan m) (some (countedOf w.plan m, w.squaresOf (family σ m 0)))
  holders : ∀ i ∈ active w.plan m \ σ.exposed, (σ.mem i).values = some (family σ m i) ∧
    countedOf w.plan (σ.mem i) = countedOf w.plan m
  dealers : ∀ i ∈ active w.plan m \ σ.exposed, m.held i = some (tdeal z (runOf w.plan m) i (w.seed (nameOf w.plan m) i))
  many : 2 * f < #(active w.plan m \ σ.exposed)

theorem view_sig {m : Member F w.τ} {x : Inbox F w.τ} {s i a} (h : (view w.plan m (filtered σ x)).1 s i = some a) :
    a.1.step = s ∧ Sig σ i (context w.plan m s) a.1 := by
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hb
  have := of_decide_eq_true (p := Counts σ b.1 s i b.2.1) (Option.filter_eq_some_iff.1 h1).2
  rw [of_decide_eq_true h2] at this
  exact this
/-- More than f of 2f + 1 senders are unexposed. -/
theorem Decoded.honest (hw : w.Ok N B η) (hI : Inv z σ) {M : Type} [AddCommGroup M] [Module F M] {n : w.τ.Name}
    {W : F → M} {Q : F → Prop} (h : Decoded σ n W Q) :
    ∃ J : Finset F, f < #J ∧ ∀ i ∈ J, i ∈ w.act n \ σ.exposed ∧ Q i := by
  obtain ⟨-, J, h1, h2, h3⟩ := h
  have := le_card_sdiff σ.exposed J
  have := hI.exposed.2.2.trans hw.sizes.2.2.2.2.1
  exact ⟨J \ σ.exposed, by omega, fun i hi => ⟨sdiff_subset_sdiff h1 Subset.rfl hi,
    (h3 i (mem_sdiff.1 hi).1).resolve_left (mem_sdiff.1 hi).2⟩⟩
/-- Under T goes each unexposed active party has extracted its values from the dealings that go names. -/
theorem Quorum.holders (hw : w.Ok N B η) (hI : Inv z σ) {n : w.τ.Name} {g : w.τ.Go} (hq : Quorum σ n (some g)) {i : F}
    (hi : i ∈ w.act n \ σ.exposed) : (σ.mem i).values = some (valuesC z g.1 i) ∧ countedOf w.plan (σ.mem i) = g.1 := by
  obtain ⟨rfl, -, W, -, hd⟩ := hq.said hw hI
  obtain ⟨J, h1, h2⟩ := hd.honest hw hI
  obtain ⟨h, hh⟩ : J.Nonempty := card_pos.1 (by omega)
  obtain ⟨rd, hl⟩ := (h2 h hh).2
  obtain ⟨y, -, hs⟩ := (hI.log _ _ _ hl _ rfl).2.2.2.2 i (mem_sdiff.1 hi).1
  rcases hI.place _ _ _ (hs.resolve_left (mem_sdiff.1 hi).2) _ rfl with c | ⟨-, c, -, -, hv⟩
  · exact absurd (quorum_last hw hI hq i) (not_le.2 c)
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hv rfl)
    have e : countedOf w.plan (σ.mem i) = g.1 := (Ctx.counted.inj c).symm
    exact ⟨by rw [ha, ((hI.good i).values a ha).1, e], e⟩
theorem slices_eq {M : Finset F} {y : Slot w.τ → F} {h : F} {u : Slice F w.τ} (e : slices M y h = some u) :
    u = colAt y h := by
  unfold slices at e
  split_ifs at e
  exact (Option.some.inj e).symm

theorem squares_true (hw : w.Ok N B η) (hI : Inv z σ) (hf : Fit z σ) {n : w.τ.Name} {g : w.τ.Go}
    (hq : Quorum σ n (some g)) (hm : 2 * f < #(w.act n \ σ.exposed)) {W : F → V → F} (hW : Low f W)
    (e : ∀ i ∈ w.act n \ σ.exposed, valuesC z g.1 i = W i) : g.2 = w.squaresOf (W 0) := by
  obtain ⟨-, Z, hZ, hZ0, eZ⟩ := hf g.1 (w.act n \ σ.exposed) fun i hi =>
    ⟨by rw [(hq.holders hw hI hi).1]; rfl, (hq.holders hw hI hi).2⟩
  obtain ⟨rfl, -, W', e', hd⟩ := hq.said hw hI
  let M (x : F) (s : Slot w.τ) : F := ((w.base.square s).map fun v => W x v ^ 2 + Z x s).getD 0
  have hM : Low (2 * f) M := low_pi fun s => by
    cases hs : w.base.square s with
    | none => simpa only [M, hs, Option.map_none, Option.getD_none] using low_const 0
    | some v =>
      simp only [M, hs, Option.map_some, Option.getD_some]
      exact (hW.apply v).sq.poly.add (hZ.apply s)
  have h0 : M 0 = w.squaresOf (W 0) := by simp only [M, hZ0, Pi.zero_apply, add_zero]; rfl
  have h1 : ∀ i ∈ w.act g.1.1.1 \ σ.exposed, maskedC z g.1 i = M i := fun i hi => funext fun s => by
    change ((w.base.square s).map fun v => valuesC z g.1 i v ^ 2 + _).getD 0 = _
    cases hs : w.base.square s with
    | none => simp only [M, hs, Option.map_none]
    | some v =>
      simp only [M, hs, Option.map_some, Option.getD_some, e i hi]
      exact congrArg _ (eZ i hi s (by rw [hs]; rfl))
  obtain ⟨J, h2, h3⟩ := hd.honest hw hI
  have h4 : listOf W' = M 0 := listOf_eq hw.slots hd.1 h2 fun h hh => by
    obtain ⟨rd, hl⟩ := (h3 h hh).2
    obtain ⟨-, a1, -, -, a2⟩ := hI.log _ _ _ hl _ rfl
    obtain ⟨U, c1, c2⟩ : ∃ U : F → Slice F w.τ, Low (2 * f) U ∧ ∀ i ∈ _, _ = some (U i) := by_contra fun c => by
      rw [result, if_neg c] at a1
      cases a1
    rw [result_eq (hm.trans_le (card_le_card sdiff_subset)) c1 c2] at a1
    rw [Option.some.inj a1, c1.ext (hM.colAt h) hm fun i hi => by
      obtain ⟨y, b1, b2⟩ := a2 i (mem_sdiff.1 hi).1
      have b3 := c2 i (mem_sdiff.1 hi).1
      dsimp only at b1 b3
      rw [b1, (hI.log _ _ _ (b2.resolve_left (mem_sdiff.1 hi).2)).2.2.2] at b3
      rw [slices_eq b3, h1 i hi]]
  rw [e']
  funext s
  unfold trim
  rw [h4, h0]
  split_ifs with c
  · rfl
  · rw [squaresOf, show w.base.square s = none from Option.not_isSome_iff_eq_none.1 c]
    rfl

/-- The first follower of T goes keeps its state but for the squares and what it has noted. -/
theorem Trigger.shape (hw : w.Ok N B η) {x : w.Call} {m : Member F w.τ} (ht : Trigger z xs x m) :
    ∃ j s, (∃ sn tw, m = { (after true z xs).mem j with
        squares := some s, went := true, last := some .digits, seen := sn, twice := tw }) ∧
      ((after true z xs).mem j).values.isSome ∧
      Quorum (after true z xs) (nameOf w.plan m) (some (countedOf w.plan m, s)) := by
  obtain ⟨h0, h1, j, y, o, -, ho⟩ := ht
  have hI := inv_after (z := z) (xs := xs) hw
  have h2 := hI.secret.1 h0 j
  obtain ⟨sn, tw, en⟩ := split_noted w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
  rcases round_cases (out_cases hI.shift ho).2.2.2 with ⟨-, rfl, -⟩ |
    ⟨-, ⟨-, -, rfl⟩ | ⟨t, -, -, rfl | ⟨s, -, -, rfl⟩⟩⟩ | ⟨n, s, b, ps, sl, hm, rfl, -⟩
  · cases h1
  · obtain ⟨J, a, b, ec, -⟩ := split_catchUp w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
    rw [ec] at h1
    exact absurd h1 h2
  · rw [en] at h1; exact absurd h1 h2
  · rw [en] at h1; exact absurd h1 h2
  rw [en] at hm
  cases hm
  case digits t a s _ _ _ ha _ hv =>
    refine ⟨j, s, ⟨sn, tw, rfl⟩, by rw [show ((after true z xs).mem j).values = _ from ha]; rfl, _,
      filter_subset _ _, hv, fun h hh => ?_⟩
    obtain ⟨u, hu⟩ := (mem_filter.1 hh).2
    exact (view_sig hu).2
  case deal hn => subst hn; exact absurd h1 h2
  all_goals exact absurd h1 h2
theorem many_of (hw : w.Ok N B η) {n : w.τ.Name} {E : Finset F} (h : #(n.2 ∪ E) ≤ f) : 2 * f < #(w.act n \ E) := by
  have := le_card_sdiff (n.2 ∪ E) w.base.committee
  have := hw.sizes.1
  rw [act, sdiff_sdiff_left, sup_eq_union]
  omega

theorem settled (hw : w.Ok N B η) {x : w.Call} {m : Member F w.τ} (ht : Trigger z xs x m) (hf : Fit z (after true z xs))
    (hp : #(m.out ∪ (after true z xs).exposed) ≤ f) : Settled z (after true z xs) m := by
  have hI := inv_after (z := z) (xs := xs) hw
  obtain ⟨j, s, ⟨sn, tw, hm⟩, hv, hq⟩ := ht.shape hw
  have hn := many_of hw (n := nameOf w.plan m) hp
  have h1 : Through (after true z xs) m (family (after true z xs) m) := by
    obtain ⟨⟨W, hW, e⟩, -⟩ := hf (countedOf w.plan m) {i | ((after true z xs).mem i).values.isSome ∧
      countedOf w.plan ((after true z xs).mem i) = countedOf w.plan m} fun i hi => (mem_filter.1 hi).2
    have : Through (after true z xs) m W := ⟨hW, fun i y hy c => by
      rw [((hI.good i).values y hy).1, c]
      exact e i (mem_filter.2 ⟨mem_univ _, by rw [hy]; rfl, c⟩)⟩
    rwa [this.family_eq (J := w.act (nameOf w.plan m) \ (after true z xs).exposed) (sdiff_subset.trans sdiff_subset)
      (by omega) fun i hi => ⟨by rw [(hq.holders hw hI hi).1]; rfl, (hq.holders hw hI hi).2⟩]
  have h2 := fun i hi => h1.2 i _ (hq.holders hw hI (i := i) hi).1 (hq.holders hw hI hi).2
  obtain rfl : s = w.squaresOf (family (after true z xs) m 0) := squares_true hw hI hf hq hn h1.1 h2
  refine ⟨h1, (congrArg Member.squares hm :), hq,
    fun i hi => ⟨h2 i hi ▸ (hq.holders hw hI hi).1, (hq.holders hw hI hi).2⟩, fun i hi => ?_, hn⟩
  have e1 : active w.plan m = active w.plan ((after true z xs).mem j) := (congrArg (active w.plan) hm :)
  have e2 : runOf w.plan m = runOf w.plan ((after true z xs).mem j) := (congrArg (runOf w.plan) hm :)
  obtain ⟨d, -, hd, -⟩ := (hI.good j).sharesC hv (e1 ▸ (mem_sdiff.1 hi).1)
  rw [show nameOf w.plan m = (runOf w.plan m).1 from rfl, e2,
    ← (hI.log _ _ _ (((hI.good j).held i d hd).2.1.resolve_left (mem_sdiff.1 hi).2)).2.2, ← hd]
  exact congrFun (congrArg Member.held hm) i

theorem secret_origin (h : (after true z xs).secret ≠ none) : ∃ x ys m, x :: ys <:+ xs ∧ Trigger z ys x m ∧
    (after true z xs).secret = (goOn z (after true z ys) true m).secret := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    by_cases c : (after true z xs).secret = none
    swap
    · obtain ⟨y, ys, m, h1, h2, h3⟩ := ih c
      exact ⟨y, ys, m, h1.trans (List.suffix_cons _ _), h2, (secret_step true x c).trans h3⟩
    rw [after_cons] at h ⊢
    cases x
    case round j y =>
      simp only [step, secret_record] at h ⊢
      unfold before at h ⊢
      split at h
      · rename_i m o ho
        split_ifs at h ⊢ with a
        · exact ⟨_, xs, m, List.suffix_rfl, ⟨c, a.1, j, y, o, rfl, ho⟩, rfl⟩
        · exact absurd c h
      · exact absurd c h
    case corrupt => simp only [step] at h; split_ifs at h <;> exact absurd c h
    case fix => simp only [step] at h; split_ifs at h <;> exact absurd c h
    all_goals exact absurd c h

/-- What holds for each follower of T goes under the premise on X. -/
theorem went_true (hw : w.Ok N B η) (hc : Clean z xs) {j : F} (hj : ((after true z xs).mem j).went)
    (hp : #(((after true z xs).mem j).out ∪ (after true z xs).exposed) ≤ f) :
    ∃ W, Through (after true z xs) ((after true z xs).mem j) W ∧
      ((after true z xs).mem j).squares = some (w.squaresOf (W 0)) ∧
      (∀ i ∈ active w.plan ((after true z xs).mem j) \ (after true z xs).exposed,
        ((after true z xs).mem i).values = some (W i) ∧
          valuesC z (countedOf w.plan ((after true z xs).mem j)) i = W i) ∧
      (after true z xs).secret = some (some (W 0)) := by
  have hI := inv_after (z := z) (xs := xs) hw
  obtain ⟨x, ys, m, h1, ht, h2⟩ := secret_origin (z := z) (xs := xs) fun a => hI.secret.1 a j hj
  have hs := (List.suffix_cons x ys).trans h1
  have hL := le_after (z := z) true hs
  have hI' := inv_after (z := z) (xs := ys) hw
  obtain ⟨s, e0, hq⟩ := (hI.good j).gone hj
  obtain ⟨-, s', -, -, hq'⟩ := ht.shape hw
  obtain ⟨e1, e2⟩ := quorum_go hw hI hq (hq'.mono hL)
  have e3 : countedOf w.plan ((after true z xs).mem j) = countedOf w.plan m := congrArg Prod.fst e2
  have e4 : ((after true z xs).mem j).out = m.out := congrArg Prod.snd e1
  have hp' : #(m.out ∪ (after true z ys).exposed) ≤ f :=
    (card_le_card (union_subset_union e4.ge hL.exposed)).trans hp
  have hS := settled hw ht (hc x ys m h1 ht) hp'
  have e5 := (quorum_go hw hI hq (hS.quorum.mono hL)).2
  have hT : Through (after true z xs) ((after true z xs).mem j) (family (after true z ys) m) := by
    refine ⟨hS.through.1, fun i y hy c => ?_⟩
    by_cases hi : i ∈ (after true z ys).exposed
    · rw [frozen hw (hI'.exposed.2.1 hi) hs] at hy c
      exact hS.through.2 i y hy (c.trans e3)
    · have a1 := ((hI.good i).joins ((hI.good i).spread (by rw [hy]; rfl)).2).2
      have a2 : active w.plan ((after true z xs).mem i) = active w.plan m :=
        (congrArg (fun c : w.τ.Counted => w.act c.1.1) (c.trans e3) :)
      obtain ⟨b1, b2⟩ := hS.holders i (mem_sdiff.2 ⟨a2 ▸ a1, hi⟩)
      rw [((hI.good i).values y hy).1, c, e3, ← b2]
      exact (((hI'.good i).values _ b1).1).symm
  refine ⟨_, hT, e0.trans (congrArg some (congrArg Prod.snd e5)), fun i hi => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := hq.holders hw hI hi
    have := hT.2 i _ b1 b2
    exact ⟨this ▸ b1, this⟩
  · rw [h2, goOn, if_neg (not_lt.2 hp'), if_pos rfl]

theorem root_true (hw : w.Ok N B η) (hI : Inv z σ) {g : w.τ.Go} {W : F → V → F} (hW : Low f W)
    (e : ∀ i ∈ w.act g.1.1.1 \ σ.exposed, valuesC z g.1 i = W i) :
    (∀ ω, DigitsOk σ g ω → ω = fun l => W 0 (w.base.digit l)) ∧ ∀ U, (Decoded σ g.1.1.1 U fun h =>
      (h, .go g, .gatherKeys (some (U h))) ∈ σ.log) → let ω l := W 0 (w.base.digit l)
        listOf U = w.base.lin g.2 ω (W 0, w.tail 0) + w.base.const g.2 ω := by
  have h1 : ∀ ω, DigitsOk σ g ω → ω = fun l => W 0 (w.base.digit l) := fun ω ⟨D, e1, hd⟩ => by
    obtain ⟨J, a1, a2⟩ := hd.honest hw hI
    rw [e1, hd.1.ext (W' := fun x l => W x (w.base.digit l)) (low_pi fun l => hW.apply _) a1 fun i hi => by
      rw [(hI.log _ _ _ (a2 i hi).2).2, e i (a2 i hi).1]]
  refine ⟨h1, fun U hU => ?_⟩
  intro ω
  let L (x : F) := w.base.lin g.2 ω (W x, tail0 z x) + w.base.const g.2 ω
  have hL : Low f L := by
    refine Uq.Poly.add (Uq.Poly.map (w.base.lin g.2 ω) (g := fun x => (W x, tail0 z x)) ?_) (low_const _)
    simpa using (hW.poly.map (LinearMap.inl F (V → F) (Tl → F))).add
      (hw.tail.poly.map (LinearMap.inr F (V → F) (Tl → F)))
  obtain ⟨J, a1, a2⟩ := hU.honest hw hI
  refine listOf_eq hw.slots hU.1 a1 fun h hh => ?_
  obtain ⟨D, b1, hd⟩ := (hI.log _ _ _ (a2 h hh).2).2 _ rfl
  obtain ⟨J', c1, c2⟩ := hd.honest hw hI
  rw [b1, hd.1.ext (hL.colAt h) c1 fun i hi => by
    obtain ⟨s, d1, d2⟩ := (c2 i hi).2
    obtain ⟨ω', d3, rfl⟩ := (hI.log _ _ _ d1).2 _ rfl
    rw [slices_eq d2, keysC, h1 ω' d3, e i (c2 i hi).1]]

theorem fixed_origin {t : Root} (h : (t, true) ∈ (after true z xs).fixed) : ∃ ys, ys <:+ xs ∧
    w.base.T ≤ #{j ∈ w.base.committee | Signed (after true z ys) j t} ∧
      ∀ j, #(((after true z ys).mem j).out ∪ {i ∈ w.base.committee | i ∈ (after true z ys).corrupt}) ≤ f := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases c : (t, true) ∈ (after true z xs).fixed
    · obtain ⟨ys, h1, h2⟩ := ih c
      exact ⟨ys, h1.trans (List.suffix_cons _ _), h2⟩
    rw [after_cons] at h
    cases x
    case round j y =>
      simp only [step] at h
      unfold record at h
      split at h <;> exact absurd ((le_before true j y).2.2.2.1 ▸ h :) c
    case corrupt => simp only [step] at h; split_ifs at h <;> exact absurd h c
    case fix t' =>
      simp only [step] at h
      split_ifs at h with a
      · obtain ⟨rfl, e⟩ := Prod.mk.inj ((List.mem_cons.1 h).resolve_right c)
        exact ⟨xs, List.suffix_cons _ _, a, by simpa using e.symm⟩
      · exact absurd h c
    all_goals exact absurd h c
theorem secret_later (h : (after true z ys).secret ≠ none) (hs : ys <:+ xs) :
    (after true z xs).secret = (after true z ys).secret := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => rfl
  | cons x t ih => exact (secret_step true x (ih ▸ h)).trans ih

theorem not_falseRoot (hw : w.Ok N B η) (hc : Clean z xs) : ¬ FalseRoot (after true z xs) := fun ⟨t, ht, hn⟩ => by
  obtain ⟨ys, hs, h1, h2⟩ := fixed_origin ht
  have hI := inv_after (z := z) (xs := ys) hw
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ {j ∈ w.base.committee | Signed (after true z ys) j t},
      j ∉ {i ∈ w.base.committee | i ∈ (after true z ys).corrupt} := by
    refine exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le ?_ h1)
    have := (card_le_card subset_union_right).trans (h2 0)
    obtain ⟨a1, -, a2, -⟩ := hw.sizes
    omega
  obtain ⟨g, ω, U, -, a1, rfl, a2, a3, a4⟩ := hI.log _ _ _ ((mem_filter.1 hj).2.resolve_left
    fun a => hj' (mem_filter.2 ⟨(mem_filter.1 hj).1, a⟩))
  obtain ⟨W, b1, b2, b3, b4⟩ := went_true hw (fun x t m h => hc x t m (h.trans hs)) a3 ((card_le_card
    (union_subset_union Subset.rfl fun i hi => mem_filter.2 ⟨hI.exposed.1 hi, hI.exposed.2.1 hi⟩)).trans (h2 j))
  obtain rfl : (countedOf w.plan ((after true z ys).mem j), w.squaresOf (W 0)) = g := by
    rw [← Ctx.go.inj a4, b2]
    rfl
  obtain ⟨c1, c2⟩ := root_true hw hI (g := (countedOf w.plan ((after true z ys).mem j), w.squaresOf (W 0))) b1.1
    fun i hi => (b3 i hi).2
  refine hn ⟨W 0, (secret_later (by rw [b4]; simp) hs).trans b4, ?_⟩
  rw [c1 ω a1, c2 U a2]

theorem trueValues (hw : w.Ok N B η) : w.TrueValues N B η := fun 𝒜 l n hl hn => by
  rw [play_eq]
  refine (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (Tree.prob_mono _ 𝒜 fun _ z xs h hc => ?_)).trans
    (split_le hw true 𝒜 l n hl hn)
  rcases h with ⟨j, h1, h2, h3⟩ | h
  · obtain ⟨W, a1, a2, a3, a4⟩ := went_true hw hc h1 h2
    exact h3 ⟨W, a1, a2, fun i hi => (a3 i hi).1, a4⟩
  · exact not_falseRoot hw hc h
end Seed.Phase.Game
