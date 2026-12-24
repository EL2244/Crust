import Seed.Proof.SessionSplitWrite
import Seed.Proof.SessionTree
import Seed.Proof.UniqueHit
/-! # The event Split -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {i : F} {hd : F → w.τ.PartD} {g : G} {π : Pr}
/-- The point that the header hd gives the member j. -/
def pt (z : w.Draws Y) (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) (j : F) : Point p w.τ :=
  ((hd j).map fun y => z.stream r i j (w.keyAt r j y.1) + y.2.getD 0).getD 0
/-- On the set J the points y lie on no polynomial of degree f, and some response passes under the weights g. -/
def LooseOn (f : ℕ) (y : F → Point p w.τ) (J : Finset F) (g : G) : Prop :=
  (∃ Z, Poly (f + 1) Z ∧ ∀ j ∈ J, Z j = (y j).2 + w.base.check g (y j).1) ∧ ¬ ∃ c, ∀ j ∈ J, (y j).1 = at' f c j
/-- The weights that let a response pass on f + 2 loose points of the header. -/
def badW (z : w.Draws Y) (r : w.τ.Run) (i : F) (hd : F → w.τ.PartD) : Finset G :=
  ((p.committee r.1).powersetCard (p.f r.1 + 2)).biUnion fun J => {g | LooseOn (p.f r.1) (pt z r i hd) J g}

theorem card_looseOn (hw : w.Ok N B ε η) {f : ℕ} (y : F → Point p w.τ) {J : Finset F} (hJ : #J = f + 2) :
    #{g | LooseOn f y J g} ≤ ⌊η * Fintype.card G⌋₊ := by
  obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #J by omega)
  have hc : #(J.erase j) = f + 1 := by rw [card_erase_of_mem hj, hJ]; rfl
  set e := (y j).1 - through (J.erase j) (fun h => (y h).1) j
  by_cases he : e = 0
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ h => h.2 ?_)).trans_le (Nat.zero_le _)
    obtain ⟨c, hc'⟩ := poly_through (J.erase j) fun h => (y h).1
    rw [hc] at hc'
    refine ⟨c, fun h hh => ?_⟩
    rw [at', ← hc']
    by_cases e' : h = j
    · rw [e']; exact sub_eq_zero.1 he
    · exact (through_node (mem_erase.2 ⟨e', hh⟩) fun h => (y h).1).symm
  · refine Nat.le_floor (le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_))
      (card_le_of_universal hw.check.2 he (through (J.erase j) (fun h => (y h).2) j - (y j).2)))
    obtain ⟨⟨Z, hZ, h⟩, -⟩ := (mem_filter.1 hg).2
    refine mem_filter'.2 ⟨mem_univ _, ?_⟩
    have h1 := through_poly hZ hc.ge j
    rw [through_congr fun a ha => h a (mem_of_mem_erase ha), through_add, through_map, h j hj] at h1
    rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm, ← h1]
theorem card_badW (hw : w.Ok N B ε η) : #(badW z r i hd) ≤ B * ⌊η * Fintype.card G⌋₊ :=
  (card_biUnion_le_card_mul _ _ _ fun _ hJ => card_looseOn hw _ (mem_powersetCard.1 hJ).2).trans
    (Nat.mul_le_mul_right _ ((card_powersetCard _ _).trans_le (hw.quorum r.1).2.2))

/-- Points that lie on no polynomial of degree f hold f + 2 points that lie on none. -/
theorem exists_loose {M : Type} [AddCommGroup M] [Module F M] {f : ℕ} {J : Finset F} {y : F → M}
    (h : ¬ ∃ c, ∀ j ∈ J, y j = at' f c j) : ∃ J' ⊆ J, #J' = f + 2 ∧ ¬ ∃ c, ∀ j ∈ J', y j = at' f c j := by
  by_cases hJ : #J ≤ f + 1
  · obtain ⟨c, hc⟩ := (poly_through J y).mono hJ
    exact absurd ⟨c, fun j hj => by rw [at', ← hc, through_node hj]⟩ h
  obtain ⟨L, hL, hc⟩ := exists_subset_card_eq (s := J) (n := f + 1) (by omega)
  obtain ⟨c, hc'⟩ := poly_through L y
  rw [hc] at hc'
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ J, y j ≠ at' f c j := by
    by_contra hn
    exact h ⟨c, fun j hj => by_contra fun e => hn ⟨j, hj, e⟩⟩
  have hjL : j ∉ L := fun e => hne (by rw [at', ← hc', through_node e])
  refine ⟨insert j L, insert_subset hj hL, by rw [card_insert_of_notMem hjL, hc], fun ⟨c', h'⟩ => hne ?_⟩
  rw [at', ← hc', through_congr fun a ha => h' a (mem_insert_of_mem ha), h' j (mem_insert_self _ _)]
  exact (through_poly (g := at' f c') ⟨c', fun _ => rfl⟩ hc.ge j).symm

theorem accepted_pt {j : F} {d : Dealing (F := F) w.τ} {y : p.Row} (h : accepted z r i j d = some y) :
    y = (pt z r i d.1 j).1 ∧ through (w.nodesOf r i) d.2 j =
      (pt z r i d.1 j).2 + w.base.check (z.weigh r i d.1) (pt z r i d.1 j).1 := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  simp only [pt, ha, Option.map_some, Option.getD_some]
  exact ⟨(Option.some.inj h).symm, hc.2⟩

/-- If the points under some post fit no polynomial, a process holds a header with bad weights. -/
theorem bad_of_not_fit (hw : w.Ok N B ε η) (hi : Inv z σ) (h : ¬ Fit σ) :
    ∃ r i hd, (∃ π, HoldsAt π (σ.mem π) r i hd) ∧ ¬ Own z r i hd ∧ z.weigh r i hd ∈ badW z r i hd := by
  obtain ⟨r, i, d, h⟩ : ∃ (r : w.τ.Run) (i : F) (d : Dealing (F := F) w.τ), ¬ ∃ c, ∀ π y,
      (w.attempt π, (σ.mem π).joins) = r → (σ.mem π).held i = some (d, some y) → y = at' (p.f r.1) c (w.point π) := by
    by_contra hn
    exact h fun r i d => by_contra fun e => hn ⟨r, i, d, e⟩
  obtain ⟨π₀, y₀, e₀, h₀⟩ : ∃ π y, (w.attempt π, (σ.mem π).joins) = r ∧ (σ.mem π).held i = some (d, some y) := by
    by_contra hn
    exact h ⟨0, fun π y a b => absurd ⟨π, y, a, b⟩ hn⟩
  have rk : ∀ π o, (σ.mem π).held i = some (d, o) → 2 ≤ (σ.mem π).rank := fun π o a => by
    by_contra hn
    rw [(hi.good π).held0 (by omega)] at a
    cases a
  have live : w.Live r i := e₀ ▸ ⟨((hi.good π₀).held _ _ _ h₀).1, ((hi.good π₀).joins (rk _ _ h₀)).2.1.2⟩
  -- On an honest header all points are the dealer's.
  have hown : ¬ Own z r i d.1 := fun ho => by
    obtain ⟨c, hc⟩ := (poly_hshare (z := z) hw live).map (LinearMap.fst F _ _)
    refine h ⟨c, fun π y e hy => ?_⟩
    rw [at', ← hc]
    have hg := (hi.good π).held _ _ _ hy
    have er : σ.run π = r := e
    rw [er] at hg
    by_cases ei : i = w.point π
    · exact ei ▸ Option.some.inj (hg.2.2.1 ei).2
    · have hm : w.point π ∈ (w.membersOf r).erase i :=
        mem_erase.2 ⟨Ne.symm ei, er ▸ ((hi.good π).joins (rk _ _ hy)).2.1.1⟩
      rw [(accepted_pt (hg.2.2.2 ei y rfl)).1, ho.2]
      exact (accepted_pt (accepted_honest hw live hm (er ▸ rfl) rfl
        (er ▸ ((hi.good π).joins (rk _ _ hy)).1))).1.symm
  refine ⟨r, i, d.1, ⟨π₀, e₀, d, _, h₀, rfl⟩, hown, ?_⟩
  let J : Finset F := {j ∈ p.committee r.1 | (accepted z r i j d).isSome}
  have hJ : ¬ ∃ c, ∀ j ∈ J, (pt z r i d.1 j).1 = at' (p.f r.1) c j := fun ⟨c, hc⟩ => h ⟨c, fun π y e hy => by
    have hg := (hi.good π).held _ _ _ hy
    have er : σ.run π = r := e
    rw [er] at hg
    have ei : i ≠ w.point π := fun ei => hown ⟨live, by rw [(hg.2.2.1 ei).1]; rfl⟩
    have ha := hg.2.2.2 ei y rfl
    rw [(accepted_pt ha).1]
    exact hc _ (mem_filter.2 ⟨er ▸ hw.point π, by rw [ha]; rfl⟩)⟩
  obtain ⟨J', h1, h2, h3⟩ := exists_loose hJ
  refine mem_biUnion.2 ⟨J', mem_powersetCard.2 ⟨h1.trans (filter_subset _ _), h2⟩, mem_filter.2 ⟨mem_univ _,
    ⟨through (w.nodesOf r i) d.2, card_nodes hw live ▸ poly_through _ _, fun j hj => ?_⟩, h3⟩⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_filter.1 (h1 hj)).2
  exact (accepted_pt hy).2

/-- The weights at a header that nothing has read are bad on a small share of the draws. The run may depend on the
state, and Q is any condition on the state. -/
theorem fresh_le (hw : w.Ok N B ε η) (real : Bool) (ρ : w.State → w.τ.Run) (Q : w.State → Prop) (A : Finset (w.Draws Y))
    (hA : Tree.Whole (rep rule real) xs A) :
    (#{z ∈ A | Q (after rule z xs) ∧ ¬ Touched rule z xs (ρ (after rule z xs)) i hd ∧
      ¬ Own z (ρ (after rule z xs)) i hd ∧ z.weigh (ρ (after rule z xs)) i hd ∈ badW z (ρ (after rule z xs)) i hd} :
        ℝ≥0∞) ≤ B * ENNReal.ofReal η * #{z ∈ A | Q (after rule z xs)} := by
  set A' := A.filter fun z => Q (after rule z xs) ∧ ¬ Touched rule z xs (ρ (after rule z xs)) i hd ∧
    ¬ Own z (ρ (after rule z xs)) i hd
  have st : ∀ z ∈ A', ∀ g, after rule (setW (ρ (after rule z xs)) i hd z g) xs = after rule z xs := fun z hz g =>
    after_setW hw (mem_filter.1 hz).2.2.2 (mem_filter.1 hz).2.2.1
  have := Tree.card_meets_on (fun z : w.Draws Y => z.weigh (ρ (after rule z xs)) i hd)
    (fun z g => setW (ρ (after rule z xs)) i hd z g) A' (fun z hz g => by rw [st z hz, setW_get])
    (fun z hz g => by rw [st z hz, setW_setW, setW_self])
    (fun z hz g => by
      obtain ⟨h0, h1, h2, h3⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨hA z h0 _ fun x ys hx => rep_setW hw h3 h2 real hx, ?_⟩
      unfold Touched
      rw [st z hz]
      exact ⟨h1, h2, h3⟩)
    (fun z => badW z (ρ (after rule z xs)) i hd) (fun z hz g => by rw [st z hz]; rfl) _ fun z _ => card_badW hw
  rw [sum_const, smul_eq_mul, mul_comm #A'] at this
  refine le_of_mul_card (c := Fintype.card G) (m := B * ⌊η * Fintype.card G⌋₊) Fintype.card_pos ?_ B ?_
  · have h1 : #A' ≤ #{z ∈ A | Q (after rule z xs)} :=
      card_le_card fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.1⟩
    refine le_trans (le_of_eq ?_) (le_trans (Nat.cast_le.2 (this.trans (Nat.mul_le_mul_left _ h1))) (le_of_eq ?_))
    · rw [Nat.cast_mul]
      congr 3
      ext z
      simp only [A', mem_filter', and_assoc]
    · rw [Nat.cast_mul]
  · rw [Nat.cast_mul, mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card G), ← ENNReal.ofReal_mul hw.check.1]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hw.check.1 (Nat.cast_nonneg _)))

/-- The call x is the first to read a header with bad weights. -/
def HitW (rule : w.Rule) (z : w.Draws Y) (xs : List w.Call) (x : w.Call) : Prop :=
  ∃ r i hd, ¬ Touched rule z xs r i hd ∧
  Touched rule z (x :: xs) r i hd ∧ ¬ Own z r i hd ∧ z.weigh r i hd ∈ badW z r i hd
theorem first_touched {r : w.τ.Run} (h : Touched rule z xs r i hd) :
    ∃ x ys, x :: ys <:+ xs ∧ ¬ Touched rule z ys r i hd ∧ Touched rule z (x :: ys) r i hd := by
  induction xs with
  | nil =>
    obtain h | ⟨π, -, d, o, h, -⟩ := h
    · cases h
    · cases h
  | cons x xs ih =>
    by_cases e : Touched rule z xs r i hd
    · obtain ⟨y, ys, h1, h2⟩ := ih e
      exact ⟨y, ys, h1.trans (List.suffix_cons _ _), h2⟩
    · exact ⟨x, xs, List.suffix_rfl, e, h⟩
/-- The processes that have not yet checked the dealings. -/
def early (σ : w.State) : Finset Pr := {π | (σ.mem π).rank < 3}
/-- The next round of π checks the dealings. -/
def Checks (π : Pr) (σ : w.State) : Prop := (σ.mem π).last = some .deal ∧
  p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ π ∉ σ.book.wiped
/-- The header that the posts x hold for dealer i. -/
def headerIn (x : Inbox p w.τ) (i : F) : F → w.τ.PartD := match x i with | some (.deal d, _) => d.1 | _ => fun _ => none

theorem early_step (x : w.Call) : early (step z σ rule x) ⊆ early σ := fun π h =>
  mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt ((le_step x).mem π).rank (mem_filter.1 h).2⟩
theorem early_checks {x : Inbox p w.τ} (h : Checks π σ) : #(early (step z σ rule (.round π x))) + 1 ≤ #(early σ) := by
  refine card_lt_card ⟨early_step _, fun hs => ?_⟩
  have := (mem_filter.1 (hs (mem_filter.2 ⟨mem_univ π, by simp [Member.rank, h.1, Step.rank]⟩))).2
  simp [step, out, h.1, h.2.1, h.2.2, round, state, plain, Member.rank, Step.rank] at this
theorem receive_header {τ : Types} {q : Plan p τ} {e : Env p τ} {m : Member p τ} {x : Inbox p τ} {a}
    (h : receive q e m x i = some a) : i ∈ members e m ∧ ∃ b, x i = some (.deal a.1.1, b) := by
  unfold receive at h
  split at h
  · rename_i d part c hx
    split_ifs at h with h1 h2
    · cases h; exact ⟨h1, _, hx⟩
    · split at h <;> cases h <;> exact ⟨h1, _, hx⟩
  · cases h
theorem hit_round (hw : w.Ok N B ε η) {x : Inbox p w.τ} (h : HitW rule z xs (.round π x)) :
    ∃ i ∈ p.committee (w.attempt π), Checks π (after rule z xs) ∧
      ¬ Touched rule z xs ((after rule z xs).run π) i (headerIn x i) ∧
      ¬ Own z ((after rule z xs).run π) i (headerIn x i) ∧
      z.weigh ((after rule z xs).run π) i (headerIn x i) ∈ badW z ((after rule z xs).run π) i (headerIn x i) := by
  obtain ⟨r, i, hd, h1, h2 | ⟨ρ, h2⟩, h3⟩ := h
  · exact absurd (.inl (by simpa using h2)) h1
  have hi : Inv z (after rule z (.round π x :: xs)) := inv_after hw
  rw [after_cons] at h2 hi
  cases ho : out z (after rule z xs) π x with
  | none => simp only [step, ho] at h2; exact absurd (.inr ⟨ρ, h2⟩) h1
  | some a =>
    obtain ⟨m', y⟩ := a
    have g := hi.good π
    simp only [step, ho] at h2 g
    by_cases e : ρ = π
    swap
    · rw [Function.update_of_ne e] at h2; exact absurd (.inr ⟨ρ, h2⟩) h1
    subst e
    rw [Function.update_self] at h2
    obtain ⟨e, d, o, h4, h5⟩ := h2
    have g3 : 3 ≤ m'.rank := by
      by_contra hn
      have := g.held0 (by simpa using hn)
      simp only [Function.update_self] at this
      rw [this] at h4
      cases h4
    unfold out at ho
    obtain ⟨hc, ho⟩ := Option.ite_none_right_eq_some.1 ho
    have ext := (round_ext ho).1
    have lt : ((after rule z xs).mem ρ).rank < 3 := by
      by_contra hn
      exact h1 (.inr ⟨ρ, by rw [← ext.joins (by omega)]; exact e, d, o, by rw [← ext.held (by omega)]; exact h4, h5⟩)
    have hl : ((after rule z xs).mem ρ).last = some .deal := by
      revert ho lt
      unfold round Member.rank
      split <;> rename_i hl <;> simp only [hl] <;> intro ho lt
      · cases ho; simp [Member.rank, Step.rank] at g3
      · obtain ⟨-, ho⟩ := Option.ite_none_right_eq_some.1 ho
        cases ho; simp [Member.rank, Step.rank] at g3
      · trivial
      all_goals simp [Step.rank] at lt
    simp only [round, hl, state, plain, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, -⟩ := ho
    obtain ⟨a, ha, e'⟩ := Option.map_eq_some_iff.1 h4
    obtain ⟨hm, b, hb⟩ := receive_header ha
    rw [e'] at hb
    have hh : headerIn x i = hd := by
      unfold headerIn
      rw [(Option.filter_eq_some_iff.1 hb).1]
      exact h5
    have er : (after rule z xs).run ρ = r := e
    rw [← er, ← hh] at h1 h3
    exact ⟨i, (mem_filter.1 hm).1, ⟨hl, hc.1, hc.2.resolve_right (by simp [hl])⟩, h1, h3⟩
theorem hit_other {x : w.Call} (hx : ¬ ∃ π y, x = .round π y) (h : HitW rule z xs x) : ∃ r i hd, x = .hashWeigh r i hd ∧
    ¬ Touched rule z xs r i hd ∧ ¬ Own z r i hd ∧ z.weigh r i hd ∈ badW z r i hd := by
  obtain ⟨r, i, hd, h1, h2 | ⟨ρ, h2⟩, h3⟩ := h
  · exact ⟨r, i, hd, ((List.mem_cons.1 h2).resolve_right fun a => h1 (.inl a)).symm, h1, h3⟩
  · refine absurd (.inr ⟨ρ, ?_⟩) h1
    rw [after_cons] at h2
    cases x with
    | round => exact absurd ⟨_, _, rfl⟩ hx
    | fix t => simp only [step] at h2; split_ifs at h2 <;> exact h2
    | _ => exact h2

theorem split_le (hw : w.Ok N B ε η) (real : Bool) (𝒜 : w.Adversary Y α) (l : ℕ)
    (hl : 𝒜.Calls (· matches .hashWeigh ..) l) :
    (Tree.prob (rep rule real) 𝒜 fun _ z xs => ¬ Fit (after rule z xs)).toReal ≤ split (Pr := Pr) N B η l := by
  set δ : ℝ≥0∞ := B * ENNReal.ofReal η with hδ
  have main := Tree.hits_pot (rep rule real) (HitW rule) (fun z xs => #(early (after rule z xs)) * (N * δ))
    (· matches .hashWeigh ..) δ (Fintype.card Pr * (N * δ)) (fun z => by gcongr; exact card_le_univ _)
    (fun xs x A hA => ?_) 𝒜 l hl
  · refine (ENNReal.toReal_mono ?_ ((Tree.prob_mono _ _ fun _ z xs h => ?_).trans main)).trans (le_of_eq ?_)
    · rw [hδ]; finiteness
    · obtain ⟨r, i, hd, h1, h2⟩ := bad_of_not_fit hw (inv_after hw) h
      obtain ⟨x, ys, h3, h4, h5⟩ := first_touched (.inr h1)
      exact ⟨x, ys, h3, r, i, hd, h4, h5, h2⟩
    · rw [hδ, ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hw.check.1, split]
      ring
  have keep : ∑ z ∈ A, (#(early (after rule z (x :: xs))) * (N * δ) : ℝ≥0∞) ≤
      ∑ z ∈ A, #(early (after rule z xs)) * (N * δ) :=
    sum_le_sum fun z _ => by rw [after_cons]; gcongr; exact early_step x
  by_cases hx : ∃ π y, x = .round π y
  · obtain ⟨π, x, rfl⟩ := hx
    have h1 : (#{z ∈ A | HitW rule z xs (.round π x)} : ℝ≥0∞) ≤ #{z ∈ A | Checks π (after rule z xs)} * (N * δ) := by
      refine le_trans (Nat.cast_le.2 ((card_le_card (t := (p.committee (w.attempt π)).biUnion fun i =>
        {z ∈ A | Checks π (after rule z xs) ∧ ¬ Touched rule z xs ((after rule z xs).run π) i (headerIn x i) ∧
          ¬ Own z ((after rule z xs).run π) i (headerIn x i) ∧ z.weigh ((after rule z xs).run π) i (headerIn x i) ∈
            badW z ((after rule z xs).run π) i (headerIn x i)}) fun z hz => ?_).trans card_biUnion_le)) ?_
      · obtain ⟨i, hi, h⟩ := hit_round hw (mem_filter.1 hz).2
        exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨(mem_filter.1 hz).1, h⟩⟩
      · rw [Nat.cast_sum]
        refine (sum_le_sum fun i _ => fresh_le hw real (·.run π) (Checks π) A hA).trans ?_
        rw [sum_const, nsmul_eq_mul, mul_comm _ (N * δ), mul_assoc (N : ℝ≥0∞)]
        gcongr
        exact (hw.setup.2.1 _).2.1
    refine le_trans ?_ le_self_add
    refine (add_le_add h1 le_rfl).trans ?_
    rw [card_filter, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [← add_mul, ← Nat.cast_add]
    gcongr
    split_ifs with h
    · rw [add_comm, after_cons]; exact early_checks (rule := rule) (z := z) h
    · rw [zero_add, after_cons]; exact card_le_card (early_step (rule := rule) (z := z) _)
  · rw [add_comm]
    refine add_le_add keep ?_
    rcases (A.filter fun z => HitW rule z xs x).eq_empty_or_nonempty with e | ⟨z₀, h₀⟩
    · simp [e]
    obtain ⟨r, i, hd, rfl, -⟩ := hit_other hx (mem_filter.1 h₀).2
    refine le_trans (Nat.cast_le.2 (card_le_card fun z hz => ?_))
      ((fresh_le (i := i) (hd := hd) hw real (fun _ => r) (fun _ => True) A hA).trans (by simp [hδ]))
    obtain ⟨r', i', hd', e, h⟩ := hit_other hx (mem_filter.1 hz).2
    cases e
    exact mem_filter'.2 ⟨(mem_filter.1 hz).1, trivial, h⟩
end Seed.Session.Frame
