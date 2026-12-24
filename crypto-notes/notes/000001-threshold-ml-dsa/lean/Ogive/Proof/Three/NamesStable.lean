import Ogive.Proof.Three.NamesCall
import Ogive.Proof.Three.TidyShapeStep
/-! # The values of records stay through writes and through steps on other records -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {G G' : (z : Ora .three Γ) → z.Ans} {A : Mat} {x₀ : Option Pair} {β β₁ : Books Γ} {e e₁ : Extra Γ} {v : Way}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {skip : Hash → ℕ → Prop}

section
variable (same : ∀ z, Settled β z → G' z = G z) {P : Pool Γ} {pid : Hash} {r : Γ.Party → Pair} {kit : ℕ} {places : List (ℕ × Attempt × Pick)}
include same
theorem trueB_same : trueB G' P pid kit places = trueB G P pid kit places := funext fun _ =>
  (only_staged (U := Settled β) fun _ _ _ => only_piece (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial).eval_congr same
variable (h : ∀ y ∈ places, (β.pools y.2.1.pid).isSome)
include h
theorem trueO_same : trueO G' A P pid r x₀ kit places = trueO G A P pid r x₀ kit places := funext fun _ =>
  (only_realO (U := Settled β) (fun _ _ => trivial) fun y hy => ⟨⟨trivial, fun _ => h y hy⟩, ⟨trivial, fun _ => h y hy⟩⟩).eval_congr same
theorem trueBit_same : trueBit G' A P pid r x₀ kit places = trueBit G A P pid r x₀ kit places := by
  funext m; simp only [trueBit, trueO_same same h, trueB_same same]
theorem claimOf_same {p told c n} : claimOf G' A P pid r x₀ kit places p told c n = claimOf G A P pid r x₀ kit places p told c n := by
  simp only [claimOf_eq, trueO_same same h, trueB_same same]
end
theorem pooled (T : Tidy v β e) {i d l} {t : ℕ} {y : Scored Γ} (hl : β.lists (i, d) = some l) (hy : (β.stages (i, d))[t]? = some y) :
    ∀ x ∈ y.st.places, (β.pools x.2.1.pid).isSome := fun x hx => by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, all⟩ := T.lists.lists i d l hl
  obtain ⟨-, P', h, -⟩ := all _ (List.mem_of_getElem? ((T.lists.stage i d l t y hl hy).2.2.2.2.2.2.1 x hx).2.2)
  rw [Option.mem_def.1 h]; rfl
theorem pooled_dig (T : Tidy v β e) (D : TidyDigests β e) {x} {t : ℕ} {z : Dig Γ} (hz : (e.digs x)[t]? = some z) : ∀ y ∈ z.places, (β.pools y.2.1.pid).isSome := by
  obtain ⟨y, hy⟩ := stage_of_dig D hz; obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (listed_of_dig T hz)
  rw [(D.dig _ t y z hy hz).2.2.1]; exact pooled (i := x.1) (d := x.2) T hl hy
variable (T : Tidy v β e) (D : TidyDigests β e)
include T D
theorem Valued.table (V : Valued G A x₀ β e st) (same : ∀ z, Settled β z → G' z = G z) : Valued G' A x₀ β e st := by
  have H (x : Point .three Γ) (h : Settled β (pt x)) : G' (pt x) = G (pt x) := same _ h
  have S (d₀ z) : stageOf G' d₀ z = stageOf G d₀ z := H _ trivial
  refine ⟨fun k i d l P t y hk h hy => ?_, fun x y z hy hz => by rw [S]; exact V.zero x y z hy hz, fun k i d l P t y z z' n kit told hk h hz hy hz' hr => ?_,
    fun k i d l P y z c hk h hy hz hc => ?_, fun k i d l P hk h => ?_, V.nil⟩
  · have lv := T.lists.coined i d (by rw [(T.lists.stage i d l t y (at_some h).1 hy).2.2.2.2.1]; rfl)
    rw [(only_picks (U := Settled β) (fun _ => trivial) fun _ => lv).eval_congr same, H (.opened ..) trivial, trueO_same same (pooled T (at_some h).1 hy)]
    exact V.stage k i d l P t y hk h hy
  · intro c; rw [S, H (.claim ..) trivial, show c = _ from claimOf_same same (pooled_dig T D hz)]
    exact V.succ k i d l P t y z z' n kit told hk h hz hy hz' hr
  · obtain ⟨t, -, ht⟩ := last_index hz
    rw [claimOf_same same (pooled_dig T D ht), H (.call ..) trivial, H (.claim ..) trivial]
    exact V.label k i d l P y z c hk h hy hz hc
  · rw [V.other k i d l P hk h]
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hy
    simp only [ren, trueO_same same (pooled T (at_some h).1 ht)]
theorem Shut.table (W : Shut G A x₀ β e cl skip) (same : ∀ z, Settled β z → G' z = G z) : Shut G' A x₀ β e cl skip := by
  refine ⟨fun k i d l P t c hk h hc => ?_, W.met, W.nil⟩
  obtain ⟨z, hz, sh⟩ := W.closed k i d l P t c hk h hc
  obtain ⟨-, seat, hon, -, -⟩ := at_facts T h
  have := pooled_dig T D (hz P.p (seat ▸ hon))
  exact ⟨z, hz, by simp only [Shuts, trueO_same same this, trueBit_same same this]; exact sh⟩
omit T D

/-- A step that leaves the records of Scores and Releases as they are. -/
structure Quiet (β : Books Γ) (e : Extra Γ) (β₁ : Books Γ) (e₁ : Extra Γ) : Prop where
  (key : ∀ k, β.key = some k → β₁.key = some k) (pools : ∀ p P, β.pools p = some P → β₁.pools p = some P) (lists : ∀ x l, β.lists x = some l → β₁.lists x = some l)
  (live : ∀ d, β₁.live d = none → β.live d = none) (stages : β₁.stages = β.stages) (gave : β₁.gave = β.gave) (digs : e₁.digs = e.digs) (lbs : e₁.lbs = e.lbs)
theorem Quiet.old (Q : Quiet β e β₁ e₁) (T : Tidy v β e) {i d l P} (h : β₁.at i d = some (l, P)) :
    β.lists (i, d) = none ∨ β.at i d = some (l, P) ∧ β.key = β₁.key := by
  rcases h₀ : β.lists (i, d) with _ | l'
  · exact .inl rfl
  obtain rfl : l' = l := Option.some.inj ((Q.lists _ _ h₀).symm.trans (at_some h).1)
  obtain ⟨P₀, hP, -⟩ := T.lists.lists i d l' h₀
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (T.blocks.pools _ _ hP).2.1
  refine .inr ⟨at_of h₀ ?_, hk.trans (Q.key k hk).symm⟩
  rw [← (at_some h).2]; simp only [Books.seat, Option.mem_def.1 hP, Q.pools _ _ hP]
theorem startOf_congr (h : β₁.stages = β.stages) (i d t) : startOf β₁ i d t = startOf β i d t := by cases t <;> simp only [startOf, h]
theorem Valued.quiet (V : Valued G A x₀ β e st) (Q : Quiet β e β₁ e₁) (T : Tidy v β e) : Valued G A x₀ β₁ e₁ st := by
  refine ⟨fun k i d l P t y hk h hy => ?_, fun x y z hy hz => V.zero x y z (Q.stages ▸ hy) (Q.digs ▸ hz), fun k i d l P t y z z' n kit told hk h hz hy hz' hr => ?_,
    fun k i d l P y z c hk h hy hz hc => ?_, fun k i d l P hk h => ?_, fun x h => V.nil x ?_⟩
  · rw [Q.stages] at hy; rw [startOf_congr Q.stages]
    rcases Q.old T h with o | o
    · rw [(T.lists.empty _ o).1] at hy; simp at hy
    · exact V.stage k i d l P t y (o.2.trans hk) o.1 hy
  · rw [Q.stages] at hy; rw [Q.digs] at hz hz'
    rcases Q.old T h with o | o
    · rw [(T.lists.empty _ o).1] at hy; simp at hy
    · exact V.succ k i d l P t y z z' n kit told (o.2.trans hk) o.1 hz hy hz' hr
  · rw [Q.gave] at hy; rw [Q.digs] at hz; rw [Q.lbs] at hc
    rcases Q.old T h with o | o
    · rw [(T.lists.empty _ o).2.1] at hy; simp at hy
    · exact V.label k i d l P y z c (o.2.trans hk) o.1 hy hz hc
  · rw [Q.stages]
    rcases Q.old T h with o | o
    · rw [(T.lists.empty _ o).1, V.nil _ o]; rfl
    · exact V.other k i d l P (o.2.trans hk) o.1
  · rcases h₀ : β.lists x with _ | l
    · rfl
    · rw [Q.lists _ _ h₀] at h; cases h
theorem Shut.quiet (W : Shut G A x₀ β e cl skip) (Q : Quiet β e β₁ e₁) (T : Tidy v β e) (T₁ : Tidy v β₁ e₁) : Shut G A x₀ β₁ e₁ cl skip := by
  refine ⟨fun k i d l P t c hk h hc => ?_, fun i d l P t D h M s => ?_, fun d h => W.nil d (Q.live d h)⟩
  · rw [Q.digs]
    rcases Q.old T h with o | o
    · obtain ⟨-, seat, hon, hS, -⟩ := at_facts T₁ h
      have : β.live d = none := by
        by_contra c
        obtain ⟨i', l', h', op⟩ := (T.lists.live d).1 (Option.ne_none_iff_isSome.1 c)
        obtain rfl := T₁.lists.same _ _ _ _ _ (Q.lists _ _ h') (at_some h).1
        have := op P.p (by rw [hS, seat]; exact hon)
        rw [hS, seat, o] at this; cases this
      rw [W.nil d this] at hc; simp at hc
    · exact W.closed k i d l P t c (o.2.trans hk) o.1 hc
  · unfold Met at M; rw [Q.digs] at M
    rcases Q.old T h with o | o
    · obtain ⟨-, seat, hon, -, -⟩ := at_facts T₁ h
      have := M P.p (seat ▸ hon)
      rw [seat, (T.lists.empty _ o).2.2.2.2.1] at this; simp at this
    · exact W.met i d l P t D o.1 M s
/-- Calls other than Score and Release. -/
def Other : Op Γ → Prop | .score .. | .release .. => False | _ => True
theorem quiet_of_next {a x r} (o : Other x) (pre : Pre β e x) (n : Next v a x₀ β e x r β₁ e₁) (f : e₁.Fine) : Quiet β e β₁ e₁ := by
  have up {α γ : Type} [DecidableEq α] {f : α → Option γ} {a : α} {b} (h : f a = none) (x l) (hx : f x = some l) : update f a b x = some l := by
    rw [update_of_ne (by rintro rfl; rw [h] at hx; cases hx), hx]
  cases n with
  | dead h => exact (h f).elim
  | deal => exact ⟨fun k h => absurd (h.symm.trans (show β.key = none from pre)) (Option.some_ne_none k), fun _ _ => id, fun _ _ => id, fun _ => id, rfl, rfl, rfl, rfl⟩
  | toss pid => exact ⟨fun _ => id, fun p P h => by
      have : p ≠ pid := fun c => by rw [c, pre.2.1] at h; cases h
      simp only [update_of_ne this, h], fun _ _ => id, fun _ => id, rfl, rfl, rfl, rfl⟩
  | list _ _ _ _ _ _ s => exact ⟨fun _ => id, fun _ _ => id, fun x l h => up s.1 x l h, fun _ => id, rfl, rfl, rfl, rfl⟩
  | opening _ d₁ _ _ _ _ _ s => exact ⟨fun _ => id, fun _ _ => id, fun x l h => up s.1 x l h, fun d h => by
      by_cases c : d = d₁
      · subst c; simp at h
      · simpa [update_of_ne c] using h, rfl, rfl, rfl, rfl⟩
  | scoreDigest | scoreName | close | releaseDigest | releaseLast | releaseName | releaseEvent => exact o.elim
  | _ => exact ⟨fun _ => id, fun _ _ => id, fun _ _ => id, fun _ => id, rfl, rfl, rfl, rfl⟩
end Ogive.Three.Proof.Naming
