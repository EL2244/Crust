import Nunatak.Engine.Proof.Facts.Tags
/-! # The shape of a signer's next body -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

/-! ## Every possible return value -/

section Always
variable {Q : Type} {R : Q → Type}

theorem always_of_forall {α : Type} (P : α → Prop) (h : ∀ a, P a) : ∀ p : Prog Q R α, Always P p
  | .ret a => h a
  | .draw _ k => fun b => always_of_forall P h (k b)
  | .ask _ k => fun r => always_of_forall P h (k r)

theorem always_bind {α β : Type} (P : β → Prop) (p : Prog Q R α) (f : α → Prog Q R β) (h : ∀ a, Always P (f a)) :
    Always P (p >>= f) := by
  show Always P (Prog.bind p f)
  induction p with
  | ret a => exact h a
  | draw _ k ih => exact fun b => ih b
  | ask _ k ih => exact fun r => ih r

theorem always_pure {α : Type} (P : α → Prop) (a : α) (h : P a) : Always P (pure a : Prog Q R α) := h

theorem always_law {σ α : Type} (P : α → Prop) (h : (x : Q) → σ → PMF (R x × σ)) :
    ∀ (p : Prog Q R α) (s : σ), Always P p → ∀ r ∈ (lawWith h p s).support, P r.1
  | .ret a, s, hp, r, hr => by
    simp only [lawWith, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hp
  | .draw q k, s, hp, r, hr => by
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact always_law P h (k b) s (hp b) r hb
  | .ask x k, s, hp, r, hr => by
    simp only [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    exact always_law P h (k b.1) b.2 (hp b.1) r hb
end Always

/-! ## The shape -/

section Shape
variable {F : Field₂} {M : EtaMac}

/-- The shape of a signer's next body, from the count of openings and the run so far. -/
def schedShape (n : ℕ) (st : RunState F M) : Body F :=
  let mineN := (Inputs.halvesOf st true).length
  let theirsN := (Inputs.halvesOf st false).length
  let osn := ((List.range n).filter fun o => mineN ≤ o ∧ o ≤ theirsN).length
  let kc := Inputs.coinsOut st
  let kl := Inputs.levelsOut st
  let hasLevel : Prop := kl < 5 ∧ kl + 1 ≤ (Inputs.coinsIn st).length
  ⟨if st.mine = [] then some 0 else none, List.replicate osn 0,
    if theirsN = n ∧ mineN + osn = n ∧ kc < 5 ∧ (kc = 0 ∨ kc ≤ (Inputs.levelsIn st).length) then some 0 else none,
    if hasLevel then some 0 else none,
    if ¬ (st.mine.filterMap (·.fin)).length > 0 ∧ (Inputs.levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
      kl + (if hasLevel then 1 else 0) = 5 then some 0 else none⟩

theorem foldl_length {α β : Type} (g : List α → β → α) :
    ∀ (os : List β) (acc : List α), (os.foldl (fun acc o => acc ++ [g acc o]) acc).length = acc.length + os.length
  | [], acc => by simp
  | o :: os, acc => by
    simp only [List.foldl_cons]
    rw [foldl_length g os, List.length_append, List.length_cons]
    simp; omega

theorem always_map_bind {Q : Type} {R : Q → Type} {α β γ : Type} (P : γ → Prop) (g : α → β) (p : Prog Q R α)
    (f : β → Prog Q R γ) (h : ∀ a, Always P (f (g a))) : Always P ((g <$> p) >>= f) := by
  show Always P (Prog.bind (Prog.bind p fun a => Prog.ret (g a)) f)
  induction p with
  | ret a => exact h a
  | draw _ k ih => exact fun b => ih b
  | ask _ k ih => exact fun r => ih r

theorem pure_bind' {Q : Type} {R : Q → Type} {α β : Type} (a : α) (f : α → Prog Q R β) :
    ((pure a : Prog Q R α) >>= f) = f a := rfl

theorem nextBody_shape (I : Inputs F M) (P : Part F M) (st : RunState F M) :
    Always (fun b => b.shape = schedShape I.total st) (I.nextBody P st) := by
  unfold Inputs.nextBody
  refine always_bind _ _ _ fun gs => ?_
  dsimp only
  have hl : ∀ (os : List ℕ) (g : List (Opening .commit) → ℕ → Opening .commit),
      (os.foldl (fun acc o => acc ++ [g acc o]) []).map (fun _ => (0 : Opening .commit)) = List.replicate os.length 0 := by
    intro os g
    rw [List.map_const', foldl_length]
    simp
  split_ifs with h1 h2 h3
  all_goals first
    | refine always_map_bind _ _ _ _ fun x => ?_
    | rw [pure_bind']
    | skip
  all_goals first
    | refine always_map_bind _ _ _ _ fun y => ?_
    | rw [pure_bind']
    | skip
  all_goals simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, if_true, if_false, add_zero]
  all_goals split_ifs with h4
  all_goals first
    | refine always_bind _ _ _ fun mac => ?_
    | skip
  all_goals apply always_pure
  all_goals simp only [Body.shape, schedShape, Option.map_some, Option.map_none, hl, Option.isSome_some,
    Option.isSome_none, Bool.false_eq_true, if_true, if_false, add_zero]
  all_goals split_ifs
  all_goals first | rfl | simp_all | tauto

theorem always_mono {Q : Type} {R : Q → Type} {α : Type} (P P' : α → Prop) (h : ∀ a, P a → P' a) :
    ∀ p : Prog Q R α, Always P p → Always P' p
  | .ret a, hp => h a hp
  | .draw _ k, hp => fun b => always_mono P P' h (k b) (hp b)
  | .ask _ k, hp => fun r => always_mono P P' h (k r) (hp r)

theorem len_halves (l : List (Body F)) : (l.flatMap (·.halves)).length = ((l.map Body.shape).flatMap (·.halves)).length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [Body.shape, ih]

theorem len_coin (l : List (Body F)) : (l.filterMap (·.coin)).length = ((l.map Body.shape).filterMap (·.coin)).length := by
  induction l with
  | nil => rfl
  | cons b l ih => rcases hb : b.coin with _ | c <;> simp [Body.shape, hb, ih]

theorem len_level (l : List (Body F)) : (l.filterMap (·.level)).length = ((l.map Body.shape).filterMap (·.level)).length := by
  induction l with
  | nil => rfl
  | cons b l ih => rcases hb : b.level with _ | c <;> simp [Body.shape, hb, ih]

theorem len_fin (l : List (Body F)) : (l.filterMap (·.fin)).length = ((l.map Body.shape).filterMap (·.fin)).length := by
  induction l with
  | nil => rfl
  | cons b l ih => rcases hb : b.fin with _ | c <;> simp [Body.shape, hb, ih]

theorem schedShape_congr (n : ℕ) (st st' : RunState F M) (hm : st.mine.map Body.shape = st'.mine.map Body.shape)
    (ht : st.theirs.map Body.shape = st'.theirs.map Body.shape) : schedShape n st = schedShape n st' := by
  have e1 : (Inputs.halvesOf st true).length = (Inputs.halvesOf st' true).length := by
    simp only [Inputs.halvesOf, if_true]; rw [len_halves, hm, ← len_halves]
  have e2 : (Inputs.halvesOf st false).length = (Inputs.halvesOf st' false).length := by
    simp only [Inputs.halvesOf, Bool.false_eq_true, if_false]; rw [len_halves, ht, ← len_halves]
  have e3 : Inputs.coinsOut st = Inputs.coinsOut st' := by simp only [Inputs.coinsOut]; rw [len_coin, hm, ← len_coin]
  have e4 : Inputs.levelsOut st = Inputs.levelsOut st' := by simp only [Inputs.levelsOut]; rw [len_level, hm, ← len_level]
  have e5 : (Inputs.coinsIn st).length = (Inputs.coinsIn st').length := by
    simp only [Inputs.coinsIn]; rw [len_coin, ht, ← len_coin]
  have e6 : (Inputs.levelsIn st).length = (Inputs.levelsIn st').length := by
    simp only [Inputs.levelsIn]; rw [len_level, ht, ← len_level]
  have e7 : (st.mine.filterMap (·.fin)).length = (st'.mine.filterMap (·.fin)).length := by rw [len_fin, hm, ← len_fin]
  have e8 : (st.mine = []) = (st'.mine = []) := by
    apply propext
    rw [← List.map_eq_nil_iff (f := Body.shape), hm, List.map_eq_nil_iff]
  have e9 : (st.theirs = []) = (st'.theirs = []) := by
    apply propext
    rw [← List.map_eq_nil_iff (f := Body.shape), ht, List.map_eq_nil_iff]
  unfold schedShape
  simp only [ne_eq, e1, e2, e3, e4, e5, e6, e7, e8, e9]

theorem count_filter_ge (m : ℕ) : ∀ n, ((List.range n).filter fun o => decide (m ≤ o)).length = n - m
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_filter_ge m n]
    by_cases h : m ≤ n <;> simp [h] <;> omega

theorem halves_fill (n m : ℕ) (hm : m ≤ n) :
    ((List.range n).filter fun o => decide (m ≤ o ∧ o ≤ n)).length = n - m := by
  rw [List.filter_congr (q := fun o => decide (m ≤ o)) (fun o ho => by
    simp only [List.mem_range] at ho
    simp only [decide_eq_decide]
    omega)]
  exact count_filter_ge m n
end Shape

theorem schedule : Schedule := by
  refine ⟨fun F M I I' P P' st st' htot hm ht => ⟨schedShape I.total st, nextBody_shape I P st, ?_⟩,
    fun F M I P st hth hmn => ?_, fun P h p s hp => always_law P h p s hp⟩
  · rw [htot, schedShape_congr _ st st' hm ht]
    exact nextBody_shape I' P' st'
  · refine always_mono _ _ (fun b hb => ?_) _ (nextBody_shape I P st)
    have hl : b.halves.length = (schedShape I.total st).halves.length := by
      rw [← hb]; simp [Body.shape]
    rw [hl]
    simp only [schedShape, List.length_replicate, hth]
    rw [halves_fill _ _ hmn]
    omega
end Nunatak.Engine.Facts
