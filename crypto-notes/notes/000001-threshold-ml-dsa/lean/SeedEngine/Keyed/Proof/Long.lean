import SeedEngine.Keyed.Statement.Prf
import Common.Tools.Same
import Common.Tools.StatDistBind
/-! Long streams from a generator. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal

namespace LongRun
variable {O L α : Type} {RO : O → Type} {Y Y₀ : L → Type}

/-- A table whose new entries follow a law that reads the count of long labels so far. -/
def counting (long : L → Prop) (law : ℕ → (l : L) → PMF (Y l)) : (c : O ⊕ L) → ℕ × ((l : L) → Option (Y l)) →
    Prog O RO (Two RO Y c × ℕ × ((l : L) → Option (Y l)))
  | .inl y, s => (·, s) <$> call y
  | .inr l, s =>
    match s.2 l with
    | some v => pure (v, s)
    | none => (fun v => (v, if long l then s.1 + 1 else s.1, update s.2 l (some v))) <$> sample (law s.1 l)

theorem ask_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q)
    (k : R x → Prog Q R α) (s : σ) : (Prog.ask x k).serve h s = h x s >>= fun r => (k r.1).serve h r.2 := rfl

/-- A law that ignores the count gives a plain table. -/
theorem counting_const (long : L → Prop) (ν : (l : L) → PMF (Y l)) (D : Prog (O ⊕ L) (Two RO Y) α) (c : ℕ)
    (T : (l : L) → Option (Y l)) :
    Prod.fst <$> D.serve (counting long fun _ => ν) (c, T) = Prod.fst <$> D.serve (keeps ν) T := by
  have e := serve_abs (h := counting (RO := RO) long fun _ => ν) (h' := keeps ν) Prod.snd (fun x s => by
    rcases x with y | l
    · simp only [counting, keeps, Functor.map_map]
    · rcases h : s.2 l with _ | v <;> simp only [counting, keeps, h, Functor.map_map, map_pure]) D (c, T)
  rw [← e, Functor.map_map]

variable [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (gen : (l : L) → Y₀ l → Y l)
  (long : L → Prop)

/-- The law of a new entry in the hybrid of number j. -/
def upTo (j c : ℕ) (l : L) : PMF (Y l) := if ¬ long l ∨ c < j then unif (Y l) else expanded gen l

/-- The solver under a challenge with the law ν. -/
theorem around_keeps (ν : (l : L) → PMF (Y l)) (m : ℕ) (D : Prog (O ⊕ L) (Two RO Y) α) (s : ℕ × ((l : L) → Option (Y l)))
    (T : (l : L) → Option (Y l)) (hT : ∀ l, s.2 l = none → T l = none) :
    Prod.fst <$> (D.serve (aroundLabel gen long m) s).serve (keeps ν) T =
      D.serve (counting long fun c l =>
        if ¬ long l ∨ c < m then unif (Y l) else if c = m then ν l else expanded gen l) s := by
  induction D generalizing s T with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s T hT)
  | ask x k ih =>
    have grow (l : L) (v : Y l) (l' : L) (h : update s.2 l (some v) l' = none) : T l' = none := by
      by_cases e : l' = l
      · subst e; simp at h
      · rw [update_of_ne e] at h; exact hT l' h
    rw [ask_serve, ask_serve, serve_seq, map_bind]
    rcases x with y | l
    · simp only [aroundLabel, counting, serve_map, serve_call, keeps, bind_map_left, Functor.map_map]
      exact congrArg _ (funext fun r => ih r s T hT)
    · rcases h : s.2 l with _ | v
      · simp only [aroundLabel, counting, h, serve_map, bind_map_left]
        generalize (if long l then s.1 + 1 else s.1) = c'
        split_ifs with c₁ c₂
        · simp only [serve_sample, bind_map_left]
          exact congrArg _ (funext fun v => ih v _ T (grow l v))
        · simp only [serve_call, keeps, hT l h, bind_map_left]
          refine congrArg _ (funext fun v => ih v _ _ fun l' h' => ?_)
          by_cases e : l' = l
          · subst e; simp at h'
          · rw [update_of_ne e]; exact grow l v l' h'
        · simp only [serve_sample, bind_map_left]
          exact congrArg _ (funext fun v => ih v _ T (grow l v))
      · simp only [aroundLabel, counting, h, serve_pure, pure_bind]
        exact ih v s T hT

theorem aside_toLabel (ν : (l : L) → PMF (Y l)) (m : ℕ) (D : Prog (O ⊕ L) (Two RO Y) Prop) :
    aside ν (toLabel gen long m D) = Prod.fst <$> D.serve (counting long fun c l =>
      if ¬ long l ∨ c < m then unif (Y l) else if c = m then ν l else expanded gen l) (0, fun _ => none) := by
  rw [← around_keeps gen long ν m D (0, fun _ => none) (fun _ => none) fun _ _ => rfl, aside, toLabel, serve_map]
  simp only [Functor.map_map]

/-- With few long labels the last hybrid is the uniform table. -/
theorem counting_last {n : ℕ} {D : Prog (O ⊕ L) (Two RO Y) α} {s : Finset L} (hD : Distinct long n D s)
    (T : (l : L) → Option (Y l)) (hT : ∀ l, T l = none → l ∉ s) (hs : ∀ l v, long l → T l = some v → l ∈ s) :
    Prod.fst <$> D.serve (counting long (upTo gen long n)) (s.card, T) =
      Prod.fst <$> D.serve (keeps fun l => unif (Y l)) T := by
  induction D generalizing s T with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hD b) T hT hs)
  | ask x k ih =>
    rw [ask_serve, ask_serve, map_bind, map_bind]
    rcases x with y | l
    · simp only [counting, keeps, bind_map_left]
      exact congrArg _ (funext fun r => ih r (hD r) T hT hs)
    · obtain ⟨h₁, h₂⟩ := hD
      rcases h : T l with _ | v
      · simp only [counting, keeps, h, bind_map_left]
        by_cases hl : long l
        · rw [if_pos hl] at h₁ h₂
          rw [card_insert_of_notMem (hT l h)] at h₁
          rw [upTo, if_pos (.inr (by omega)), if_pos hl, ← card_insert_of_notMem (hT l h)]
          refine congrArg _ (funext fun v => ih v (h₂ v) _ (fun l' h' => ?_) fun l' v' hl' h' => ?_)
          · by_cases e : l' = l
            · subst e; simp at h'
            · rw [update_of_ne e] at h'; simp [e, hT l' h']
          · by_cases e : l' = l
            · simp [e]
            · rw [update_of_ne e] at h'; simp [hs l' v' hl' h']
        · rw [if_neg hl] at h₁ h₂
          rw [upTo, if_pos (.inl hl), if_neg hl]
          refine congrArg _ (funext fun v => ih v (h₂ v) _ (fun l' h' => ?_) fun l' v' hl' h' => ?_)
          · by_cases e : l' = l
            · subst e; simp at h'
            · rw [update_of_ne e] at h'; exact hT l' h'
          · by_cases e : l' = l
            · exact absurd (e ▸ hl') hl
            · rw [update_of_ne e] at h'; exact hs l' v' hl' h'
      · simp only [counting, keeps, h, pure_bind]
        have e : (if long l then insert l s else s) = s := by
          split_ifs with hl
          exacts [insert_eq_of_mem (hs l v hl h), rfl]
        rw [e] at h₂
        exact ih v (h₂ v) T hT hs

omit [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] in
/-- A table of uniform keys that are expanded at each read is a table of expansions. -/
theorem expanding_keeps (D : Prog (O ⊕ L) (Two RO Y) α) (T : (l : L) → Option (Y₀ l)) :
    (Prod.fst <$> (D.via (expanding gen)).serve (keeps fun l => unif (Y₀ l)) T).Same
      (Prod.fst <$> D.serve (keeps (expanded gen)) fun l => (T l).map (gen l)) := by
  induction D using Prog.induction_do generalizing T with
  | hp a => exact .refl _
  | hs β p k ih =>
    simp only [via_bind, via_sample, serve_seq, serve_sample, map_bind, bind_map_left]
    exact .right _ fun b => ih b T
  | hc x k ih =>
    simp only [via_bind, via_call, serve_seq, serve_call, map_bind]
    rcases x with y | l
    · simp only [expanding, serve_call, keeps, bind_map_left]
      exact .right _ fun r => ih r T
    · rcases h : T l with _ | v
      · simp only [expanding, serve_map, serve_call, keeps, h, Option.map_none, bind_map_left]
        refine .trans (.right _ fun v => (ih (gen l v) _).trans (.of_eq ?_)) (Prog.Same.sample_map _ (gen l) _).symm
        congr 2
        funext l'
        by_cases e : l' = l
        · subst e; simp
        · simp [update_of_ne e]
      · simp only [expanding, serve_map, serve_call, keeps, h, Option.map_some, map_pure, pure_bind]
        exact ih (gen l v) T

/-! ## Counts -/

theorem once (m : ℕ) (D : Prog (O ⊕ L) (Two RO Y) α) (s : ℕ × ((l : L) → Option (Y l))) :
    (D.serve (aroundLabel gen long m) s).Calls Sum.isRight (if s.1 ≤ m then 1 else 0) := by
  induction D generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b s
  | ask x k ih =>
    rw [ask_serve]
    rcases x with y | l
    · simp only [aroundLabel, bind_map_left]
      exact ⟨Nat.zero_le _, fun r => ih r s⟩
    · rcases h : s.2 l with _ | v
      · simp only [aroundLabel, h, bind_map_left]
        have more (v : Y l) := (ih v (if long l then s.1 + 1 else s.1, update s.2 l (some v))).mono
          (b := if s.1 ≤ m then 1 else 0) (by dsimp only; split_ifs <;> omega)
        by_cases c₁ : ¬ long l ∨ s.1 < m
        · rw [if_pos c₁]; exact more
        · rw [if_neg c₁]
          by_cases c₂ : s.1 = m
          · rw [if_pos c₂, if_pos c₂.le]
            refine ⟨le_rfl, fun v => (ih v _).mono ?_⟩
            have hl : long l := by by_contra n; exact c₁ (.inl n)
            dsimp only
            rw [if_pos hl, if_neg (by omega)]
            exact Nat.zero_le _
          · rw [if_neg c₂]; exact more
      · simp only [aroundLabel, h, pure_bind]
        exact ih v s

theorem step_calls (m : ℕ) {o o' : O ⊕ L → Bool} (e : ∀ y, o' (.inl y) → o (.inl y)) (e' : ∀ l, long l → o' (.inr l) = false)
    (x : O ⊕ L) (s : ℕ × ((l : L) → Option (Y l))) :
    (aroundLabel (RO := RO) gen long m x s).Calls o' (1 * (o x).toNat) := by
  rcases x with y | l
  · refine ((Prog.Calls.call _).mono ?_).map
    have := e y
    cases h : o' (.inl y) <;> simp_all
  · rcases h : s.2 l with _ | v
    · simp only [aroundLabel, h]
      refine Prog.Calls.map ?_
      split_ifs with c₁ c₂
      · exact .sample _ _
      · exact .call_zero (e' l (by by_contra n; exact c₁ (.inl n))) _
      · exact .sample _ _
    · simp only [aroundLabel, h]
      exact .pure _ _

omit [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] in
theorem distinct_of_calls {n m : ℕ} {D : Prog (O ⊕ L) (Two RO Y) α}
    (hD : D.Calls (Sum.elim (fun _ => false) fun l => long l) m) {s : Finset L} (hs : s.card + m ≤ n) : Distinct long n D s := by
  induction D generalizing s m with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hD b) hs
  | ask x k ih =>
    rcases x with y | l
    · exact fun r => ih r (hD.2 r) hs
    · obtain ⟨h₁, h₂⟩ := hD
      have := card_insert_le l s
      by_cases hl : long l
      · simp only [Sum.elim_inr, hl, decide_true, Bool.toNat_true] at h₁ h₂
        simp only [Distinct, if_pos hl]
        exact ⟨by omega, fun r => ih r (h₂ r) (by omega)⟩
      · simp only [Sum.elim_inr, hl, decide_false, Bool.toNat_false] at h₁ h₂
        simp only [Distinct, if_neg hl]
        exact ⟨by omega, fun r => ih r (h₂ r) hs⟩
end LongRun
open LongRun

theorem longStreams : LongStreams := by
  intro O L K RO Y Y₀ _ _ _ _ _ _ E F₀ gen long D n short hD
  let P (j : ℕ) : ℝ := E.Pr (Prod.fst <$> D.serve (counting long (upTo gen long j)) (0, fun _ => none))
  have step (m : ℕ) : prg gen E (toLabel gen long m D) = P m - P (m + 1) := by
    rw [prg, aside_toLabel, aside_toLabel]
    congr 5 <;> funext c l <;> unfold upTo
    · split_ifs <;> rfl
    · by_cases c₁ : ¬ long l ∨ c < m
      · rw [if_pos c₁, if_pos (c₁.imp_right fun h => by omega)]
      · rw [if_neg c₁]
        by_cases c₂ : c = m
        · rw [if_pos c₂, if_pos (.inr (by omega))]
        · rw [if_neg c₂, if_neg fun h => c₁ (h.imp_right fun h => by omega)]
  have first : P 0 = E.Pr (aside (fun l => unif (Y₀ l)) (D.via (expanding gen))) := by
    have e : upTo gen long 0 = fun _ => expanded gen := by
      funext c l
      unfold upTo
      split_ifs with h
      · exact (short l (by simpa using h)).symm
      · rfl
    simp only [P, e, counting_const]
    exact ((expanding_keeps gen D fun _ => none).pr E).symm
  have last : P n = E.Pr (aside (fun l => unif (Y l)) D) :=
    congrArg E.Pr (counting_last gen long hD (fun _ => none) (by simp) (by simp))
  have real (k : K) : (D.via (expanding gen)).via (answering (F₀ k)) = D.via (answering fun l => gen l (F₀ k l)) := by
    rw [via_via]
    congr 1
    funext x
    rcases x with y | l <;> simp only [expanding, via_call, via_map, answering, map_pure]
  rw [sum_congr rfl fun m _ => step m, sum_range_sub', first, last, prf, prf]
  simp only [real]
  ring

theorem longCalls : LongCalls := by
  intro O L RO Y Y₀ _ _ _ _ gen long D m n
  refine ⟨fun o h => ?_, ?_, ?_, fun h => ?_, fun h => distinct_of_calls long h (by simp)⟩
  · simpa using Prog.Calls.via (k := 1) (g := expanding gen) (o' := o) (fun x => by
      rcases x with y | l
      · simpa [expanding] using Prog.Calls.call _
      · simpa [expanding] using (Prog.Calls.call _).map) h
  · simpa [toLabel] using (once gen long m D (0, fun _ => none)).map
  · simpa [toLabel] using (Prog.Calls.serve (step_calls gen long m (o := fun _ => false) (by simp) (by simp +contextual))
      (Prog.Calls.none D 0) _).map
  · simpa [toLabel] using (Prog.Calls.serve (step_calls gen long m (o := Sum.isLeft) (by simp) (by simp)) h _).map

end SeedEngine.Keyed.Proof
