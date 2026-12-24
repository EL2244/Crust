import Ogive.Proof.Three.BareScore
/-! # Values o and closings: the cells that are read, and the law -/
noncomputable section
namespace Ogive.Three.Proof.BareStep
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {A : Mat} {g : Table Γ} {w : Written Γ}
variable (v : Way) (A) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (d₁ : Hash)
  (rq : Request Γ) (d₂ : Hash) (places : List (ℕ × Attempt × Pick)) (noted : (Fin 3 → Counts Γ) → Tables Γ → Books Γ)

/-- The first pass of a closing. -/
def firstC : C Γ (Option ℕ) := if v.direct then pure (firstOf ((β.live d₁).getD []) places) else firstBit places.length <$> stagedC places fun m x =>
  verdictOf v A (allOf r x₀) P.S x.2.1 x.2.2.c (if v.bare then sec (.cell (.num d₁ x.1)) else run (F (.number pid (rq.sizes.2 + m))))
/-- What follows the values o. -/
def tail (o : Fin 3 → Counts Γ) : C Γ (Option ((Fin 3 → Counts Γ) × Tables Γ × Books Γ × Extra Γ)) := do
  let k := (β.stages (i, d₁)).length
  let T := cut places.length (← sample (unif (Tables Γ)))
  if (noted o T).Closes P.S d₁ k rq then do
    let st : Stage Γ := ⟨places, rq.sizes.2, (noted o T).shown P.S d₁ k o⟩
    let first ← firstC A v β P pid r x₀ d₁ rq places
    let (d, T') ← run (close (noted o T) P pid d₁ rq.sizes.1 d₂ st first T)
    pure (if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[k]?.map (·.st.places) = some places then
      some (o, T', { noted o T' with closed := update β.closed d₁ (β.closed d₁ ++ [⟨d, st, first⟩]) }, e) else none)
  else pure (some (o, T, noted o T, e))
def moreC : C Γ (Counts Γ) := if v.bare ∨ ¬ Hidden P.S P.p then pure 0 else
  stagedC places fun _ x => (fun c : ℤ => (c : Γ.ρ.Circle)) <$> countOf v A (allOf r x₀) P.S x.2.1 x.2.2.c P.p
theorem byName_eq : scoreByName v A β e i P pid r x₀ d₁ rq d₂ places noted = (do
    let o ← run (counts A P pid r rq.sizes.2 places); let more ← moreC A v P r x₀ places
    tail A v β e i P pid r x₀ d₁ rq d₂ places noted (update o P.p (o P.p + more))) := by
  unfold scoreByName moreC; dsimp only; refine congrArg (Bind.bind _) (funext fun o => ?_)
  by_cases c : v.bare ∨ ¬ Hidden P.S P.p
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl
variable {v A β e i P pid r x₀ d₁ rq d₂ places noted}
theorem spared_count {s S x c k} : Only (fun z => False ∨ ¬ KitAt z) (count (Γ := Γ) A s S x c k) := only_count mild_streams mild_streams
theorem run_counts (kit) : run (counts A P pid r kit places) = each 3 fun c => if Hidden P.S c then
    (if c = P.p then stagedC (α := Γ.ρ.Circle) places fun m _ => run (F (.mask pid (kit + m) c)) else pure 0)
    else run (staged (α := Γ.ρ.Circle) places fun m x => do pure (P.more.named.mask (kit + m) c + (← count A (update r Γ.u 0) P.S x.2.1 x.2.2.c c))) := by
  simp only [run, counts, via_each]; congr 1; funext c
  split_ifs; exacts [run_staged _ _, rfl, rfl]
theorem spared_known {kit c} : Only (fun z => False ∨ ¬ KitAt z)
    (staged places fun m x => do pure (P.more.named.mask (kit + m) c + (← count A (update r Γ.u 0) P.S x.2.1 x.2.2.c c)) : Three.Code Γ (Counts Γ)) :=
  only_staged fun _ _ _ => only_bind spared_count fun _ => trivial
theorem once_counts (kit) : OnceC A g w (run (counts A P pid r kit places)) {z | ∃ m < places.length, z = .ora (ky (.mask pid (kit + m) P.p))} fun _ => True := by
  rw [run_counts]
  refine (OnceC.each' (U := fun c => if c = P.p then {z | ∃ m < places.length, z = .ora (ky (.mask pid (kit + m) P.p))} else ∅) (fun c => ?_) fun c c' ne => ?_).mono
    (Set.iUnion_subset fun c => by split_ifs <;> simp) fun _ => id
  · split_ifs with a b c'
    · subst b
      refine (OnceC.staged' (fun m _ => .ora (ky (.mask pid (kit + m) P.p))) (fun _ _ => .kit (x := .mask ..) trivial) fun k k' _ _ _ _ h => ?_).mono ?_ fun _ => id
      · simp only [Cell.ora.injEq, Sum.inr.injEq, Keyed.mask.injEq] at h; exact Fin.ext (by omega)
      · rintro z ⟨k, y, a, rfl⟩; exact ⟨k, (List.getElem?_eq_some_iff.1 a).1, rfl⟩
    · exact .pure' trivial
    all_goals exact (OnceC.run' spared_known).mono subset_rfl fun _ _ => trivial
  · simp only [onFun]; split_ifs with a b
    exacts [(ne (a.trans b.symm)).elim, by simp, by simp, by simp]
theorem once_more (hv : v.direct = false) : OnceC A g w (moreC A v P r x₀ places) ∅ fun _ => True := by
  unfold moreC; split_ifs
  · exact .pure' trivial
  · refine (OnceC.each' (U := fun _ => ∅) (fun k => ?_) fun _ _ _ => by simp [onFun]).mono (by simp) fun _ => id
    cases places[k.val]? with
    | none => exact .pure' trivial
    | some x => exact .map (by rw [countOf_eq hv]; exact (OnceC.run' spared_count).mono subset_rfl fun _ _ => trivial)
theorem once_verdict (hv : v.direct = false) {s S x c} {E : C Γ ℕ} {U} (h : OnceC A g w E U fun _ => True) : OnceC A g w (verdictOf v A s S x c E) U fun _ => True :=
  .after (P := fun _ => True) ((OnceC.each' (U := fun _ => ∅) (fun k => by rw [countOf_eq hv]; exact (OnceC.run' spared_count).mono subset_rfl fun _ _ => trivial)
    fun _ _ _ => by simp [onFun]).mono (by simp) fun _ => id) fun _ _ => h.before fun _ _ => .pure' trivial
theorem once_first (hv : v.direct = false) (lt : (places.map (·.1)).Pairwise (· < ·)) : OnceC A g w (firstC A v β P pid r x₀ d₁ rq places)
    {z | (∃ m < places.length, z = .ora (ky (.number pid (rq.sizes.2 + m)))) ∨ ∃ k ∈ places.map (·.1), z = .num d₁ k} fun _ => True := by
  rw [firstC, if_neg (by simp [hv])]
  refine .map ((OnceC.staged' (fun m x => if v.bare then .num d₁ x.1 else .ora (ky (.number pid (rq.sizes.2 + m)))) (fun m x => once_verdict hv ?_)
    fun k k' y y' a a' h => ?_).mono ?_ fun _ => id)
  · split_ifs; exacts [.cell' trivial, .kit (x := .number ..) trivial]
  · split_ifs at h
    · obtain ⟨b, rfl⟩ := List.getElem?_eq_some_iff.1 a; obtain ⟨b', rfl⟩ := List.getElem?_eq_some_iff.1 a'
      simp only [Cell.num.injEq, true_and] at h
      have := List.pairwise_iff_getElem.1 (List.pairwise_map.1 lt)
      rcases lt_trichotomy k.val k'.val with c | c | c
      exacts [absurd (this _ _ b b' c) (by omega), Fin.ext c, absurd (this _ _ b' b c) (by omega)]
    · simp only [Cell.ora.injEq, Sum.inr.injEq, Keyed.number.injEq] at h; exact Fin.ext (by omega)
  · rintro z ⟨k, y, a, rfl⟩; split_ifs
    exacts [.inr ⟨_, List.mem_map_of_mem (List.mem_of_getElem? a), rfl⟩, .inl ⟨k, (List.getElem?_eq_some_iff.1 a).1, rfl⟩]
theorem spared_close (s : Seated .three P.S) {β' n st first T} : Only (fun z => False ∨ ¬ KitAt z) (close β' P pid d₁ n d₂ st first T) :=
  only_close s (fun _ _ _ _ _ => .inr id) (fun _ _ _ _ => .inr id) fun _ _ _ => mild_streams
theorem once_byName (hv : v.direct = false) (s : Seated .three P.S) (lt : (places.map (·.1)).Pairwise (· < ·)) {closes : Prop}
    (cl : ∀ o T, (noted o T).Closes P.S d₁ (β.stages (i, d₁)).length rq → closes) : OnceC A g w (scoreByName v A β e i P pid r x₀ d₁ rq d₂ places noted)
    (readAt P pid d₁ rq.sizes.2 (places.map (·.1)) closes) fun _ => True := by
  rw [byName_eq]
  refine ((once_counts _).bind (S' := {z | closes ∧ ((∃ m < places.length, z = .ora (ky (.number pid (rq.sizes.2 + m)))) ∨ ∃ k ∈ places.map (·.1), z = .num d₁ k)})
    (fun o _ => (once_more hv).after fun more _ => (OnceC.sample' _).after fun T _ => ?_) ?_).mono ?_ fun _ => id
  · dsimp only
    by_cases c : (noted (update o P.p (o P.p + more)) (cut places.length T)).Closes P.S d₁ (β.stages (i, d₁)).length rq
    · rw [if_pos c]
      exact ((once_first hv lt).before fun _ _ => (OnceC.run' (spared_close s)).after fun _ _ => .pure' (P := fun _ => True) trivial).mono (fun z hz => ⟨cl _ _ c, hz⟩) fun _ => id
    · rw [if_neg c]; exact .pure' trivial
  · refine Set.disjoint_left.2 ?_
    rintro z ⟨m, -, rfl⟩ ⟨-, ⟨_, -, k⟩ | ⟨_, -, k⟩⟩ <;> cases k
  · intro z hz; simp only [readAt, List.length_map]; exact hz

/-! ## One law -/
theorem newC_staged {γ α : Type} [Zero α] {l : List γ} {x : Fin 64 → γ → C Γ α} {q : Fin 64 → γ → PMF α} (h : ∀ k y, newC A g w (x k y) = (q k y).map (·, w)) :
    newC A g w (stagedC l x) = (each 64 fun k : Fin 64 => l[k.val]?.elim (.pure 0) (q k)).map (·, w) :=
  newC_each fun k => by cases l[k.val]? <;> simp [h, PMF.pure_map]
theorem each_pure' {α : Type} {n : ℕ} (a : Fin n → α) : (each n fun i => PMF.pure (a i)) = PMF.pure a := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih => rw [Ladder.each_succ, PMF.pure_bind, ih fun i => a i.succ, PMF.pure_map]; exact congrArg _ (Fin.cons_self_tail a)
theorem newC_verdict (hv : v.direct = false) {s S x c} {E : C Γ ℕ} (h : newC A g w E = Γ.D.kit.map (·, w)) : newC A g w (verdictOf v A s S x c E) =
    (Γ.D.kit.map fun E => Γ.ρ.verdict E 0 ((∑ k, Hop.eval (seen .late A g w) (count A s S x c k) : ℤ) + Γ.ρ.lo)).map (·, w) := by
  have : newC A g w (each 3 (countOf v A s S x c)) = (each 3 fun k => PMF.pure (Hop.eval (seen .late A g w) (count A s S x c k))).map (·, w) :=
    newC_each fun k => by rw [countOf_eq hv, newC_run spared_count, PMF.pure_map]
  simp only [verdictOf, newC_bind, this, each_pure', PMF.pure_map, PMF.pure_bind, h, newC_pure, PMF.bind_map, PMF.map_comp]; rfl
theorem newC_first : newC A g w (firstC A named β P pid r x₀ d₁ rq places) = newC A g w (firstC A bare β P pid r x₀ d₁ rq places) := by
  rw [firstC, firstC, if_neg (by decide), if_neg (by decide), newC_map, newC_map,
    newC_staged fun m x => newC_verdict (v := named) rfl (by rw [if_neg (by decide)]; exact newC_kit (x := .number ..) trivial),
    newC_staged fun m x => newC_verdict (v := bare) rfl (by rw [if_pos (by decide)]; exact newC_num ..)]
theorem newC_tail (o) : newC A g w (tail A named β e i P pid r x₀ d₁ rq d₂ places noted o) = newC A g w (tail A bare β e i P pid r x₀ d₁ rq d₂ places noted o) := by
  simp only [tail, newC_bind]
  have : newC A g w (sample (unif (Tables Γ))) = (unif (Tables Γ)).map (·, w) := by rw [newC, under_sample, anew_map, anew_sample]
  simp only [this, PMF.bind_map]; refine congrArg _ (funext fun T => ?_)
  simp only [Function.comp]
  by_cases c : (noted o (cut places.length T)).Closes P.S d₁ (β.stages (i, d₁)).length rq
  · simp only [if_pos c, newC_bind, newC_first]
  · simp only [if_neg c]
theorem newC_byName : newC A g w (scoreByName named A β e i P pid r x₀ d₁ rq d₂ places noted) = newC A g w (scoreByName bare A β e i P pid r x₀ d₁ rq d₂ places noted) := by
  obtain ⟨q, hq, hid⟩ : ∃ q : Fin 3 → PMF (Counts Γ), newC A g w (run (counts A P pid r rq.sizes.2 places)) = (each 3 q).map (·, w) ∧ (Hidden P.S P.p → q P.p = spread places) := by
    refine ⟨fun c => if Hidden P.S c then (if c = P.p then spread places else .pure 0) else .pure (Hop.eval (seen .late A g w) (staged (α := Γ.ρ.Circle) places fun m x => do
      pure (P.more.named.mask (rq.sizes.2 + m) c + (← count A (update r Γ.u 0) P.S x.2.1 x.2.2.c c)))), ?_, fun h => by simp [h]⟩
    rw [run_counts]; refine newC_each fun c => ?_
    split_ifs
    exacts [newC_staged fun _ _ => newC_kit (x := .mask ..) trivial, (PMF.pure_map ..).symm ▸ rfl, by rw [newC_run spared_known, PMF.pure_map]]
  have zero (o : Fin 3 → Counts Γ) : update o P.p (o P.p + 0) = o := by simp
  rw [byName_eq, byName_eq, newC_bind, newC_bind, hq, PMF.bind_map, PMF.bind_map]
  simp only [Function.comp_def, newC_bind, newC_tail, moreC, show bare.bare = true from rfl, true_or, if_true, newC_pure, PMF.pure_bind, zero,
    show named.bare = false from rfl, Bool.false_eq_true, false_or]
  by_cases h : Hidden P.S P.p
  · obtain ⟨c, hc, c0⟩ : ∃ c : Counts Γ, newC A g w (stagedC places fun _ x => (fun c : ℤ => (c : Γ.ρ.Circle)) <$> countOf named A (allOf r x₀) P.S x.2.1 x.2.2.c P.p) =
        .pure (c, w) ∧ ∀ k : Fin 64, places[k.val]? = none → c k = 0 := by
      refine ⟨fun k => places[k.val]?.elim 0 fun x => (Hop.eval (seen .late A g w) (count A (allOf r x₀) P.S x.2.1 x.2.2.c P.p) : ℤ), ?_, fun k n => by simp [n]⟩
      rw [newC_staged (q := fun _ x => .pure ((Hop.eval (seen .late A g w) (count A (allOf r x₀) P.S x.2.1 x.2.2.c P.p) : ℤ) : Γ.ρ.Circle)) fun _ x => by
        rw [newC_map, countOf_eq rfl, newC_run spared_count, PMF.pure_map, PMF.pure_map], ← PMF.pure_map (·, w), ← each_pure']
      congr 2; funext k; cases places[k.val]? <;> rfl
    have law : (each 3 q).map (fun o => update o P.p (o P.p + c)) = each 3 q := by
      have := Ladder.each_map 3 q fun k y => if k = P.p then y + c else y
      refine Eq.trans (congrArg (PMF.map · _) (funext fun o => funext fun k => ?_)) (this.symm.trans (congrArg (each 3) (funext fun k => ?_)))
      · by_cases a : k = P.p <;> simp [a]
      · split_ifs with a
        · rw [a, hid h]; exact spread_add _ _ c0
        · exact PMF.map_id _
    simp only [if_neg (not_not.2 h), hc, PMF.pure_bind]
    conv_rhs => rw [← law, PMF.bind_map]
    rfl
  · simp only [if_pos h, newC_pure, PMF.pure_bind, zero]
end Ogive.Three.Proof.BareStep
