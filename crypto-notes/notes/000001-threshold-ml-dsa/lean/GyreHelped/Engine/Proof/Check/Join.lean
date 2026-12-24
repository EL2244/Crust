import GyreHelped.Engine.Proof.Check.FoldsSound
/-! # The last opening and the joining coin are sound

The last opening refutes a false claim with true lists. The joining coin `γ` turns the shows' errors in a lane into the
coefficients of a polynomial `∑_t e_t X^(t+1)`, which is nonzero when a show is false in that lane and then vanishes at no more
than the count of shows; off these roots the joined claim is false in that lane. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {α : Type}

theorem getD_blocks {S : Type} [Zero S] (F G H D : Fin 16 → S) (c : Fin 16) :
    (List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn D).getD (0 + c) 0 = F c ∧
    (List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn D).getD (16 + c) 0 = G c ∧
    (List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn D).getD (32 + c) 0 = H c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp <;> omega), List.getElem?_append_left (by simp <;> omega),
      List.getElem?_append_left (by simp), List.getElem?_ofFn]
    try simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp <;> omega), List.getElem?_append_left (by simp <;> omega),
      List.getElem?_append_right (by simp), List.getElem?_ofFn]
    try simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp <;> omega),
      List.getElem?_append_right (by simp <;> omega), List.getElem?_ofFn]
    try simp
theorem getD_map_pair {A : Type} [Zero A] (l : List A) (d j : ℕ) : ((l.map fun x => (x, d)).getD j (0, 0)).1 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

theorem safe_lastOpen (g : Geometry) (n : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) (i : ℕ) (F G H : Ext (Fin g.κ → Fq))
    (k : Plan g.κ (Fin g.κ → Fq) α) (P : α → Prop) (off : ℕ) (hk : Safe off P k) :
    Safe off (fun a => P a ∧ ∀ s, (F.lane s).ev * (G.lane s).ev = (H.lane s).ev) (lastOpen g n τ τ' i F G H k) := by
  unfold lastOpen
  refine safe_echo (safe_coin (Q := fun _ a => P a ∧ ∀ s, (F.lane s).ev * (G.lane s).ev = (H.lane s).ev) ∅
    (by simp) (fun δ => ?_) (fun _ _ _ h => h))
  refine safe_list fun ps hps => safe_ite (fun ht => safe_echo (hk.mono fun a ha => ⟨ha, fun s => ?_⟩))
    (fun _ => safe_stop _ _)
  have hl : ∀ (o : ℕ) (X : Ext (Fin g.κ → Fq)), o + 16 ≤ 64 → (∀ c : Fin 16, (List.ofFn F ++ List.ofFn G ++ List.ofFn H ++
      List.ofFn (combine (Ext.read τ' i) τ n δ)).getD (o + c) 0 = X c) → laneExt ps o s = X.lane s := fun o X ho hX => by
    funext c
    rw [laneExt, hps.2 (o + c) (by simp; omega) s, getD_map_pair, hX c]; rfl
  have := congrArg Ext.ev (ht s)
  rw [Ext.ev_mul, hl 0 F (by norm_num) fun c => (getD_blocks F G H _ c).1, hl 16 G (by norm_num) fun c => (getD_blocks F G H _ c).2.1,
    hl 32 H (by norm_num) fun c => (getD_blocks F G H _ c).2.2] at this
  exact this

theorem sum_range_getD {A M : Type} [AddCommMonoid M] (f : A → A → M) (d : A) :
    ∀ l1 l2 : List A, l1.length = l2.length →
      ∑ i ∈ range l1.length, f (l1.getD i d) (l2.getD i d) = (List.zipWith f l1 l2).sum
  | [], [], _ => by simp
  | x :: l1, y :: l2, h => by
    rw [List.length_cons, sum_range_succ', List.zipWith_cons_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD f d l1 l2 (by simpa using h), add_comm]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sum_mapIdx {A M : Type} [AddCommMonoid M] (d : A) :
    ∀ (l : List A) (f : ℕ → A → M), (l.mapIdx f).sum = ∑ t ∈ range l.length, f t (l.getD t d)
  | [], f => by simp
  | x :: l, f => by
    rw [List.mapIdx_cons, List.sum_cons, sum_mapIdx d l, List.length_cons, sum_range_succ', add_comm]
    simp

variable {κ : ℕ}

theorem length_joinU (c : ℕ → Ext Fq) : ∀ log : List (Show (Fin κ → Fq) × (Fin κ → Fq)),
    ((log.mapIdx fun t x => x.1.pairs.map fun p => (c t).scale p.1).flatten).length = (log.map (·.1.pairs.length)).sum := by
  intro log
  induction log generalizing c with
  | nil => simp
  | cons x log ih => rw [List.mapIdx_cons, List.flatten_cons, List.length_append, ih]; simp

theorem length_joinV : ∀ log : List (Show (Fin κ → Fq) × (Fin κ → Fq)),
    ((log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).length = (log.map (·.1.pairs.length)).sum := by
  intro log
  induction log with
  | nil => simp
  | cons x log ih => rw [List.map_cons, List.flatten_cons, List.length_append, ih]; simp

theorem join_zip (s : Fin κ) : ∀ (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (c : ℕ → Ext Fq),
    (List.zipWith (fun x y => (Ext.lane x s).ev * (Ext.lane y s).ev)
      (log.mapIdx fun t x => x.1.pairs.map fun p => (c t).scale p.1).flatten
      (log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).sum =
    (log.mapIdx fun t x => (c t).ev * algebraMap Fq F16 ((x.1.pairs.map fun p => p.1 s * p.2 s).sum)).sum
  | [], c => by simp
  | x :: log, c => by
    rw [List.mapIdx_cons, List.flatten_cons, List.map_cons, List.flatten_cons, List.zipWith_append (by simp),
      List.sum_append, join_zip s log (fun t => c (t + 1)), List.mapIdx_cons, List.sum_cons]
    refine congrArg (· + _) ?_
    rw [List.zipWith_map, List.zipWith_self, map_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, Ext.lane_scale, Ext.lane_of, Ext.ev_scale, Ext.ev_of, map_mul, mul_assoc]

theorem join_z (s : Fin κ) : ∀ (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (c : ℕ → Ext Fq),
    (((log.mapIdx fun t x => (c t).scale ((LinearMap.id : (Fin κ → Fq) →ₗ[Fq] (Fin κ → Fq)) x.2 - x.1.lin)).sum).lane s).ev =
      (log.mapIdx fun t x => (c t).ev * algebraMap Fq F16 (x.2 s - x.1.lin s)).sum
  | [], c => by simp
  | x :: log, c => by
    rw [List.mapIdx_cons, List.sum_cons, Ext.lane_add, Ext.ev_add, join_z s log (fun t => c (t + 1)), List.mapIdx_cons,
      List.sum_cons]
    simp [Ext.ev_scale]

/-- The error of show `t` in lane `s`: its value less its opened lane. -/
def joinErr (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (s : Fin κ) (t : ℕ) : Fq :=
  (log.getD t (⟨[], 0⟩, 0)).1.value s - (log.getD t (⟨[], 0⟩, 0)).2 s

theorem value_apply (x : Show (Fin κ → Fq)) (s : Fin κ) : x.value s = (x.pairs.map fun p => p.1 s * p.2 s).sum + x.lin s := by
  rw [Show.value, Pi.add_apply, Pi.list_sum_apply, List.map_map]; rfl

theorem join_claim_iff (log : List (Show (Fin κ → Fq) × (Fin κ → Fq))) (γ : Ext Fq) (s : Fin κ) :
    LaneClaim s (log.map (·.1.pairs.length)).sum
      (((log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten).getD · 0)
      (((log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).getD · 0)
      ((log.mapIdx fun t x => (γ.pow (t + 1)).scale ((LinearMap.id : (Fin κ → Fq) →ₗ[Fq] (Fin κ → Fq)) x.2 - x.1.lin)).sum) ↔
    (combPoly LinearMap.id 0 (joinErr log s) log.length).eval γ.ev = 0 := by
  have hl := length_joinU (fun t => γ.pow (t + 1)) log
  rw [LaneClaim, ← hl, sum_range_getD (fun x y => (Ext.lane x s).ev * (Ext.lane y s).ev) 0 _ _ (by rw [hl, length_joinV]),
    join_zip, join_z, combPoly_eval, sum_mapIdx (⟨[], 0⟩, 0), sum_mapIdx (⟨[], 0⟩, 0), ← sub_eq_zero, ← sum_sub_distrib]
  have e : (fun k => (LinearMap.id : Fq →ₗ[Fq] Fq) (combine 0 (joinErr log s) log.length γ k)) =
      ∑ u ∈ range log.length, (γ.pow (u + 1)).scale (joinErr log s u) := by
    funext k; simp [combine]
  rw [e, Ext.ev_sum]
  constructor <;> intro h <;> rw [← h] <;> refine sum_congr rfl fun t _ => ?_ <;>
    simp only [Ext.ev_scale, joinErr, value_apply] <;> push_cast <;> ring

theorem combPoly_ne_of_err {log : List (Show (Fin κ → Fq) × (Fin κ → Fq))} {s : Fin κ} {x : Show (Fin κ → Fq) × (Fin κ → Fq)}
    (hx : x ∈ log) (hs : x.2 s ≠ x.1.value s) : combPoly LinearMap.id 0 (joinErr log s) log.length ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
  intro h0
  have := combPoly_coeff_succ (LinearMap.id : Fq →ₗ[Fq] Fq) 0 (joinErr log s) log.length hu
  rw [h0, coeff_zero] at this
  have he : joinErr log s u = 0 := (algebraMap Fq F16).injective (by rw [map_zero, this]; rfl)
  apply hs
  have : log.getD u (⟨[], 0⟩, 0) = log[u] := by rw [List.getD_eq_getElem _ _ hu]
  simp only [joinErr, this, sub_eq_zero] at he
  exact he.symm

/-- The check is sound on lanes: off bad coins, with true lists, a pass shows that every show of the log opened its true
lanes. -/
theorem safe_check (g : Geometry) (n : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) (log : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq)))
    (k : Plan g.κ (Fin g.κ → Fq) α) (P : α → Prop) (hk : ∀ off, Safe off P k) :
    Safe log.length (fun a => P a ∧ ∀ x ∈ log, x.2 = x.1.value) (check g LinearMap.id n τ τ' log k) := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  refine safe_ite (fun _ => safe_stop _ _) (fun _ => ?_)
  refine safe_deal (safe_echo (safe_take (safe_echo ?_)))
  unfold coinPlan
  refine safe_list fun _ _ => ?_
  let B : Finset (Ext Fq) := if h : ∃ s, ∃ x ∈ log, x.2 s ≠ x.1.value s then
    rootsOf (combPoly LinearMap.id 0 (joinErr log h.choose) log.length) else ∅
  refine safe_coin (Q := fun γ a => P a ∧ ∀ s, LaneClaim s (log.map (·.1.pairs.length)).sum
      (((log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten).getD · 0)
      (((log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten).getD · 0)
      ((log.mapIdx fun t x => (γ.pow (t + 1)).scale ((LinearMap.id : (Fin g.κ → Fq) →ₗ[Fq] (Fin g.κ → Fq)) x.2 - x.1.lin)).sum))
    B ?_ (fun γ => ?_) ?_
  · show #B ≤ log.length
    by_cases h : ∃ s, ∃ x ∈ log, x.2 s ≠ x.1.value s
    · rw [show B = rootsOf (combPoly LinearMap.id 0 (joinErr log h.choose) log.length) from dif_pos h]
      obtain ⟨x, hx, hs⟩ := h.choose_spec
      exact (card_rootsOf (combPoly_ne_of_err hx hs)).trans (combPoly_natDegree _ _ _ _)
    · rw [show B = ∅ from dif_neg h, card_empty]; exact Nat.zero_le _
  · exact safe_folds g τ' _ P (fun off i F G H => safe_lastOpen g n τ τ' i F G H k P off (hk off)) 8 0 _ _ _ _ _ _
  · rintro γ hγ a ⟨hPa, hcl⟩
    refine ⟨hPa, fun x hx => ?_⟩
    by_contra hne
    have h : ∃ s, ∃ x ∈ log, x.2 s ≠ x.1.value s := by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hne
      exact ⟨s, x, hx, hs⟩
    apply hγ
    rw [show B = rootsOf (combPoly LinearMap.id 0 (joinErr log h.choose) log.length) from dif_pos h, mem_rootsOf]
    exact (join_claim_iff log γ h.choose).1 (hcl h.choose)
end GyreHelped.Engine
