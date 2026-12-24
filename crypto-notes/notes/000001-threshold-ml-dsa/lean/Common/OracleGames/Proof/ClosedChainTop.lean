import Common.OracleGames.Statement.ClosedChain
import Common.OracleGames.Proof.HashChainTop
import Common.Prog
import Common.Oracle
/-! # The bound on HashChain with a closed part, for programs with counted calls

The proof is that of Common.OracleGames.Proof.HashChainTop with two sharper counts. Only entries in the part name heads, and the cost of equal
heads grows with the table. -/
noncomputable section
namespace Common.HashChain.Closed
open Classical Function Finset Common.HashChain.Count
open scoped ENNReal
variable {W X Y T : Type} [Fintype Y] [Nonempty Y] {Γ : Game W X Y T} {z : Sizes} {w : W}

/-- The entries in a part. -/
def inner (Γ : Game W X Y T) (w : W) (D : Finset (X × Y)) : Finset (X × Y) := D.filter fun b => (Γ.part w b.1).isSome
theorem fresh (hz : Γ.Ok z) (closed : ∀ w x, Γ.part w x = none → Γ.names w x = ∅) {ε : ℝ} (hε : ∀ r < z.R, z.ε r ≤ ε)
    {D : Finset (X × Y)} {x : X} (hf : ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b) (hx : ∀ y, (x, y) ∉ D) :
    ∑' y, unif Y y * (if Γ.Wins w (insert (x, y) D) then 1 else 0) ≤
      (if Γ.Wins w D then 1 else 0) + (share Γ w ε x + (D.card + z.ν * (inner Γ w D).card : ℕ) * .ofReal z.γ) := by
  by_cases hD : Γ.Wins w D
  · rw [if_pos hD]
    exact (mean_le_of_support _ _ 1 fun y _ => by split_ifs <;> simp).trans le_self_add
  rw [if_neg hD, zero_add, mean_ite]
  let A := {y | ∃ D' ⊆ insert (x, y) D, Γ.wit w D' x}
  let H := D.image (fun b => Γ.head b.2) ∪ (inner Γ w D).biUnion fun b => Γ.names w b.1
  have hs : {y | Γ.Wins w (insert (x, y) D)} ⊆ A ∪ ⋃ t ∈ H, {y | Γ.head y = t} := by
    intro y hy
    have old {a : X × Y} (ha : a ∈ insert (x, y) D) (hne : a.1 ≠ x) : a ∈ D :=
      (mem_insert.1 ha).resolve_left fun e => hne (e ▸ rfl)
    have near {t} (ht : t ∈ H) (e : Γ.head y = t) : y ∈ A ∪ ⋃ t ∈ H, {y | Γ.head y = t} :=
      .inr (Set.mem_biUnion (mem_coe.2 ht) e)
    rcases hy with ⟨a, ha, b, hb, hab, e⟩ | ⟨D', hD', x₀, hw⟩
    · rcases mem_insert.1 ha with rfl | ha'
      · exact near (mem_union_left _ (mem_image_of_mem _ (old hb hab.symm))) e
      rcases mem_insert.1 hb with rfl | hb'
      · exact near (mem_union_left _ (mem_image_of_mem _ ha')) e.symm
      · exact (hD (.inl ⟨a, ha', b, hb', hab, e⟩)).elim
    by_cases hin : (x, y) ∈ D'
    · by_cases e : x₀ = x
      · exact .inl ⟨D', hD', e ▸ hw⟩
      · obtain ⟨b, hb, hne, hn⟩ := hz.linked w D' x₀ hw _ hin (Ne.symm e)
        refine near (mem_union_right _ (mem_biUnion.2 ⟨b, mem_filter.2 ⟨old (hD' hb) hne, ?_⟩, hn⟩)) rfl
        exact Option.isSome_iff_ne_none.2 fun no => by simp [closed w b.1 no] at hn
    · exact (hD (.inr ⟨D', fun a ha => (mem_insert.1 (hD' ha)).resolve_left fun e => hin (e ▸ ha), x₀, hw⟩)).elim
  refine (MeasureTheory.measure_mono hs).trans ((MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ ?_))
  · unfold share
    cases e : Γ.part w x with
    | none =>
      have : A = ∅ := Set.eq_empty_of_forall_notMem fun y ⟨D', _, h⟩ => by simpa [e] using (hz.last w D' x h).2
      simp [this]
    | some r =>
      exact (hz.rare w D x r hf (fun h => hD (.inl h)) hx e).trans
        (by simpa using ENNReal.ofReal_le_ofReal (hε r (hz.parts w x r e)))
  · refine (MeasureTheory.measure_biUnion_finset_le H _).trans ((sum_le_sum fun t _ => hz.spread t).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_left (Nat.cast_le.2 ((card_union_le _ _).trans (add_le_add card_image_le ?_))) _
    exact (card_biUnion_le_card_mul _ _ _ fun b _ => hz.few w b.1).trans_eq (mul_comm ..)
/-- The heads that m more calls may meet, from a table of t entries, if entries in a part stay at most u. -/
def cost (ν : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, t, u => t + ν * u + cost ν m (t + 1) u
theorem cost_eq (ν m t u : ℕ) : 2 * cost ν m t u + m = m * (2 * t + m) + 2 * ν * m * u := by
  induction m generalizing t with
  | zero => simp [cost]
  | succ m ih => have := ih (t + 1); rw [cost]; nlinarith
theorem cost_le (ν m t u : ℕ) : cost ν m t u ≤ cost ν (m + 1) t u := by
  have := cost_eq ν m t u; have := cost_eq ν (m + 1) t u; nlinarith [Nat.zero_le (ν * u), Nat.zero_le t]
theorem core (hz : Γ.Ok z) (closed : ∀ w x, Γ.part w x = none → Γ.names w x = ∅) {ε : ℝ} (hε : ∀ r < z.R, z.ε r ≤ ε)
    (u : ℕ) (p : Prog (Probe X) (fun _ => Y) Unit) :
    ∀ m k, Law.Calls (fun _ => true) p m → Law.Calls (fun c => (Γ.part w c.point).isSome) p k →
    ∀ (l D : Finset (X × Y)) (U : X → Option Y) (t : ℕ), D.card ≤ t → (inner Γ w D).card + k ≤ u →
    (∀ x y, (x, y) ∈ D ↔ U x = some y) → l ⊆ D →
    lazy (fun _ => unif Y) ((p.serve answer l).bind fun r => .ret (decide (Γ.Wins w r.2))) U true ≤
      (if Γ.Wins w D then 1 else 0) + (k * .ofReal ε + cost z.ν m t u * .ofReal z.γ) := by
  induction p with
  | ret _ =>
    intro m k _ _ l D U t _ _ _ hl
    change PMF.pure _ true ≤ _
    rw [PMF.pure_apply]
    split_ifs with h h'
    · exact le_self_add
    · exact (h' (wins_mono hl (of_decide_eq_true h.symm))).elim
    all_goals exact zero_le
  | draw q f ih =>
    intro m k hm hk l D U t ht hu hU hl
    change (q.bind _) true ≤ _
    rw [PMF.bind_apply]
    exact mean_le_of_support _ _ _ fun b hb => ih b m k (hm b hb) (hk b hb) l D U t ht hu hU hl
  | ask c f ih =>
    intro m k hm hk l D U t ht hu hU hl
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hm.1; simp at this; omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + (Γ.part w c.point).isSome.toNat := ⟨_, (Nat.sub_add_cancel hk.1).symm⟩
    have h1 : ∀ y, Law.Calls (fun _ => true) (f y) m := hm.2
    have h2 : ∀ y, Law.Calls (fun c => (Γ.part w c.point).isSome) (f y) k := by simpa using hk.2
    change lazy _ (.ask c.point fun y => ((f y).serve answer (noted c y l)).bind _) U true ≤ _
    have sub {D' : Finset (X × Y)} {y} (h : (c.point, y) ∈ D') (h' : l ⊆ D') : noted c y l ⊆ D' := by
      unfold noted
      split_ifs
      exacts [insert_subset h h', h']
    cases h : U c.point with
    | some y =>
      rw [lazy_some _ h]
      refine (ih y m k (h1 y) (h2 y) _ D U t ht (by omega) hU (sub ((hU _ _).2 h) hl)).trans ?_
      gcongr
      exacts [Nat.le_add_right .., cost_le ..]
    | none =>
      rw [lazy_none _ h, PMF.bind_apply]
      have hx : ∀ y, (c.point, y) ∉ D := fun y e => by simp [(hU _ _).1 e] at h
      refine (mean_le_add _ _ _ _ fun y _ => ih y m k (h1 y) (h2 y) _ (insert (c.point, y) D) _ (t + 1)
        ((card_insert_le ..).trans (by omega)) ?_ (fun x y' => ?_) (sub (mem_insert_self ..) (hl.trans (subset_insert ..)))).trans
        ((add_le_add_left (fresh hz closed hε (fun a ha b hb e => ?_) hx) _).trans ?_)
      · have : (inner Γ w (insert (c.point, y) D)).card ≤ (inner Γ w D).card + (Γ.part w c.point).isSome.toNat := by
          rw [inner, filter_insert]
          split_ifs with e
          · rw [e]; exact card_insert_le ..
          · exact Nat.le_add_right ..
        omega
      · by_cases e : x = c.point
        · subst e
          simp [hx y', eq_comm]
        · simp [e, hU]
      · have := ((hU a.1 a.2).1 ha).symm.trans (e ▸ (hU b.1 b.2).1 hb)
        exact Prod.ext e (Option.some.inj this)
      · have e1 : share Γ w ε c.point = ((Γ.part w c.point).isSome.toNat : ℕ) * .ofReal ε := by
          unfold share
          cases (Γ.part w c.point).isSome <;> simp
        have e2 : (((D.card + z.ν * (inner Γ w D).card : ℕ) : ℝ≥0∞) + cost z.ν m (t + 1) u) ≤ cost z.ν (m + 1) t u := by
          have : z.ν * (inner Γ w D).card ≤ z.ν * u := Nat.mul_le_mul_left _ (by omega)
          exact_mod_cast (by rw [cost]; omega : D.card + z.ν * (inner Γ w D).card + cost z.ν m (t + 1) u ≤ cost z.ν (m + 1) t u)
        rw [e1, add_assoc, Nat.cast_add k, add_mul]
        exact add_le_add_right (le_trans (le_of_eq (by ring)) (add_le_add_right
          (mul_le_mul_left e2 (ENNReal.ofReal z.γ)) _)) _

section Calls
variable {Q G Z α β : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {a c : G → Bool}
theorem plain_off (off : ∀ g, a g → c g = false) {f : Prog (G ⊕ Z) (Two RG V) β} {k : ℕ}
    (pl : Law.Plain (Sum.elim a fun _ => true) f k) : Law.Calls (Sum.elim c fun _ => false) f 0 := by
  induction f generalizing k with
  | ret _ => trivial
  | draw _ _ _ => exact pl.elim
  | ask y f ih =>
    have e : Sum.elim c (fun _ => false) y = false := by
      rcases y with g | _
      exacts [off g pl.1, rfl]
    exact ⟨by simp [e], fun r => by simpa [e] using ih r (pl.2.2 r)⟩
/-- If answers to calls make no call that c marks, the relay's own calls are all that c marks. -/
theorem calls_own (off : ∀ g, a g → c g = false) (M : Relay R RG) {o : Q → Bool} {k : ℕ}
    (h : Law.Pointwise o (Sum.elim a fun _ => true) k M.answer) {p : Prog Q R α} {s : M.σ} {U : Side M.V} {n N : ℕ}
    (m : M.Mine o c p s U n) (l : n ≤ N) : Law.Calls c (M.go p s U) N := by
  induction p generalizing s U n N with
  | ret _ => trivial
  | draw p f ih => exact fun b hb => ih b (m b hb) l
  | ask x f ih =>
    refine Law.calls_bind.2 ?_
    cases hx : o x
    · exact (spends_two (d := 0) m (calls_none _) (fun g hg => .inl (by simp [hg, hx])) (by omega)).imp
        fun r j ⟨i, e, l'⟩ => ih _ e l'
    · obtain ⟨g, pl, e⟩ := h x s hx
      have none : Law.Calls c (down M.ν (M.answer x s) U) 0 := by
        rw [e]
        exact Law.calls_iff.2 (spends_down M.ν (Law.calls_iff.1 (Law.calls_map.2 (plain_off off pl))) U)
      exact (spends_two (d := 0) m none (fun g hg => .inr hg) (by omega)).imp fun r j ⟨i, e, l'⟩ => ih _ e l'
theorem plain_more {a' : G → Bool} (le : ∀ g, a g → a' g) {f : Prog G RG β} {k : ℕ} (pl : Law.Plain a f k) :
    Law.Plain a' f k := by
  induction f generalizing k with
  | ret _ => trivial
  | draw _ _ _ => exact pl.elim
  | ask y f ih => exact ⟨le y pl.1, pl.2.1, fun r => ih r (pl.2.2 r)⟩
end Calls

theorem counted : Counted := by
  intro Q α R o k p q ν n m γ ε hq h0 h1 N W X Y T _ _ Γ H hz closed fits
  have all (w) : Law.Calls (fun _ => true) ((fun _ => ()) <$> (H w).run p) (q + n) := Law.calls_map.2 (by
    simpa using relayed.1 _ _ _ _ _ (H w) _ _ _ p 1 n q (Marks.fits_and (H w) (fits w).2.2 (fits w).1) hq)
  have part (w) : Law.Calls (fun c : Probe X => (Γ.part w c.point).isSome) ((fun _ => ()) <$> (H w).run p) m := by
    rw [Law.calls_map, Relay.run_eq]
    exact calls_own (fun g hg => by simpa using (Bool.and_eq_true_iff.1 hg).2) (H w) (fits w).2.1.1
      ((H w).mine_iff.1 (fits w).2.1.2) le_rfl
  have hN : 0 ≤ N := by positivity
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  change (Γ.ω.bind _) true ≤ _
  rw [PMF.bind_apply]
  refine mean_le_of_support _ _ _ fun w _ => (core hz closed (fun _ _ => le_rfl) m _ (q + n) m (all w) (part w) ∅ ∅ _ 0 le_rfl
    (by simp [inner]) (by simp) (empty_subset _)).trans ?_
  have no : ¬ Γ.Wins w ∅ := by
    rintro (⟨_, h, _⟩ | ⟨D, hD, x, h⟩)
    · exact notMem_empty _ h
    · exact (hz.last w D x h).1.elim fun _ e => notMem_empty _ (hD e)
  have le : (cost ν (q + n) 0 m : ℝ) ≤ (N / 2 + ν * m) * N := by
    have e : ((2 * cost ν (q + n) 0 m + (q + n) : ℕ) : ℝ) = _ := congrArg Nat.cast (cost_eq ν (q + n) 0 m)
    push_cast at e
    simp only [N] at hN ⊢
    nlinarith
  rw [if_neg no, zero_add, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast (cost ..), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right le h0))
theorem narrower : Narrower := fun _ _ _ _ _ _ _ _ _ _ _ _ h W X Y T _ _ Γ H hz _ fits =>
  have wide (w) : Law.Pointwise _ (Sum.elim (· matches .ask _) fun _ => true) 1 (H w).answer := fun x s hx =>
    let ⟨f, pl, e⟩ := (fits w).1.1 x s hx
    ⟨f, plain_more (by rintro (g | _) hg; exacts [(Bool.and_eq_true_iff.1 hg).1, rfl]) pl, e⟩
  h W X Y T Γ H hz fun w => ⟨⟨wide w, (fits w).1.2⟩, ⟨wide w, (fits w).2.1.2⟩, (fits w).2.2⟩
theorem claims : Counted ∧ Narrower := ⟨counted, narrower⟩
end Common.HashChain.Closed
