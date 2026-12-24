import Aggregate.Flat.Statement.Prover
import Common.LowBits.Proof.Chance
import Common.LowBits.Proof.Prog

/-! # A plan ends with a proof: RunStmt -/

noncomputable section
namespace Aggregate.Hashed
open Classical Common Function
open Common.LowBits (le_chance_bind chance_pure chance_bind_affine chance_le_one chance_nonneg)

variable {C V O : Type} [Fintype V] [Nonempty V]

/-- The law of a closed program. -/
abbrev lw {α : Type} (q : Prog Empty (fun _ => Unit) α) : PMF α := Env.closed.law q

theorem lw_ret {α : Type} (a : α) : lw (.ret a : Prog Empty (fun _ => Unit) α) = .pure a := by
  simp [lw, Env.law, Env.closed, Env.fixed, lawWith, PMF.pure_map]

theorem lw_draw {α β : Type} (p : PMF β) (k : β → Prog Empty (fun _ => Unit) α) :
    lw (.draw p k) = p.bind fun b => lw (k b) := by
  simp only [lw, Env.law, Env.closed, Env.fixed, lawWith, PMF.pure_bind, PMF.map_bind]

theorem lw_bind {α β : Type} (q : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    lw (q.bind f) = (lw q).bind fun a => lw (f a) := by
  simp only [lw, Env.law, Env.closed, Env.fixed, PMF.pure_bind]
  rw [show q.bind f = q >>= f from rfl, Common.LowBits.lawWith_bind, PMF.map_bind, PMF.bind_map]
  congr 1

/-- The oracle of the statement: values drawn as cells are called, kept in the log. -/
abbrev host (c : C) (log : C → Option V) : Prog Empty (fun _ => Unit) (V × (C → Option V)) :=
  keeps (fun _ => unif V) (.inr c) log

/-- A log holds another. -/
def Holds (L D : C → Option V) : Prop := ∀ c v, L c = some v → D c = some v

/-- What the run should end with. -/
def Good (p : Plan C V O) (L : C → Option V) (r : Option O × (C → Option V)) : Prop :=
  ∃ a, r.1 = some a ∧ p.Reaches r.2 a ∧ Holds L r.2

theorem host_fresh {c : C} {L : C → Option V} (h : L c = none) :
    lw (host c L) = (unif V).map fun v => (v, update L c (some v)) := by
  simp only [host, keeps, h]
  rw [show ((fun v => (v, update L c (some v))) <$> sample (unif V) : Prog Empty (fun _ => Unit) _) =
    .draw (unif V) fun v => .ret (v, update L c (some v)) from rfl, lw_draw]
  simp only [lw_ret]
  rfl

theorem holds_update {L : C → Option V} {c : C} (h : L c = none) (v : V) : Holds L (update L c (some v)) :=
  fun c' v' e => by
    rw [update_apply, if_neg]
    · exact e
    · rintro rfl; rw [h] at e; cases e

theorem holds_trans {A B D : C → Option V} (h₁ : Holds A B) (h₂ : Holds B D) : Holds A D := fun c v e => h₂ c v (h₁ c v e)

theorem img_succ (cell : ℕ → C) (i : ℕ) : cell '' Set.Iio (i + 1) = insert (cell i) (cell '' Set.Iio i) := by
  ext c
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact .inr ⟨j, h, rfl⟩
    · exact .inl rfl
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨j, by omega, rfl⟩

theorem img_Iic (cell : ℕ → C) (i : ℕ) : cell '' Set.Iic i = cell '' Set.Iio (i + 1) := by
  congr 1; ext j; simp only [Set.mem_Iic, Set.mem_Iio]; omega

theorem dom_update {L : C → Option V} (c : C) (v : V) :
    {c' | update L c (some v) c' ≠ none} = insert c {c' | L c' ≠ none} := by
  ext c'; by_cases h : c' = c <;> simp [h, update_apply]

theorem serve_ask_fresh {c : C} {L : C → Option V} (h : L c = none) (k : V → Prog C (fun _ => V) (Option O)) (G : _ → Prop) :
    Common.LowBits.chance (lw ((Prog.ask c k).serve host L)) G =
      Common.LowBits.chance ((unif V).bind fun v => lw ((k v).serve host (update L c (some v)))) G := by
  show Common.LowBits.chance (lw ((host c L).bind fun r => (k r.1).serve host r.2)) G = _
  rw [lw_bind, host_fresh h, PMF.bind_map]
  rfl

/-- The tries from `i` on. -/
theorem tries_good (n : ℕ) (δ : ℝ) (cell : ℕ → C) (good : V → Prop) (k : ℕ → V → Plan C V O) (ε' : ℝ) (hε' : 0 ≤ ε')
    (L : C → Option V) (hδ : 0 ≤ δ) (hq : δ ≤ Common.LowBits.chance (unif V) good)
    (hk : ∀ i < n, ∀ v, good v → ∀ L', {c | L' c ≠ none} = {c | L c ≠ none} ∪ cell '' Set.Iic i →
      (k i v).Fresh {c | L' c ≠ none} → 1 - ε' ≤ Common.LowBits.chance (lw ((k i v).run.serve host L')) (Good (k i v) L'))
    (hfresh : ∀ i < n, cell i ∉ {c | L c ≠ none}) (hinj : Set.InjOn cell (Set.Iio n))
    (hf : ∀ i < n, ∀ v, (k i v).Fresh ({c | L c ≠ none} ∪ cell '' Set.Iic i)) :
    ∀ m i, i + m = n → ∀ L', Holds L L' → {c | L' c ≠ none} = {c | L c ≠ none} ∪ cell '' Set.Iio i →
      (1 - (1 - δ) ^ m) * (1 - ε') ≤ Common.LowBits.chance
        (lw ((tries n cell good (fun i v => (k i v).run) i).serve host L'))
        (Good (.seek n δ cell good k) L)
  | 0, i, e, L', _, _ => by
    rw [tries, if_neg (by omega)]
    simpa using chance_nonneg _ _
  | m + 1, i, e, L', hL, hdom => by
    have hi : i < n := by omega
    by_cases hneg : 1 - ε' ≤ 0
    · refine le_trans ?_ (chance_nonneg _ _)
      have : 0 ≤ 1 - (1 - δ) ^ (m + 1) := sub_nonneg.2 (pow_le_one₀ (by linarith [hq.trans (chance_le_one _ _)]) (by linarith))
      nlinarith
    have hfree : L' (cell i) = none := by
      by_contra hc
      have : cell i ∈ {c | L' c ≠ none} := hc
      rw [hdom] at this
      rcases this with h | ⟨j, hj, e'⟩
      · exact hfresh i hi h
      · exact absurd (hinj (Set.mem_Iio.2 (show j < n by simp at hj; omega)) (Set.mem_Iio.2 hi) e') (by simp at hj; omega)
    rw [tries, if_pos hi, serve_ask_fresh hfree]
    have hδ1 : δ ≤ 1 := hq.trans (chance_le_one _ _)
    set B := (1 - (1 - δ) ^ m) * (1 - ε')
    have ha0 : 0 ≤ (1 - δ) ^ m := pow_nonneg (by linarith) _
    have ha1 : (1 - δ) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hB : B ≤ 1 - ε' := mul_le_of_le_one_left (by linarith) (by linarith)
    have dom' : ∀ v, {c | update L' (cell i) (some v) c ≠ none} = {c | L c ≠ none} ∪ cell '' Set.Iic i := fun v => by
      rw [dom_update, hdom, img_Iic, img_succ]; ext c; simp only [Set.mem_insert_iff, Set.mem_union]; tauto
    have each : ∀ v, (if good v then 1 - ε' else B) ≤ Common.LowBits.chance
        (lw ((if good v then (k i v).run else tries n cell good (fun i v => (k i v).run) (i + 1)).serve host
          (update L' (cell i) (some v)))) (Good (.seek n δ cell good k) L) := fun v => by
      split_ifs with hg
      · refine (hk i hi v hg _ (dom' v) (by rw [dom' v]; exact hf i hi v)).trans
          (Common.LowBits.chance_mono fun r _ ⟨a, h1, h2, h3⟩ => ⟨a, h1, ⟨i, hi, v, h3 _ _ (by simp), hg, h2⟩, ?_⟩)
        exact holds_trans (holds_trans hL (holds_update hfree v)) h3
      · exact tries_good n δ cell good k ε' hε' L hδ hq hk hfresh hinj hf m (i + 1) (by omega) _
          (holds_trans hL (holds_update hfree v)) (by rw [dom_update, hdom, img_succ]; ext c; simp only [Set.mem_insert_iff, Set.mem_union]; tauto)
    rw [Common.LowBits.chance_unif_bind]
    have hq' := hq
    rw [Common.LowBits.chance_unif] at hq'
    calc (1 - (1 - δ) ^ (m + 1)) * (1 - ε') = B + (1 - ε' - B) * δ := by ring
      _ ≤ B + (1 - ε' - B) * Finset.univ.expect (fun v => if good v then (1 : ℝ) else 0) := by
          have := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 1 - ε' - B by linarith)
          linarith
      _ = Finset.univ.expect (fun v => if good v then 1 - ε' else B) := by
          have e : ∀ v, (if good v then 1 - ε' else B) = B + (1 - ε' - B) * (if good v then (1 : ℝ) else 0) :=
            fun v => by split_ifs <;> ring
          simp only [e, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, Finset.mul_expect]
      _ ≤ _ := Finset.expect_le_expect fun v _ => by
          have := each v
          split_ifs at this ⊢ with hg <;> simpa [hg] using this

theorem map_true {β : Type} (p : PMF β) (P : β → Prop) :
    ((p.map P) True).toReal = Common.LowBits.chance p P := by
  unfold Common.LowBits.chance
  congr 1
  rw [PMF.map_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : P a <;> simp [h, Set.indicator]

theorem chance_lw {β : Type} (X : Prog Empty (fun _ => Unit) β) (P : β → Prop) :
    Aggregate.chance (X >>= fun r => pure (P r)) = Common.LowBits.chance (lw X) P := by
  show ((lw (X.bind fun r => .ret (P r))) True).toReal = _
  rw [lw_bind]
  simp only [lw_ret]
  rw [show ((lw X).bind fun a => PMF.pure (P a)) = (lw X).map P from PMF.bind_pure_comp P (lw X), map_true]

theorem chance_sample (P : V → Prop) :
    Aggregate.chance (do let v ← sample (unif V); pure (P v)) = Common.LowBits.chance (unif V) P := by
  rw [show (do let v ← sample (unif V); pure (P v) : Prog Empty (fun _ => Unit) Prop) =
    (.draw (unif V) .ret >>= fun v => pure (P v)) from rfl, chance_lw]
  congr 1
  rw [lw_draw]
  simp only [lw_ret, PMF.bind_pure]

theorem holds_refl (L : C → Option V) : Holds L L := fun _ _ h => h

/-- **A plan ends with a proof**, on fresh cells. -/
theorem run_good : ∀ (p : Plan C V O) (ε : ℝ) (L : C → Option V), p.Fresh {c | L c ≠ none} → p.Risk ε →
    1 - ε ≤ Common.LowBits.chance (lw (p.run.serve host L)) (Good p L) := by
  intro p
  induction p with
  | done o =>
    rintro ε L - ⟨ho, hε⟩
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 ho
    show _ ≤ Common.LowBits.chance (lw (.ret (some a, L))) _
    rw [lw_ret, chance_pure, if_pos ⟨a, rfl, rfl, holds_refl L⟩]
    linarith
  | ask c k ih =>
    rintro ε L ⟨hc, hk⟩ hr
    have hfree : L c = none := by simpa using hc
    show _ ≤ Common.LowBits.chance (lw ((Prog.ask c fun v => (k v).run).serve host L)) _
    rw [serve_ask_fresh hfree]
    refine le_chance_bind fun v _ => (ih v ε _ (by rw [dom_update]; exact hk v) (hr v)).trans
      (Common.LowBits.chance_mono fun r _ ⟨a, h1, h2, h3⟩ => ⟨a, h1, ⟨v, h3 _ _ (by simp), h2⟩, ?_⟩)
    exact holds_trans (holds_update hfree v) h3
  | seek n δ cell good k ih =>
    rintro ε L ⟨hfresh, hinj, hf⟩ ⟨hδ, hq, ε', hε', hsum, hk⟩
    rw [chance_sample] at hq
    have hδ1 : δ ≤ 1 := hq.trans (chance_le_one _ _)
    have t := tries_good n δ cell good k ε' hε' L hδ hq
      (fun i hi v hg L' hd hfr => ih i v ε' L' hfr (hk i hi v hg)) hfresh hinj hf n 0 (by omega) L (holds_refl L)
      (by simp)
    have ha : 0 ≤ (1 - δ) ^ n := pow_nonneg (by linarith) _
    refine le_trans ?_ t
    nlinarith

end Aggregate.Hashed
