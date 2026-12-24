import Nunatak.Engine.Proof.Toward.Dealer
import Nunatak.Engine.Proof.Check.After
import Nunatak.Engine.Proof.Tools.Given
/-! # The honest signer's proof, level by level

Over a uniform stream, the dealer's final pair of an honest signer's proof is uniform. Given that pair and the levels sent so far,
the next level has the law of `simLevel`, when the relations hold. The file also holds the facts on conditioned uniform tables
that carry these laws to many names at once. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

/-! ## Conditioned uniform tables -/
section Given
theorem event_ne_top' {β : Type} (p : PMF β) (A : β → Prop) : p.toOuterMeasure {x | A x} ≠ ⊤ := by
  rw [← mean_ind]; exact mean_ind_ne_top _ _
theorem unif_event_ne_zero {β : Type} [Fintype β] [Nonempty β] {A : β → Prop} (h : ∃ x, A x) :
    (unif β).toOuterMeasure {x | A x} ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  exact event_ne_zero_iff.2 ⟨x, hx, PMF.mem_support_uniformOfFintype x⟩
theorem mean_ind_mul {β : Type} (p : PMF β) (A : β → Prop) (k : ℝ≥0∞) :
    mean p (fun x => ind (A x) * k) = p.toOuterMeasure {x | A x} * k := by
  rw [← mean_ind, ← mean_mul_const]
theorem mul_mean_given' {β : Type} (p : PMF β) (A : β → Prop) (φ : β → ℝ≥0∞) :
    p.toOuterMeasure {x | A x} * mean (given p A) φ = mean p fun x => ind (A x) * φ x := by
  rw [mul_mean_given]
  refine congrArg _ (funext fun x => ?_)
  by_cases h : A x <;> simp [ind, h]
/-- A value that reads a part which the test does not read has, given the test, the law that the part gives it. -/
theorem given_fresh {Ω V Y : Type} (l : PMF Ω) (l' : PMF V) (set : Ω → V → Ω)
    (hres : ∀ G : Ω → ℝ≥0∞, mean l G = mean l' fun v => mean l fun x => G (set x v)) (test : Ω → Prop)
    (ht : ∀ x v, test (set x v) ↔ test x) (out : Ω → Y) (φ : V → Y) (ho : ∀ x v, test x → out (set x v) = φ v)
    (h0 : l.toOuterMeasure {x | test x} ≠ 0) : (given l test).map out = l'.map φ := by
  refine ext_mean fun ψ => ?_
  refine (ENNReal.mul_right_inj h0 (event_ne_top' _ _)).1 ?_
  rw [mean_map, mul_mean_given', hres, mean_map, ← mean_mul]
  refine congrArg _ (funext fun v => ?_)
  rw [← mean_ind_mul]
  refine congrArg _ (funext fun x => ?_)
  by_cases h : test x
  · rw [ind_congr (ht x v), ho x v h]
  · rw [ind_neg (mt (ht x v).1 h), ind_neg h, zero_mul, zero_mul]
variable {N V Y : Type} [Fintype N] [DecidableEq N] [Fintype V] [Nonempty V]
/-- One entry of a uniform table, given a test on each entry, has the law given its own test. -/
theorem given_table_apply (C : N → V → Prop) (hC : ∀ n, ∃ v, C n v) (n₀ : N) :
    (given (unif (N → V)) fun T => ∀ n, C n (T n)).map (· n₀) = given (unif V) (C n₀) := by
  have h0 : (unif (N → V)).toOuterMeasure {T | ∀ n, C n (T n)} ≠ 0 :=
    unif_event_ne_zero ⟨fun n => (hC n).choose, fun n => (hC n).choose_spec⟩
  set m := (unif (N → V)).toOuterMeasure {T | ∀ n, n ≠ n₀ → C n (T n)}
  have key (ψ : V → ℝ≥0∞) : (mean (unif (N → V)) fun T => ind (∀ n, C n (T n)) * ψ (T n₀)) =
      m * ((unif V).toOuterMeasure {v | C n₀ v} * mean (given (unif V) (C n₀)) ψ) := by
    rw [mul_mean_given', mean_unif_update n₀, ← mean_mul]
    refine congrArg _ (funext fun v => ?_)
    rw [← mean_ind_mul]
    refine congrArg _ (funext fun T => ?_)
    have : (∀ n, C n (update T n₀ v n)) ↔ C n₀ v ∧ ∀ n, n ≠ n₀ → C n (T n) := by
      rw [forall_update_iff T (fun n x => C n x)]
    rw [ind_congr this, ind_and, update_self, mul_left_comm, mul_assoc]
  have one := key fun _ => 1
  rw [mean_ind_mul, mean_const, mul_one, mul_one] at one
  refine ext_mean fun ψ => ?_
  refine (ENNReal.mul_right_inj h0 (event_ne_top' _ _)).1 ?_
  rw [mean_map, mul_mean_given', key, one, mul_assoc]
/-- A value shown of one entry of a conditioned uniform table may be drawn first. -/
theorem given_table_step (C : N → V → Prop) (hC : ∀ n, ∃ v, C n v) (n₀ : N) (f : V → Y) (Φ : Y → (N → V) → ℝ≥0∞) :
    mean (given (unif (N → V)) fun T => ∀ n, C n (T n)) (fun T => Φ (f (T n₀)) T) =
      mean ((given (unif V) (C n₀)).map f) fun y =>
        mean (given (unif (N → V)) fun T => ∀ n, update C n₀ (fun v => C n₀ v ∧ f v = y) n (T n)) (Φ y) := by
  have h0 : (unif (N → V)).toOuterMeasure {T | ∀ n, C n (T n)} ≠ 0 :=
    unif_event_ne_zero ⟨fun n => (hC n).choose, fun n => (hC n).choose_spec⟩
  have key := congrArg (fun l => mean l fun x : Y × (N → V) => Φ x.1 x.2)
    (Tools.givenSplit (unif (N → V)) (fun T => ∀ n, C n (T n)) (fun T => f (T n₀)) h0)
  simp only [mean_bind, mean_map] at key
  rw [← key, ← given_table_apply C hC n₀, PMF.map_comp, mean_map]
  refine congrArg _ (funext fun T => ?_)
  congr 2
  funext T'
  refine propext ⟨fun h n => ?_, fun h => ⟨fun n => ?_, ?_⟩⟩
  · by_cases e : n = n₀
    · subst e; rw [update_self]; exact ⟨h.1 n, h.2⟩
    · rw [update_of_ne e]; exact h.1 n
  · have := h n
    by_cases e : n = n₀
    · subst e; rw [update_self] at this; exact this.1
    · rwa [update_of_ne e] at this
  · have := h n₀
    rw [update_self] at this; exact this.2
/-- Entries of a uniform table at distinct places are uniform. -/
theorem unif_map_comp {K : Type} [Fintype K] [DecidableEq K] (f : K → N) (hf : Injective f) :
    (unif (N → V)).map (· ∘ f) = unif (K → V) := by
  let e : (N → V) ≃ (K → V) × ({n // n ∉ Set.range f} → V) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) fun _ => V).trans
      (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl V)) (Equiv.refl _))
  refine ext_mean fun g => ?_
  have := mean_unif_congr e fun x => g x.1
  rw [mean_unif_prod] at this
  simp only [mean_const] at this
  rw [mean_map, ← this]
  rfl
end Given

/-! ## The levels -/
section Levels
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} (pr : List ℕ) (u v l₁ l₂ : ℕ → Adder.Bit) (w : ℕ → F.E) (pv : F.E) (pts : Fin 5 → F.E)
/-- The values `m` with the first value of the last level set so that the test passes with the pair `p`. -/
def fitLast (p : FinalPair F) (m : Fin 5 → LevelVals F) (i : Fin 5) : LevelVals F :=
  if i = 4 then
    let b := Check.Field.pair₂ F pr v l₂ w (fun k => if k = 4 then update (m 4) 0 0 else m k) pv pts
    update (m 4) 0 ((p.1 * b.1 - p.2 - b.2) / Check.lag (Check.Field.nodes F) 0 (2 * Check.width pr.sum 4) 0 (pts 4))
  else m i
/-- The first 128 places of each level. -/
def toVals (m : Fin 5 → ℕ → F.E) : Fin 5 → LevelVals F := fun i p => m i p

theorem readMsgs_law (ns : ℕ) (hm : ns ≤ Facts.maxSlots) :
    (unif (Fin (Check.draws ns) → F.E)).map (fun r => toVals (Check.readMsgs ns r)) =
      (unif (Fin 5 → LevelVals F)).map fun m k => cutLevel ns k (m k) := by
  let K := {x : Fin 5 × Fin 128 // x.2.val < Check.count ns x.1}
  let f₁ : K → Fin (Check.draws ns) := fun x => ⟨Check.place ns x.1.1 x.1.2, (Check.place_lt ns _ _ x.1.1.isLt x.2).1⟩
  have h₁ : Injective f₁ := fun x y e => by
    have e' : Check.place ns x.1.1 x.1.2 = Check.place ns y.1.1 y.1.2 := congrArg Fin.val e
    have a := Check.lvl_place ns _ _ x.1.1.isLt x.2
    have b := Check.posIn_place ns _ _ x.1.1.isLt x.2
    rw [e', Check.lvl_place ns _ _ y.1.1.isLt y.2] at a
    rw [e', Check.posIn_place ns _ _ y.1.1.isLt y.2] at b
    exact Subtype.ext (Prod.ext (Fin.ext a.symm) (Fin.ext b.symm))
  let ext : (K → F.E) → Fin 5 → LevelVals F := fun y i p => if h : p.val < Check.count ns i then y ⟨(i, p), h⟩ else 0
  have e₁ : (fun r : Fin (Check.draws ns) → F.E => toVals (Check.readMsgs ns r)) = ext ∘ (· ∘ f₁) := by
    funext r i p
    simp only [toVals, Check.readMsgs, ext, Function.comp]
    by_cases h : p.val < Check.count ns i
    · rw [if_pos h, dif_pos h]; exact Check.streamOf_lt r (Check.place_lt ns _ _ i.isLt h).1
    · rw [if_neg h, dif_neg h]
  have e₂ : (fun (m : Fin 5 → LevelVals F) k => cutLevel ns k (m k)) =
      (ext ∘ (· ∘ (Subtype.val : K → _))) ∘ (Equiv.curry (Fin 5) (Fin 128) F.E).symm := by
    funext m i p
    simp only [cutLevel, ext, Function.comp]
    split_ifs <;> rfl
  rw [e₁, e₂, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, unif_map_equiv, unif_map_comp f₁ h₁,
    unif_map_comp _ Subtype.val_injective]

theorem vals_toVals (ns : ℕ) (hm : ns ≤ Facts.maxSlots) {n : ℕ} (r : Fin n → F.E) (i : Fin 5) :
    Check.Field.vals F (toVals (Check.readMsgs ns r) i) = Check.readMsgs ns r i := by
  funext p
  have := (Facts.sizes_counts ns hm).2.2.1 i i.isLt
  simp only [Check.Field.vals, toVals]
  split_ifs with h
  · rfl
  · simp only [Check.readMsgs]; rw [if_neg (by omega)]

/-- The joint law of the pair and the five levels of an honest proof. -/
theorem joint_law (hm : pr.sum ≤ Facts.maxSlots) (hh : Check.Holds pr u v l₁ l₂)
    (hp : ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (pts k)) :
    (unif (Stream F)).map (fun st => (Check.Field.pair₁ F pr u l₁ w st pts, Check.Field.level F pr u v l₁ l₂ w st pv pts)) =
      (unif (FinalPair F × (Fin 5 → LevelVals F))).map fun x =>
        (x.1, fitLast pr v l₂ w pv pts x.1 fun k => cutLevel pr.sum k (x.2 k)) := by
  have key := Check.stepsAfter (Check.Field.ofBit F) (Check.Field.nodes F) (Facts.sizes.2.2.2.2.2.2 F) pr
    (Facts.sizes_counts _ hm).2.1 u l₁ (fun _ => (v, l₂)) (fun _ => hh) w pv pts hp
  have k₂ := congrArg (PMF.map fun x : (F.E × F.E) × (Fin 5 → ℕ → F.E) => (x.1, toVals x.2)) key
  rw [PMF.monad_map_eq_map, ← Facts.sizes.2.2.2.2.1 F _ hm, PMF.map_comp, PMF.map_comp] at k₂
  refine Eq.trans (congrArg (PMF.map · _) (funext fun st => ?_)) (k₂.trans ?_)
  · have f := Facts.sizes.2.2.2.1 F pr u v l₁ l₂ w st pv pts hm
    refine Prod.ext f.2 (funext fun i => funext fun p => ?_)
    simp only [Function.comp, toVals, ← f.1 i, Check.Field.vals, p.isLt, dif_pos]
  rw [unif_prod (α := FinalPair F) (β := Fin 5 → LevelVals F), PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun p => ?_)
  rw [PMF.map_comp, PMF.map_comp, Check.simLevels_eq, PMF.map_comp]
  have e := congrArg (PMF.map fun m => (p, fitLast pr v l₂ w pv pts p m)) (readMsgs_law (F := F) pr.sum hm)
  rw [PMF.map_comp, PMF.map_comp] at e
  refine Eq.trans (congrArg (PMF.map · _) (funext fun r => ?_)) e
  refine Prod.ext rfl (funext fun i => ?_)
  have h0 (x : F.E) : toVals (Check.atFirst pr.sum r x) = fun k => if k = 4 then update (toVals (Check.readMsgs pr.sum r) 4) 0 x
      else toVals (Check.readMsgs pr.sum r) k := by
    funext k q
    by_cases hk : k = 4
    · subst hk
      by_cases hq : q = 0
      · subst hq; simp [toVals, Check.atFirst]
      · have : q.val ≠ 0 := fun e => hq (Fin.ext e)
        simp [toVals, Check.atFirst, update_of_ne hq, this]
    · have : k.val ≠ 4 := fun e => hk (Fin.ext e)
      simp [toVals, Check.atFirst, hk, this]
  have h1 : (fun k => Check.Field.vals F (toVals (Check.atFirst pr.sum r 0) k)) = Check.atFirst pr.sum r 0 := by
    funext k q
    have := congrFun (vals_toVals pr.sum hm r k) q
    simp only [Check.Field.vals, toVals, Check.atFirst] at this ⊢
    split_ifs with a b b
    · rfl
    · rfl
    · rfl
    · rwa [dif_neg a] at this
  simp only [h0 0] at h1
  simp only [Function.comp, fitLast, Check.Field.pair₂, h1, h0, Check.solved]

/-- The dealer's final pair of an honest signer's proof is uniform. -/
theorem pair_law (hm : pr.sum ≤ Facts.maxSlots) (hp : ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (pts k)) :
    (unif (Stream F)).map (fun st => Check.Field.pair₁ F pr u l₁ w st pts) = unif (FinalPair F) := by
  have key := Check.pairUniform (Check.Field.ofBit F) (Check.Field.nodes F) (Facts.sizes.2.2.2.2.2.2 F) pr
    (Facts.sizes_counts _ hm).2.1 u l₁ w pts hp
  rw [PMF.monad_map_eq_map, ← Facts.sizes.2.2.2.2.1 F _ hm, PMF.map_comp] at key
  exact (congrArg (PMF.map · _) (funext fun st => Facts.field_pair₁ F pr u l₁ w st pts)).trans key

/-- The streams that give the pair `p` and the levels `sent`. -/
def Gives (p : FinalPair F) (sent : List (LevelVals F)) (st : Stream F) : Prop :=
  Check.Field.pair₁ F pr u l₁ w st pts = p ∧
    ∀ k : Fin 5, k.val < sent.length → Check.Field.level F pr u v l₁ l₂ w st pv pts k = sent.getD k 0

/-- Given the pair and the levels sent so far, the next level of an honest proof has the law of `simLevel`. -/
theorem level_law (hm : pr.sum ≤ Facts.maxSlots) (hh : Check.Holds pr u v l₁ l₂)
    (hp : ∀ k, ¬ Check.IsNode (Check.Field.nodes F) (pts k)) (p : FinalPair F) (sent : List (LevelVals F)) (i : Fin 5)
    (hi : i.val = sent.length) (pts' : Fin 5 → F.E) (hne : ∃ st, Gives pr u v l₁ l₂ w pv pts p sent st) :
    (given (unif (Stream F)) (Gives pr u v l₁ l₂ w pv pts p sent)).map
      (fun st => Check.Field.level F pr u v l₁ l₂ w st pv pts i) = simLevel ⟨(pr, v, l₂), w, pv, pts', pts, p, sent, i⟩ := by
  let test : FinalPair F × (Fin 5 → LevelVals F) → Prop := fun y => y.1 = p ∧ ∀ k : Fin 5, k.val < sent.length → y.2 k = sent.getD k 0
  let sim : FinalPair F × (Fin 5 → LevelVals F) → FinalPair F × (Fin 5 → LevelVals F) := fun x =>
    (x.1, fitLast pr v l₂ w pv pts x.1 fun k => cutLevel pr.sum k (x.2 k))
  have j := joint_law pr u v l₁ l₂ w pv pts hm hh hp
  have g₁ := Tools.givenMap (unif (Stream F))
    (fun st => (Check.Field.pair₁ F pr u l₁ w st pts, Check.Field.level F pr u v l₁ l₂ w st pv pts)) test
  rw [j, Tools.givenMap] at g₁
  have g₂ := congrArg (PMF.map fun y : FinalPair F × (Fin 5 → LevelVals F) => y.2 i) g₁
  rw [PMF.map_comp, PMF.map_comp] at g₂
  refine g₂.symm.trans ?_
  have low (x : FinalPair F × (Fin 5 → LevelVals F)) (k : Fin 5) (hk : k.val < sent.length) :
      (sim x).2 k = cutLevel pr.sum k (x.2 k) := if_neg fun e => by subst e; have := i.isLt; simp at hk; omega
  refine given_fresh _ (unif (LevelVals F)) (fun x m => (x.1, update x.2 i m)) (fun G => ?_) _ (fun x m => ?_) _ _
    (fun x m hx => ?_) ?_
  · simp only [mean_unif_prod (α := FinalPair F) (β := Fin 5 → LevelVals F)]
    rw [mean_comm (unif (LevelVals F))]
    exact congrArg _ (funext fun q => mean_unif_update i fun T => G (q, T))
  · refine and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun hk => ?_)
    have : k ≠ i := fun e => by subst e; omega
    show (sim (x.1, update x.2 i m)).2 k = _ ↔ (sim x).2 k = _
    rw [low _ k hk, low _ k hk]
    simp only [update_of_ne this]
  · obtain ⟨rfl, hx⟩ : x.1 = p ∧ _ := hx
    simp only [Function.comp, fitLast]
    split_ifs with h4
    · subst h4
      have : (fun k : Fin 5 => if k = 4 then update (cutLevel pr.sum 4 m) 0 0 else cutLevel pr.sum k (update x.2 4 m k)) =
          fun k : Fin 5 => if k = 4 then update (cutLevel pr.sum 4 m) 0 0 else sent.getD k 0 := by
        funext k
        split_ifs with hk
        · rfl
        · have hk' : k.val < sent.length := by
            have := k.isLt; have : k.val ≠ 4 := fun e => hk (Fin.ext e); simp at hi; omega
          rw [update_of_ne hk, ← low x k hk']; exact hx k hk'
      simp only [update_self, this]
    · rw [update_self]
  · obtain ⟨st, hst⟩ := hne
    have : ((unif (Stream F)).map fun st => (Check.Field.pair₁ F pr u l₁ w st pts,
        Check.Field.level F pr u v l₁ l₂ w st pv pts)).toOuterMeasure {y | test y} ≠ 0 := by
      rw [PMF.toOuterMeasure_map_apply]; exact unif_event_ne_zero ⟨st, hst⟩
    rw [j, PMF.toOuterMeasure_map_apply] at this
    exact this
end Levels
end Nunatak.Engine
