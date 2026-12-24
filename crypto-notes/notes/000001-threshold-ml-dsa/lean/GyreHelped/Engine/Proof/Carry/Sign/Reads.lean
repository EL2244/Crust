import GyreHelped.Engine.Proof.Carry.Sign.Counts
import GyreHelped.Engine.Proof.Check.Follow
import GyreHelped.Engine.Proof.Shape
/-! # The check reads its tape and its covers within its counts

The check reads its own tape only below the count of random sharings that it deals, and the program's tape only below the
program's count (`body_congr`). After its take it shows no more values than the count of covers that it deals (`showsLe_body`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {S α : Type} [AddCommGroup S] [Module Fq S]

/-! ## Counts -/

/-- The places of the check's tape that the folds read, from their first. -/
def cost (κ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, len => if 16 < len then 480 + coinShares κ + cost κ fuel ((len + 15) / 16) else 32 + 32 * max len 1 + coinShares κ
/-- The values that the folds show. -/
def showCost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, len => if 16 < len then 480 + showCost fuel ((len + 15) / 16) else 32 * max len 1
/-- The kept values of the folds of a schedule. -/
def keptOf (s : List ℕ) : ℕ := (s.dropLast.map fun K => 2 * K - 2).sum + (s.getLast?.map (2 * ·)).getD 0

theorem keptOf_cons (s : List ℕ) : 30 + keptOf s ≤ keptOf (16 :: s) := by
  cases s with
  | nil => simp [keptOf]
  | cons a s => simp [keptOf, List.getLast?_cons_cons]; omega

theorem costs_le (κ fuel len : ℕ) : cost κ fuel len ≤ (scheduleTo fuel len).length * coinShares κ + 16 * keptOf (scheduleTo fuel len) + 32 ∧
    showCost fuel len ≤ 16 * keptOf (scheduleTo fuel len) := by
  induction fuel generalizing len with
  | zero => simp [cost, showCost]
  | succ fuel ih =>
    unfold cost showCost scheduleTo
    split_ifs
    · obtain ⟨h1, h2⟩ := ih ((len + 15) / 16)
      have := keptOf_cons (scheduleTo fuel ((len + 15) / 16))
      rw [List.length_cons, add_mul, one_mul]
      omega
    · simp [keptOf]; omega

theorem cost_le (κ pairs : ℕ) : coinShares κ + cost κ 8 pairs + 16 ≤ (checkCounts κ pairs).1 := by
  have := (costs_le κ 8 pairs).1
  unfold checkCounts
  rw [schedule_min]
  dsimp only
  rw [add_mul, one_mul]
  unfold keptOf at this
  omega
theorem showCost_le (κ pairs : ℕ) : showCost 8 pairs ≤ (checkCounts κ pairs).2 := by
  rw [checkCounts, schedule_min]; exact (costs_le κ 8 pairs).2

theorem length_shown {lo nH K : ℕ} (h1 : lo ≤ K) (h2 : K < lo + nH) :
    ((List.range' lo nH).filter (· ≠ K)).length = nH - 1 := by
  have e : (List.range' lo nH).filter (· ≠ K) = (List.range' lo nH).erase K := by
    rw [(List.nodup_range' (s := lo) (n := nH)).erase_eq_filter]
    exact List.filter_congr fun x _ => by by_cases h : x = K <;> simp [h]
  rw [e, List.length_erase_of_mem (by simp; omega), List.length_range']

/-! ## The tape -/

variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)

theorem coinPlan_congr {τ' τ'' : ℕ → S} {i : ℕ} (t : Tag) (k : Ext Fq → Plan g.κ S α)
    (h : ∀ x < i + coinShares g.κ, τ' x = τ'' x) : coinPlan g τ' i t k = coinPlan g τ'' i t k := by
  unfold coinPlan
  congr 1
  exact List.map_congr_left fun j hj => by rw [h _ (by have := List.mem_range.1 hj; omega)]

theorem fold_congr {τ' τ'' : ℕ → S} (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    {k k' : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} (hlo : lo ≤ 1) (hK : 1 ≤ K)
    (h : ∀ x < i + 16 * (2 * K - 2 * lo) + coinShares g.κ, τ' x = τ'' x)
    (hk : k (i + 16 * (2 * K - 2 * lo) + coinShares g.κ) = k' (i + 16 * (2 * K - 2 * lo) + coinShares g.κ)) :
    fold g pub τ' f K lo a b i len u v z k = fold g pub τ'' f K lo a b i len u v z k' := by
  have hl : ((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).length = 2 * K - 2 * lo := by
    rw [length_shown (by omega) (by omega)]; omega
  have hp : ∀ c, lo ≤ c → c < lo + (2 * K + 1 - 2 * lo) → c ≠ K → ∀ kk : Fin 16,
      τ' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk) = τ'' (i + 16 * (if c < K then c - lo else c - lo - 1) + kk) :=
    fun c h1 h2 h3 kk => h _ (by have := kk.2; split_ifs <;> omega)
  unfold fold
  dsimp only
  rw [hl]
  congr 1
  · refine List.flatMap_congr fun c hc => ?_
    obtain ⟨hc, hne⟩ := List.mem_filter.1 hc
    have hr := List.mem_range'_1.1 hc
    congr 1; funext kk
    rw [hp c hr.1 hr.2 (by simpa using hne) kk]
  · funext o
    congr 1
    rw [coinPlan_congr g _ _ (fun x hx => h x (by omega))]
    congr 1; funext r
    split_ifs
    · rfl
    · rw [hk]
      congr 1
      unfold interp
      refine Finset.sum_congr rfl fun c hc => ?_
      have hr := Finset.mem_Ico.1 hc
      congr 1
      beta_reduce
      split_ifs with e e'
      · congr 1
        refine Finset.sum_congr rfl fun c' hc' => ?_
        have hr' := Finset.mem_Ico.1 hc'
        funext kk
        rw [hp c' (by omega) (by omega) (by omega) kk]
      all_goals
        funext kk
        have := hp c hr.1 hr.2 e kk
        simp only [e', if_true, if_false] at this
        rw [this]

theorem folds_congr {τ' τ'' : ℕ → S} {last last' : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} (fuel f i len : ℕ)
    (u v : ℕ → Ext S) (z : Ext S) (h : ∀ x < i + cost g.κ fuel len, τ' x = τ'' x)
    (hl : ∀ i' ≤ i + cost g.κ fuel len, last i' = last' i') :
    foldsTo g pub τ' last fuel f i len u v z = foldsTo g pub τ'' last' fuel f i len u v z := by
  induction fuel generalizing f i len u v z with
  | zero => rfl
  | succ fuel ih =>
    unfold foldsTo
    unfold cost at h hl
    split_ifs with hlen
    · rw [if_pos hlen] at h hl
      refine fold_congr g pub _ _ _ _ _ _ _ _ _ _ le_rfl (by omega) (fun x hx => h x (by omega)) ?_
      funext _ u' v' z'
      exact ih _ _ _ _ _ _ (fun x hx => h x (by omega)) fun i' hi' => hl i' (by omega)
    · rw [if_neg hlen] at h hl
      have e1 : Ext.read τ' i = Ext.read τ'' i := funext fun k => h _ (by have := k.2; omega)
      have e2 : Ext.read τ' (i + 16) = Ext.read τ'' (i + 16) := funext fun k => h _ (by have := k.2; omega)
      rw [e1, e2]
      refine fold_congr g pub _ _ _ _ _ _ _ _ _ _ (by omega) (le_max_right _ _) (fun x hx => h x (by omega)) ?_
      funext _ u' v' z'
      rw [hl _ (by omega)]

/-- The check's plan after its take. -/
def body (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) : Plan g.κ S α :=
  .echo <| coinPlan g τ' 0 (.coin 0) fun γ =>
    let us := (log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten
    let vs := (log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten
    let z := (log.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum
    foldsTo g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H k) 8 0 (coinShares g.κ) (log.map (·.1.pairs.length)).sum
      (us.getD · 0) (vs.getD · 0) z
/-- The pairs of a log. -/
def pairsOf (log : List (Show S × (Fin g.κ → Fq))) : ℕ := (log.map (·.1.pairs.length)).sum
theorem check_eq (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) :
    check g pub n τ τ' log k = if 2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairsOf g log then .stop else
      .deal (checkCounts g.κ (pairsOf g log)).1 (checkCounts g.κ (pairsOf g log)).2 (.echo (.take (body g pub n τ τ' log k))) :=
  check_to g pub n τ τ' log k

/-- **The check reads its tape below its count**, and the program's tape below the program's. -/
theorem body_congr {n : ℕ} {τ τ₁ τ' τ'₁ : ℕ → S} (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    (h : ∀ u < n, τ u = τ₁ u) (h' : ∀ u < (checkCounts g.κ (pairsOf g log)).1, τ' u = τ'₁ u) :
    body g pub n τ τ' log k = body g pub n τ₁ τ'₁ log k := by
  have hc := cost_le g.κ (pairsOf g log)
  unfold body
  rw [coinPlan_congr g _ _ (fun x hx => h' x (by omega))]
  congr 2; funext γ
  refine folds_congr g pub _ _ _ _ _ _ _ (fun x hx => h' x (by unfold pairsOf at hc ⊢; omega)) fun i' hi' => ?_
  funext F G H
  unfold lastOpen
  have e1 : Ext.read τ' i' = Ext.read τ'₁ i' := funext fun c => h' _ (by have := c.2; unfold pairsOf at hc ⊢; omega)
  have e2 : ∀ δ, combine (Ext.read τ'₁ i') τ n δ = combine (Ext.read τ'₁ i') τ₁ n δ := fun δ => by
    unfold combine
    rw [Finset.sum_congr rfl fun u hu => by rw [h u (Finset.mem_range.1 hu)]]
  simp only [e1, e2]

/-! ## The covers -/

omit [AddCommGroup S] [Module Fq S] in
/-- The plan makes and takes no dealing and shows at most `m` values along any inputs. -/
def ShowsLe {κ : ℕ} : Plan κ S α → ℕ → Prop
  | .deal .., _ => False
  | .show v k, m => v.length ≤ m ∧ ∀ o, ShowsLe (k o) (m - v.length)
  | .echo k, m => ShowsLe k m
  | .take _, _ => False
  | .list _ k, m => ∀ ps, ShowsLe (k ps) m
  | .coin _ k, m => ∀ r, ShowsLe (k r) m
  | .sealed _ k, m => ∀ ps, ShowsLe (k ps) m
  | .pass _, _ => True
  | .stop, _ => True

omit [AddCommGroup S] [Module Fq S] in
theorem ShowsLe.mono {κ : ℕ} {c : Plan κ S α} {m m' : ℕ} (h : ShowsLe c m) (hm : m ≤ m') : ShowsLe c m' := by
  induction c generalizing m m' with
  | deal => exact h
  | «show» v k ih => exact ⟨h.1.trans hm, fun o => ih o (h.2 o) (by omega)⟩
  | echo k ih => exact ih h hm
  | take => exact h
  | list v k ih => exact fun o => ih o (h o) hm
  | coin t k ih => exact fun o => ih o (h o) hm
  | sealed v k ih => exact fun o => ih o (h o) hm
  | pass => trivial
  | stop => trivial

omit [AddCommGroup S] [Module Fq S] in
theorem ShowsLe.run {κ : ℕ} {c : Plan κ S α} {m : ℕ} (h : ShowsLe c m) {W : List (Input κ)} {v : List (Show S)}
    {k : List (Fin κ → Fq) → Plan κ S α} (hW : c.run W = .show v k) : takesIn W = 0 ∧ showCount W + v.length ≤ m := by
  induction W generalizing c m with
  | nil => obtain rfl : c = .show v k := hW; exact ⟨rfl, by simpa [showCount] using h.1⟩
  | cons i W ih =>
    have hW' : (c.after i).run W = .show v k := hW
    have stop : c.after i ≠ .stop := fun e => by rw [e, run_stop] at hW'; cases hW'
    have key : ∀ m', ShowsLe (c.after i) m' → takesIn W = 0 ∧ showCount W + v.length ≤ m' := fun m' h' => ih h' hW'
    cases c <;> cases i <;> simp only [Plan.after] at stop key <;> first
      | exact absurd rfl stop
      | exact h.elim
      | (have := key m h; simpa [takesIn, showCount] using this)
      | (have := key m (h _); simpa [takesIn, showCount] using this)
      | skip
    all_goals
      split_ifs at key stop with ho
      · first
          | (have := key m (h _); simpa [takesIn, showCount] using this)
          | (have := key _ (h.2 _)
             have h1 := h.1
             simp only [takesIn, showCount, List.map_cons, List.sum_cons] at this ⊢
             exact ⟨by simpa using this.1, by omega⟩)
      · exact absurd rfl stop

omit [AddCommGroup S] [Module Fq S] in
theorem ShowsLe.dealings {κ : ℕ} {c : Plan κ S α} {m : ℕ} (h : ShowsLe c m) (W : List (Input κ)) : Hide.dealings c W = [] := by
  induction W generalizing c m with
  | nil => cases c <;> first | rfl | exact h.elim
  | cons i W ih =>
    have hs : Hide.dealings (Plan.stop : Plan κ S α) W = [] := ih (m := 0) trivial
    rw [dealings_cons]
    cases c <;> cases i <;> simp only [Plan.after, Hide.dealAt, List.nil_append] <;> first
      | exact h.elim
      | exact hs
      | exact ih (m := m) h
      | exact ih (m := m) (h _)
      | (split_ifs; exacts [ih (m := m) (h _), hs])
      | (split_ifs; exacts [ih (h.2 _), hs])

theorem showsLe_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    {k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α} (hlo : lo ≤ 1) (hK : 1 ≤ K) {m : ℕ}
    (hk : ∀ i r u v z, ShowsLe (k i r u v z) m) : ShowsLe (fold g pub τ' f K lo a b i len u v z k) (16 * (2 * K - 2 * lo) + m) := by
  have hl : ((List.range' lo (2 * K + 1 - 2 * lo)).filter (· ≠ K)).length = 2 * K - 2 * lo := by
    rw [length_shown (by omega) (by omega)]; omega
  unfold fold coinPlan
  dsimp only
  have e : ∀ (l : List ℕ) (F : ℕ → Fin 16 → Show S), (l.flatMap fun c => List.ofFn (F c)).length = 16 * l.length := by
    intro l F; induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
  refine ⟨by rw [e, hl]; omega, fun o ps r => ?_⟩
  rw [e, hl, Nat.add_sub_cancel_left]
  dsimp only
  split_ifs
  exacts [trivial, hk _ _ _ _ _]

theorem showsLe_folds (τ' : ℕ → S) {last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α} (hl : ∀ i F G H, ShowsLe (last i F G H) 0)
    (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) : ShowsLe (foldsTo g pub τ' last fuel f i len u v z) (showCost fuel len) := by
  induction fuel generalizing f i len u v z with
  | zero => trivial
  | succ fuel ih =>
    unfold foldsTo showCost
    split_ifs
    · exact showsLe_fold g pub _ _ 16 1 _ _ _ _ _ _ _ le_rfl (by omega) fun _ _ _ _ _ => ih _ _ _ _ _ _
    · exact (showsLe_fold g pub _ _ _ 0 _ _ _ _ _ _ _ (by omega) (le_max_right _ _) fun _ _ _ _ _ => hl _ _ _ _).mono (by omega)

/-- **After its take the check shows no more values than it deals covers.** -/
theorem showsLe_body (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (a : α) :
    ShowsLe (body g pub n τ τ' log (.pass a)) (checkCounts g.κ (pairsOf g log)).2 := by
  intro ps γ
  have hl : ∀ i F G H, ShowsLe (lastOpen g n τ τ' i F G H (.pass a)) 0 := fun i F G H δ ps => by
    dsimp only
    split_ifs <;> trivial
  exact (showsLe_folds g pub τ' hl _ _ _ _ _ _ _).mono (showCost_le _ _)
end GyreHelped.Engine.SignLift
