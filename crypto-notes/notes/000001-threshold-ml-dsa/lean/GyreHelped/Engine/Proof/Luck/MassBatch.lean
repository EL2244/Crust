import GyreHelped.Engine.Proof.Luck.Armed
import GyreHelped.Engine.Proof.Luck.MassShape
import GyreHelped.Engine.Proof.PlanMap
import GyreHelped.Engine.Proof.Key.Form
/-! # The bad coins of one batch, tag by tag

Read a batch on held values `S` with a map `ev a` to each helper's point. A coin of the batch is *seen* at a view when the echo before
its opening lies on a fixed path `Y` (an honest helper's view) and the list after that echo goes through every honest helper's
values (`CoinSeen`). Then each tag has one input with the coins struck out (`CoinSeen.hashed_eq`), one view for the joining coin and the
folds' coins, and for the degree test's coin one combination, whatever the last fold's coin. So the bad values of all seen coins of
one tag number at most `cap n t` (`card_le_cap`), and these caps add up to `2^24 + 256` (`tsum_cap`). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial
open scoped ENNReal

variable {p : Setup}

/-! ## Lists through the honest helpers' values -/

theorem pts_eval {M : ℕ} (hM : Injective (helperPt : Fin M → Fq)) (v : Fin M → Fq) (c : Fin M) :
    (throughPts v).eval (helperPt c) = v c := by
  unfold throughPts
  rw [Polynomial.eval_finset_sum, Finset.sum_eq_single c]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun b hb => inv_mul_cancel₀ (sub_ne_zero.2 fun e => (Finset.mem_erase.1 hb).1 (hM e).symm)]
    simp
  · intro a _ hac
    have : (∏ b ∈ univ.erase a, (X - C (helperPt b))).eval (helperPt c) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hac, Finset.mem_univ c⟩) (by simp)
    rw [Polynomial.eval_mul, this, mul_zero]
  · simp
theorem pts_natDegree_lt {M : ℕ} (hM : 0 < M) (v : Fin M → Fq) : (throughPts v).natDegree < M := by
  unfold throughPts
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun a _ => ?_) (by omega)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have h1 : ∀ b ∈ (univ : Finset (Fin M)).erase a, (X - C (helperPt b)).natDegree ≤ 1 :=
    fun b _ => Polynomial.natDegree_X_sub_C_le _
  refine (Finset.sum_le_sum h1).trans ?_
  simp [Finset.card_erase_of_mem]
theorem pts_natDegree_le {M : ℕ} (hM : Injective (helperPt : Fin M → Fq)) {d : ℕ} (hd : d < M) {v : Fin M → Fq}
    (h : FitsOn univ d v) : (throughPts v).natDegree ≤ d := by
  obtain ⟨P, hP, hv⟩ := h
  have e : throughPts v = P := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hM
    (fun c => by rw [pts_eval hM, hv c (mem_univ c)])
    (by rw [Fintype.card_fin]; exact max_lt (pts_natDegree_lt (by omega) v) (by omega))
  exact e ▸ hP
theorem eq_on_honest (hp : p.Ok) {P Q : Fq[X]} (hP : P.natDegree < #p.honest) (hQ : Q.natDegree < #p.honest)
    (h : ∀ a, a ∉ p.Ch → P.eval (helperPt a) = Q.eval (helperPt a)) : P = Q := by
  rw [← honestPoly_eval_self hp hP, ← honestPoly_eval_self hp hQ]
  exact honestPoly_congr h

theorem honest_exists (hp : p.Ok) : ∃ b : Fin p.M, b ∉ p.Ch := by
  obtain ⟨b, hb⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hp.D₀_lt_honest)
  exact ⟨b, Setup.mem_honest.1 hb⟩
/-- Lists of degree below the count of honest helpers that go through every honest helper's values are one. -/
theorem through_unique (hp : p.Ok) {d : ℕ} (hd : d < #p.honest) {v : Fin p.M → List (Fq × ℕ)}
    (hv : ∀ b, b ∉ p.Ch → ∀ x ∈ v b, x.2 ≤ d) {ps ps' : List Fq[X]} (h : ∀ b, b ∉ p.Ch → Batch.Through b (v b) ps)
    (h' : ∀ b, b ∉ p.Ch → Batch.Through b (v b) ps') : ps = ps' := by
  obtain ⟨b, hb⟩ := honest_exists hp
  have hl : ps.length = ps'.length := (h b hb).1.trans (h' b hb).1.symm
  refine List.ext_getElem hl fun i hi hi' => ?_
  have hib : i < (v b).length := (h b hb).1 ▸ hi
  have hdeg : ((v b).getD i (0, 0)).2 ≤ d := by
    rw [List.getD_eq_getElem _ _ hib]; exact hv b hb _ (List.getElem_mem hib)
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi']
  refine eq_on_honest hp (lt_of_le_of_lt (((h b hb).2 i hib).1.trans hdeg) hd)
    (lt_of_le_of_lt (((h' b hb).2 i hib).1.trans hdeg) hd) fun a ha => ?_
  have hia : i < (v a).length := (h a ha).1 ▸ hi
  rw [((h a ha).2 i hia).2, ((h' a ha).2 i hia).2]
/-- A list that a helper accepts goes through its values at their degrees. -/
theorem through_of_opens_mass (hp : p.Ok) {b : Fin p.M} {v : List (Fq × ℕ)} {Ls : Fin p.M → List Fq} (h : Opens b v Ls)
    (hv : ∀ x ∈ v, x.2 < p.M) : Batch.Through b v (polysOf p.M v.length Ls) := by
  refine ⟨by simp [polysOf], fun i hi => ?_⟩
  have e : (polysOf p.M v.length Ls).getD i 0 = throughPts fun a => (Ls a).getD i 0 := by
    unfold polysOf
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [e]
  constructor
  · refine pts_natDegree_le hp.helperPt_injective ?_ (h.2.2 i hi)
    rw [List.getD_eq_getElem _ _ hi]; exact hv _ (List.getElem_mem hi)
  · rw [pts_eval hp.helperPt_injective, h.2.1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases v[i]? with _ | ⟨a, d⟩ <;> simp

/-- The vectors of points that fit degree `d` on the helpers `J`. -/
def fitSub {M : ℕ} (J : Finset (Fin M)) (d : ℕ) : Submodule Fq (Fin M → Fq) where
  carrier := {v | FitsOn J d v}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := fun ⟨P, hP, hv⟩ ⟨Q, hQ, hw⟩ => ⟨P + Q, (natDegree_add_le _ _).trans (max_le hP hQ), fun j hj => by
    simp [hv j hj, hw j hj]⟩
  smul_mem' := fun c _ ⟨P, hP, hv⟩ => ⟨c • P, (natDegree_smul_le _ _).trans hP, fun j hj => by simp [hv j hj]⟩
theorem fitsOn_congr {M : ℕ} {J : Finset (Fin M)} {d : ℕ} {v w : Fin M → Fq} (h : ∀ j ∈ J, v j = w j) (hv : FitsOn J d v) :
    FitsOn J d w := let ⟨P, hP, e⟩ := hv; ⟨P, hP, fun j hj => (e j hj).trans (h j hj)⟩

/-! ## The caps -/

/-- The most bad values of the coins of one tag, in a batch with `n` random sharings. -/
def cap (n : ℕ) : Tag → ℕ
  | .coin 0 => 2 ^ 24 - n
  | .coin (j + 1) => if j < 8 then 32 else 0
  | .degree => min n (2 ^ 24)
  | .form => 0
theorem tsum_cap (n : ℕ) : ∑' t, (cap n t : ℝ≥0∞) ≤ 2 ^ 24 + 256 := by
  rw [tsum_eq_sum (s := insert Tag.degree ((range 9).image Tag.coin)) fun t ht => by
    rcases t with (_ | j) | _ | _
    · simp at ht
    · have : ¬ j < 8 := fun h => ht (by simp; omega)
      simp [cap, this]
    · simp at ht
    · simp [cap]]
  rw [sum_insert (by simp), sum_image fun _ _ _ _ h => Tag.coin.inj h]
  have h1 : ∑ j ∈ range 9, cap n (.coin j) = 8 * 32 + (2 ^ 24 - n) := by
    have e : ∑ j ∈ range 8, cap n (.coin (j + 1)) = ∑ _j ∈ range 8, 32 := sum_congr rfl fun j hj => if_pos (mem_range.1 hj)
    rw [sum_range_succ', e, sum_const, card_range]
    rfl
  have h2 : cap n .degree + ∑ j ∈ range 9, cap n (.coin j) ≤ 2 ^ 24 + 256 := by
    rw [h1, show cap n .degree = min n (2 ^ 24) from rfl]; omega
  rw [← Nat.cast_sum, ← Nat.cast_add]
  exact_mod_cast h2

/-! ## Seen coins -/

section Seen
variable {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry}

/-- The plan `P` stands at a coin of the tag `t` at the view `V`, the echo before the last opening in `V` lies on the path `Y`, and the
list after it goes through every honest helper's values, read by `ev`. -/
def CoinSeen (P : Plan g.κ S α) (ev : Fin p.M → S →ₗ[Fq] Fq) (Y V : List (Input g.κ)) (t : Tag) : Prop :=
  (∃ k, P.run V = .coin t k) ∧ ∀ V₀ ps Z, V = V₀ ++ [.echoed, .listed ps] ++ Z → Cut V₀ → (∀ e ∈ Z, ¬ Free e) →
    V₀ <+: Y ∧ ∀ v k, P.run (V₀ ++ [.echoed]) = .list v k → ∀ b, b ∉ p.Ch → Batch.Through b (v.map (Prod.map (ev b) id)) ps

/-- The opening of a coin on the path. -/
structure Opened (P : Plan g.κ S α) (ev : Fin p.M → S →ₗ[Fq] Fq) (Y V₀ : List (Input g.κ)) (v : List (S × ℕ)) (ps : List Fq[X])
    (j : ℕ) (K : Ext Fq → Plan g.κ S α) : Prop where
  cut : Cut V₀
  pre : V₀ <+: Y
  run : P.run V₀ = .echo (.list v fun _ => .coin (.coin j) K)
  len : ps.length = v.length
  coins : coinsIn V₀ = j
  thru : ∀ b, b ∉ p.Ch → Batch.Through b (v.map (Prod.map (ev b) id)) ps
/-- The coin at `V` is the opened coin, or the degree test's coin after it. -/
def After (n : ℕ) (τ τ' : ℕ → S) (V₀ : List (Input g.κ)) (ps : List Fq[X]) (j : ℕ) (K : Ext Fq → Plan g.κ S α)
    (V : List (Input g.κ)) (t : Tag) : Prop :=
  (t = .coin j ∧ j ≤ 8 ∧ V = V₀ ++ [.echoed, .listed ps] ∧ (j = 0 → showCount V₀ + n ≤ 2 ^ 24)) ∨
    (t = .degree ∧ (∃ ρ, V = V₀ ++ [.echoed, .listed ps, .coin ρ, .echoed]) ∧
      ∃ i a, ∀ r, K r = .stop ∨ ∃ F G H, K r = lastOpen g n τ τ' i F G H (.pass a))

variable {pub : (Fin g.κ → Fq) →ₗ[Fq] S} {n nC : ℕ} {τ τ' : ℕ → S} {c : Circ g.κ S α} {ev : Fin p.M → S →ₗ[Fq] Fq}
  {Y V V' : List (Input g.κ)} {t : Tag}

theorem CoinSeen.opened (h : CoinSeen (batch g pub n nC τ τ' c) ev Y V t) : n ≤ 2 ^ 24 ∧
    ∃ V₀ v ps j K, Opened (batch g pub n nC τ τ' c) ev Y V₀ v ps j K ∧ After n τ τ' V₀ ps j K V t := by
  obtain ⟨⟨k, hk⟩, h2⟩ := h
  obtain ⟨hn, V₀, v, ps, j, K, hcut, hrun, hlen, hc, hcase⟩ := batch_coinAt g pub n τ τ' nC c hk
  have hl : (batch g pub n nC τ τ' c).run (V₀ ++ [.echoed]) = .list v fun _ => .coin (.coin j) K := by
    rw [run_snoc, hrun]; rfl
  have : V₀ <+: Y ∧ ∀ v k, (batch g pub n nC τ τ' c).run (V₀ ++ [.echoed]) = .list v k → ∀ b, b ∉ p.Ch →
      Batch.Through b (v.map (Prod.map (ev b) id)) ps := by
    rcases hcase with ⟨-, -, hV, -⟩ | ⟨-, ⟨ρ, hV⟩, -⟩
    · exact h2 V₀ ps [] (by simp [hV]) hcut (by simp)
    · exact h2 V₀ ps [.coin ρ, .echoed] (by simp [hV]) hcut (by simp [Free])
  exact ⟨hn, V₀, v, ps, j, K, ⟨hcut, this.1, hrun, hlen, hc, this.2 _ _ hl⟩, hcase⟩

theorem Opened.unique (hp : p.Ok) (hD : g.D₀ < #p.honest) {V₀ V₀' : List (Input g.κ)} {v v' : List (S × ℕ)}
    {ps ps' : List Fq[X]} {j j' : ℕ} {K K' : Ext Fq → Plan g.κ S α} (h : Opened (batch g pub n nC τ τ' c) ev Y V₀ v ps j K)
    (a : After n τ τ' V₀ ps j K V t) (h' : Opened (batch g pub n nC τ τ' c) ev Y V₀' v' ps' j' K')
    (a' : After n τ τ' V₀' ps' j' K' V' t) : V₀ = V₀' ∧ ps = ps' ∧ j = j' ∧ K = K' := by
  have ne : (batch g pub n nC τ τ' c).run V₀ ≠ .stop := by rw [h.run]; simp
  have ne' : (batch g pub n nC τ τ' c).run V₀' ≠ .stop := by rw [h'.run]; simp
  have e : V₀ = V₀' := by
    rcases a with ⟨rfl, -⟩ | ⟨rfl, -, i, x, hK⟩ <;> rcases a' with ⟨ht, -⟩ | ⟨ht, -, i', x', hK'⟩
    · obtain rfl := Tag.coin.inj ht
      rcases List.prefix_or_prefix_of_prefix h.pre h'.pre with hv | hv
      · exact opening_eq_of_coins h.run hv h'.cut ne' (h.coins.trans h'.coins.symm)
      · exact (opening_eq_of_coins h'.run hv h.cut ne (h'.coins.trans h.coins.symm)).symm
    · cases ht
    · cases ht
    · have pl : ∀ r, Plain (K r) := fun r => by
        rcases hK r with e | ⟨F, G, H, e⟩ <;> rw [e]; exacts [trivial, plain_lastOpen g n τ τ' i F G H x]
      have pl' : ∀ r, Plain (K' r) := fun r => by
        rcases hK' r with e | ⟨F, G, H, e⟩ <;> rw [e]; exacts [trivial, plain_lastOpen g n τ τ' i' F G H x']
      rcases List.prefix_or_prefix_of_prefix h.pre h'.pre with hv | hv
      · exact opening_eq_of_plain h.run pl hv h'.cut ne'
      · exact (opening_eq_of_plain h'.run pl' hv h.cut ne).symm
  subst e
  have e2 := h.run.symm.trans h'.run
  obtain ⟨rfl, e3⟩ := Plan.list.inj (Plan.echo.inj e2)
  obtain ⟨e4, e5⟩ := Plan.coin.inj (congrFun e3 [])
  refine ⟨rfl, through_unique hp hD (v := fun b => v.map (Prod.map (ev b) id)) (fun b _ x hx => ?_) h.thru h'.thru,
    Tag.coin.inj e4, e5⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hl : (batch g pub n nC τ τ' c).run (V₀ ++ [.echoed]) = .list v fun _ => .coin (.coin j) K := by
    rw [run_snoc, h.run]; rfl
  exact (Shape.batch_list_degree g pub n nC τ τ' c hl y hy).le

/-- Seen coins of one tag have one input with the coins struck out. -/
theorem CoinSeen.hashed_eq (hp : p.Ok) (hD : g.D₀ < #p.honest) (h : CoinSeen (batch g pub n nC τ τ' c) ev Y V t)
    (h' : CoinSeen (batch g pub n nC τ τ' c) ev Y V' t) : Input.hashed V = Input.hashed V' := by
  obtain ⟨-, V₀, v, ps, j, K, o, a⟩ := h.opened
  obtain ⟨-, V₀', v', ps', j', K', o', a'⟩ := h'.opened
  obtain ⟨rfl, rfl, rfl, rfl⟩ := o.unique hp hD a o' a'
  rcases a with ⟨rfl, -, rfl, -⟩ | ⟨rfl, ⟨ρ, rfl⟩, -⟩ <;> rcases a' with ⟨ht, -, rfl, -⟩ | ⟨ht, ⟨ρ', rfl⟩, -⟩
  · rfl
  · cases ht
  · cases ht
  · simp [Input.hashed, List.filter_append]

/-- **The bad values of the seen coins of one tag** number at most its cap, for sets `snd` within the budgets of the check's
soundness and the degree test's set `degreeBad` on the honest helpers' points. -/
theorem card_le_cap (hC : Check.Combination) (hp : p.Ok) (hD : g.D₀ < #p.honest) (snd : List (Input g.κ) → Finset (Ext Fq))
    (hs : ∀ V t, CoinSeen (batch g pub n nC τ τ' c) ev Y V t → #(snd V) ≤ ((batch g pub n nC τ τ' c).run V).budget (showCount V))
    (pts : Fin p.M → ℕ → Fq) (hpts : ∀ a, a ∉ p.Ch → ∀ u, pts a u = ev a (τ u))
    (tst : List (Input g.κ) → Ext Fq → Fin p.M → List Fq)
    (ht : ∀ V δ v k, CoinSeen (batch g pub n nC τ τ' c) ev Y V .degree → (batch g pub n nC τ τ' c).run (V ++ [.coin δ]) = .list v k →
      ∀ a, a ∉ p.Ch → tst V δ a = v.map fun x => ev a x.1) (t : Tag) :
    {r | ∃ V, CoinSeen (batch g pub n nC τ τ' c) ev Y V t ∧
      r ∈ snd V ∪ if t = .degree then degreeBad g.D₀ n pts (tst V) else ∅}.ncard ≤ cap n t := by
  by_cases hex : ∃ V₁, CoinSeen (batch g pub n nC τ τ' c) ev Y V₁ t
  swap
  · refine le_of_eq_of_le ((congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)) (Nat.zero_le _)
    rintro r ⟨V, hV, -⟩; exact hex ⟨V, hV⟩
  obtain ⟨V₁, h₁⟩ := hex
  obtain ⟨hn, V₀, v, ps, j, K, o, a⟩ := h₁.opened
  rcases id a with ⟨rfl, hj, rfl, hsh⟩ | ⟨rfl, -, i, x, hK⟩
  · refine (Set.ncard_le_ncard (t := ↑(snd (V₀ ++ [.echoed, .listed ps]))) ?_ (Finset.finite_toSet _)).trans ?_
    · rintro r ⟨V, hV, hr⟩
      obtain ⟨-, V₀', v', ps', j', K', o', a'⟩ := hV.opened
      obtain ⟨rfl, rfl, rfl, rfl⟩ := o.unique hp hD a o' a'
      rcases a' with ⟨-, -, rfl, -⟩ | ⟨e, -⟩
      · simpa using hr
      · cases e
    · rw [Set.ncard_coe_finset]
      refine (hs _ _ h₁).trans ?_
      obtain ⟨k, hk⟩ := h₁.1
      rw [hk]
      rcases j with _ | j
      · have : showCount (V₀ ++ [.echoed, .listed ps]) = showCount V₀ := by simp [showCount]
        have := hsh rfl
        show showCount _ ≤ 2 ^ 24 - n
        omega
      · show 32 ≤ if j < 8 then 32 else 0
        rw [if_pos (by omega)]
  · let W : Submodule Fq S := (fitSub p.honest g.D₀).comap (LinearMap.pi ev)
    let D : Finset (Ext Fq) := if ∃ u < n, τ u ∉ W then univ.filter fun δ => ∀ k, combine (Ext.read τ' i) τ n δ k ∈ W else ∅
    refine (Set.ncard_le_ncard (t := ↑D) ?_ (Finset.finite_toSet _)).trans ?_
    · rintro r ⟨V, hV, hr⟩
      obtain ⟨-, V₀', v', ps', j', K', o', a'⟩ := hV.opened
      obtain ⟨rfl, rfl, rfl, rfl⟩ := o.unique hp hD a o' a'
      obtain ⟨k, hk⟩ := hV.1
      have h0 : snd V = ∅ := card_eq_zero.1 (Nat.le_zero.1 ((hs _ _ hV).trans (by rw [hk]; rfl)))
      rw [h0, empty_union, if_pos rfl] at hr
      rcases a' with ⟨e, -⟩ | ⟨-, ⟨ρ, hVe⟩, -⟩
      · cases e
      have hK0 : (batch g pub n nC τ τ' c).run (V₀ ++ [.echoed] ++ [.listed ps] ++ [.coin ρ]) = K ρ := by
        rw [run_snoc, run_snoc, run_snoc, o.run]; exact after_opening o.len ρ
      have hVe' : V = V₀ ++ [.echoed] ++ [.listed ps] ++ [.coin ρ] ++ [.echoed] := by simp [hVe]
      rcases hK ρ with e | ⟨F, G, H, e⟩
      · rw [hVe', run_snoc, hK0, e] at hk; cases hk
      have hl : ∃ k', (batch g pub n nC τ τ' c).run (V ++ [.coin r]) = .list
          ((List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn (combine (Ext.read τ' i) τ n r)).map (·, g.D₀)) k' := by
        rw [hVe', run_snoc, run_snoc, hK0, e]; exact ⟨_, rfl⟩
      obtain ⟨k', hl⟩ := hl
      unfold degreeBad at hr
      split_ifs at hr with hm
      · obtain ⟨u, hu, hm⟩ := hm
        have hm' : τ u ∉ W := fun hw => hm (fitsOn_congr (fun a ha => (hpts a (Setup.mem_honest.1 ha) u).symm) hw)
        simp only [D, if_pos (⟨u, hu, hm'⟩ : ∃ u < n, τ u ∉ W), coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
        intro kk
        simp only [mem_filter, mem_univ, true_and] at hr
        refine fitsOn_congr (fun a ha => ?_) (hr kk kk.2)
        rw [ht V r _ _ hV hl a (Setup.mem_honest.1 ha), List.map_map, ← List.map_drop,
          List.drop_left' (by simp only [List.length_append, List.length_ofFn]),
          List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_ofFn]; exact kk.2)]
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp]
        rfl
      · simp at hr
    · rw [Set.ncard_coe_finset]
      show #D ≤ min n (2 ^ 24)
      rw [min_eq_left hn]
      simp only [D]
      split_ifs with hm
      · exact Key.combination_sub hC W _ τ n (.inl hm)
      · simp
end Seen
end GyreHelped.Engine.Luck
