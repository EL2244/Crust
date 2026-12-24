import Ml87.Glaze.Centred.Game.Proof.Honest.PoolRun
-- A copy of `Glaze.Centred.Game.Proof.Engine.SignsLined` at the constants of ML-DSA-87.
/-! # The honest run on stored coins: steps 2 to 7 of the pool -/
noncomputable section
namespace Glaze.Game.OnEngine.Stored
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Game.Run
open Finset hiding image pi
variable {Γ : Setting} {g : Table₂ Γ} {δ : Party Γ.ρ → Score} {step : Steps Γ} {J : Job Γ} {σ Z : Type}
  {H : (x : Act (pooled step)) → σ → PMF (x.Ans × σ)} (D : Hall g J H Z) {s : σ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32}

/-- **Steps 2 to 7 of the pool**, after a first round with the replies `r`, for all shares that sum to the values `x`. -/
theorem lead_summed (hs : Trusts step (∑ i ∈ J.S, δ i = 0)) {E : ℤ} (hD : ∑ i ∈ J.S, δ i = E) {pub} {Rel : Option Sig × σ → Option Sig → Prop}
    {x : Fin J.B.size → Coin} {a : J.S → Draw J} {r : Party Γ.ρ → Option (Said₂ Γ)} {bound : J.S → Prop} {lines} {coins : Party Γ.ρ → ℕ → Coin}
    (hc : ∀ n : Fin J.B.size, ∑ i ∈ J.S, coins i n = x n + (∑ i ∈ J.S, δ i, 0)) (hI : D.I s)
    (sound : ∀ n, Sound (x n)) (h : ∀ i : J.S, ∃ y, r i = some y ∧ Entered g J k d K (coins i) i (a i) y (D.st s i) (bound i))
    (said : ∀ i : J.S, (r i).bind lineOf = some (lines i))
    (accept : (∀ i, bound i) → ∀ s x i, ∀ l : J.S, D.L s x i (.inr (.accept (J.id, l, (a l).2.1))) (D.z i) = .pure ((), D.z i))
    (blocks : (∀ i, bound i) → ∀ s p, let P := planAt g J k d K coins a; D.I s → Ready g J P p →
      (∀ i : J.S, At J P i 0 .fresh (D.st s i).1 ∧ (D.st s i).2 J.id = some (p i) ∧ (p i).own.1 = (a i).2.1 ∧ (p i).coins = coins i) →
      Cpl Rel (lawWith H (Job.blocks₂ J pub) s) (blocksLaw g.low J P (List.range J.B.blocks))) :
    Cpl Rel (lawWith H (Job.lined J pub lines).run s) (afterDraws J k d g E x a) := by
  obtain ⟨a, rfl⟩ : ∃ a' : Party Γ.ρ → Draw J, a = fun i : J.S => a' i :=
    ⟨fun i => if h : i ∈ J.S then a ⟨i, h⟩ else Classical.arbitrary _, funext fun i => by simp⟩
  choose y e h using h
  have fits (i : J.S) (n) : ((a i).1 n).1.Fits := not_not.1 fun no => by
    have := said i
    rw [show r i = _ from e i, (if_neg fun all => no (all n)).mp (h i)] at this; cases this
  replace h (i) (hi : i ∈ J.S) := (if_pos (fits ⟨i, hi⟩)).mp (h ⟨i, hi⟩)
  replace said (i) (hi : i ∈ J.S) : lines i = (first g J (coins i) i (a i)).own := by
    have := said ⟨i, hi⟩
    rw [show r _ = _ from e _, (h i hi).1] at this; exact (Option.some.inj this).symm
  replace accept := accept fun i => (h i i.2).2.2.2.2.2
  replace blocks := blocks fun i => (h i i.2).2.2.2.2.2
  have entry := planAt_entry (g := g) (k := k) (d := d) (K := K) (coins := coins) (a := fun i : J.S => a i)
  rw [afterDraws, if_pos fits, show (fun n => (x n).1 + E) = fun n : Fin _ => ∑ j ∈ J.S, (coins j n).1 from funext fun n => by
    rw [← Prod.fst_sum, hc, hD]; rfl, ← blocksLaw_tail J k d g.low K (seedAt J k g fun i => a i) _ _
      (fun i => g.G (.tossOut (seedAt J k g fun i => a i) i 0)) fun n i => (coins i n).1]
  unfold planAt at entry blocks
  generalize ht : seedAt J k g (fun i => a i) = t at entry blocks
  let P := planOf J k d K t (fun i => (a i).1) (fun n i => g.G (.tossOut t i n)) (fun i => g.G (.tossOut t i 0)) fun n i => (coins i n).1
  have has (i) (hi : i ∈ J.S) : Has J P i (first g J (coins i) i (a i)) (D.st s i) := let ⟨_, s, l, p, q, _⟩ := h i hi
    ⟨⟨s.pub, s.approved, s.key, s.pair, fun n hn => (l n).trans (entry ⟨i, hi⟩ hn)⟩, p, q⟩
  clear h e y fits
  rw [Job.lined]
  -- Pool2 and Pool3
  refine lead_sure hs D hI (by rfl) has (fun i hi => next_two rfl (said i hi) fun l hl => by rw [said l hl]; exact accept s _ i ⟨l, hl⟩)
    (fun _ => rfl) fun secrets s hI hsec has => ?_
  have seed (i) : tossed₂ g (trOf g P.k) J.id { first g J (coins i) i (a i) with step := 2, lines } secrets = t :=
    ht ▸ congrArg (fun l => g.G (.toss _ _ _ l)) (funext fun l => by
      by_cases hl : l ∈ J.S
      · simp only [onSet, first, hl, if_true, dif_pos, said l hl, hsec l hl]
      · simp only [onSet, first, hl, if_false, dif_neg, not_false_eq_true])
  refine lead_sure hs D hI (by rfl) has (fun i hi => (next_three rfl fun l hl => by
    rw [hsec l hl]; exact congrArg (·.2.1) (said l hl).symm).trans (by rw [seed])) (fun _ => rfl) fun shares s hI hsh has => ?_
  dsimp only [first] at has hsh
  generalize g.G (.link t) = lam at hsh has
  generalize hlk : ∑ i ∈ J.S, shares i = links
  replace hlk (n) (hn : n < J.B.size) : links n = ∑ i ∈ J.S, (coins i n).link lam := by
    rw [← hlk, Finset.sum_apply]
    exact sum_congr rfl fun i hi => by simp [hsh i hi, hn]
  -- Pool4 to Pool6
  refine lead_sure hs D hI (by rfl) has (fun i hi => by rw [Round.next, if_pos rfl]; rfl) (fun _ => rfl) fun checks s hI hch has => ?_
  dsimp only at has hch
  refine lead_middle hs D hI (by rfl) has (fun i hi => next_five rfl fun l hl => by rw [hch l hl]; exact congrArg (·.2.2) (said l hl).symm)
    (fun _ _ => rfl) fun commits s salt hI hcm has => ?_
  dsimp only at has hcm
  refine lead_sure hs D hI (by rfl) has (fun i hi => by rw [Round.next, if_pos ⟨rfl, hcm i hi⟩]; rfl) (fun _ => rfl) fun o s hI ho has => ?_
  dsimp only at has ho
  have zero (hz : ∑ i ∈ J.S, δ i = 0) : ∑ l ∈ J.S, (o l).1 = 0 := by
    rw [sum_congr rfl fun l hl => congrArg Prod.fst (ho l hl)]
    simp only [shareOf, sum_add_distrib, pairOf, Round.size]
    rw [sum_pads J.S fun a b => g.G (.checkPad (P.K a b) J.id _ a b), add_zero]
    change ∑ x ∈ J.S, ∑ n : Fin J.B.size, (coins x n).check lam (links n) _ = 0
    rw [sum_comm]
    refine sum_eq_zero fun n _ => ?_
    rw [hlk n n.2]; exact sum_check _ _ _ _ (by rw [hc, hz, ← Prod.zero_eq_mk, add_zero]; exact sound n)
  obtain ⟨p, hp⟩ : ∃ p : Party Γ.ρ → Round Γ, ∀ i ∈ J.S, Has J P i (p i) (D.st s i) ∧ (p i).step = 6 ∧ (p i).set = J.S ∧ (p i).seed = t ∧ (p i).order = J.B ∧
      (p i).commits = commits ∧ (p i).coins = coins i ∧ (p i).own.1 = (a i).2.1 ∧ (p i).lines = lines ∧ (p i).lam = lam ∧ (p i).links = links :=
    ⟨_, fun i hi => ⟨has i hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  clear has
  -- Pool7
  refine lead_still D hI nofun (Post := fun i _ s => At J P i 0 .fresh s.1 ∧ s.2 J.id = some { p i with step := 7 }) (fun i hi => ?_)
    fun _ s hI has => ?_
  · obtain ⟨⟨held, pool, has⟩, six, set, seed, -, cms, -⟩ := hp i hi
    rw [move_seven hs has pool (next_seven six fun l hl => by rw [cms, ho l (set ▸ hl), hcm l (set ▸ hl)])
      (fun hz => if_pos (set ▸ zero hz)) (by dsimp only; split_ifs <;> simp)]
    exact Coupled.pure ⟨⟨(), rfl, ⟨⟨held.pub, held.approved, held.key, held.pair, held.listed⟩, fun _ => .fresh, by simp [seed, P, planOf],
      rfl, fun _ _ => rfl⟩, by simp⟩, rfl⟩
  choose! _ _ set seed order _ coin own line lam' link using hp
  exact blocks s (fun i => { p i with step := 7 }) hI ⟨set, order, fun i hi n hn => by rw [seed i hi]; simp [planOf, numbered, hn],
    fun i hi n hn => by simp [planOf, numbered, hn, coin i hi],
    fun i hi j hj => ⟨(seed i hi).trans (seed j hj).symm, (lam' i hi).trans (lam' j hj).symm, by
      dsimp only; rw [line i hi, own j hj, said j hj]; rfl⟩,
    fun i hi n hn => by dsimp only; rw [link i hi, hlk n hn]; exact sum_congr rfl fun j hj => by rw [coin j hj, lam' j hj]⟩
    fun i => ⟨(has i i.2).1, (has i i.2).2, own i i.2, coin i i.2⟩

end Glaze.Game.OnEngine.Stored
