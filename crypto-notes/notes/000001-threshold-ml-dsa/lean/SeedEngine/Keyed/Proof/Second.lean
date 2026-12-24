import SeedEngine.Keyed.Statement.Second
import SeedEngine.Keyed.Proof.Top
/-! Two sets for the proof in one game. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal

theorem furtherSet : FurtherSet := by
  intro G _ hC hN
  have hp : #G.plus.1 = G.f := G.plus.2
  have hc : #G.corrupt ≤ G.f := hp ▸ card_le_card hC
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (s := univ \ G.plus.1) (n := G.f - #G.corrupt) (by rw [card_univ_sdiff, hp]; omega)
  have dj : Disjoint G.corrupt B := disjoint_left.2 fun x hx hb' => (mem_sdiff.1 (hB hb')).2 (hC hx)
  have e : (G.corrupt ∪ B) ∩ G.plus.1 = G.corrupt := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨a, b⟩ => a.resolve_right fun h => (mem_sdiff.1 (hB h)).2 b, fun h => ⟨.inl h, hC h⟩⟩
  refine ⟨⟨G.corrupt ∪ B, by rw [card_union_of_disjoint dj, hb]; omega⟩, e, fun v hv => ?_⟩
  by_contra! h
  exact hv (e ▸ mem_inter.2 ⟨h.2, h.1⟩)

section Same
variable {G : Setting} (c c' : G.Chosen) (X : G.Profile)

theorem engine_on (x : G.Call) (s : G.Real) (t : G.Table) : @engine G c X x (s.on t) = @engine G c' X x (s.on t) := by
  cases x <;> simp only [engine, @table_on G c, @table_on G c']

theorem asks_same : @asks G c X = @asks G c' X := by
  funext x s
  cases x with
  | start i x priv =>
    have : @engine G c X (.start i x priv) s = @engine G c' X (.start i x priv) s := by
      simp only [engine, Real.table, Table.mix]
    simp only [asks, this]
  | join | verdict | peek => simp only [asks, engine_on c c']
  | reply => simp only [asks]
  | _ => simp only [asks, engine]

theorem exposed_same {K : G.Keying} {α : Type} (S : Finset G.Sets) (F : K.Fn) (A : K.Holder α) :
    @exposed G c K α X S F A = @exposed G c' K α X S F A := by
  have : @opened G c K X S F = @opened G c' K X S F := by
    funext x s
    rcases x with x | _ | _
    · cases x <;> simp only [opened, asks_same c c']
    all_goals rfl
  simp only [exposed, this]

theorem unkeyed_same {K : G.Keying} {α : Type} (S : Finset G.Sets) (F : K.Fn) (A : K.Holder α) :
    @unkeyed G c K α X S F A = @unkeyed G c' K α X S F A := by
  simp only [unkeyed, runOn, exposed_same c c']

theorem perStep_same : @perStep G c = @perStep G c' := by
  have key (U : G.Sets) : ∑ a ∈ hiddenKeys {U}, perKey a = 1 + ∑ a ∈ hiddenKeys (∅ : Finset G.Sets), perKey a := by
    have : hiddenKeys {U} = insert (Sum.inl U) (hiddenKeys (∅ : Finset G.Sets)) := by
      ext a
      rcases a with V | a | B <;> simp [hiddenKeys]
    rw [this, sum_insert (by simp [hiddenKeys])]
    rfl
  simp only [perStep, key]
end Same

theorem sameRun : SameRun := fun _ c c' X _ S F =>
  ⟨fun _ A => ⟨exposed_same c c' X S F A, by simp only [keyed, runOn, exposed_same c c'],
    fun _ => by simp only [partly, runOn, exposed_same c c']⟩, fun _ _ => by simp only [terms, solver, exposed_same c c']⟩

theorem secondChoice : SecondChoice := by
  intro G X hN all c
  obtain ⟨U, e, out⟩ := @furtherSet G c.chosen (@Setting.Ok.within G c.chosen c.ok) hN
  obtain ⟨c', rfl⟩ := all U (e ▸ inter_subset_left)
  refine ⟨c', out, (card_le_card (t := insert (.inl c'.chosen.plus) (hiddenKeys {c.chosen.plus})) fun a => ?_).trans (card_insert_le _ _)⟩
  rcases a with V | a | B <;> simp [hiddenKeys]
  exact Or.symm

section Events
variable {G : Setting} {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α β : Type}

theorem unkeyed_map [G.Chosen] (F : K.Fn) (f : α → β) (A : K.Holder α) : unkeyed X S F (f <$> A) = (unkeyed X S F A).map f := by
  simp only [unkeyed, runOn, exposed, serve_map, Functor.map_map, PMF.map_bind, ← Env.law_map, via_map]

theorem streamed_map (F : K.Fn) (W : Env G.Call (Call.Ans G)) (f : α → β) (A : K.Holder α) :
    streamed S F W (f <$> A) = (streamed S F W A).map f := by
  simp only [streamed, via_map, Env.law_map, PMF.map_bind]

theorem atRandom_map {W : K.Fn → K.Holder α → PMF α} {W' : K.Fn → K.Holder β → PMF β} (f : α → β)
    (h : ∀ F A, W' F (f <$> A) = (W F A).map f) (A : K.Caller α) : atRandom W' (f <$> A) = (atRandom W A).map f := by
  simp only [atRandom, via_map, h, PMF.map_bind]

/-- One of two events, each read in a world of its own. -/
theorem either_le {μ ν ν' : PMF α} {e e' : ℝ} (h : statDist μ ν ≤ e) (h' : statDist μ ν' ≤ e') (E E' : α → Prop) :
    (μ.map (fun a => E a ∨ E' a) True).toReal ≤ (ν.map E True).toReal + (ν'.map E' True).toReal + e + e' := by
  have a := (le_abs_self _).trans ((abs_apply_sub_le (μ.map E) (ν.map E) True).trans ((statDist_map _ _ E).trans h))
  have b := (le_abs_self _).trans ((abs_apply_sub_le (μ.map E') (ν'.map E') True).trans ((statDist_map _ _ E').trans h'))
  have o : (μ.map (fun a => E a ∨ E' a) True).toReal ≤ (μ.map E True).toReal + (μ.map E' True).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
    simp only [← mean_ind_true, mean_map]
    exact mean_ind_or_le μ E E'
  linarith

variable {δ : ℝ} {apart : ℕ} (hK : K.Reads X δ apart) (c : Choice X) {k link : ℕ} (hk : 1 ≤ k)
  (hk' : ∀ r ∈ X.used, k ≤ residues (G.ring r).Λ) (hl : link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked)
include hK hk hk' hl

theorem choice_near (F : K.Fn) (hS : c.chosen.plus ∈ S) {A : K.Holder α} {N : Counts} {m : ℕ} (hN : N.Keeps A)
    (hm : A.Calls (KCall.mark Call.reads) m) :
    statDist (@unkeyed G c.chosen K α X S F A) (streamed S F c.world A) ≤ c.cost N k link m δ apart :=
  letI := c.chosen
  drawn_near (shaped_of_ok c.rules) hK F hS
    (fun B hB => SeedEngine.realizes G c.ok X c.M c.rules k link hk hk' hl α B N hB) hN hm
end Events

theorem twoSetsPartly : TwoSetsPartly := by
  intro G X K δ apart hK c c' k link hk hk' hl F S hS hS' T hT α A E E' N m hN hm B
  have a := (@toStreams G c.chosen X K F S B).2 T hT
  have b := either_le (choice_near hK c hk hk' hl F hS hN hm)
    (unkeyed_same c'.chosen c.chosen X S F A ▸ choice_near hK c' hk hk' hl F hS' hN hm) E E'
  rw [← @unkeyed_map G X K S _ _ c.chosen, ← streamed_map, ← streamed_map] at b
  linarith [le_abs_self (@terms G c.chosen K X S F T B)]

theorem twoSets : TwoSets := by
  intro G X K δ apart hK c c' k link hk hk' hl F S hS hS' α A E E' N m hN hm B
  rw [@keyed_partly G c.chosen]
  exact twoSetsPartly G X K δ apart hK c c' k link hk hk' hl F S hS hS' ∅ (empty_subset _) α A E E' N m hN hm

theorem either_oracle {G : Setting} {X : G.Profile} {K : G.Keying} (c c' : G.Chosen) {S : Finset G.Sets} {α : Type}
    {W W' : Env G.Call (Call.Ans G)} {A : K.Caller α} (E E' : α → Prop) {n : ℕ} (hn : A.Calls Sum.isRight n) {e e' : ℝ}
    (h : ∀ F : K.Fn, statDist (@unkeyed G c K α X S F (A.via (answering fun y : K.Key × K.Label => F y.1 y.2)))
      (streamed S F W (A.via (answering fun y : K.Key × K.Label => F y.1 y.2))) ≤ e)
    (h' : ∀ F : K.Fn, statDist (@unkeyed G c' K α X S F (A.via (answering fun y : K.Key × K.Label => F y.1 y.2)))
      (streamed S F W' (A.via (answering fun y : K.Key × K.Label => F y.1 y.2))) ≤ e') :
    (atRandom (@keyed G c K _ X S) ((fun a => E a ∨ E' a) <$> A) True).toReal ≤
      (atRandom (streamed S · W) (E <$> A) True).toReal + (atRandom (streamed S · W') (E' <$> A) True).toReal +
        e + e' + n / Fintype.card K.Key := by
  let _ := c
  have a := (le_abs_self _).trans ((abs_apply_sub_le _ _ True).trans
    (toStreamsOracle G X K S Prop ((fun a => E a ∨ E' a) <$> A) n hn.map))
  have b := either_le (μ := atRandom (unkeyed X S) A) (ν := atRandom (streamed S · W) A) (ν' := atRandom (streamed S · W') A)
    (statDist_bind_right _ fun F _ => h F) (statDist_bind_right _ fun F _ => unkeyed_same c' c X S F _ ▸ h' F) E E'
  rw [← atRandom_map _ fun F A => unkeyed_map F _ A, ← atRandom_map _ fun F A => streamed_map F _ _ A,
    ← atRandom_map _ fun F A => streamed_map F _ _ A] at b
  linarith

theorem twoSetsOracle : TwoSetsOracle := by
  intro G X K δ apart hK c c' k link hk hk' hl S hS hS' α A E E' N m n hN hm hn
  let _ := c.chosen
  exact either_oracle c.chosen c'.chosen E E' hn (fun F => choice_near hK c hk hk' hl F hS (keeps_left F hN) (calls_left F hm))
    fun F => choice_near hK c' hk hk' hl F hS' (keeps_left F hN) (calls_left F hm)

set_option exponentiation.threshold 600 in
theorem twoSetsAtSize : TwoSetsAtSize := by
  intro G X K δ hK c c' l s r hk S hS hS' α A E E' N m hN cap hm hδ hn
  have one (d : Choice X) (hd : d.chosen.plus ∈ S) (F : K.Fn) :
      statDist (@unkeyed G d.chosen K α X S F (A.via (answering fun y : K.Key × K.Label => F y.1 y.2)))
        (streamed S F d.world (A.via (answering fun y : K.Key × K.Label => F y.1 y.2))) ≤
        1 / 2 ^ 120 + (1 / 2 ^ 129 + (2 ^ 128) ^ 2 / 2 ^ 512) := by
    let _ := d.chosen
    refine (drawn_near (shaped_of_ok d.rules) hK F hd
      (fun B hB => (SeedEngine.atSize G d.ok X d.M d.rules l s r α B N hB cap).le) (keeps_left F hN) (calls_left F hm)).trans ?_
    have c₁ : (N.calls G : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
    have c₂ : (N.calls G : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
    rw [readCost, s.digest, Nat.cast_one, one_mul, Nat.cast_pow 2 512, Nat.cast_ofNat, perStep_same d.chosen c.chosen]
    exact add_le_add le_rfl (add_le_add hδ c₂)
  refine (either_oracle c.chosen c'.chosen E E' hn (one c hS) (one c' hS')).trans_lt ?_
  rw [hk, Nat.cast_pow 2 256, Nat.cast_pow 2 128, Nat.cast_ofNat, add_assoc, add_assoc, add_lt_add_iff_left]
  norm_num

end SeedEngine.Keyed.Proof
