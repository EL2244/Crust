import Selection.Proof.Seeds.HashedCore
import Selection.Proof.Seeds.HashedToy
/-! Part (b): the tree, a simulator and the game with many keys. -/
namespace Selection.Seeds
open Faest Selection.Ratio Core Hashed
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w nb : Nat} {α : Type}

theorem shaped_tree (R : OracleIn O lam s b w) (T : Keyed O lam s 2) (Λ : Keyed O lam s (w + nb)) :
    Hashed.Shaped R T Λ (treeReal T Λ) treeIdeal id id :=
  ⟨fun _ _ _ _ => rfl, treeIdeal, fun t => ⟨coinsOnly_treeIdeal t, fun _ => rfl⟩⟩

theorem tree_core {R : OracleIn O lam s b w} {T : Keyed O lam s 2} {Λ : Keyed O lam s (w + nb)} {labT labΛ}
    {lam' τ D ν₀ ν qp : Nat} {B : TreeAdv O lam s (w + nb)} (hT : ∀ H, Encrypts (R.cipher H) T labT)
    (hΛ : R.Commits Λ labΛ) (sT : Spread labT lam') (sΛ : Spread labΛ lam') (h₀ : 1 ≤ ν₀) (h₁ : 1 ≤ ν)
    (hB : B.Names qp fun t => t.inner.length ≤ τ * D ∧ t.leaves.length ≤ τ ∧ (names b t.leaves).Nodup ∧
      ∀ salt, Apart (labelsOf labT salt t.inner ++ labelsOf labΛ salt t.leaves) ν₀)
    {q : Rat} (hq : R.mean (aim R id id B) ≤ q) :
    Within (R.mean fun f => B.adv f (treeReal T Λ) treeIdeal)
      (bound lam lam' τ D nb ν₀ ν qp (R.cipherCalls (B.play treeIdeal)) + added lam s qp q) := by
  refine hashed_core (labT := labT) (shaped_tree R T Λ) hΛ h₀ h₁ (fun H => all_of_forall (fun _ _ _ _ => hT H) _)
    ((always_iff.1 hB).mono fun r hr => ?_) hq
  rw [List.map_id]
  exact ⟨⟨le_of_spread sT, hr.1, fun t h => (hr.2 t h).1, fun t h => (hr.2 t h).2.1, fun t h => (hr.2 t h).2.2.2,
    fun _ _ _ => sT, sΛ⟩, fun t h => (hr.2 t h).2.2.1⟩

theorem treeHashed : TreeHashed := fun _ _ _ _ _ _ R T Λ _ _ _ _ _ _ _ _ B hT hΛ sT sΛ h₀ h₁ hB =>
  tree_core hT hΛ sT sΛ h₀ h₁ hB (aim_le_all (shaped_tree R T Λ) B)

theorem prfHashed : PrfHashed := by
  intro O lam s b w nb R F lab lam' τ ν₀ ν qp B hF sF hl h₀ h₁ hB
  have h : Hashed.Shaped R .uniform F (prfWorld F) (prfWorld .uniform) chain fun a => (a.1, a.2.outs.map (·.2)) := by
    refine ⟨fun H E q g => ?_, prfWorld .uniform, fun q => ⟨?_, fun g => ?_⟩⟩
    · simp only [prfWorld, treeReal, bind_eq, pure_eq, withFns_bind, withFns_bits, withFns_pure, expect_bind, expect_pure]
      congr 1; funext salt
      simp only [fun k => walk_chain (R.fns H E) .uniform F salt q k fun x => g (salt, x), expect_const]
    · simp only [prfWorld, Keyed.uniform, bind_eq, pure_eq, coinsOnly_bind, coinsOnly_mapList, coinsOnly_pure,
        coinsOnly_bits, coinsOnly_vec]
    · simp only [prfWorld, treeIdeal, uniformOpening, Keyed.uniform, bind_eq, pure_eq, expect_bind, expect_pure,
        expect_const, chain_leaves]
      congr 1; funext salt
      suffices ∀ G : List (Blocks lam (w + nb)) → Rat,
          (mapList (fun _ => (bits lam).bind fun _ => vec (bits lam) (w + nb)) q).expect G =
          (mapList (fun v => (vec (bits lam) (w + nb)).bind fun o => .pure (v, o)) q).expect fun o => G (o.map (·.2)) from
        this fun x => g (salt, x)
      induction q with
      | nil => exact fun _ => rfl
      | cons v q ih => intro G; simp only [mapList, expect_bind, expect_pure, expect_const, ih, List.map_cons]
  refine hashed_core (labT := fun _ _ => .replicate 2 0) h hF h₀ h₁ (fun H => all_of_forall (fun _ t ht h => ?_) _)
    ((always_iff.1 hB).mono fun r hr => ?_) (aim_le_all h B)
  · obtain ⟨l, _, rfl⟩ := List.mem_map.1 ht
    exact absurd (chain_inner l) h
  · have all {P : Paths → Prop} (h : ∀ l ∈ r.1, P (chain l)) : ∀ t ∈ r.1.map chain, P t := fun t ht => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht; exact h l hl
    refine ⟨⟨hl, by simpa using hr.1, all fun l _ => by simp [chain_inner], all fun l h => ?_, all fun l h salt => ?_,
      all fun l _ h => absurd (chain_inner l) h, sF⟩, all fun l h => ?_⟩
    · rw [chain_leaves]; exact (hr.2 l h).1
    · simpa [nodeLabels, chain_inner, chain_leaves, labelsOf] using (hr.2 l h).2.2 salt
    · rw [chain_leaves]; exact (hr.2 l h).2.1

/-! The calls of the signer are not aimed at hidden leaves. -/

variable {R : OracleIn O lam s b w} {P P' : Input lam s b → Bool}

theorem calls_mono (h : ∀ x, P x → P' x) {p : Prog O α} {n : Nat} (hp : p.AtMost (R.calls P') n) :
    p.AtMost (R.calls P) n := by
  induction p generalizing n with
  | pure => trivial
  | unif _ k ih => exact fun i => ih i (hp i)
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 hp
    have : R.calls P q → R.calls P' q := by
      unfold OracleIn.calls; cases R.hashes q <;> simp; exact h _
    refine atMost_query.2 ⟨fun e => h1 (this e), fun r => (ih r (h2 r)).mono ?_⟩
    split <;> split <;> first | omega | simp_all

theorem count_run (f) {p : Prog O α} {n : Nat} (hp : p.AtMost (R.calls P) n) (L M) :
    All (fun r => r.2.countP P ≤ n + M.countP P) (run R f p L M) := by
  induction p generalizing n L M with
  | pure => exact Nat.le_add_left ..
  | unif _ k ih => exact fun i => ih i (hp i) L M
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 hp
    refine (ih _ (h2 (f q)) _ ((R.hashes q).toList ++ M)).mono fun r hr => Nat.le_trans hr ?_
    rw [List.countP_append]
    unfold OracleIn.calls at *
    cases hq : R.hashes q <;> simp only [hq, Option.any, Option.toList, List.countP_singleton] at * <;> grind

theorem opening_fits {m : Nat} (salt : BitVec s) (F : Filled lam m) : TreeFits F.paths (salt, F.opening) := by
  have app (x y : Opening lam m) : (x ++ y).outs = x.outs ++ y.outs ∧ (x ++ y).z = x.z ++ y.z := ⟨rfl, rfl⟩
  induction F <;> simp_all [TreeFits, Filled.opening, Filled.paths, Paths.leaves, Paths.cover]

theorem Salts.inj {vs : List (Session lam s (w + nb))} (hs : Salts vs) {u v} (hu : u ∈ vs) (hv : v ∈ vs)
    (e : u.1 = v.1) : u = v := by
  induction vs with
  | nil => cases hu
  | cons a vs ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hs
    cases hu <;> cases hv
    · rfl
    · exact absurd (List.mem_map.2 ⟨v, ‹_›, e.symm⟩) h1
    · exact absurd (List.mem_map.2 ⟨u, ‹_›, e⟩) h1
    · exact ih h2 ‹_› ‹_›

theorem aimed_closed {vs : List (Session lam s (w + nb))} (hs : Salts vs) {v} (hv : v ∈ vs) (x : Input lam s b)
    (hx : tag x ∈ allTags b vs) : (!isOpen b v.1 v.2.paths x) = true := by
  obtain ⟨u, hu, hx'⟩ := List.mem_flatMap.1 hx
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hx'
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  by_cases h : u.1 = v.1
  · simp [isOpen, ← Salts.inj hs hu hv h, hy]
  · simp [isOpen, ← e1, h]

theorem zkHashed : ZkHashed := by
  intro S lam s b w nb X R sim labT labΛ lam' τ D ν₀ ν qp q'' Dist hf hs hn hT hΛ sT sΛ h₀ h₁ ha hg hsel hsig hD
  have : (R.mean fun f => S.advZk f sim qp Dist) = R.mean fun f => (X.treeAdv qp Dist).adv f (treeReal X.T X.Λ) treeIdeal :=
    congrArg (randomTable lam s b w).expect (funext fun H => expect_congr_on (all_valid lam lam) fun E hE =>
      zkIsTree S lam s _ X _ sim qp Dist (hf H E hE))
  rw [this]
  refine tree_core hT hΛ sT sΛ h₀ h₁ (treeAdv_names X qp Dist fun i => ⟨inner_le (hs i).1 (hs i).2.1, (hs i).2.2.1, hn i, ha i⟩)
    (Rat.le_trans (mean_mono fun f => ?_) (le_of_eq' (mean_const _)))
  have h1 : (show Prog S.O _ from X.treeAdv qp Dist).AtMost (R.calls fun _ => true) 0 :=
    hg.bind (m := 0) fun _ => AtMost.map (n := 0) (by
      exact atMost_vec (a := X.challenge) (n := 0) (((by simpa using atMost_vec (atMost_bits _ 0) _ :
        (vec (bits S.h) S.c).AtMost _ 0).bind (m := 0) fun _ => (hsel _).bind (m := 0) fun _ =>
          (atMost_lift_zero (S := Sig.empty) (fun (q : Empty) => nomatch q) _).map _)) qp) _
  have h2 : All (fun r => ∀ vs : List (Session lam s (w + nb)), Salts vs → vs.map (·.2.paths) = r.1 →
      (r.2 (shownOf vs)).AtMost (R.calls fun x => tag x ∈ allTags b vs) q'') (X.treeAdv qp Dist) := by
    refine all_bind.2 (all_of_forall (fun (pk, key) => all_bind.2 (all_of_forall (fun cs vs hv hl => ?_) _)) _)
    refine ((atMost_mapList (n := 0) fun x hx => ?_).bind_on (all_mapList_length _ _) fun l hl' =>
      calls_mono (fun _ _ => rfl) (hD pk l ?_)).mono (by omega)
    · obtain ⟨v, hm, e⟩ := List.mem_map.1 (List.of_mem_zip hx).2
      refine AtMost.map ?_ _
      obtain ⟨c, _, ec⟩ := List.mem_map.1 (hl ▸ List.mem_map_of_mem hm : v.2.paths ∈ cs.toList.map _)
      replace ec : X.paths c.2.2 = v.2.paths := ec
      rw [← e]
      exact calls_mono (fun y hy => ec ▸ aimed_closed hv hm y (of_decide_eq_true hy))
        (hsig _ _ _ c.2.2 _ (ec ▸ opening_fits v.1 v.2))
    · have := congrArg List.length hl
      simp at this; simp [hl', shownOf, this]
  refine expect_le_on ((count_run f h1 [] []).and (all_run R f h2 [] [])) fun r hr =>
    expect_le_on (drawAll_has_paths _) fun vs hv => ?_
  by_cases hS : Salts vs
  · have hM : r.2 = [] := by simpa using hr.1
    rw [List.map_id, hM]
    refine expect_le_on (count_run f (hr.2 vs hS (by simpa using hv)) _ []) fun a ha => ?_
    show ind (Salts vs) * _ ≤ _
    rw [ind_true hS, Rat.one_mul]
    refine Rat.natCast_le_natCast.2 (Nat.le_trans (Sdith.length_eraseDups_le fun _ h => h) ?_)
    simpa [List.countP_eq_length_filter] using ha
  · refine expect_le _ fun a => ?_
    show ind (Salts vs) * _ ≤ _
    rw [ind_false hS, Rat.zero_mul]; exact Rat.natCast_nonneg

end Selection.Seeds
