import Nunatak.Engine.Proof.Check.FsStep
import Nunatak.Engine.Proof.Check.Hides
/-! # Fiat-Shamir: the bound for one new entry -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

section Means
variable {α : Type} [Fintype α] [Nonempty α]

/-- A uniform value falls in a set with chance at most the set's size over the size of the type. -/
theorem mean_unif_mem (S : Set α) : mean (unif α) (fun a => ind (a ∈ S)) ≤ (S.encard : ℝ≥0∞) / Fintype.card α := by
  by_cases h : S.encard = ⊤
  · rw [h, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]; exact le_top
  · have hk : S.encard = ((S.encard.toNat : ℕ) : ℕ∞) := (ENat.coe_toNat h).symm
    refine (mean_unif_set S S.encard.toNat hk.le).trans (le_of_eq ?_)
    rw [hk, ENat.toENNReal_coe, ENat.toNat_coe]

theorem mean_coin_mem {E : Type} [Field E] [Fintype E] (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16)))
    (hE : 2 ^ 16 < Fintype.card E) (S : Set E) :
    mean (coin nd) (fun a => ind (a ∈ S)) ≤ (S.encard : ℝ≥0∞) / (Fintype.card E - 2 ^ 16 : ℕ) := by
  by_cases h : S.encard = ⊤
  · rw [h, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]; exact le_top
  · have hk : S.encard = ((S.encard.toNat : ℕ) : ℕ∞) := (ENat.coe_toNat h).symm
    refine (mean_coin_le nd hnd hE S S.encard.toNat hk.le).trans (le_of_eq ?_)
    rw [hk, ENat.toENNReal_coe, ENat.toNat_coe]

end Means

section OneEntry
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- The table with a new digest. -/
def updDig {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (y : X ⊕ (ℕ → E)) (d : Dg) : Tab (FsAns X E Dg nr) :=
  update T (FsCall.dig y) (some d)

/-- The table with a new coin answer. -/
def updCoin {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (gs : List Dg) (cs : List E) (a : (Fin nr → E) × E) :
    Tab (FsAns X E Dg nr) :=
  update T (FsCall.coin gs cs) (some a)

/-- A new digest makes the table bad with chance at most twice its size over the count of digests. -/
theorem dig_step (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (T : Tab (FsAns X E Dg pr.length))
    (y : X ⊕ (ℕ → E)) (hy : digAt T y = none) :
    mean (unif Dg) (fun d => ind (Bad φ nd pr inst (updDig T y d))) ≤
      ind (Bad φ nd pr inst T) + 2 * (Tab.size T : ℝ≥0∞) / Fintype.card Dg := by
  by_cases hT : Bad φ nd pr inst T
  · rw [ind_pos hT]
    exact (mean_le_one _ fun _ => ind_le_one _).trans le_self_add
  rw [ind_neg hT, zero_add]
  have hsub : ∀ d, Bad φ nd pr inst (updDig T y d) → d ∈ digAns T ∪ lastDigs T :=
    fun d h => bad_dig φ nd pr inst T y hy d hT h
  refine (mean_mono _ fun d _ => ind_mono (hsub d)).trans ((mean_unif_mem _).trans ?_)
  have h1 := Set.encard_union_le (digAns T) (lastDigs T)
  have h2 : (digAns T ∪ lastDigs T).encard ≤ 2 * Tab.size T :=
    h1.trans (by rw [two_mul]; exact add_le_add (digAns_le T) (lastDigs_le T))
  refine ENNReal.div_le_div_right ?_ _
  have := (ENat.toENNReal_le).2 h2
  simpa [ENat.toENNReal_mul] using this

end OneEntry

section NewChain
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- The new coin answer `a` is the last coin of a chain that it takes from doomed to not doomed. -/
def NewBad (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (T : Tab (FsAns X E Dg pr.length))
    (gs : List Dg) (cs : List E) (a : (Fin pr.length → E) × E) : Prop :=
  ∃ ℓ ≤ 5, ∃ x ms g w zs, InT pr.length (updCoin T gs cs a) ℓ x ms g w zs ∧ ChainBad φ nd pr inst ℓ x ms w zs ∧
    gs = gsOf g ℓ ∧ cs = csOf (weights w 0) zs ℓ

/-- Two chains whose last coin is the same new call read the same statement, levels, weights and earlier points. -/
theorem chains_agree {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (hT : ¬ DigColl nr T) (gs : List Dg) (cs : List E)
    (hc : coinAt T gs cs = none) {ℓ : ℕ} {a a' : (Fin nr → E) × E} {x x' : X} {ms ms' : ℕ → ℕ → E} {g g' : ℕ → Dg}
    {w w' : Fin nr → E} {zs zs' : ℕ → E}
    (h1 : InT nr (updCoin T gs cs a) ℓ x ms g w zs) (hg : gs = gsOf g ℓ) (hcs : cs = csOf (weights w 0) zs ℓ)
    (h2 : InT nr (updCoin T gs cs a') ℓ x' ms' g' w' zs') (hg' : gs = gsOf g' ℓ)
    (hcs' : cs = csOf (weights w' 0) zs' ℓ) :
    x = x' ∧ (∀ i < ℓ, ms i = ms' i) ∧ (ℓ = 0 → w = a.1 ∧ w' = a'.1) ∧ (1 ≤ ℓ → w = w') ∧
      (∀ i < ℓ - 1, zs i = zs' i) ∧ (1 ≤ ℓ → zs (ℓ - 1) = a.2 ∧ zs' (ℓ - 1) = a'.2) := by
  obtain ⟨hx, hms, ⟨z, hf⟩, hks⟩ := h1
  obtain ⟨hx', hms', ⟨z', hf'⟩, hks'⟩ := h2
  have hgg := gsOf_inj (hg.symm.trans hg')
  simp only [updCoin, digAt_update_coin] at hx hx' hms hms'
  have uniq : ∀ y y' (d : Dg), digAt T y = some d → digAt T y' = some d → y = y' := fun y y' d e e' => by
    by_contra hne; exact hT ⟨y, y', d, hne, e, e'⟩
  refine ⟨?_, fun i hi => ?_, fun h0 => ?_, fun h1 => ?_, fun i hi => ?_, fun h1 => ?_⟩
  · have := uniq _ _ _ hx (by rw [hx', ← hgg 0 (by omega)])
    simpa using this
  · have := uniq _ _ _ (hms i hi) (by rw [hms' i hi, ← hgg (i + 1) (by omega)])
    simpa using this
  · subst h0
    have e1 : coinAt (updCoin T gs cs a) (gsOf g 0) [] = some a := by
      simp only [updCoin, coinAt_update_coin]
      rw [if_pos (show gsOf g 0 = gs ∧ ([] : List E) = cs from ⟨hg.symm, hcs.symm⟩)]
    have e2 : coinAt (updCoin T gs cs a') (gsOf g' 0) [] = some a' := by
      simp only [updCoin, coinAt_update_coin]
      rw [if_pos (show gsOf g' 0 = gs ∧ ([] : List E) = cs from ⟨hg'.symm, hcs'.symm⟩)]
    rw [e1] at hf; rw [e2] at hf'
    exact ⟨by rw [Option.some.inj hf], by rw [Option.some.inj hf']⟩
  · have hne : ∀ (b : (Fin nr → E) × E) (g₁ : ℕ → Dg), gs = gsOf g₁ ℓ →
        coinAt (updCoin T gs cs b) (gsOf g₁ 0) [] = coinAt T (gsOf g₁ 0) [] := fun b g₁ hg₁ => by
      simp only [updCoin, coinAt_update_coin]
      rw [if_neg]; rintro ⟨-, e⟩
      have := congrArg List.length e; rw [hcs, csOf_length] at this; simp at this; omega
    rw [hne a g hg] at hf; rw [hne a' g' hg'] at hf'
    have e0 : gsOf g 0 = gsOf g' 0 := by simp [gsOf, hgg 0 (by omega)]
    rw [e0, hf'] at hf
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    exact hf.1.symm
  · exact ((csOf_inj (by omega) (hcs.symm.trans hcs')).2 i hi)
  · obtain ⟨v, hv⟩ := hks ℓ h1 le_rfl
    obtain ⟨v', hv'⟩ := hks' ℓ h1 le_rfl
    rw [← hg, ← hcs] at hv; rw [← hg', ← hcs'] at hv'
    simp only [updCoin, coinAt_update_coin] at hv hv'
    rw [if_pos (And.intro trivial trivial)] at hv hv'
    exact ⟨by rw [Option.some.inj hv], by rw [Option.some.inj hv']⟩

end NewChain

section NewChainBound
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

theorem mean_coinLaw (nr : ℕ) (nd : ℕ → E) (gs : List Dg) (cs : List E) (f : (Fin nr → E) × E → ℝ≥0∞) :
    mean (fsLaw (X := X) nr nd (FsCall.coin gs cs)) f =
      mean (unif (Fin nr → E)) (fun w => mean (coin nd) fun z => f (w, z)) := by
  show mean ((unif (Fin nr → E)).bind fun w => (coin nd).map fun z => (w, z)) f = _
  rw [mean_bind]
  simp only [mean_map]

theorem deg_le_round (ns j : ℕ) (hj : j < 5) (E : Type) [Fintype E] :
    (deg ns j : ℝ≥0∞) / (Fintype.card E - 2 ^ 16 : ℕ) ≤ roundBound E ns := by
  unfold roundBound
  refine le_trans ?_ le_add_self
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast Finset.le_sup (f := deg ns) (Finset.mem_range.2 hj)

/-- The last coin of a new chain takes it from doomed to not doomed with chance at most the bound of one coin. -/
theorem newBad_bound (φ : K →+* E) (hφ : Injective φ) (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16)))
    (hE : 2 ^ 16 < Fintype.card E) (pr : List ℕ) (hfit : Fits pr.sum) (inst : X → FsInst K E)
    (T : Tab (FsAns X E Dg pr.length)) (hT : ¬ DigColl pr.length T) (gs : List Dg) (cs : List E)
    (hc : coinAt T gs cs = none) :
    mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a => ind (NewBad φ nd pr inst T gs cs a)) ≤
      roundBound E pr.sum := by
  by_cases hex : ∃ a₀, NewBad φ nd pr inst T gs cs a₀
  swap
  · push Not at hex
    refine le_trans (le_of_eq ?_) zero_le
    exact (mean_congr _ fun a _ => ind_neg (hex a)).trans (mean_const _ _)
  obtain ⟨a₀, ℓ, hℓ, x₀, ms₀, g₀, w₀, zs₀, hin₀, hb₀, hg₀, hcs₀⟩ := hex
  set I := inst x₀
  have hlen : ∀ {ℓ' : ℕ} {h' : E} {zs' : ℕ → E}, cs = csOf h' zs' ℓ' → ℓ' = ℓ := fun e => by
    have := congrArg List.length (e.symm.trans hcs₀); rwa [csOf_length, csOf_length] at this
  refine (mean_coinLaw (X := X) pr.length nd gs cs (fun a => ind (NewBad φ nd pr inst T gs cs a))).trans_le ?_
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · -- the weights
    subst h0
    have key : ∀ w₁ z₁, NewBad φ nd pr inst T gs cs (w₁, z₁) →
        ¬ Holds pr I.u I.v I.l₁ I.l₂ ∧ ¬ Doomed φ nd pr I.u I.v I.l₁ I.l₂ (weights w₁) I.st₁ I.pv
          (fun i => ms₀ i) (fun i => zs₀ i) 0 := by
      rintro w₁ z₁ ⟨ℓ', -, x, ms, g, w, zs, hin, hb, hg, hcs⟩
      have e := hlen hcs; subst e
      obtain ⟨hx, -, hw, -, -, -⟩ := chains_agree T hT gs cs hc hin hg hcs hin₀ hg₀ hcs₀
      obtain ⟨hw1, -⟩ := hw rfl
      subst hx; rw [hw1] at hb
      exact ⟨hb.1, (doomed_congr φ nd pr _ _ _ _ _ _ _ _ _ _ _ 0 fun k hk => absurd hk (Nat.not_lt_zero _)).not.1 hb.2.2⟩
    by_cases hh : Holds pr I.u I.v I.l₁ I.l₂
    · refine le_trans (le_of_eq ?_) zero_le
      refine (mean_congr _ fun w _ => (mean_congr _ fun z _ => ind_neg fun h => (key w z h).1 hh).trans
        (mean_const _ _)).trans (mean_const _ _)
    · refine le_trans (mean_mono _ fun w _ => (mean_mono _ fun z _ => ind_mono fun h => (key w z h).2).trans
        (le_of_eq (mean_const _ _))) ?_
      exact (start_bound φ hφ nd pr I.u I.v I.l₁ I.l₂ I.st₁ I.pv hh _ _).trans le_self_add
  · -- a point
    set j := ℓ - 1 with hj
    have hj5 : j < 5 := by omega
    have hjℓ : j + 1 = ℓ := by omega
    set D : (ℕ → E) → ℕ → Prop := fun zs k => Doomed φ nd pr I.u I.v I.l₁ I.l₂ (weights w₀) I.st₁ I.pv
      (fun i => ms₀ i) (fun i => zs i) k
    have key : ∀ w₁ z₁, NewBad φ nd pr inst T gs cs (w₁, z₁) → D zs₀ j ∧ ¬ D (Function.update zs₀ j z₁) ℓ := by
      rintro w₁ z₁ ⟨ℓ', -, x, ms, g, w, zs, hin, hb, hg, hcs⟩
      have e := hlen hcs; subst ℓ'
      obtain ⟨hx, hms, -, hw, hzs, hlast⟩ := chains_agree T hT gs cs hc hin hg hcs hin₀ hg₀ hcs₀
      have hw' := hw hpos
      have hl := (hlast hpos).1
      subst hx hw'
      obtain ⟨-, hd, hnd'⟩ := hb
      have hd' := hd.resolve_left (by omega)
      refine ⟨(doomed_congr φ nd pr _ _ _ _ _ _ _ _ _ _ _ j fun k hk => ⟨hms k (by omega), hzs k (by omega)⟩).1 hd',
        fun h => hnd' ((doomed_congr φ nd pr _ _ _ _ _ _ _ _ _ _ _ ℓ fun k hk => ⟨hms k hk, ?_⟩).2 h)⟩
      by_cases hk' : (k : ℕ) = j
      · rw [hk', Function.update_self]; exact hl
      · rw [Function.update_of_ne hk']; exact hzs k (by omega)
    by_cases hd : D zs₀ j
    · refine le_trans (mean_le _ fun w _ => (mean_mono _ fun z _ => ind_mono fun h => (key w z h).2).trans ?_)
        (deg_le_round pr.sum j hj5 E)
      have hupd : ∀ z, (fun i : Fin 5 => Function.update zs₀ j z i) = update (fun i : Fin 5 => zs₀ i) ⟨j, hj5⟩ z :=
        fun z => funext fun i => by
          by_cases hi : (i : ℕ) = j
          · have : i = ⟨j, hj5⟩ := Fin.ext hi
            subst this; simp
          · rw [Function.update_of_ne hi, Function.update_of_ne (fun e => hi (by rw [e]))]
      simp only [D, hupd, ← hjℓ]
      exact step_bound φ nd hnd hE pr hfit I.u I.v I.l₁ I.l₂ I.st₁ I.pv (weights w₀) _ _ j hj5 hd
    · refine le_trans (le_of_eq ?_) zero_le
      refine (mean_congr _ fun w _ => (mean_congr _ fun z _ => ind_neg fun h => hd (key w z h).1).trans
        (mean_const _ _)).trans (mean_const _ _)

end NewChainBound

section Potential
variable {E K X Dg : Type} [Field E] [Fintype E] [CommRing K] [Fintype Dg] [Nonempty Dg]

/-- The potential: the bad set, and the pending guesses, each with the chance that its one answer meets it. -/
def Psi (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (inst : X → FsInst K E) (T : Tab (FsAns X E Dg pr.length)) : ℝ≥0∞ :=
  ind (Bad φ nd pr inst T) + ((pendH T).encard : ℝ≥0∞) / Fintype.card E +
    ((pendZ T).encard : ℝ≥0∞) / (Fintype.card E - 2 ^ 16 : ℕ)

theorem pendH_updDig {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (y : X ⊕ (ℕ → E)) (d : Dg) :
    pendH (updDig T y d) = pendH T := by
  ext p; simp only [pendH, updDig, Set.mem_setOf_eq, coinAt_update_dig]

theorem pendZ_updDig {nr : ℕ} (T : Tab (FsAns X E Dg nr)) (y : X ⊕ (ℕ → E)) (d : Dg) :
    pendZ (updDig T y d) = pendZ T := by
  ext p; simp only [pendZ, updDig, Set.mem_setOf_eq, coinAt_update_dig]

theorem enat_div_le {a b : ℕ∞} (h : a ≤ b) (c : ℝ≥0∞) : (a : ℝ≥0∞) / c ≤ (b : ℝ≥0∞) / c :=
  ENNReal.div_le_div_right (ENat.toENNReal_le.2 h) _

/-- A new coin answer raises the potential by at most the bound of one coin and one new pending guess of each kind. -/
theorem coin_step (φ : K →+* E) (hφ : Injective φ) (nd : ℕ → E) (hnd : Set.InjOn nd (Set.Iio (2 ^ 16)))
    (hE : 2 ^ 16 < Fintype.card E) (pr : List ℕ) (hfit : Fits pr.sum) (inst : X → FsInst K E)
    (T : Tab (FsAns X E Dg pr.length)) (gs : List Dg) (cs : List E) (hc : coinAt T gs cs = none) :
    mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a => Psi φ nd pr inst (updCoin T gs cs a)) ≤
      Psi φ nd pr inst T + (roundBound E pr.sum + 1 / Fintype.card E + 1 / (Fintype.card E - 2 ^ 16 : ℕ)) := by
  set cE : ℝ≥0∞ := (Fintype.card E : ℝ≥0∞)
  set N : ℝ≥0∞ := ((Fintype.card E - 2 ^ 16 : ℕ) : ℝ≥0∞)
  set AH := {p ∈ pendH T | p.1.take 1 = gs ∧ cs = []}
  set AZ := {p ∈ pendZ T | p.1.dropLast = gs ∧ p.2.dropLast = cs}
  have hPH : ∀ a, (pendH (updCoin T gs cs a)).encard + AH.encard ≤ (pendH T).encard + 1 :=
    fun a => pendH_update T gs cs hc a
  have hPZ : ∀ a, (pendZ (updCoin T gs cs a)).encard + AZ.encard ≤ (pendZ T).encard + 1 :=
    fun a => pendZ_update T gs cs hc a
  -- the pending sets after the call do not read the answer
  have hPH' : ∀ a b, pendH (updCoin T gs cs a) = pendH (updCoin T gs cs b) := fun a b => by
    ext p; simp only [pendH, updCoin, Set.mem_setOf_eq, coinAt_update_coin]; split_ifs <;> simp
  have hPZ' : ∀ a b, pendZ (updCoin T gs cs a) = pendZ (updCoin T gs cs b) := fun a b => by
    ext p; simp only [pendZ, updCoin, Set.mem_setOf_eq, coinAt_update_coin]; split_ifs <;> simp
  obtain ⟨a₀⟩ : Nonempty ((Fin pr.length → E) × E) := ⟨(fun _ => 0, 0)⟩
  set PH' := pendH (updCoin T gs cs a₀)
  set PZ' := pendZ (updCoin T gs cs a₀)
  -- the bad set after the call, against three events
  set hit : (Fin pr.length → E) × E → ℝ≥0∞ := fun a =>
    ind (weights a.1 0 ∈ (fun p : List Dg × List E => p.2.head?.getD 0) '' AH ∧ 0 < pr.length) +
      ind (a.2 ∈ (fun p : List Dg × List E => p.2.getLast?.getD 0) '' AZ) + ind (NewBad φ nd pr inst T gs cs a)
  have hbad : ∀ a, ind (Bad φ nd pr inst (updCoin T gs cs a)) ≤ ind (Bad φ nd pr inst T) + hit a := by
    intro a
    by_cases hT : Bad φ nd pr inst T
    · rw [ind_pos hT]; exact (ind_le_one _).trans le_self_add
    rw [ind_neg hT, zero_add]
    by_cases hB : Bad φ nd pr inst (updCoin T gs cs a)
    swap
    · rw [ind_neg hB]; exact zero_le
    rw [ind_pos hB]
    by_cases hnr : pr.length = 0
    · exfalso
      rcases hB with ⟨y₁, y₂, d', hne, e₁, e₂⟩ | ⟨ℓ, -, x, -, -, -, -, -, hb, -⟩
      · simp only [updCoin, digAt_update_coin] at e₁ e₂
        exact hT (Or.inl ⟨y₁, y₂, d', hne, e₁, e₂⟩)
      · exact hb fun x' _ j hj => absurd hj (by omega)
    rcases bad_coin φ nd pr inst T gs cs hc a hT hB with ⟨hcs, p, hp, hp1, hp2⟩ | ⟨p, hp, hp1, hp2, hp3⟩ | hn
    · refine le_trans (le_of_eq ?_) (le_trans le_self_add le_self_add)
      rw [ind_pos ⟨⟨p, ⟨hp, hp1, hcs⟩, by simp [hp2]⟩, by omega⟩]
    · refine le_trans (le_of_eq ?_) (le_trans le_add_self le_self_add)
      rw [ind_pos ⟨p, ⟨hp, hp1, hp2⟩, by simp [hp3]⟩]
    · exact le_trans (le_of_eq (ind_pos hn).symm) le_add_self
  have hmeanH : mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a =>
      ind (weights a.1 0 ∈ (fun p : List Dg × List E => p.2.head?.getD 0) '' AH ∧ 0 < pr.length)) ≤ (AH.encard : ℝ≥0∞) / cE := by
    refine (mean_coinLaw (X := X) pr.length nd gs cs _).trans_le ?_
    simp only [mean_const]
    by_cases hnr : 0 < pr.length
    · have hw : ∀ w : Fin pr.length → E, weights w 0 = w ⟨0, hnr⟩ := fun w => by simp [weights, hnr]
      simp only [hw, hnr, and_true]
      rw [mean_unif_coord (E := E) (⟨0, hnr⟩ : Fin pr.length) (fun v => ind (v ∈ (fun p : List Dg × List E => p.2.head?.getD 0) '' AH))]
      exact (mean_unif_mem _).trans (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_image_le _ _)) _)
    · simp only [hnr, and_false, ind_false, mean_const]; exact zero_le
  have hmeanZ : mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a =>
      ind (a.2 ∈ (fun p : List Dg × List E => p.2.getLast?.getD 0) '' AZ)) ≤ (AZ.encard : ℝ≥0∞) / N := by
    refine (mean_coinLaw (X := X) pr.length nd gs cs _).trans_le ?_
    refine (mean_le _ fun w _ => (mean_coin_mem nd hnd hE _).trans
      (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_image_le _ _)) _))
  have eH : ((PH'.encard : ℝ≥0∞)) / cE + (AH.encard : ℝ≥0∞) / cE ≤ ((pendH T).encard : ℝ≥0∞) / cE + 1 / cE := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    have := ENat.toENNReal_le.2 (hPH a₀)
    rw [ENat.toENNReal_add, ENat.toENNReal_add] at this
    simpa using this
  have eZ : ((PZ'.encard : ℝ≥0∞)) / N + (AZ.encard : ℝ≥0∞) / N ≤ ((pendZ T).encard : ℝ≥0∞) / N + 1 / N := by
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    have := ENat.toENNReal_le.2 (hPZ a₀)
    rw [ENat.toENNReal_add, ENat.toENNReal_add] at this
    simpa using this
  have hpt : ∀ a, Psi φ nd pr inst (updCoin T gs cs a) ≤
      ind (Bad φ nd pr inst T) + hit a + ((PH'.encard : ℝ≥0∞) / cE + (PZ'.encard : ℝ≥0∞) / N) := fun a => by
    unfold Psi
    rw [hPH' a a₀, hPZ' a a₀]
    have := hbad a
    calc ind (Bad φ nd pr inst (updCoin T gs cs a)) + (PH'.encard : ℝ≥0∞) / ↑(Fintype.card E) + (PZ'.encard : ℝ≥0∞) / N
        ≤ (ind (Bad φ nd pr inst T) + hit a) + (PH'.encard : ℝ≥0∞) / ↑(Fintype.card E) + (PZ'.encard : ℝ≥0∞) / N := by
          gcongr
      _ = _ := by ring
  by_cases hT : Bad φ nd pr inst T
  · -- already bad: the pending counts grow by at most one each
    have hPH1 : (PH'.encard : ℝ≥0∞) / cE ≤ ((pendH T).encard : ℝ≥0∞) / cE + 1 / cE :=
      le_trans le_self_add eH
    have hPZ1 : (PZ'.encard : ℝ≥0∞) / N ≤ ((pendZ T).encard : ℝ≥0∞) / N + 1 / N := le_trans le_self_add eZ
    refine (mean_le _ fun a _ => ?_)
    unfold Psi
    rw [hPH' a a₀, hPZ' a a₀, ind_pos hT]
    calc ind (Bad φ nd pr inst (updCoin T gs cs a)) + (PH'.encard : ℝ≥0∞) / ↑(Fintype.card E) + (PZ'.encard : ℝ≥0∞) / N
        ≤ 1 + (((pendH T).encard : ℝ≥0∞) / cE + 1 / cE) + (((pendZ T).encard : ℝ≥0∞) / N + 1 / N) := by
          gcongr
          exact ind_le_one _
      _ ≤ 1 + ((pendH T).encard : ℝ≥0∞) / ↑(Fintype.card E) + ((pendZ T).encard : ℝ≥0∞) / N +
            (roundBound E pr.sum + 1 / ↑(Fintype.card E) + 1 / N) := by
          rw [show (1 : ℝ≥0∞) + ((pendH T).encard / cE + 1 / cE) + ((pendZ T).encard / N + 1 / N) =
            1 + (pendH T).encard / cE + (pendZ T).encard / N + (0 + 1 / cE + 1 / N) by ring]
          gcongr
          exact zero_le
  · have hND : ¬ DigColl pr.length T := fun h => hT (Or.inl h)
    have hmeanN := newBad_bound φ hφ nd hnd hE pr hfit inst T hND gs cs hc
    calc mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a => Psi φ nd pr inst (updCoin T gs cs a))
        ≤ mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs))
            (fun a => ind (Bad φ nd pr inst T) + hit a + ((PH'.encard : ℝ≥0∞) / cE + (PZ'.encard : ℝ≥0∞) / N)) :=
          mean_mono _ fun a _ => hpt a
      _ = ind (Bad φ nd pr inst T) + (mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a =>
            ind (weights a.1 0 ∈ (fun p : List Dg × List E => p.2.head?.getD 0) '' AH ∧ 0 < pr.length)) +
            mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a =>
              ind (a.2 ∈ (fun p : List Dg × List E => p.2.getLast?.getD 0) '' AZ)) +
            mean (fsLaw (X := X) pr.length nd (FsCall.coin gs cs)) (fun a => ind (NewBad φ nd pr inst T gs cs a))) +
            ((PH'.encard : ℝ≥0∞) / cE + (PZ'.encard : ℝ≥0∞) / N) := by
          simp only [hit, mean_add, mean_const]
      _ ≤ 0 + ((AH.encard : ℝ≥0∞) / cE + (AZ.encard : ℝ≥0∞) / N + roundBound E pr.sum) +
            ((PH'.encard : ℝ≥0∞) / cE + (PZ'.encard : ℝ≥0∞) / N) := by
          rw [ind_neg hT]
          gcongr
      _ = ((PH'.encard : ℝ≥0∞) / cE + (AH.encard : ℝ≥0∞) / cE) + ((PZ'.encard : ℝ≥0∞) / N + (AZ.encard : ℝ≥0∞) / N) +
            roundBound E pr.sum := by ring
      _ ≤ (((pendH T).encard : ℝ≥0∞) / cE + 1 / cE) + (((pendZ T).encard : ℝ≥0∞) / N + 1 / N) + roundBound E pr.sum := by
          gcongr
      _ = Psi φ nd pr inst T + (roundBound E pr.sum + 1 / Fintype.card E + 1 / (Fintype.card E - 2 ^ 16 : ℕ)) := by
          unfold Psi; rw [ind_neg hT]; ring

end Potential
end Nunatak.Engine.Check
