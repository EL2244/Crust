import Aggregate.Inner.Proof.Opening.Query
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

attribute [local irreducible] chance

variable [Fintype E] {S : Type} {R : S → Prop} {κ : ℚ}

theorem all_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} (hκ : 0 ≤ κ)
    (h : ∀ c, Doomed (ENNReal.ofReal κ) R (k c)) : Doomed (ENNReal.ofReal κ) R (draw C k) :=
  doomed_draw_of ∅ (by rw [chance_empty]; exact hκ) fun c _ => h c

theorem pass_small {g : ℕ} (hg : g ≤ 56) : pass g = 1 / 2 ^ g := by
  have h1 : g / 64 = 0 := by omega
  have h2 : g % 64 = g := by omega
  rw [pass, h1, h2, pow_add]
  norm_num [eighths]
  field_simp

omit [CharP E 2] in
theorem queries_doomed {g t : ℕ} (hg : g ≤ 56) {k : (ℕ → ℕ) → E → Prot S}
    (B : Set ((Fin t → Fin (2 ^ 21)) × E)) {x : ℚ} (hB : chance B ≤ x) (hx : x / 2 ^ g ≤ κ)
    (h : ∀ d, d ∉ B → Doomed (ENNReal.ofReal κ) R (k (fldOf d.1) d.2)) :
    Doomed (ENNReal.ofReal κ) R (queries g t k) :=
  doomed_ground_of (by omega) B hB (by rw [pass_small hg, mul_one_div]; exact hx) h

def SD (cm : ℕ → K) (A : Run E) (G : Option (Run E)) (zj : E) : Prop :=
  DeadJ cm A (joining A G) zj ∨ (joining A G = none ∧ ∃ g ∈ G, RDead cm g)

def joinCost (Q : ℕ) (A : Run E) (G : Option (Run E)) : ℚ :=
  match joining A G with
  | some g => (A.code.L * g.code.L : ℕ) / (Q : ℚ)
  | none => 0

omit [CharP E 2] [Fintype E] in
theorem joinCost_nonneg (Q : ℕ) (A : Run E) (G : Option (Run E)) : 0 ≤ joinCost Q A G := by
  unfold joinCost
  split <;> positivity

theorem chance_SD {cm : ℕ → K} (hcm : Cantor cm) (A : Run E) (G : Option (Run E)) (hA : A.code.Ok)
    (hG : ∀ g ∈ G, g.code.Ok) (h : RDead cm A ∨ ∃ g ∈ G, RDead cm g) :
    chance {zj : E | ¬ SD cm A G zj} ≤ joinCost (Fintype.card E) A G := by
  unfold SD joinCost
  cases hJ : joining A G with
  | none =>
    refine chance_le_of_none le_rfl fun zj => ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩
  | some g =>
    obtain ⟨hGg, _⟩ := joining_some hJ
    subst hGg
    refine le_trans (chance_mono ?_) (chance_join hcm A g hA (hG g rfl) ?_)
    · intro z hz hp
      exact hz (Or.inl hp)
    · rcases h with h | ⟨g', hg', h⟩
      · exact Or.inl h
      · obtain rfl : g = g' := by simpa using hg'
        exact Or.inr h

omit [CharP E 2] [Fintype E] in
theorem filter_code (A : Run E) (G : Option (Run E)) :
    ((G.map Run.code).filter fun g => g.n = A.code.n) = (joining A G).map Run.code := by
  cases G with
  | none => rfl
  | some g =>
    by_cases h : g.code.n = A.code.n <;> simp [joining, Option.filter, h]

def OkAt (Q : ℕ) (κ : ℚ) (pow : ℕ → ℕ) (l : ℕ) (lvs : List Level) (A : Run E) (G : Option (Run E)) :
    Prop :=
  match lvs with
  | [] => G.map Run.code = (joining A G).map Run.code ∧
      (missOf A (joining A G) + (count A G + 1 : ℕ) / Q) / 2 ^ pow l ≤ κ ∧ 2 / (Q : ℚ) ≤ κ
  | lv :: rest =>
    1 ≤ lv.fold ∧ lv.fold ≤ total A G ∧ (lv.code (total A G)).Ok ∧
      ((lv.code (total A G)).L ^ 2 * 2 ^ (total A G - 1) : ℕ) / (Q : ℚ) ≤ κ ∧
      (missOf A (joining A G) + ((lv.code (total A G)).L * (count A G + 1) : ℕ) / Q) / 2 ^ pow l ≤ κ ∧
      (lv.code (total A G)).fold Q ≤ κ ∧
      BoundariesOk Q κ pow (l + 1) rest (lv.code (total A G))
        ((if (joining A G).isSome then none else G).map Run.code) ((lv.code (total A G)).fold Q)

omit [CharP E 2] [Fintype E] in
theorem ok_view {Q : ℕ} {pow : ℕ → ℕ} {l : ℕ} {lvs : List Level} {A : Run E} {G : Option (Run E)}
    {before : ℚ} (h : BoundariesOk Q κ pow l lvs A.code (G.map Run.code) before) :
    pow l ≤ 56 ∧ (before ≤ κ → before + joinCost Q A G ≤ κ) ∧ OkAt Q κ pow l lvs A G := by
  unfold BoundariesOk at h
  simp only [filter_code] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hb => ?_, ?_⟩
  · unfold joinCost
    cases hJ : joining A G with
    | none => simpa using hb
    | some g => exact h2 g.code (by rw [hJ]; rfl)
  · unfold OkAt missOf total count
    cases hJ : joining A G <;> cases lvs <;> simpa [hJ] using h3

omit [CharP E 2] [Fintype E] in
theorem fold_nonneg (c : Code) (Q : ℕ) : 0 ≤ c.fold Q := by
  unfold Code.fold Code.X
  positivity

theorem val_ood (tot : ℕ) (zd gq : E) (T : ℕ → E) :
    val tot (oodTerm tot zd gq) T = gq * val tot (oodTerm tot zd 1) T := by
  rw [← val_smul]
  simp only [val, oodTerm, one_mul]

theorem boundaries_doomed {cm : ℕ → K} (hcm : Cantor cm) (pow : ℕ → ℕ) (hκ : 0 ≤ κ) :
    ∀ (lvs : List Level) (l : ℕ) (A : Run E) (G : Option (Run E)) (zj : E) (before : ℚ),
      A.code.Ok → AffOn (Set.Iio A.code.n) A.w →
      (∀ g ∈ G, g.code.Ok ∧ AffOn (Set.Iio g.code.n) g.w) →
      BoundariesOk (Fintype.card E) κ pow l lvs A.code (G.map Run.code) before → SD cm A G zj →
      Doomed (ENNReal.ofReal κ) (fun _ => True) (boundaries cm pow l lvs A G zj)
  | [], l, A, G, zj, before, hA, hAw, hG, hok, hD => by
    obtain ⟨hp, -, h1, h2, h3⟩ := ok_view hok
    have hD' : DeadJ cm A (joining A G) zj := by
      rcases hD with hD | ⟨hJ, g, hg, _⟩
      · exact hD
      · rw [hJ, show G = some g from hg] at h1
        simp at h1
    rw [boundaries, doomed_send]
    intro fin
    have hq := chance_queries hcm A G zj hA hAw hG hD' {fin} (L := 1) (by simp) (fun _ => 0)
      (fun T hT T' hT' _ _ => hT.trans hT'.symm)
    refine queries_doomed hp _ hq (by simpa using h2) fun d hd => ?_
    have haff := aff_afterQueries cm A G zj (fldOf d.1) d.2 hAw fun g hg => (hG g hg).2
    refine rounds_plain (Set.univ : Set Unit) (L := 1) (by simp) haff (by simpa using h3) _
      (fun _ => fin) _ _ _ (fun _ _ e => hd ⟨fin, rfl, ?_⟩) fun h' pt' x' _ hne => ?_
    · rw [val_mix haff] at e
      rw [e, mul_zero, add_zero, CharTwo.add_self_eq_zero]
    · rw [doomed_check]
      intro hc
      exact absurd hc.2.2 (hne () trivial)
  | lv :: rest, l, A, G, zj, before, hA, hAw, hG, hok, hD => by
    obtain ⟨hp, -, h1, h2, hc, h3, h4, h5, h6⟩ := ok_view hok
    have hG' : ∀ g ∈ (if (joining A G).isSome then none else G),
        g.code.Ok ∧ AffOn (Set.Iio g.code.n) g.w := by
      intro g hg
      split at hg
      · simp at hg
      · exact hG g hg
    have haff : ∀ fld gq zd, AffOn (Set.Iio (total A G)) (fun r =>
        (afterQueries cm A (joining A G) zj fld gq).2 r + oodTerm (total A G) zd gq r) :=
      fun fld gq zd => (aff_afterQueries cm A G zj fld gq hAw fun g hg => (hG g hg).2).add
        (aff_oodTerm _ _ _)
    have next : ∀ (A' : Run E) (b : Prop) [Decidable b], A'.code = lv.code (total A G) →
        AffOn (Set.Iio A'.code.n) A'.w →
        (RDead cm A' ∨ ∃ g ∈ (if (joining A G).isSome then none else G), RDead cm g) →
        chance {x | ¬ Doomed (ENNReal.ofReal κ) (fun _ => True) (check b
          (boundaries cm pow (l + 1) rest A' (if (joining A G).isSome then none else G) x))} ≤
          joinCost (Fintype.card E) A' (if (joining A G).isSome then none else G) := by
      intro A' b _ e hw hd
      refine le_trans (chance_mono ?_)
        (chance_SD hcm A' _ (e ▸ hc) (fun g hg => (hG' g hg).1) hd)
      intro x hx hs
      exact hx (doomed_check.mpr fun _ =>
        boundaries_doomed hcm pow hκ rest (l + 1) A' _ x _ (e ▸ hc) hw hG' (e ▸ h6) hs)
    obtain ⟨ε, hε0, hεκ, hε⟩ : ∃ ε : ℚ, 0 ≤ ε ∧
        (lv.code (total A G)).fold (Fintype.card E) + ε ≤ κ ∧ ∀ A' : Run E,
          A'.code = lv.code (total A G) →
          joinCost (Fintype.card E) A' (if (joining A G).isSome then none else G) ≤ ε := by
      refine ⟨joinCost (Fintype.card E) ⟨0, 0, 0, lv.code (total A G)⟩
        (if (joining A G).isSome then none else G), joinCost_nonneg _ _ _,
        (ok_view (A := ⟨0, 0, 0, lv.code (total A G)⟩) h6).2.1 h5, fun A' e => le_of_eq ?_⟩
      unfold joinCost joining
      rw [e]
    rw [boundaries, doomed_send]
    intro nw
    rcases hD with hD | ⟨hJ, hg⟩
    · have hL := inL_encard (E := E) hcm hc lv.fold nw
      have hn : (lv.code (total A G)).n + lv.fold = total A G := by
        show total A G - lv.fold + lv.fold = _
        omega
      refine doomed_draw_of _ ((ood_parts (total A G) _ (by omega) _ hL
        fun T hT u hu => hT.1 u (by rwa [hn])).trans h3) fun zd hzd => ?_
      rw [doomed_send]
      intro vd
      have hq := chance_queries hcm A G zj hA hAw hG hD _ hL
        (fun T => val (total A G) (oodTerm (total A G) zd 1) T + vd) fun T hT T' hT' e e' => by
          by_contra hne
          exact hzd ⟨T, hT, T', hT', hne,
            (CharTwo.add_eq_zero.mp e).trans (CharTwo.add_eq_zero.mp e').symm⟩
      refine queries_doomed hp _ hq h4 fun d hd => ?_
      refine (rounds_fold hcm hc (haff (fldOf d.1) d.2 zd) hε0 hεκ lv.fold nw _ 0 ?_
        fun h' pt' _ hD' => ?_).2 h1 0
      · intro T hT e
        rw [hn, val_mix (haff (fldOf d.1) d.2 zd), val_add, val_ood] at e
        refine hd ⟨T, hT, ?_⟩
        have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
        linear_combination e + ((afterQueries cm A (joining A G) zj (fldOf d.1) d.2).1 +
          d.2 * vd) * h2
      · refine (next _ _ rfl (aff_mix (haff (fldOf d.1) d.2 zd) _ pt') (Or.inl ?_)).trans
          (hε _ rfl)
        exact hD'
    · refine all_draw hκ fun zd => ?_
      rw [doomed_send]
      intro vd
      refine queries_doomed hp ∅ (le_of_eq chance_empty) (by simpa using hκ) fun d _ => ?_
      refine (rounds_free _ hε0 ((le_add_of_nonneg_left (fold_nonneg _ _)).trans hεκ)
        (fun h' pt' => ?_) lv.fold _ 0).2 h1 0
      refine (next _ _ rfl (aff_mix (haff (fldOf d.1) d.2 zd) _ pt') (Or.inr ?_)).trans (hε _ rfl)
      simpa [hJ] using hg

end Aggregate.Iop.Inner.Open
