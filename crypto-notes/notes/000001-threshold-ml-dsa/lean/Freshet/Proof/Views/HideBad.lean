import Freshet.Proof.Views.HideA
/-! # Two locks: the named run is rarely bad

The named run is bad when its tables collide or a guess of the lock hits. Its guesses number at most one for each call of
`G` by the adversary and one for each salt point and check of a vote: each entry of the table at a lock point is guessed
once, when its name is made or when it is called after (`guesses_end`), and the chance of a hit is at most the guesses
over `|F|` (`hits_le_of`). Its tables collide with the chance of a birthday bound over the digests and the multipliers,
and of meeting a check name, at most once for each check (`coll_le`). -/
noncomputable section
namespace Freshet.Lin
open Common Classical Finset Function
open scoped ENNReal
variable {F V Ix : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V] [FiniteDimensional F V]
variable [DecidableEq Ix] {Z τ α : Type} {W : Z → Type}
variable (hO : (z : Z) → τ → PMF (W z × τ))

/-- **Hits are rare**, for guesses bounded at the end of every run. -/
theorem hits_le_of {p : Prog (Z ⊕ LCall F V Ix) (Two W LCall.Reply) α} {n : ℝ≥0∞} (t : τ)
    (hg : ∀ r ∈ (lawWith (both hO) p (t, LState.empty)).support, ∑' v, (r.2.2.guesses v : ℝ≥0∞) ≤ n) :
    mean (lawWith (both hO) p (t, LState.empty)) (fun r => ind (∃ v, 0 < r.2.2.hits v)) ≤
      n * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  set L := lawWith (both hO) p (t, LState.empty)
  have hF0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp
  have hFt : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := by simp
  have mean_tsum : ∀ (h : Ix → α × (τ × LState F V Ix) → ℝ≥0∞), mean L (fun r => ∑' v, h v r) = ∑' v, mean L (h v) := by
    intro h; unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
  have per : ∀ v, mean L (fun r => (r.2.2.hits v : ℝ≥0∞)) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ * mean L (fun r => (r.2.2.guesses v : ℝ≥0∞)) := by
    intro v
    have h := avg_hits hO v p t LState.empty
    have hn : (LState.empty : LState F V Ix).vec v = none := rfl
    rw [avg_none hn, avg_none hn] at h
    simp only [endMean, LState.empty, Nat.cast_zero, mul_zero, add_zero] at h
    rw [mean_mul] at h
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hF0) (Or.inl hFt), mul_comm]
    exact h
  calc mean L (fun r => ind (∃ v, 0 < r.2.2.hits v))
      ≤ mean L (fun r => ∑' v, (r.2.2.hits v : ℝ≥0∞)) := mean_mono _ fun r _ => by
        unfold ind; split_ifs with h
        · obtain ⟨v, hv⟩ := h
          exact le_trans (by exact_mod_cast hv) (ENNReal.le_tsum v)
        · exact zero_le
    _ = ∑' v, mean L (fun r => (r.2.2.hits v : ℝ≥0∞)) := mean_tsum _
    _ ≤ ∑' v, (Fintype.card F : ℝ≥0∞)⁻¹ * mean L (fun r => (r.2.2.guesses v : ℝ≥0∞)) := ENNReal.tsum_le_tsum per
    _ = (Fintype.card F : ℝ≥0∞)⁻¹ * mean L (fun r => ∑' v, (r.2.2.guesses v : ℝ≥0∞)) := by
        rw [ENNReal.tsum_mul_left, mean_tsum]
    _ ≤ (Fintype.card F : ℝ≥0∞)⁻¹ * n := by gcongr; exact mean_le _ fun r hr => hg r hr
    _ = _ := mul_comm _ _
end Freshet.Lin

namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The calls of the lock calls' program as the named game's: each lock call, answered by `tB`. -/
def hNC (c : LC St) (t : NB St × Lin.LState St.F (Free St) ℕ) : PMF (c.Reply × (NB St × Lin.LState St.F (Free St) ℕ)) :=
  lawWith (Lin.both (hostNB St)) (tB c) t

/-- The named run as the run of the adversary's program of lock calls under `hNC`. -/
theorem mean_hLN (a : Rho × Mat) (𝒜 : Adversary St) (φ : NB St × Lin.LState St.F (Free St) ℕ → ℝ≥0∞) :
    mean (lawWith (hLN St a) (𝒜 a) (lnStart St)) (fun r => φ r.2.2) =
      mean (lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty)) (fun r => φ r.2) := by
  have e : hLN St a = under hNC (stepL St a) := by
    funext x u
    simp only [hLN, under]
    rw [lawWith_via]
    rfl
  rw [mean_lawWith_serve, e]
  rfl

section Grow
variable {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool}
/-- A quantity in `ℝ≥0∞` that grows by at most `k` at a marked call, and not at another, grows by at most `k m`. -/
theorem lawWith_grows_e {μ : σ → ℝ≥0∞} {k : ℝ≥0∞}
    (hh : ∀ x s, ∀ r ∈ (h x s).support, μ r.2 ≤ μ s + k * (o x).toNat)
    {p : Prog Q R α} {m : ℕ} (hp : Law.Calls o p m) (s : σ) : ∀ r ∈ (lawWith h p s).support, μ r.2 ≤ μ s + k * m := by
  intro r hr
  obtain ⟨m', e⟩ := lawWith_inv_calls (Inv := fun m' t => μ t + k * m' ≤ μ s + k * m) (fun x t m' l i y hy => by
    refine le_trans ?_ i
    calc μ y.2 + k * ((m' - (o x).toNat : ℕ) : ℝ≥0∞) ≤ μ t + k * (o x).toNat + k * ((m' - (o x).toNat : ℕ) : ℝ≥0∞) := by
          gcongr; exact hh x t y hy
      _ = μ t + k * m' := by
          rw [add_assoc, ← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' l]) hp le_rfl r hr
  exact le_self_add.trans e
end Grow

/-! ## The guesses -/
/-- The table's entries at lock points whose name is not made yet. -/
def lockPts (σ : NB St) : Set (GIn St) :=
  {z | ∃ lab dig i e, z = LLab.point lab dig i e ∧ σ.T (.g z) ≠ none ∧ σ.TN (lab, dig, i) = none}
/-- The table's salt points not yet guessed. -/
def saltPts (σ : NB St) : Set (GIn St) := {z | ∃ dig φq, z = .salt dig φq ∧ σ.T (.g z) ≠ none ∧ z ∉ σ.marked}
/-- The table's entries at check points whose name is not made yet and that no preFull has guessed. -/
def pendChkU (σ : NB St) : Set (GIn St) :=
  {z | ∃ d j e, z = .check d j e ∧ σ.T (.g z) ≠ none ∧ σ.TN (.check, d, j) = none ∧ z ∉ σ.marked}
/-- The guesses made and owed: the lock's guesses, one for each entry at a lock point with no name yet, one more for
each such check entry that no preFull has guessed, and one for each salt point not yet guessed. -/
def muG (t : NB St × Lin.LState St.F (Free St) ℕ) : ℝ≥0∞ :=
  ∑' v, (t.2.guesses v : ℝ≥0∞) + ((lockPts t.1).encard : ℝ≥0∞) + ((pendChkU t.1).encard : ℝ≥0∞) +
    ((saltPts t.1).encard : ℝ≥0∞)

/-- The lock points and salt points of `G`. -/
def GIn.isLockOrSalt : GIn St → Bool
  | .tag .. => true | .check .. => true | .key .. => true | .pad .. => true | .salt .. => true | _ => false
/-- The lock calls that may add a guess: the adversary's calls of `G`, and the calls at lock or salt points. -/
def oG : LC St → Bool
  | .adv _ => true
  | .pt (.g z) => z.isLockOrSalt
  | _ => false

theorem LLab.point_inj {lab lab' : LLab St} {dig dig' : Dig} {i i' : Fin St.N} {e e' : St.F}
    (h : LLab.point lab dig i e = LLab.point lab' dig' i' e') : lab = lab' ∧ dig = dig' ∧ i = i' ∧ e = e' := by
  cases lab <;> cases lab' <;> simp [LLab.point] at h ⊢ <;> simp_all

/-- The entries of a name's family: its kind, digest and party with any element. -/
def family (n : NameK St) : Set (GIn St) := {z | ∃ e, z = LLab.point n.1 n.2.1 n.2.2 e}

/-- A table that changes only at the points of `S` has its pending lock points among the old ones and `S`. -/
theorem lockPts_sub {σ σ' : NB St} {S : Set (GIn St)} (hT : ∀ w, w ∉ S → σ'.T (.g w) = σ.T (.g w))
    (hTN : ∀ n, σ'.TN n = none → σ.TN n = none) : lockPts σ' ⊆ lockPts σ ∪ S := by
  rintro w ⟨lab, dig, i, e, rfl, h1, h2⟩
  by_cases hw : LLab.point lab dig i e ∈ S
  · exact Or.inr hw
  · exact Or.inl ⟨lab, dig, i, e, rfl, by rwa [← hT _ hw], hTN _ h2⟩
theorem saltPts_sub {σ σ' : NB St} {S : Set (GIn St)} (hT : ∀ w, w ∉ S → σ'.T (.g w) = σ.T (.g w))
    (hm : σ.marked ⊆ σ'.marked) : saltPts σ' ⊆ saltPts σ ∪ S := by
  rintro w ⟨dig, φq, rfl, h1, h2⟩
  by_cases hw : GIn.salt dig φq ∈ S
  · exact Or.inr hw
  · exact Or.inl ⟨dig, φq, rfl, by rwa [← hT _ hw], fun h => h2 (hm h)⟩

theorem encard_le_union (A S : Set (GIn St)) (B : Set (GIn St)) (h : B ⊆ A ∪ S) :
    ((B.encard : ℕ∞) : ℝ≥0∞) ≤ (A.encard : ℝ≥0∞) + (S.encard : ℝ≥0∞) := by
  have := (Set.encard_le_encard h).trans (Set.encard_union_le A S)
  exact_mod_cast this

/-! ### The calls of the named game's tables -/
theorem mem_both_inl {β : Type} {z : ZB St} {k : z.Reply → ON St β} {t : NB St × Lin.LState St.F (Free St) ℕ}
    {r : β × (NB St × Lin.LState St.F (Free St) ℕ)} :
    r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl z) >>= k) t).support ↔
      ∃ y ∈ (hostNB St z t.1).support, r ∈ (lawWith (Lin.both (hostNB St)) (k y.1) (y.2, t.2)).support := by
  rw [lawWith_call_seq]
  simp only [Lin.both, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨y, ⟨y', hy', rfl⟩, hr⟩; exact ⟨y', hy', hr⟩
  · rintro ⟨y', hy', hr⟩; exact ⟨_, ⟨y', hy', rfl⟩, hr⟩
theorem mem_both_inr {β : Type} {c : Lin.LCall St.F (Free St) ℕ} {k : c.Reply → ON St β}
    {t : NB St × Lin.LState St.F (Free St) ℕ} {r : β × (NB St × Lin.LState St.F (Free St) ℕ)} :
    r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inr c) >>= k) t).support ↔
      ∃ y ∈ (Lin.lockHost c t.2).support, r ∈ (lawWith (Lin.both (hostNB St)) (k y.1) (t.1, y.2)).support := by
  rw [lawWith_call_seq]
  simp only [Lin.both, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨y, ⟨y', hy', rfl⟩, hr⟩; exact ⟨y', hy', hr⟩
  · rintro ⟨y', hy', hr⟩; exact ⟨_, ⟨y', hy', rfl⟩, hr⟩

theorem hostNB_pt_supp {z : Point St} {σ : NB St} {y : z.Ans × NB St} (hy : y ∈ (hostNB St (.pt z) σ).support) :
    y.2 = σ ∨ (σ.T z = none ∧ y.2.T = update σ.T z (some y.1) ∧ y.2.TN = σ.TN ∧ y.2.marked = σ.marked) := by
  simp only [hostNB] at hy
  split at hy
  · simp at hy; exact Or.inl (by rw [hy])
  · rename_i h
    simp only [PMF.mem_support_map_iff] at hy
    obtain ⟨a, -, rfl⟩ := hy
    exact Or.inr ⟨h, rfl, rfl, rfl⟩
theorem hostNB_mkName_supp {n : NameK St} {v : ℕ} {α : Fin 2 → St.F} {copy : Option n.1.Ans} {σ : NB St}
    {y : n.1.Ans × NB St} (hy : y ∈ (hostNB St (.mkName n v α copy) σ).support) :
    y.2.T = σ.T ∧ y.2.marked = σ.marked ∧
      (y.2.TN = σ.TN ∨ (σ.TN n = none ∧ y.2.TN = update σ.TN n (some (y.1, v, α)))) := by
  simp only [hostNB] at hy
  split at hy
  · simp at hy; rw [hy]; exact ⟨rfl, rfl, Or.inl rfl⟩
  · rename_i h
    split at hy
    · simp at hy; rw [hy]; exact ⟨rfl, rfl, Or.inr ⟨h, rfl⟩⟩
    · simp only [PMF.mem_support_map_iff] at hy
      obtain ⟨a, -, rfl⟩ := hy
      exact ⟨rfl, rfl, Or.inr ⟨h, rfl⟩⟩
theorem hostNB_snap_supp {σ : NB St} {y : NB St × NB St} (hy : y ∈ (hostNB St .snap σ).support) : y = (σ, σ) := by
  simpa [hostNB] using hy
theorem hostNB_mark_supp {ms : Set (GIn St)} {σ : NB St} {y : Unit × NB St} (hy : y ∈ (hostNB St (.mark ms) σ).support) :
    y.2 = { σ with marked := σ.marked ∪ ms } := by
  simp [hostNB] at hy; rw [hy]
theorem hostNB_dealK_supp {v : ℕ} {ψ : Known St} {σ : NB St} {y : Unit × NB St}
    (hy : y ∈ (hostNB St (.dealK v ψ) σ).support) : y.2.T = σ.T ∧ y.2.TN = σ.TN ∧ y.2.marked = σ.marked := by
  simp [hostNB] at hy; rw [hy]; exact ⟨rfl, rfl, rfl⟩

/-! ### The potential of guesses under one call of the tables -/
/-- Points of `G` with a lock point's shape, and with a salt point's. -/
def IsLockPt (w : GIn St) : Prop := ∃ lab dig i e, w = LLab.point lab dig i e
def IsSaltPt (w : GIn St) : Prop := ∃ dig φq, w = GIn.salt dig φq
/-- A call of the table at a lock or salt point. -/
def ptMark : Point St → Bool | .g w => w.isLockOrSalt | .h _ => false

theorem isLockOrSalt_of_lock {w : GIn St} (h : IsLockPt w) : w.isLockOrSalt = true := by
  obtain ⟨lab, dig, i, e, rfl⟩ := h; cases lab <;> rfl
theorem isLockOrSalt_of_salt {w : GIn St} (h : IsSaltPt w) : w.isLockOrSalt = true := by
  obtain ⟨dig, φq, rfl⟩ := h; rfl
theorem not_lock_and_salt {w : GIn St} (h1 : IsLockPt w) (h2 : IsSaltPt w) : False := by
  obtain ⟨lab, dig, i, e, rfl⟩ := h1; obtain ⟨d, φq, h⟩ := h2; cases lab <;> cases h

/-- Points of `G` with a check point's shape. -/
def IsChkPt (w : GIn St) : Prop := ∃ d j e, w = GIn.check d j e

theorem isLock_of_chk {w : GIn St} (h : IsChkPt w) : IsLockPt w := by
  obtain ⟨d, j, e, rfl⟩ := h; exact ⟨.check, d, j, e, rfl⟩

/-- The potential's sets change only at the point set, and only if it is a lock or salt point: by at most two. -/
theorem muG_update {σ σ' : NB St} (ls : Lin.LState St.F (Free St) ℕ) (z : Point St)
    (hT : ∀ w, .g w ≠ z → σ'.T (.g w) = σ.T (.g w)) (hTN : σ'.TN = σ.TN) (hm : σ'.marked = σ.marked) :
    muG (σ', ls) ≤ muG (σ, ls) + 2 * (ptMark z).toNat := by
  set SL : Set (GIn St) := {w | .g w = z ∧ IsLockPt w}
  set SC : Set (GIn St) := {w | .g w = z ∧ IsChkPt w}
  set SS : Set (GIn St) := {w | .g w = z ∧ IsSaltPt w}
  have h1 : lockPts σ' ⊆ lockPts σ ∪ SL := by
    rintro w ⟨lab, dig, i, e, rfl, hw1, hw2⟩
    by_cases hz : Point.g (LLab.point lab dig i e) = z
    · exact Or.inr ⟨hz, lab, dig, i, e, rfl⟩
    · exact Or.inl ⟨lab, dig, i, e, rfl, by rwa [← hT _ hz], by rwa [← hTN]⟩
  have h3 : pendChkU σ' ⊆ pendChkU σ ∪ SC := by
    rintro w ⟨d, j, e, rfl, hw1, hw2, hw3⟩
    by_cases hz : Point.g (GIn.check d j e) = z
    · exact Or.inr ⟨hz, d, j, e, rfl⟩
    · exact Or.inl ⟨d, j, e, rfl, by rwa [← hT _ hz], by rwa [← hTN], by rwa [← hm]⟩
  have h2 : saltPts σ' ⊆ saltPts σ ∪ SS := by
    rintro w ⟨dig, φq, rfl, hw1, hw2⟩
    by_cases hz : Point.g (GIn.salt dig φq) = z
    · exact Or.inr ⟨hz, dig, φq, rfl⟩
    · exact Or.inl ⟨dig, φq, rfl, by rwa [← hT _ hz], by rwa [← hm]⟩
  have hset : ∀ (P : GIn St → Prop) (w : GIn St), ({w' | Point.g w' = Point.g w ∧ P w'} : Set (GIn St)) =
      if P w then {w} else ∅ := by
    intro P w; ext w'
    by_cases hw : P w
    · simp only [hw, if_true, Set.mem_singleton_iff, Set.mem_ofPred_eq, Point.g.injEq]
      constructor
      · rintro ⟨rfl, -⟩; rfl
      · rintro rfl; exact ⟨rfl, hw⟩
    · simp only [hw, if_false, Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, Point.g.injEq]
      rintro ⟨rfl, h⟩; exact hw h
  have hsum : (SL.encard : ℝ≥0∞) + (SS.encard : ℝ≥0∞) + (SC.encard : ℝ≥0∞) ≤ 2 * (ptMark z).toNat := by
    rcases z with x | w
    · have e1 : ∀ (P : GIn St → Prop), ({w | Point.g w = Point.h x ∧ P w} : Set (GIn St)) = ∅ :=
        fun P => Set.eq_empty_of_forall_notMem fun w hw => by cases hw.1
      simp only [SL, SS, SC, e1, Set.encard_empty]; simp
    · simp only [SL, SS, SC, hset]
      by_cases hc : IsChkPt w
      · have hl := isLock_of_chk hc
        have hs : ¬ IsSaltPt w := fun h => not_lock_and_salt hl h
        simp [hc, hl, hs, ptMark, isLockOrSalt_of_lock hl]; norm_num
      · by_cases hl : IsLockPt w
        · have hs : ¬ IsSaltPt w := fun h => not_lock_and_salt hl h
          simp [hc, hl, hs, ptMark, isLockOrSalt_of_lock hl]
        · by_cases hs : IsSaltPt w
          · simp [hc, hl, hs, ptMark, isLockOrSalt_of_salt hs]
          · simp [hc, hl, hs]
  have hl1 := encard_le_union _ _ _ h1
  have hl3 := encard_le_union _ _ _ h3
  have hl2 := encard_le_union _ _ _ h2
  simp only [muG]
  calc ∑' v, (ls.guesses v : ℝ≥0∞) + ((lockPts σ').encard : ℝ≥0∞) + ((pendChkU σ').encard : ℝ≥0∞) +
        ((saltPts σ').encard : ℝ≥0∞)
      ≤ ∑' v, (ls.guesses v : ℝ≥0∞) + ((lockPts σ).encard + SL.encard) + ((pendChkU σ).encard + SC.encard) +
          ((saltPts σ).encard + SS.encard) := by gcongr
    _ = ∑' v, (ls.guesses v : ℝ≥0∞) + (lockPts σ).encard + (pendChkU σ).encard + (saltPts σ).encard +
          ((SL.encard + SS.encard) + SC.encard) := by ring
    _ ≤ _ := by gcongr

theorem muG_mkName_le {n : NameK St} {v : ℕ} {α : Fin 2 → St.F} {copy : Option n.1.Ans} {σ : NB St}
    {y : n.1.Ans × NB St} (hy : y ∈ (hostNB St (.mkName n v α copy) σ).support) (ls : Lin.LState St.F (Free St) ℕ) :
    muG (y.2, ls) ≤ muG (σ, ls) := by
  obtain ⟨hT, hm, hTN⟩ := hostNB_mkName_supp hy
  have h1 : lockPts y.2 ⊆ lockPts σ := by
    rintro w ⟨lab, dig, i, e, rfl, hw1, hw2⟩
    refine ⟨lab, dig, i, e, rfl, by rwa [← hT], ?_⟩
    rcases hTN with h | ⟨h0, h⟩
    · rwa [← h]
    · rw [h] at hw2
      by_cases hn : (lab, dig, i) = n
      · subst hn; simp at hw2
      · rwa [update_of_ne hn] at hw2
  have h3 : pendChkU y.2 ⊆ pendChkU σ := by
    rintro w ⟨d, j, e, rfl, hw1, hw2, hw3⟩
    refine ⟨d, j, e, rfl, by rwa [← hT], ?_, by rwa [← hm]⟩
    rcases hTN with h | ⟨h0, h⟩
    · rwa [← h]
    · rw [h] at hw2
      by_cases hn : ((.check : LLab St), d, j) = n
      · subst hn; simp at hw2
      · rwa [update_of_ne hn] at hw2
  have h2 : saltPts y.2 = saltPts σ := by
    ext w; simp only [saltPts, Set.mem_ofPred_eq, hT, hm]
  simp only [muG, h2]
  gcongr

/-- The elements at which the table holds a name's entries. -/
def esOf (σ : NB St) (n : NameK St) : Finset St.F :=
  univ.filter fun e => (σ.T (.g (LLab.point n.1 n.2.1 n.2.2 e))).isSome

/-- **A name made takes its pending entries off.** -/
theorem lockPts_mkName {n : NameK St} {v : ℕ} {α : Fin 2 → St.F} {copy : Option n.1.Ans} {σ : NB St}
    {y : n.1.Ans × NB St} (hy : y ∈ (hostNB St (.mkName n v α copy) σ).support) (h0 : σ.TN n = none) :
    (lockPts σ).encard = (lockPts y.2).encard + (esOf σ n).card := by
  obtain ⟨hT, -, hTN⟩ := hostNB_mkName_supp hy
  have hTN' : y.2.TN = update σ.TN n (some (y.1, v, α)) := by
    rcases hTN with h | ⟨-, h⟩
    · exfalso
      simp only [hostNB, h0] at hy
      split at hy
      · simp at hy; rw [hy] at h; have := congrFun h n; simp at this; rw [h0] at this; exact Option.some_ne_none _ this
      · simp only [PMF.mem_support_map_iff] at hy
        obtain ⟨a, -, rfl⟩ := hy
        have := congrFun h n; simp at this; rw [h0] at this; exact Option.some_ne_none _ this
    · exact h
  have e1 : lockPts y.2 = lockPts σ \ family n := by
    ext w; constructor
    · rintro ⟨lab, dig, i, e, rfl, hw1, hw2⟩
      have hne : (lab, dig, i) ≠ n := fun h => by rw [hTN', h] at hw2; simp at hw2
      refine ⟨⟨lab, dig, i, e, rfl, by rwa [← hT], by rwa [hTN', update_of_ne hne] at hw2⟩, ?_⟩
      rintro ⟨e', he'⟩
      obtain ⟨h1, h2, h3, -⟩ := LLab.point_inj he'
      exact hne (by rw [h1, h2, h3])
    · rintro ⟨⟨lab, dig, i, e, rfl, hw1, hw2⟩, hf⟩
      have hne : (lab, dig, i) ≠ n := fun h => hf ⟨e, by rw [← h]⟩
      exact ⟨lab, dig, i, e, rfl, by rwa [hT], by rwa [hTN', update_of_ne hne]⟩
  have e2 : lockPts σ ∩ family n = (fun e => LLab.point n.1 n.2.1 n.2.2 e) '' (esOf σ n : Set St.F) := by
    ext w; constructor
    · rintro ⟨⟨lab, dig, i, e, rfl, hw1, hw2⟩, ⟨e', he'⟩⟩
      obtain ⟨h1, h2, h3, h4⟩ := LLab.point_inj he'
      refine ⟨e, ?_, by rw [h1, h2, h3]⟩
      simp only [esOf, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← h1, ← h2, ← h3]; exact Option.ne_none_iff_isSome.1 hw1
    · rintro ⟨e, he, rfl⟩
      simp only [esOf, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he
      exact ⟨⟨n.1, n.2.1, n.2.2, e, rfl, Option.ne_none_iff_isSome.2 he, h0⟩, ⟨e, rfl⟩⟩
  have hinj : Set.InjOn (fun e => LLab.point n.1 n.2.1 n.2.2 e) (esOf σ n : Set St.F) :=
    fun e _ e' _ h => (LLab.point_inj h).2.2.2
  rw [← Set.encard_sdiff_add_encard_inter (lockPts σ) (family n), e1, e2, hinj.encard_image,
    Set.encard_coe_eq_coe_finsetCard]

theorem tsum_guesses_incG (ls : Lin.LState St.F (Free St) ℕ) (w : ℕ) (c : ℕ) :
    ∑' v, (((ls.incG w).addHits w c).guesses v : ℝ≥0∞) = ∑' v, (ls.guesses v : ℝ≥0∞) + 1 := by
  simp only [Lin.LState.addHits, Lin.LState.incG]
  exact Lin.tsum_update_succ _ _

/-- **A loop of guesses** adds one guess for each element, and changes nothing of the tables. -/
theorem forM_guess_supp {β : Type} (l : List β) (f : β → ON St Unit)
    (hf : ∀ b, ∃ w k e, f b = call (Sum.inr (Lin.LCall.guess w k e))) :
    ∀ (t : NB St × Lin.LState St.F (Free St) ℕ),
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (l.forM f) t).support,
      r.2.1 = t.1 ∧ ∑' v, (r.2.2.guesses v : ℝ≥0∞) = ∑' v, (t.2.guesses v : ℝ≥0∞) + l.length := by
  induction l with
  | nil => intro t r hr; simp at hr; subst hr; simp
  | cons b l ih =>
    intro t r hr
    obtain ⟨w, k, e, hb⟩ := hf b
    rw [show (b :: l).forM f = f b >>= fun _ => l.forM f from rfl, hb, mem_both_inr] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [Lin.lockHost_guess, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨h1, h2⟩ := ih _ r hr
    refine ⟨h1, ?_⟩
    rw [h2, tsum_guesses_incG]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem mem_both_inl_call {z : ZB St} {t : NB St × Lin.LState St.F (Free St) ℕ}
    {r : z.Reply × (NB St × Lin.LState St.F (Free St) ℕ)} :
    r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl z) : ON St z.Reply) t).support ↔
      ∃ y ∈ (hostNB St z t.1).support, r = (y.1, y.2, t.2) := by
  rw [lawWith_call]
  simp only [Lin.both, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
theorem mem_both_inr_call {c : Lin.LCall St.F (Free St) ℕ} {t : NB St × Lin.LState St.F (Free St) ℕ}
    {r : c.Reply × (NB St × Lin.LState St.F (Free St) ℕ)} :
    r ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inr c) : ON St c.Reply) t).support ↔
      ∃ y ∈ (Lin.lockHost c t.2).support, r = (y.1, t.1, y.2) := by
  rw [lawWith_call]
  simp only [Lin.both, PMF.support_map, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

theorem guesses_of_read {w : ℕ} {k : Module.Dual St.F (Free St)} {ls : Lin.LState St.F (Free St) ℕ}
    {y : St.F × Lin.LState St.F (Free St) ℕ} (hy : y ∈ (Lin.lockHost (.read w k) ls).support) : y.2.guesses = ls.guesses := by
  rcases h : ls.vec w with _ | x
  · rw [Lin.lockHost_read_none k h] at hy; simp at hy; rw [hy]
  · rw [Lin.lockHost_read_some k h] at hy; simp at hy; rw [hy]; rfl
theorem guesses_of_span {w : ℕ} {k : Module.Dual St.F (Free St)} {ls : Lin.LState St.F (Free St) ℕ}
    {y : Bool × Lin.LState St.F (Free St) ℕ} (hy : y ∈ (Lin.lockHost (.span w k) ls).support) : y.2 = ls := by
  rw [Lin.lockHost_span] at hy; simp at hy; rw [hy]
theorem guesses_of_deal {w : ℕ} {ls : Lin.LState St.F (Free St) ℕ}
    {y : Unit × Lin.LState St.F (Free St) ℕ} (hy : y ∈ (Lin.lockHost (.deal w) ls).support) : y.2.guesses = ls.guesses := by
  rcases h : ls.vec w with _ | x
  · rw [Lin.lockHost_deal_none h] at hy; simp only [PMF.mem_support_map_iff] at hy
    obtain ⟨x, -, rfl⟩ := hy; rfl
  · rw [Lin.lockHost_deal_some h] at hy; simp at hy; rw [hy]

theorem muG_guesses {σ : NB St} {ls ls' : Lin.LState St.F (Free St) ℕ} (h : ls'.guesses = ls.guesses) :
    muG (σ, ls') = muG (σ, ls) := by simp [muG, h]

theorem nameCopy_isSome (σ : NB St) (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) :
    (nameCopy σ lab dig i e).isSome = (σ.T (.g (LLab.point lab dig i e))).isSome := by cases lab <;> rfl

/-- **An honest call at a lock point adds no guess that it does not take off.** -/
theorem muG_namedB (v : ℕ) (α : Fin 2 → St.F) (lab : LLab St) (dig : Dig) (i : Fin St.N)
    (t : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (namedB v α lab dig i) t).support, muG r.2 ≤ muG t := by
  intro r hr
  unfold namedB at hr
  rw [mem_both_inl] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [hostNB_snap_supp hy] at hr
  simp only at hr
  rcases hTN : t.1.TN (lab, dig, i) with _ | ⟨a, v', α'⟩
  · simp only [hTN] at hr
    by_cases hz : zcOf lab i = 0
    · simp only [hz, if_true] at hr
      obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr
      exact muG_mkName_le hy _
    · simp only [hz, if_false] at hr
      rw [mem_both_inr] at hr
      obtain ⟨y, hy, hr⟩ := hr
      have hy2 := guesses_of_span hy
      split at hr
      · rw [mem_both_inr] at hr
        obtain ⟨y', hy', hr⟩ := hr
        obtain ⟨y'', hy'', rfl⟩ := mem_both_inl_call.1 hr
        calc muG (y''.2, y'.2) ≤ muG (t.1, y'.2) := muG_mkName_le hy'' _
          _ = muG (t.1, y.2) := muG_guesses (guesses_of_read hy')
          _ = muG t := by rw [hy2]
      · rw [mem_lawWith_seq] at hr
        obtain ⟨x, hx, hr⟩ := hr
        obtain ⟨hx1, hx2⟩ := forM_guess_supp _ _ (fun b => ⟨_, _, _, rfl⟩) (t.1, y.2) x hx
        obtain ⟨y'', hy'', rfl⟩ := mem_both_inl_call.1 hr
        rw [hx1] at hy''
        have hl := lockPts_mkName hy'' hTN
        have hs : saltPts y''.2 = saltPts t.1 := by
          obtain ⟨hT, hm, -⟩ := hostNB_mkName_supp hy''
          ext w; simp only [saltPts, Set.mem_ofPred_eq, hT, hm]
        have hes : ((univ : Finset St.F).filter fun e => (nameCopy t.1 lab dig i e).isSome) = esOf t.1 (lab, dig, i) := by
          simp only [esOf, nameCopy_isSome]
        rw [hes, Finset.length_toList] at hx2
        have hpc : ((pendChkU y''.2).encard : ℝ≥0∞) ≤ (pendChkU t.1).encard := by
          obtain ⟨hT, hm, hTN'⟩ := hostNB_mkName_supp hy''
          suffices hsub : pendChkU y''.2 ⊆ pendChkU t.1 by exact_mod_cast Set.encard_le_encard hsub
          rintro w ⟨d, j, e, rfl, hw1, hw2, hw3⟩
          refine ⟨d, j, e, rfl, by rwa [← hT], ?_, by rwa [← hm]⟩
          rcases hTN' with h | ⟨h0, h⟩
          · rwa [← h]
          · rw [h] at hw2
            by_cases hn : ((.check : LLab St), d, j) = (lab, dig, i)
            · rw [hn] at hw2; simp at hw2
            · rwa [update_of_ne hn] at hw2
        simp only [muG]
        rw [hx2, hy2, hs, hl]
        push_cast
        calc ∑' (v : ℕ), (t.2.guesses v : ℝ≥0∞) + ((#(esOf t.1 (lab, dig, i)) : ℕ) : ℝ≥0∞) + ((lockPts y''.2).encard : ℝ≥0∞) +
              ((pendChkU y''.2).encard : ℝ≥0∞) + ((saltPts t.1).encard : ℝ≥0∞)
            ≤ ∑' (v : ℕ), (t.2.guesses v : ℝ≥0∞) + ((#(esOf t.1 (lab, dig, i)) : ℕ) : ℝ≥0∞) + ((lockPts y''.2).encard : ℝ≥0∞) +
              ((pendChkU t.1).encard : ℝ≥0∞) + ((saltPts t.1).encard : ℝ≥0∞) := by gcongr
          _ = _ := by ring
  · simp only [hTN] at hr
    rw [mem_lawWith_pure] at hr
    rw [hr]

/-- **The guesses before a full digest take its salt points off.** -/
theorem muG_preFullB (v : ℕ) (dig : Dig) (α : Fin 2 → St.F) (t : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (preFullB v dig α) t).support, muG r.2 ≤ muG t := by
  intro r hr
  unfold preFullB at hr
  rw [mem_both_inl] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [hostNB_snap_supp hy] at hr
  simp only at hr
  split at hr
  · rw [mem_lawWith_pure] at hr; rw [hr]
  · rw [mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    set pts := (univ : Finset (Fin (St.f + 1) → St.F)).filter fun φq =>
      (t.1.T (.g (.salt dig φq))).isSome ∧ GIn.salt dig φq ∉ t.1.marked with hpts
    set cks := (univ : Finset (Fin St.N × St.F)).filter fun p =>
      (t.1.T (.g (.check dig p.1 p.2))).isSome ∧ t.1.TN (.check, dig, p.1) = none ∧
        GIn.check dig p.1 p.2 ∉ t.1.marked with hcks
    obtain ⟨hx1, hx2⟩ := forM_guess_supp pts.toList _ (fun b => ⟨_, _, _, rfl⟩) (t.1, t.2) x hx
    rw [mem_lawWith_seq] at hr
    obtain ⟨x2, hx2m, hr⟩ := hr
    obtain ⟨y', hy', rfl⟩ := mem_both_inl_call.1 hx2m
    rw [hx1] at hy'
    have hm := hostNB_mark_supp hy'
    rw [mem_lawWith_seq] at hr
    obtain ⟨x3, hx3, hr⟩ := hr
    obtain ⟨hx31, hx32⟩ := forM_guess_supp cks.toList _ (fun b => ⟨_, _, _, rfl⟩) (y'.2, x.2.2) x3 hx3
    obtain ⟨y'', hy'', rfl⟩ := mem_both_inl_call.1 hr
    rw [hx31] at hy''
    have hm' := hostNB_mark_supp hy''
    rw [Finset.length_toList] at hx2 hx32
    have hl : lockPts y''.2 = lockPts t.1 := by rw [hm', hm]; rfl
    have hS : saltPts t.1 = saltPts y''.2 ∪ ((fun φq => GIn.salt dig φq) '' (pts : Set (Fin (St.f + 1) → St.F))) := by
      ext w; constructor
      · rintro ⟨d, φq, rfl, h1, h2⟩
        by_cases hw : GIn.salt d φq ∈ ((fun φq => GIn.salt dig φq) '' (pts : Set (Fin (St.f + 1) → St.F)))
        · exact Or.inr hw
        · left; refine ⟨d, φq, rfl, by rw [hm', hm]; exact h1, ?_⟩
          rw [hm', hm]; rintro ((h | h) | h)
          · exact h2 h
          · exact hw h
          · obtain ⟨p, -, hp⟩ := h; cases hp
      · rintro (⟨d, φq, rfl, h1, h2⟩ | ⟨φq, hφ, rfl⟩)
        · rw [hm', hm] at h1 h2
          exact ⟨d, φq, rfl, h1, fun h => h2 (Or.inl (Or.inl h))⟩
        · simp only [hpts, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hφ
          exact ⟨dig, φq, rfl, Option.ne_none_iff_isSome.2 hφ.1, hφ.2⟩
    have hSd : Disjoint (saltPts y''.2) ((fun φq => GIn.salt dig φq) '' (pts : Set (Fin (St.f + 1) → St.F))) := by
      rw [Set.disjoint_left]
      rintro w ⟨d, φq, rfl, -, h2⟩ hw
      rw [hm', hm] at h2; exact h2 (Or.inl (Or.inr hw))
    have hSi : Set.InjOn (fun φq => GIn.salt dig φq) (pts : Set (Fin (St.f + 1) → St.F)) := fun a _ b _ h => by
      cases h; rfl
    have hC : pendChkU t.1 = pendChkU y''.2 ∪ ((fun p : Fin St.N × St.F => GIn.check dig p.1 p.2) '' (cks : Set (Fin St.N × St.F))) := by
      ext w; constructor
      · rintro ⟨d, j, e, rfl, h1, h2, h3⟩
        by_cases hw : GIn.check d j e ∈ ((fun p : Fin St.N × St.F => GIn.check dig p.1 p.2) '' (cks : Set (Fin St.N × St.F)))
        · exact Or.inr hw
        · left; refine ⟨d, j, e, rfl, by rw [hm', hm]; exact h1, by rw [hm', hm]; exact h2, ?_⟩
          rw [hm', hm]; rintro ((h | h) | h)
          · exact h3 h
          · obtain ⟨φq, -, hp⟩ := h; cases hp
          · exact hw h
      · rintro (⟨d, j, e, rfl, h1, h2, h3⟩ | ⟨p, hp, rfl⟩)
        · rw [hm', hm] at h1 h2 h3
          exact ⟨d, j, e, rfl, h1, h2, fun h => h3 (Or.inl (Or.inl h))⟩
        · simp only [hcks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
          exact ⟨dig, p.1, p.2, rfl, Option.ne_none_iff_isSome.2 hp.1, hp.2.1, hp.2.2⟩
    have hCd : Disjoint (pendChkU y''.2) ((fun p : Fin St.N × St.F => GIn.check dig p.1 p.2) '' (cks : Set (Fin St.N × St.F))) := by
      rw [Set.disjoint_left]
      rintro w ⟨d, j, e, rfl, -, -, h3⟩ hw
      rw [hm', hm] at h3; exact h3 (Or.inr hw)
    have hCi : Set.InjOn (fun p : Fin St.N × St.F => GIn.check dig p.1 p.2) (cks : Set (Fin St.N × St.F)) :=
      fun a _ b _ h => by simp only [GIn.check.injEq] at h; exact Prod.ext h.2.1 h.2.2
    have hcs : (saltPts t.1).encard = (saltPts y''.2).encard + pts.card := by
      rw [hS, Set.encard_union_eq hSd, hSi.encard_image, Set.encard_coe_eq_coe_finsetCard]
    have hcc : (pendChkU t.1).encard = (pendChkU y''.2).encard + cks.card := by
      rw [hC, Set.encard_union_eq hCd, hCi.encard_image, Set.encard_coe_eq_coe_finsetCard]
    simp only [muG]
    rw [hx32, hx2, hl, hcs, hcc]
    push_cast
    rw [le_iff_eq_or_lt]; left; ring

/-- A new entry at a lock point whose name exists adds no guess. -/
theorem muG_pt_named {σ : NB St} {lab : LLab St} {dig : Dig} {i : Fin St.N} {e : St.F}
    (hn : σ.TN (lab, dig, i) ≠ none) {y : _} (hy : y ∈ (hostNB St (.pt (.g (LLab.point lab dig i e))) σ).support)
    (ls : Lin.LState St.F (Free St) ℕ) : muG (y.2, ls) ≤ muG (σ, ls) := by
  rcases hostNB_pt_supp hy with h | ⟨h0, hT, hTN, hm⟩
  · rw [h]
  · have h1 : lockPts y.2 ⊆ lockPts σ := by
      rintro w ⟨lab', dig', i', e', rfl, hw1, hw2⟩
      by_cases hz : Point.g (LLab.point lab' dig' i' e') = Point.g (LLab.point lab dig i e)
      · obtain ⟨rfl, rfl, rfl, -⟩ := LLab.point_inj (Point.g.inj hz)
        rw [hTN] at hw2; exact absurd hw2 hn
      · refine ⟨lab', dig', i', e', rfl, ?_, by rwa [← hTN]⟩
        rw [hT, update_of_ne hz] at hw1; exact hw1
    have h2 : saltPts y.2 ⊆ saltPts σ := by
      rintro w ⟨d, φq, rfl, hw1, hw2⟩
      have hz : Point.g (GIn.salt d φq) ≠ Point.g (LLab.point lab dig i e) := fun h => by
        have h' := Point.g.inj h
        cases lab <;> simp [LLab.point] at h'
      refine ⟨d, φq, rfl, ?_, by rwa [← hm]⟩
      rw [hT, update_of_ne hz] at hw1; exact hw1
    have h3 : pendChkU y.2 ⊆ pendChkU σ := by
      rintro w ⟨d, j, e', rfl, hw1, hw2, hw3⟩
      by_cases hz : Point.g (GIn.check d j e') = Point.g (LLab.point lab dig i e)
      · have h' := Point.g.inj hz
        cases lab <;> simp only [LLab.point, reduceCtorEq, GIn.check.injEq] at h'
        obtain ⟨rfl, rfl, rfl⟩ := h'
        rw [hTN] at hw2; exact absurd hw2 hn
      · refine ⟨d, j, e', rfl, ?_, by rwa [← hTN], by rwa [← hm]⟩
        rw [hT, update_of_ne hz] at hw1; exact hw1
    simp only [muG]
    gcongr

theorem ptMark_lock (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) :
    ptMark (.g (LLab.point lab dig i e)) = true := by cases lab <;> rfl

/-- A call of the table adds at most two guesses to the potential at a lock or salt point, and none elsewhere. -/
theorem muG_pt {z : Point St} {t : NB St × Lin.LState St.F (Free St) ℕ} {y : z.Ans × NB St}
    (hy : y ∈ (hostNB St (.pt z) t.1).support) : muG (y.2, t.2) ≤ muG t + 2 * (ptMark z).toNat := by
  rcases hostNB_pt_supp hy with h | ⟨h0, hT, hTN, hm⟩
  · rw [h]; exact le_self_add
  · exact muG_update t.2 z (fun w hw => by rw [hT, update_of_ne hw]) hTN hm

/-- **The adversary's call at a lock point adds at most two guesses**, for a call of the table `ord` that adds at most two,
and none once the name exists. -/
theorem muG_advNamed (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (ord : ON St lab.Ans)
    (hnew : ∀ t' r', r' ∈ (lawWith (Lin.both (hostNB St)) ord t').support → muG r'.2 ≤ muG t' + 2)
    (hnamed : ∀ t' r', t'.1.TN (lab, dig, i) ≠ none → r' ∈ (lawWith (Lin.both (hostNB St)) ord t').support →
      muG r'.2 ≤ muG t')
    (t : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (advNamed lab dig i e ord) t).support, muG r.2 ≤ muG t + 2 := by
  intro r hr
  unfold advNamed at hr
  rw [mem_both_inl] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [hostNB_snap_supp hy] at hr
  simp only at hr
  rcases hTN : t.1.TN (lab, dig, i) with _ | ⟨a, v, α⟩
  · simp only [hTN] at hr
    exact hnew _ r hr
  · simp only [hTN] at hr
    have hn : t.1.TN (lab, dig, i) ≠ none := by rw [hTN]; simp
    have ord_le : ∀ (ls : Lin.LState St.F (Free St) ℕ) (r' : _),
        r' ∈ (lawWith (Lin.both (hostNB St)) ord (t.1, ls)).support → muG r'.2 ≤ muG (t.1, ls) :=
      fun ls r' hr' => hnamed (t.1, ls) r' hn hr'
    split_ifs at hr with hz hE
    · rw [mem_lawWith_pure] at hr; rw [hr]; exact le_self_add
    · exact (ord_le t.2 r hr).trans le_self_add
    · rw [mem_both_inr] at hr
      obtain ⟨y, hy, hr⟩ := hr
      have hy2 := guesses_of_span hy
      split at hr
      · rw [mem_both_inr] at hr
        obtain ⟨y', hy', hr⟩ := hr
        split at hr
        · rw [mem_lawWith_pure] at hr; rw [hr]
          rw [muG_guesses (guesses_of_read hy'), hy2]; exact le_self_add
        · refine (ord_le y'.2 r hr).trans ?_
          rw [muG_guesses (guesses_of_read hy'), hy2]; exact le_self_add
      · rw [mem_both_inr] at hr
        obtain ⟨y', hy', hr⟩ := hr
        rw [Lin.lockHost_guess, PMF.support_pure, Set.mem_singleton_iff] at hy'
        subst hy'
        refine (ord_le _ r hr).trans ?_
        simp only [muG, tsum_guesses_incG, hy2]
        calc ∑' v, (t.2.guesses v : ℝ≥0∞) + 1 + ((lockPts t.1).encard : ℝ≥0∞) + ((pendChkU t.1).encard : ℝ≥0∞) +
              ((saltPts t.1).encard : ℝ≥0∞)
            = (∑' v, (t.2.guesses v : ℝ≥0∞) + ((lockPts t.1).encard : ℝ≥0∞) + ((pendChkU t.1).encard : ℝ≥0∞) +
              ((saltPts t.1).encard : ℝ≥0∞)) + 1 := by ring
          _ ≤ _ + 2 := by gcongr; norm_num

/-- **The adversary's call adds at most two guesses.** -/
theorem muG_advB (z : GIn St) (t : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (lawWith (Lin.both (hostNB St)) (advB z) t).support, muG r.2 ≤ muG t + 2 := by
  intro r hr
  have ptle : ∀ (w : GIn St) (t' : NB St × Lin.LState St.F (Free St) ℕ) (r' : _),
      r' ∈ (lawWith (Lin.both (hostNB St)) (call (Sum.inl (ZB.pt (.g w))) : ON St _) t').support →
      muG r'.2 ≤ muG t' + 2 := by
    intro w t' r' hr'
    obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr'
    have h1 : (((ptMark (Point.g w)).toNat : ℕ) : ℝ≥0∞) ≤ 1 := by exact_mod_cast Bool.toNat_le _
    calc muG (y.2, t'.2) ≤ muG t' + 2 * (((ptMark (Point.g w)).toNat : ℕ) : ℝ≥0∞) := muG_pt (z := .g w) (t := t') hy
      _ ≤ muG t' + 2 * 1 := by gcongr
      _ = muG t' + 2 := by ring
  cases z with
  | tag dig b i j e =>
    refine muG_advNamed (.tag b j) dig i e _ (fun t' r' hr' => ptle (.tag dig b i j e) t' r' hr') (fun t' r' hn hr' => ?_) t r hr
    obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr'; exact muG_pt_named (lab := .tag b j) (e := e) hn hy _
  | check dig i e =>
    unfold advB at hr
    rw [mem_both_inl] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [hostNB_snap_supp hy] at hr
    simp only at hr
    split at hr
    · split_ifs at hr with hψ
      · exact ptle (.check dig i e) t r hr
      · rw [mem_both_inr] at hr
        obtain ⟨y1, hy1, hr⟩ := hr
        have hg1 := guesses_of_span hy1
        split at hr
        · rw [mem_both_inr] at hr
          obtain ⟨y2, hy2, hr⟩ := hr
          have hg2 := guesses_of_read hy2
          split_ifs at hr
          · obtain ⟨y3, hy3, rfl⟩ := mem_both_inl_call.1 hr
            calc muG (y3.2, y2.2) ≤ muG (t.1, y2.2) := muG_mkName_le hy3 _
              _ = muG (t.1, y1.2) := muG_guesses hg2
              _ = muG t := by rw [hg1]
              _ ≤ muG t + 2 := le_self_add
          · refine (ptle (.check dig i e) _ r hr).trans ?_
            rw [muG_guesses hg2, hg1]
        · refine (ptle (.check dig i e) _ r hr).trans ?_
          rw [hg1]
    · exact muG_advNamed .check dig i e _ (fun t' r' hr' => ptle (.check dig i e) t' r' hr') (fun t' r' hn hr' => by
        obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr'; exact muG_pt_named (lab := .check) (e := e) hn hy _) _ r hr
  | key dig i e =>
    refine muG_advNamed .key dig i e _ (fun t' r' hr' => ptle (.key dig i e) t' r' hr') (fun t' r' hn hr' => ?_) t r hr
    obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr'; exact muG_pt_named (lab := .key) (e := e) hn hy _
  | pad dig i e =>
    refine muG_advNamed .pad dig i e _ (fun t' r' hr' => ptle (.pad dig i e) t' r' hr') (fun t' r' hn hr' => ?_) t r hr
    obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr'; exact muG_pt_named (lab := .pad) (e := e) hn hy _
  | table ex ents => simp only [advB] at hr; exact ptle (.table ex ents) t r hr
  | digest b => simp only [advB] at hr; exact ptle (.digest b) t r hr
  | mult d => simp only [advB] at hr; exact ptle (.mult d) t r hr
  | salt d φq => simp only [advB] at hr; exact ptle (.salt d φq) t r hr

theorem oG_pt (z : Point St) : (oG (.pt z)).toNat = (ptMark z).toNat := by cases z <;> rfl

/-- **Each lock call adds at most two guesses to the potential, and only a marked one adds any.** -/
theorem muG_tB (c : LC St) (t : NB St × Lin.LState St.F (Free St) ℕ) :
    ∀ r ∈ (hNC c t).support, muG r.2 ≤ muG t + 2 * (oG c).toNat := by
  intro r hr
  unfold hNC at hr
  cases c with
  | pt z =>
    obtain ⟨y, hy, rfl⟩ := mem_both_inl_call.1 hr
    rw [oG_pt]; exact muG_pt hy
  | deal v ψ =>
    simp only [tB] at hr
    rw [mem_both_inl] at hr
    obtain ⟨y, hy, hr⟩ := hr
    obtain ⟨y', hy', rfl⟩ := mem_both_inr_call.1 hr
    obtain ⟨hT, hTN, hm⟩ := hostNB_dealK_supp hy
    have e1 : lockPts y.2 = lockPts t.1 := by ext w; simp only [lockPts, Set.mem_ofPred_eq, hT, hTN]
    have e2 : saltPts y.2 = saltPts t.1 := by ext w; simp only [saltPts, Set.mem_ofPred_eq, hT, hm]
    have e3 : pendChkU y.2 = pendChkU t.1 := by ext w; simp only [pendChkU, Set.mem_ofPred_eq, hT, hTN, hm]
    simp only [muG, e1, e2, e3, guesses_of_deal hy']
    exact le_self_add
  | rowVal v b α i =>
    obtain ⟨y, hy, rfl⟩ := mem_both_inr_call.1 hr
    rw [muG_guesses (guesses_of_read hy)]; exact le_self_add
  | keyVal v α =>
    obtain ⟨y, hy, rfl⟩ := mem_both_inr_call.1 hr
    rw [muG_guesses (guesses_of_read hy)]; exact le_self_add
  | named v α lab dig i => exact (muG_namedB v α lab dig i t r hr).trans le_self_add
  | preFull v dig α => exact (muG_preFullB v dig α t r hr).trans le_self_add
  | adv z => simpa [oG] using muG_advB z t r hr

/-! ### The marked calls of a move -/
section CallsK
variable {Q β γ : Type} {R : Q → Type} {o : Q → Bool}
theorem ck_zero {p : Prog Q R β} {f : β → Prog Q R γ} {m : ℕ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o m) :
    (p >>= f).Calls o m := by simpa using Prog.Calls.bind hp hf
theorem ck_one {p : Prog Q R β} {f : β → Prog Q R γ} {m : ℕ} (hp : p.Calls o 1) (hf : ∀ x, (f x).Calls o m) :
    (p >>= f).Calls o (m + 1) := by simpa [add_comm] using Prog.Calls.bind hp hf
theorem ck_mono {p : Prog Q R β} {a b : ℕ} (h : p.Calls o a) (hab : a ≤ b) : p.Calls o b := h.mono hab
end CallsK

/-- The marked calls of a move: one for the adversary's call of `G`, and for a vote one for each check of its
notarization and one for its salt point. -/
def wG (x : Move St) : ℕ := if x.isG then 1 else if x.isVote then St.N + 1 else 0

theorem oG_false_pt_h (x : Bytes) : oG (LC.pt (St := St) (.h x)) = false := rfl

/-- The reads when a digest becomes full make one marked call, at the salt point. -/
theorem touchL_calls (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) :
    (touchL a s i v M dig).Calls oG 1 := by
  simp only [touchL]
  split
  · simp only [lG, lH, digest, challengeOf]
    refine ck_zero (Prog.Calls.call_zero rfl 0) fun _ => ?_
    refine ck_zero (Prog.Calls.call_zero rfl 0) fun _ => ?_
    refine ck_one (m := 0) (Prog.Calls.call_one _) fun _ => ?_
    repeat (first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.call_zero rfl _
      | refine ck_zero ?_ fun _ => ?_)
  · exact Prog.Calls.pure _ _

/-- The checks of a notarization make one marked call for each party. -/
theorem passesL_calls (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    (passesL s v M dig φ listed chks).Calls oG St.N := by
  simp only [passesL]
  have := Prog.Calls.each (o := oG) (n := St.N) (a := 1)
    (f := fun j => (call (LC.adv (.check dig j (Locks.evalRow φ (St.x j)))) >>= fun h => pure (chks j = h) : OL St Prop))
    (fun j => by simpa using ck_one (m := 0) (Prog.Calls.call_one (LC.adv _)) fun _ => Prog.Calls.pure _ 0)
  simpa using Prog.Calls.bind this fun _ => Prog.Calls.pure _ 0

section CallsK2
variable {Q β γ : Type} {R : Q → Type} {o : Q → Bool}
theorem ck_last {p : Prog Q R β} {f : β → Prog Q R γ} {m : ℕ} (hp : p.Calls o m) (hf : ∀ x, (f x).Calls o 0) :
    (p >>= f).Calls o m := by simpa using Prog.Calls.bind hp hf
theorem ck_each0 {n : ℕ} {f : Fin n → Prog Q R β} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each hf
end CallsK2

/-- **The marked calls of a move.** -/
theorem stepL_calls (a : Rho × Mat) (x : Move St) (s : State St) : (stepL St a x s).Calls oG (wG x) := by
  cases x with
  | hash y => exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  | oracle z => exact Prog.Calls.map (by simpa [wG, Move.isG] using Prog.Calls.call_one (o := oG) (LC.adv z))
  | key κ r o =>
    simp only [stepL]; split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | table κ g =>
    simp only [stepL]; split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | entry i κ e ents =>
    simp only [stepL, lG]; split_ifs
    · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | deal v ψ =>
    simp only [stepL]; split_ifs
    · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | notarize i v M =>
    have hw : wG (St := St) (.notarize i v M) = St.N + 1 := by simp [wG, Move.isG, Move.isVote]
    rw [hw]
    refine ck_mono (a := 1) ?_ (by omega)
    simp only [stepL, lG]
    split
    · split_ifs
      · repeat (first
          | exact Prog.Calls.pure _ _
          | exact Prog.Calls.call_zero rfl _
          | exact ck_last (touchL_calls _ _ _ _ _ _) fun _ => Prog.Calls.pure _ 0
          | exact ck_each0 fun _ => Prog.Calls.call_zero rfl 0
          | refine Prog.Calls.ite ?_ ?_
          | refine ck_zero ?_ fun _ => ?_)
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | finalize i v M φ listed chks =>
    have hw : wG (St := St) (.finalize i v M φ listed chks) = St.N + 1 := by simp [wG, Move.isG, Move.isVote]
    rw [hw]
    simp only [stepL, lG, lH, digest, challengeOf]
    split
    · split
      · split
        · split_ifs
          · refine ck_zero (Prog.Calls.call_zero rfl 0) fun _ => ?_
            refine Prog.Calls.bind (passesL_calls _ _ _ _ _ _ _) fun ok => ?_
            refine Prog.Calls.ite ?_ (Prog.Calls.pure _ _)
            refine ck_one (m := 0) (Prog.Calls.call_one _) fun _ => ?_
            repeat (first
              | exact Prog.Calls.pure _ _
              | exact Prog.Calls.call_zero rfl _
              | refine ck_each0 fun _ => ?_
              | refine ck_zero ?_ fun _ => ?_)
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

/-! ### The guesses of the named run -/
theorem wG_eq (x : Move St) : wG x = 1 * (Move.isG x).toNat + (St.N + 1) * (Move.isVote x).toNat := by
  cases x <;> simp [wG, Move.isG, Move.isVote]

/-- **The adversary's program makes at most `qG + (N + 1) qV` marked calls.** -/
theorem served_calls (a : Rho × Mat) (𝒜 : Adversary St) (qG qV : ℕ) (hG : (𝒜 a).Calls Move.isG qG)
    (hV : (𝒜 a).Calls Move.isVote qV) (s : State St) :
    ((𝒜 a).serve (stepL St a) s).Calls oG (1 * qG + (St.N + 1) * qV) := by
  have := Prog.Calls.serve_sum (I := (univ : Finset Bool)) (fun b => if b then Move.isG else Move.isVote)
    (fun b => if b then 1 else St.N + 1) (o' := oG) (h := stepL St a)
    (fun x s => by simpa [Fintype.sum_bool, wG_eq, add_comm] using stepL_calls a x s)
    (p := 𝒜 a) (m := fun b => if b then qG else qV) (fun b _ => by cases b <;> simpa) s
  simpa [Fintype.sum_bool, add_comm] using this

theorem muG_start : muG (St := St) (NB.empty, Lin.LState.empty) = 0 := by
  have h1 : lockPts (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
    obtain ⟨-, -, -, -, -, h, -⟩ := hw; exact h rfl
  have h2 : saltPts (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
    obtain ⟨-, -, -, h, -⟩ := hw; exact h rfl
  have h3 : pendChkU (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
    obtain ⟨-, -, -, -, h, -⟩ := hw; exact h rfl
  simp [muG, h1, h2, h3, Lin.LState.empty]

/-- **The guesses of the named run.** -/
theorem guesses_end (a : Rho × Mat) (𝒜 : Adversary St) (qG qV : ℕ) (hG : (𝒜 a).Calls Move.isG qG)
    (hV : (𝒜 a).Calls Move.isVote qV) :
    ∀ r ∈ (lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty)).support,
      ∑' v, (r.2.2.guesses v : ℝ≥0∞) ≤ ((2 * (qG + (St.N + 1) * qV) : ℕ) : ℝ≥0∞) := by
  intro r hr
  have hc := served_calls a 𝒜 qG qV hG hV .empty
  have := lawWith_grows_e (h := hNC) (o := oG) (μ := muG) (k := 2) (fun c t r hr => by simpa using muG_tB c t r hr)
    (Prog.Calls.law hc) (NB.empty, Lin.LState.empty) r hr
  rw [muG_start, zero_add] at this
  refine le_trans ?_ (this.trans (by simp))
  simp only [muG]
  exact le_add_right (le_add_right (le_add_right le_rfl))

theorem lawWith_hNC {β : Type} (p : OL St β) (t : NB St × Lin.LState St.F (Free St) ℕ) :
    lawWith hNC p t = lawWith (Lin.both (hostNB St)) (p.via tB) t := (lawWith_via _ p t).symm

/-- **A guess of the named run hits with chance at most its guesses over `|F|`.** -/
theorem hits_end (a : Rho × Mat) (𝒜 : Adversary St) (qG qV : ℕ) (hG : (𝒜 a).Calls Move.isG qG)
    (hV : (𝒜 a).Calls Move.isVote qV) :
    mean (lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty))
        (fun r => ind (∃ v, 0 < r.2.2.hits v)) ≤
      ((2 * (qG + (St.N + 1) * qV) : ℕ) : ℝ≥0∞) * (Fintype.card St.F : ℝ≥0∞)⁻¹ := by
  have hg := guesses_end a 𝒜 qG qV hG hV
  rw [lawWith_hNC] at hg ⊢
  exact Lin.hits_le_of (hostNB St) NB.empty hg

/-! ## The collisions -/
theorem mean_unif_ind_le {Y : Type} [Fintype Y] [Nonempty Y] (E : Y → Prop) :
    mean (PMF.uniformOfFintype Y) (fun a => ind (E a)) = ((univ.filter E).card : ℝ≥0∞) / Fintype.card Y := by
  simp only [mean, PMF.uniformOfFintype_apply, tsum_fintype, ind]
  rw [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A uniform value lands in a set with chance at most its size over the type's. -/
theorem mean_unif_mem_le {Y : Type} [Fintype Y] [Nonempty Y] (S : Set Y) :
    mean (PMF.uniformOfFintype Y) (fun a => ind (a ∈ S)) ≤ (S.encard : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [mean_unif_ind_le, ENNReal.div_eq_inv_mul, mul_comm]
  gcongr
  have h : (((univ.filter fun a => a ∈ S).card : ℕ) : ℕ∞) = S.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]; congr 1; ext a; simp
  have h' : ((((univ.filter fun a => a ∈ S).card : ℕ) : ℕ∞) : ℝ≥0∞) = (S.encard : ℝ≥0∞) := by rw [h]
  rw [← h']; simp

/-- The entries at check points whose name is not made yet. -/
def pendCheck (σ : NB St) : Set (GIn St) :=
  {z | ∃ d j e, z = .check d j e ∧ σ.T (.g z) ≠ none ∧ σ.TN (.check, d, j) = none}
/-- The blocks and digests whose digest and multipliers the table holds. -/
def digKeys (σ : NB St) : Set Bytes := {b | σ.T (.g (.digest b)) ≠ none}
def multKeys (σ : NB St) : Set Dig := {d | σ.T (.g (.mult d)) ≠ none}
/-- The tables whose digest the table holds. -/
def tabKeys (σ : NB St) : Set (Bytes × (ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16)))) :=
  {p | σ.T (.g (.table p.1 p.2)) ≠ none}
/-- The chance that a check value takes a given value. -/
abbrev epsC : ℝ≥0∞ := (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞)⁻¹
/-- The flag of collision, with a debt for each check entry whose name is not made yet. -/
def psiC (t : NB St × Lin.LState St.F (Free St) ℕ) : ℝ≥0∞ := ind t.1.coll + ((pendCheck t.1).encard : ℝ≥0∞) * epsC
/-- The calls of the tables that may collide: at a digest, multipliers or a check. -/
def oZ : ZB St ⊕ Lin.LCall St.F (Free St) ℕ → Bool
  | .inl (.pt (.g (.digest _))) => true | .inl (.pt (.g (.mult _))) => true | .inl (.pt (.g (.check ..))) => true
  | .inl (.pt (.g (.table ..))) => true
  | _ => false
/-- The chance of a collision at such a call, with at most `M0` digests and multipliers in the table. -/
def deltaC (M0 : ℕ) : ℝ≥0∞ :=
  M0 * (Fintype.card Dig : ℝ≥0∞)⁻¹ + M0 * (Fintype.card (Fin 2 → St.F) : ℝ≥0∞)⁻¹ + epsC
/-- At most `M0` digests and multipliers, with `n` more to come. -/
def InvC (M0 : ℕ) (n : ℕ) (t : NB St × Lin.LState St.F (Free St) ℕ) : Prop :=
  ((digKeys t.1).encard : ℕ∞) + n ≤ M0 ∧ ((multKeys t.1).encard : ℕ∞) + n ≤ M0 ∧ ((tabKeys t.1).encard : ℕ∞) + n ≤ M0

theorem ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

/-- The pending checks change only at the point set. -/
theorem pendCheck_sub {σ σ' : NB St} (z : Point St) (hT : ∀ w, .g w ≠ z → σ'.T (.g w) = σ.T (.g w))
    (hTN : σ'.TN = σ.TN) : pendCheck σ' ⊆ pendCheck σ ∪ {w | .g w = z ∧ ∃ d j e, w = GIn.check d j e ∧ σ.TN (.check, d, j) = none} := by
  rintro w ⟨d, j, e, rfl, h1, h2⟩
  by_cases hz : Point.g (GIn.check d j e) = z
  · exact Or.inr ⟨hz, d, j, e, rfl, by rwa [← hTN]⟩
  · exact Or.inl ⟨d, j, e, rfl, by rwa [← hT _ hz], by rwa [← hTN]⟩

/-- The tables after a new entry at `z`. -/
def newSt (σ : NB St) (z : Point St) (a : z.Ans) : NB St :=
  { σ with T := update σ.T z (some a), coll := σ.coll ∨ newColl σ z a }

theorem hostNB_pt_none {σ : NB St} {z : Point St} (hz : σ.T z = none) :
    hostNB St (.pt z) σ = (Point.law z).map fun a => (a, newSt σ z a) := by
  simp only [hostNB, hz]; rfl

/-- **A call of the table at a point collides with chance at most `deltaC`, and only at a marked point.** -/
theorem psiC_pt (M0 n : ℕ) (z : Point St) (s : NB St × Lin.LState St.F (Free St) ℕ) (hI : InvC M0 n s) :
    mean (hostNB St (.pt z) s.1) (fun r => psiC (r.2, s.2)) ≤
      psiC s + (oZ (.inl (.pt z) : ZB St ⊕ Lin.LCall St.F (Free St) ℕ)).toNat * deltaC (St := St) M0 := by
  set σ := s.1 with hσ
  rcases hz : σ.T z with _ | a0
  swap
  · simp only [hostNB, hz, mean_pure]; exact le_self_add
  rw [hostNB_pt_none hz, mean_map]
  simp only
  have hsub : ∀ a, pendCheck (newSt σ z a) ⊆
      pendCheck σ ∪ {w | .g w = z ∧ ∃ d j e, w = GIn.check d j e ∧ σ.TN (.check, d, j) = none} := fun a =>
    pendCheck_sub z (fun w hw => by simp [newSt, update_of_ne hw]) rfl
  -- off the marked points: no collision and no new pending check
  have off : (∀ a, ¬ newColl σ z a) →
      (∀ w, Point.g w = z → ∀ d j e, w = GIn.check d j e → σ.TN (.check, d, j) ≠ none) →
      mean (Point.law z) (fun a => psiC (newSt σ z a, s.2)) ≤ psiC s := by
    intro hc he
    refine mean_le _ fun a _ => ?_
    have h2 : pendCheck (newSt σ z a) ⊆ pendCheck σ := by
      intro w hw
      rcases hsub a hw with h | ⟨hz', d, j, e, rfl, hn'⟩
      · exact h
      · exact absurd hn' (he _ hz' d j e rfl)
    have h3 : ((pendCheck (newSt σ z a)).encard : ℝ≥0∞) ≤ (pendCheck σ).encard :=
      ENat.toENNReal_le.2 (Set.encard_le_encard h2)
    have h1 : ind (σ.coll ∨ newColl σ z a) = ind σ.coll := by simp [hc a]
    rw [show psiC (newSt σ z a, s.2) = ind (σ.coll ∨ newColl σ z a) +
        ((pendCheck (newSt σ z a)).encard : ℝ≥0∞) * epsC from rfl,
      show psiC s = ind σ.coll + ((pendCheck σ).encard : ℝ≥0∞) * epsC from rfl, h1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 zero_le)
  -- a collision with a value among a set of old ones
  have meet : ∀ (S : Set z.Ans), (∀ a, newColl σ z a → a ∈ S) →
      (∀ w, Point.g w = z → ∀ d j e, w = GIn.check d j e → σ.TN (.check, d, j) ≠ none) →
      mean (Point.law z) (fun a => psiC (newSt σ z a, s.2)) ≤ psiC s + mean (Point.law z) (fun a => ind (a ∈ S)) := by
    intro S hc he
    calc _ ≤ mean (Point.law z) (fun a => psiC s + ind (a ∈ S)) := mean_mono _ fun a _ => by
          have h2 : pendCheck (newSt σ z a) ⊆ pendCheck σ := by
            intro w hw
            rcases hsub a hw with h | ⟨hz', d, j, e, rfl, hn'⟩
            · exact h
            · exact absurd hn' (he _ hz' d j e rfl)
          have h3 : ((pendCheck (newSt σ z a)).encard : ℝ≥0∞) ≤ (pendCheck σ).encard :=
            ENat.toENNReal_le.2 (Set.encard_le_encard h2)
          have h4 : ind (σ.coll ∨ newColl σ z a) ≤ ind σ.coll + ind (a ∈ S) :=
            (ind_or_le _ _).trans (add_le_add le_rfl (ind_mono (hc a)))
          rw [show psiC (newSt σ z a, s.2) = ind (σ.coll ∨ newColl σ z a) +
            ((pendCheck (newSt σ z a)).encard : ℝ≥0∞) * epsC from rfl,
            show psiC s = ind σ.coll + ((pendCheck σ).encard : ℝ≥0∞) * epsC from rfl]
          calc ind (σ.coll ∨ newColl σ z a) + ((pendCheck (newSt σ z a)).encard : ℝ≥0∞) * epsC
              ≤ ind σ.coll + ind (a ∈ S) + ((pendCheck σ).encard : ℝ≥0∞) * epsC :=
                add_le_add h4 ((by gcongr))
            _ = ind σ.coll + ((pendCheck σ).encard : ℝ≥0∞) * epsC + ind (a ∈ S) := by ring
      _ = psiC s + mean (Point.law z) (fun a => ind (a ∈ S)) := by rw [mean_add, mean_const]
  have hD : ((digKeys σ).encard : ℝ≥0∞) ≤ M0 := by
    have := hI.1; exact_mod_cast le_trans le_self_add this
  have hM : ((multKeys σ).encard : ℝ≥0∞) ≤ M0 := by
    have := hI.2.1; exact_mod_cast le_trans le_self_add this
  have hTb : ((tabKeys σ).encard : ℝ≥0∞) ≤ M0 := by
    have := hI.2.2; exact_mod_cast le_trans le_self_add this
  have nochk : ∀ w', (∀ d j e, w' ≠ GIn.check d j e) →
      ∀ w, Point.g w = Point.g w' → ∀ d j e, w = GIn.check d j e → σ.TN (.check, d, j) ≠ none :=
    fun w' hw' w h d j e he => absurd (he ▸ Point.g.inj h).symm (hw' d j e)
  rcases z with x | w
  · exact (off (fun a h => h) (fun w h => by cases h)).trans le_self_add
  · cases w with
    | digest b =>
      set S : Set Dig := (fun b' => (σ.T (.g (.digest b'))).getD 0) '' digKeys σ
      have hc : ∀ a, newColl σ (.g (.digest b)) a → a ∈ S := by
        rintro a ⟨b', -, hb'⟩
        exact ⟨b', by simp [digKeys, hb'], by simp [hb']⟩
      refine (meet S hc (nochk _ fun d j e h => by cases h)).trans ?_
      refine add_le_add le_rfl ?_
      calc mean (Point.law (Point.g (GIn.digest b))) (fun a => ind (a ∈ S))
          ≤ (S.encard : ℝ≥0∞) * (Fintype.card Dig : ℝ≥0∞)⁻¹ := mean_unif_mem_le S
        _ ≤ M0 * (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
            gcongr; exact (by exact_mod_cast Set.encard_image_le _ _ : (S.encard : ℝ≥0∞) ≤ _).trans hD
        _ ≤ _ := by simp only [oZ, Bool.toNat_true, Nat.cast_one, one_mul, deltaC]; exact le_add_right le_self_add
    | mult d =>
      set S : Set (Fin 2 → St.F) := (fun d' => (σ.T (.g (.mult d'))).getD 0) '' multKeys σ
      have hc : ∀ a, newColl σ (.g (.mult d)) a → a ∈ S := by
        rintro a ⟨d', -, hd'⟩
        exact ⟨d', by simp [multKeys, hd'], by simp [hd']⟩
      refine (meet S hc (nochk _ fun d j e h => by cases h)).trans ?_
      refine add_le_add le_rfl ?_
      calc mean (Point.law (Point.g (GIn.mult d))) (fun a => ind (a ∈ S))
          ≤ (S.encard : ℝ≥0∞) * (Fintype.card (Fin 2 → St.F) : ℝ≥0∞)⁻¹ := mean_unif_mem_le S
        _ ≤ M0 * (Fintype.card (Fin 2 → St.F) : ℝ≥0∞)⁻¹ := by
            gcongr; exact (by exact_mod_cast Set.encard_image_le _ _ : (S.encard : ℝ≥0∞) ≤ _).trans hM
        _ ≤ _ := by simp only [oZ, Bool.toNat_true, Nat.cast_one, one_mul, deltaC]; exact le_add_right le_add_self
    | check d j e =>
      rcases hn0 : σ.TN (.check, d, j) with _ | ⟨a0, v0, α0⟩
      · refine mean_le _ fun a _ => ?_
        have hnc : ¬ newColl σ (.g (.check d j e)) a := by simp [newColl, hn0]
        have h2 : pendCheck (newSt σ (.g (.check d j e)) a) ⊆ insert (GIn.check d j e) (pendCheck σ) := by
          intro w hw
          rcases hsub a hw with h | ⟨hz', -⟩
          · exact Set.mem_insert_of_mem _ h
          · rw [Point.g.inj hz']; exact Set.mem_insert _ _
        have h3 : ((pendCheck (newSt σ (.g (.check d j e)) a)).encard : ℝ≥0∞) ≤ (pendCheck σ).encard + 1 := by
          exact_mod_cast (Set.encard_le_encard h2).trans (Set.encard_insert_le _ _)
        rw [show psiC (newSt σ (.g (.check d j e)) a, s.2) = ind (σ.coll ∨ newColl σ (.g (.check d j e)) a) +
            ((pendCheck (newSt σ (.g (.check d j e)) a)).encard : ℝ≥0∞) * epsC from rfl,
          show psiC s = ind σ.coll + ((pendCheck σ).encard : ℝ≥0∞) * epsC from rfl]
        simp only [hnc, or_false, oZ, Bool.toNat_true, Nat.cast_one, one_mul, deltaC]
        calc ind σ.coll + ((pendCheck (newSt σ (.g (.check d j e)) a)).encard : ℝ≥0∞) * epsC
            ≤ ind σ.coll + (((pendCheck σ).encard : ℝ≥0∞) + 1) * epsC := add_le_add le_rfl ((by gcongr))
          _ = ind σ.coll + ((pendCheck σ).encard : ℝ≥0∞) * epsC + epsC := by ring
          _ ≤ _ := add_le_add le_rfl le_add_self
      · have hc : ∀ a, newColl σ (.g (.check d j e)) a → a ∈ ({a0} : Set (Fin 32 → Fin 256)) := by
          rintro a ⟨v, α, h⟩; rw [hn0] at h; simp at h; exact h.1.symm
        refine (meet {a0} hc (fun w h d' j' e' he => by
          have := Point.g.inj h; subst he; cases this; rw [hn0]; simp)).trans ?_
        refine add_le_add le_rfl ?_
        calc mean (Point.law (Point.g (GIn.check d j e))) (fun a => ind (a ∈ ({a0} : Set (Fin 32 → Fin 256))))
            ≤ (({a0} : Set (Fin 32 → Fin 256)).encard : ℝ≥0∞) * epsC := mean_unif_mem_le _
          _ = epsC := by simp
          _ ≤ _ := by simp only [oZ, Bool.toNat_true, Nat.cast_one, one_mul, deltaC]; exact le_add_self
    | table ex ents =>
      set S : Set Dig := (fun p : Bytes × (ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) =>
        (σ.T (.g (.table p.1 p.2))).getD 0) '' tabKeys σ
      have hc : ∀ a, newColl σ (.g (.table ex ents)) a → a ∈ S := by
        rintro a ⟨ex', es', -, hp⟩
        exact ⟨(ex', es'), by simp [tabKeys, hp], by simp [hp]⟩
      refine (meet S hc (nochk _ fun d j e h => by cases h)).trans ?_
      refine add_le_add le_rfl ?_
      calc mean (Point.law (Point.g (GIn.table ex ents))) (fun a => ind (a ∈ S))
          ≤ (S.encard : ℝ≥0∞) * (Fintype.card Dig : ℝ≥0∞)⁻¹ := mean_unif_mem_le S
        _ ≤ M0 * (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
            gcongr; exact (by exact_mod_cast Set.encard_image_le _ _ : (S.encard : ℝ≥0∞) ≤ _).trans hTb
        _ ≤ _ := by simp only [oZ, Bool.toNat_true, Nat.cast_one, one_mul, deltaC]; exact le_add_right le_self_add
    | tag dig b i j e => exact (off (fun a h => h) (nochk _ fun d j e h => by cases h)).trans le_self_add
    | key dig i e => exact (off (fun a h => h) (nochk _ fun d j e h => by cases h)).trans le_self_add
    | salt dig φ => exact (off (fun a h => h) (nochk _ fun d j e h => by cases h)).trans le_self_add
    | pad dig i e => exact (off (fun a h => h) (nochk _ fun d j e h => by cases h)).trans le_self_add

/-- The tables after a new name with a drawn value. -/
def newN (σ : NB St) (n : NameK St) (a : n.1.Ans) (v : ℕ) (α : Fin 2 → St.F) : NB St :=
  { σ with TN := update σ.TN n (some (a, v, α)), coll := σ.coll ∨ nameColl σ n a }
/-- The tables after a new name with a copied value. -/
def cpN (σ : NB St) (n : NameK St) (a : n.1.Ans) (v : ℕ) (α : Fin 2 → St.F) : NB St :=
  { σ with TN := update σ.TN n (some (a, v, α)) }

theorem hostNB_mkName_old {σ : NB St} {n : NameK St} {x : n.1.Ans × ℕ × (Fin 2 → St.F)} (h : σ.TN n = some x)
    (v : ℕ) (α : Fin 2 → St.F) (copy : Option n.1.Ans) : hostNB St (.mkName n v α copy) σ = PMF.pure (x.1, σ) := by
  simp [hostNB, h]
theorem hostNB_mkName_copy {σ : NB St} {n : NameK St} (h : σ.TN n = none) (v : ℕ) (α : Fin 2 → St.F) (c : n.1.Ans) :
    hostNB St (.mkName n v α (some c)) σ = PMF.pure (c, cpN σ n c v α) := by
  simp [hostNB, h, cpN]
theorem hostNB_mkName_fresh {σ : NB St} {n : NameK St} (h : σ.TN n = none) (v : ℕ) (α : Fin 2 → St.F) :
    hostNB St (.mkName n v α none) σ = (nameLaw n.1).map fun a => (a, newN σ n a v α) := by
  simp [hostNB, h, newN]

/-- A name made takes nothing from the pending checks of other families. -/
theorem pendCheck_cpN_sub (σ : NB St) (n : NameK St) (a : n.1.Ans) (v : ℕ) (α : Fin 2 → St.F) :
    pendCheck (cpN σ n a v α) ⊆ pendCheck σ := by
  rintro w ⟨d, j, e, rfl, h1, h2⟩
  refine ⟨d, j, e, rfl, h1, ?_⟩
  have h2' : update σ.TN n (some (a, v, α)) (.check, d, j) = none := h2
  by_cases he : (LLab.check, d, j) = n
  · subst he; simp at h2'
  · rwa [update_of_ne he] at h2'
theorem pendCheck_newN (σ : NB St) (n : NameK St) (a : n.1.Ans) (v : ℕ) (α : Fin 2 → St.F) :
    pendCheck (newN σ n a v α) = pendCheck (cpN σ n a v α) := rfl

/-- **A name made collides only with the check entries that it takes off the debt.** -/
theorem psiC_mkName (n : NameK St) (v : ℕ) (α : Fin 2 → St.F) (copy : Option n.1.Ans) (s : NB St × Lin.LState St.F (Free St) ℕ) :
    mean (hostNB St (.mkName n v α copy) s.1) (fun r => psiC (r.2, s.2)) ≤ psiC s := by
  set σ := s.1 with hσ
  have hps : psiC s = ind σ.coll + ((pendCheck σ).encard : ℝ≥0∞) * epsC := rfl
  rcases hn : σ.TN n with _ | x
  swap
  · rw [hostNB_mkName_old hn, mean_pure]
  rcases copy with _ | c
  · rw [hostNB_mkName_fresh hn, mean_map]
    obtain ⟨lab, d, j⟩ := n
    cases lab with
    | check =>
      set E : Set St.F := {e | σ.T (.g (.check d j e)) ≠ none}
      set V : Set (Fin 32 → Fin 256) := (fun e => (σ.T (.g (.check d j e))).getD 0) '' E
      have hc : ∀ a, nameColl σ (.check, d, j) a → a ∈ V := by
        rintro a ⟨e, he⟩; exact ⟨e, by simp [E, he], by simp [he]⟩
      set P0 := pendCheck (cpN σ (.check, d, j) (0 : Fin 32 → Fin 256) v α)
      have hP : ∀ c : Fin 32 → Fin 256, pendCheck (cpN σ (.check, d, j) c v α) = P0 := by
        intro c; ext w; constructor
        · rintro ⟨d', j', e', rfl, h1, h2⟩
          refine ⟨d', j', e', rfl, h1, ?_⟩
          have h2' : update σ.TN (.check, d, j) (some (c, v, α)) (.check, d', j') = none := h2
          show update σ.TN (.check, d, j) (some ((0 : Fin 32 → Fin 256), v, α)) (.check, d', j') = none
          by_cases hdj : ((LLab.check, d', j') : NameK St) = (LLab.check, d, j)
          · rw [hdj] at h2'; simp at h2'
          · rwa [update_of_ne hdj] at h2' ⊢
        · rintro ⟨d', j', e', rfl, h1, h2⟩
          refine ⟨d', j', e', rfl, h1, ?_⟩
          have h2' : update σ.TN (.check, d, j) (some ((0 : Fin 32 → Fin 256), v, α)) (.check, d', j') = none := h2
          show update σ.TN (.check, d, j) (some (c, v, α)) (.check, d', j') = none
          by_cases hdj : ((LLab.check, d', j') : NameK St) = (LLab.check, d, j)
          · rw [hdj] at h2'; simp at h2'
          · rwa [update_of_ne hdj] at h2' ⊢
      have hfam : pendCheck σ = P0 ∪ (fun e => GIn.check d j e) '' E := by
        ext w; constructor
        · rintro ⟨d', j', e', rfl, h1, h2⟩
          by_cases hdj : ((LLab.check, d', j') : NameK St) = (LLab.check, d, j)
          · simp only [Prod.mk.injEq, true_and] at hdj; obtain ⟨rfl, rfl⟩ := hdj
            exact Or.inr ⟨e', h1, rfl⟩
          · refine Or.inl ⟨d', j', e', rfl, h1, ?_⟩
            show update σ.TN (.check, d, j) (some ((0 : Fin 32 → Fin 256), v, α)) (.check, d', j') = none
            rwa [update_of_ne hdj]
        · rintro (h | ⟨e', h1, rfl⟩)
          · exact pendCheck_cpN_sub σ _ _ v α h
          · exact ⟨d, j, e', rfl, h1, hn⟩
      have hdisj : Disjoint P0 ((fun e => GIn.check d j e) '' E) := by
        rw [Set.disjoint_left]
        rintro w ⟨d', j', e', rfl, -, h2⟩ ⟨e'', -, he''⟩
        cases he''
        have h2' : update σ.TN (.check, d, j) (some ((0 : Fin 32 → Fin 256), v, α)) (.check, d, j) = none := h2
        simp at h2'
      have hinj : Set.InjOn (fun e => GIn.check d j e) E := fun a _ b _ h => by cases h; rfl
      have hcard : ((pendCheck σ).encard : ℝ≥0∞) = (P0.encard : ℝ≥0∞) + (E.encard : ℝ≥0∞) := by
        rw [hfam, Set.encard_union_eq hdisj, hinj.encard_image]; push_cast; rfl
      calc mean (nameLaw LLab.check) (fun a => psiC ((a, newN σ (.check, d, j) a v α).2, s.2))
          ≤ mean (nameLaw (St := St) LLab.check) (fun a => ind σ.coll + ind (a ∈ V) + (P0.encard : ℝ≥0∞) * epsC) :=
            mean_mono _ fun a _ => by
              rw [show psiC ((a, newN σ (.check, d, j) a v α).2, s.2) = ind (σ.coll ∨ nameColl σ (.check, d, j) a) +
                  ((pendCheck (newN σ (.check, d, j) a v α)).encard : ℝ≥0∞) * epsC from rfl, pendCheck_newN, hP a]
              exact add_le_add ((ind_or_le _ _).trans (add_le_add le_rfl (ind_mono (hc a)))) le_rfl
        _ = ind σ.coll + mean (nameLaw (St := St) LLab.check) (fun a => ind (a ∈ V)) + (P0.encard : ℝ≥0∞) * epsC := by
            rw [mean_add, mean_add, mean_const, mean_const]
        _ ≤ ind σ.coll + (E.encard : ℝ≥0∞) * epsC + (P0.encard : ℝ≥0∞) * epsC := by
            gcongr
            calc mean (nameLaw (St := St) LLab.check) (fun a => ind (a ∈ V))
                ≤ (V.encard : ℝ≥0∞) * epsC := mean_unif_mem_le V
              _ ≤ (E.encard : ℝ≥0∞) * epsC := by gcongr; exact_mod_cast Set.encard_image_le _ _
        _ = psiC s := by rw [hps, hcard]; ring
    | tag b j' =>
      refine mean_le _ fun a _ => ?_
      rw [hps, show psiC ((a, newN σ (.tag b j', d, j) a v α).2, s.2) = ind (σ.coll ∨ nameColl σ (.tag b j', d, j) a) +
        ((pendCheck (newN σ (.tag b j', d, j) a v α)).encard : ℝ≥0∞) * epsC from rfl, pendCheck_newN]
      exact add_le_add (le_of_eq (by simp [nameColl])) (mul_le_mul_of_nonneg_right
        (ENat.toENNReal_le.2 (Set.encard_le_encard (pendCheck_cpN_sub σ _ a v α))) zero_le)
    | key =>
      refine mean_le _ fun a _ => ?_
      rw [hps, show psiC ((a, newN σ (.key, d, j) a v α).2, s.2) = ind (σ.coll ∨ nameColl σ (.key, d, j) a) +
        ((pendCheck (newN σ (.key, d, j) a v α)).encard : ℝ≥0∞) * epsC from rfl, pendCheck_newN]
      exact add_le_add (le_of_eq (by simp [nameColl])) (mul_le_mul_of_nonneg_right
        (ENat.toENNReal_le.2 (Set.encard_le_encard (pendCheck_cpN_sub σ _ a v α))) zero_le)
    | pad =>
      refine mean_le _ fun a _ => ?_
      rw [hps, show psiC ((a, newN σ (.pad, d, j) a v α).2, s.2) = ind (σ.coll ∨ nameColl σ (.pad, d, j) a) +
        ((pendCheck (newN σ (.pad, d, j) a v α)).encard : ℝ≥0∞) * epsC from rfl, pendCheck_newN]
      exact add_le_add (le_of_eq (by simp [nameColl])) (mul_le_mul_of_nonneg_right
        (ENat.toENNReal_le.2 (Set.encard_le_encard (pendCheck_cpN_sub σ _ a v α))) zero_le)
  · rw [hostNB_mkName_copy hn, mean_pure, hps]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENat.toENNReal_le.2 (Set.encard_le_encard (pendCheck_cpN_sub σ _ c v α))) zero_le)

/-- **One call of the named game's host.** -/
theorem psiC_step (M0 n : ℕ) (x : ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (s : NB St × Lin.LState St.F (Free St) ℕ)
    (hI : InvC M0 n s) :
    mean (Lin.both (hostNB St) x s) (fun r => psiC r.2) ≤ psiC s + (oZ x).toNat * deltaC (St := St) M0 := by
  rcases x with z | c
  · simp only [Lin.both, mean_map]
    cases z with
    | snap => simp [hostNB, mean_pure]
    | pt p => exact psiC_pt M0 n p s hI
    | mkName nn v α copy => exact (psiC_mkName nn v α copy s).trans le_self_add
    | mark ms => simp only [hostNB, mean_pure]; exact le_self_add
    | dealK v ψ => simp only [hostNB, mean_pure]; exact le_self_add
  · simp only [Lin.both, mean_map]
    exact mean_le _ fun r _ => le_trans (le_rfl) le_self_add

theorem digKeys_sub {σ σ' : NB St} (z : Point St) (hT : ∀ w, .g w ≠ z → σ'.T (.g w) = σ.T (.g w)) :
    digKeys σ' ⊆ digKeys σ ∪ {b | .g (.digest b) = z} := by
  intro b hb
  by_cases hz : Point.g (GIn.digest b) = z
  · exact Or.inr hz
  · exact Or.inl (by simpa [digKeys, hT _ hz] using hb)
theorem multKeys_sub {σ σ' : NB St} (z : Point St) (hT : ∀ w, .g w ≠ z → σ'.T (.g w) = σ.T (.g w)) :
    multKeys σ' ⊆ multKeys σ ∪ {d | .g (.mult d) = z} := by
  intro d hd
  by_cases hz : Point.g (GIn.mult d) = z
  · exact Or.inr hz
  · exact Or.inl (by simpa [multKeys, hT _ hz] using hd)
theorem tabKeys_sub {σ σ' : NB St} (z : Point St) (hT : ∀ w, .g w ≠ z → σ'.T (.g w) = σ.T (.g w)) :
    tabKeys σ' ⊆ tabKeys σ ∪ {p | .g (.table p.1 p.2) = z} := by
  intro p hp
  by_cases hz : Point.g (GIn.table p.1 p.2) = z
  · exact Or.inr hz
  · exact Or.inl (by simpa [tabKeys, hT _ hz] using hp)

theorem encard_single_le (z : Point St) : ({b : Bytes | Point.g (GIn.digest b) = z}).encard ≤
    (oZ (.inl (.pt z) : ZB St ⊕ Lin.LCall St.F (Free St) ℕ)).toNat := by
  by_cases h : ∃ b0, z = .g (.digest b0)
  · obtain ⟨b0, rfl⟩ := h
    simp [oZ]
  · have : {b : Bytes | Point.g (GIn.digest b) = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b hb => h ⟨b, hb.symm⟩
    simp [this]
theorem encard_single_le' (z : Point St) : ({d : Dig | Point.g (GIn.mult d) = z}).encard ≤
    (oZ (.inl (.pt z) : ZB St ⊕ Lin.LCall St.F (Free St) ℕ)).toNat := by
  by_cases h : ∃ d0, z = .g (.mult d0)
  · obtain ⟨d0, rfl⟩ := h
    simp [oZ]
  · have : {d : Dig | Point.g (GIn.mult d) = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d hd => h ⟨d, hd.symm⟩
    simp [this]
theorem encard_single_le'' (z : Point St) :
    ({p : Bytes × (ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) | Point.g (GIn.table p.1 p.2) = z}).encard ≤
    (oZ (.inl (.pt z) : ZB St ⊕ Lin.LCall St.F (Free St) ℕ)).toNat := by
  by_cases h : ∃ p0 : Bytes × (ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))), z = .g (.table p0.1 p0.2)
  · obtain ⟨p0, rfl⟩ := h
    have : {p : Bytes × (ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) |
        Point.g (GIn.table p.1 p.2) = Point.g (St := St) (GIn.table p0.1 p0.2)} = {p0} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Point.g.injEq, GIn.table.injEq]
      exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    rw [this]; simp [oZ]
  · have : {p : Bytes × (ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) | Point.g (GIn.table p.1 p.2) = z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => h ⟨p, hp.symm⟩
    simp [this]

theorem invC_add {A K : ℕ∞} {o n M0 : ℕ} (hA : A ≤ K + o) (hn : o ≤ n) (hI : K + n ≤ M0) :
    A + ((n - o : ℕ) : ℕ∞) ≤ M0 := by
  calc A + ((n - o : ℕ) : ℕ∞) ≤ K + o + ((n - o : ℕ) : ℕ∞) := by gcongr
    _ = K + n := by rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hn]
    _ ≤ M0 := hI

/-- **The table grows at marked calls alone.** -/
theorem invC_step (M0 n : ℕ) (x : ZB St ⊕ Lin.LCall St.F (Free St) ℕ) (s : NB St × Lin.LState St.F (Free St) ℕ)
    (hn : (oZ x).toNat ≤ n) (hI : InvC M0 n s) :
    ∀ r ∈ (Lin.both (hostNB St) x s).support, InvC M0 (n - (oZ x).toNat) r.2 := by
  intro r hr
  have mono : ∀ (A : ℕ∞) (hA : A + n ≤ M0), A + ((n - (oZ x).toNat : ℕ) : ℕ∞) ≤ M0 := fun A hA =>
    le_trans (add_le_add le_rfl (by exact_mod_cast Nat.sub_le _ _)) hA
  rcases x with z | c
  · simp only [Lin.both, PMF.support_map, Set.mem_image] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have same : y.2.T = s.1.T → InvC M0 (n - (oZ (.inl z : ZB St ⊕ Lin.LCall St.F (Free St) ℕ)).toNat) (y.2, s.2) := by
      intro hT
      have e1 : digKeys y.2 = digKeys s.1 := by ext b; simp [digKeys, hT]
      have e2 : multKeys y.2 = multKeys s.1 := by ext b; simp [multKeys, hT]
      have e3 : tabKeys y.2 = tabKeys s.1 := by ext b; simp [tabKeys, hT]
      exact ⟨by rw [e1]; exact mono _ hI.1, by rw [e2]; exact mono _ hI.2.1, by rw [e3]; exact mono _ hI.2.2⟩
    cases z with
    | snap => exact same (by rw [hostNB_snap_supp hy])
    | mkName nn v α copy => exact same (hostNB_mkName_supp hy).1
    | mark ms => exact same (by rw [hostNB_mark_supp hy])
    | dealK v ψ => exact same (hostNB_dealK_supp hy).1
    | pt p =>
      rcases hostNB_pt_supp hy with h | ⟨h0, hT, -, -⟩
      · exact same (by rw [h])
      · have hT' : ∀ w, .g w ≠ p → y.2.T (.g w) = s.1.T (.g w) := fun w hw => by rw [hT, update_of_ne hw]
        have hd := (Set.encard_le_encard (digKeys_sub p hT')).trans (Set.encard_union_le _ _)
        have hm := (Set.encard_le_encard (multKeys_sub p hT')).trans (Set.encard_union_le _ _)
        have ht := (Set.encard_le_encard (tabKeys_sub p hT')).trans (Set.encard_union_le _ _)
        refine ⟨?_, ?_, ?_⟩
        · exact invC_add (hd.trans (add_le_add le_rfl (encard_single_le p))) hn hI.1
        · exact invC_add (hm.trans (add_le_add le_rfl (encard_single_le' p))) hn hI.2.1
        · exact invC_add (ht.trans (add_le_add le_rfl (encard_single_le'' p))) hn hI.2.2
  · simp only [Lin.both, PMF.support_map, Set.mem_image] at hr
    obtain ⟨y, -, rfl⟩ := hr
    simp only [oZ, Bool.toNat_false, Nat.sub_zero]; exact hI

/-! ### The marked calls for the collisions -/
/-- The lock calls that may call the table at a digest, multipliers or a check. -/
def oC : LC St → Bool
  | .adv _ => true
  | .pt (.g (.digest _)) => true | .pt (.g (.mult _)) => true | .pt (.g (.check ..)) => true
  | _ => false
/-- The lock calls at a table digest. -/
def oTab : LC St → Bool
  | .pt (.g (.table ..)) => true
  | _ => false

theorem calls_forM_zero {Q β : Type} {R : Q → Type} {o : Q → Bool} (l : List β) (f : β → Prog Q R PUnit)
    (hf : ∀ b, (f b).Calls o 0) : (l.forM f).Calls o 0 := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons b l ih => exact ck_zero (hf b) fun _ => ih

/-- The adversary's call at a lock point with a name makes at most one collision call, when its table call makes one. -/
theorem advNamed_callsZ (lab : LLab St) (dig : Dig) (i : Fin St.N) (e : St.F) (ord : ON St lab.Ans)
    (h : ord.Calls oZ 1) : (advNamed lab dig i e ord).Calls oZ 1 := by
  unfold advNamed
  refine ck_zero (Prog.Calls.call_zero rfl 0) fun σ => ?_
  split
  · exact h
  · simp only
    split_ifs
    · exact (Prog.Calls.pure _ _).mono (Nat.zero_le _)
    · exact h
    · refine ck_zero (Prog.Calls.call_zero rfl 0) fun det => ?_
      split_ifs
      · refine ck_zero (Prog.Calls.call_zero rfl 0) fun _ => ?_
        split_ifs
        · exact (Prog.Calls.pure _ _).mono (Nat.zero_le _)
        · exact h
      · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => h

/-- **A lock call of the named game calls the table at such a point at most once, and only if marked.** -/
theorem tB_callsZ (c : LC St) : (tB c).Calls oZ (oC c || oTab c).toNat := by
  cases c with
  | pt z =>
    refine (Prog.Calls.call (Sum.inl (ZB.pt z))).mono ?_
    rcases z with x | w
    · simp [oZ]
    · cases w <;> simp [oZ, oC, oTab]
  | deal v ψ => exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.call_zero rfl _
  | rowVal v b α i => exact Prog.Calls.call_zero rfl _
  | keyVal v α => exact Prog.Calls.call_zero rfl _
  | named v α lab dig i =>
    simp only [tB, namedB, oC, oTab, Bool.or_false, Bool.toNat_false]
    refine ck_zero (Prog.Calls.call_zero rfl 0) fun σ => ?_
    split
    · exact Prog.Calls.pure _ _
    · split_ifs
      · exact Prog.Calls.call_zero rfl _
      · refine ck_zero (Prog.Calls.call_zero rfl 0) fun det => ?_
        split_ifs
        · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.call_zero rfl _
        · exact ck_zero (calls_forM_zero _ _ fun _ => Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.call_zero rfl _
  | preFull v dig α =>
    simp only [tB, preFullB, oC, oTab, Bool.or_false, Bool.toNat_false]
    refine ck_zero (Prog.Calls.call_zero rfl 0) fun σ => ?_
    split_ifs
    · exact Prog.Calls.pure _ _
    · exact ck_zero (calls_forM_zero _ _ fun _ => Prog.Calls.call_zero rfl 0) fun _ =>
        ck_zero (Prog.Calls.call_zero rfl 0) fun _ =>
          ck_zero (calls_forM_zero _ _ fun _ => Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.call_zero rfl _
  | adv z =>
    simp only [tB, oC, Bool.true_or, Bool.toNat_true]
    cases z with
    | tag dig b i j e => exact advNamed_callsZ _ _ _ _ _ (Prog.Calls.call_one _)
    | key dig i e => exact advNamed_callsZ _ _ _ _ _ (Prog.Calls.call_one _)
    | pad dig i e => exact advNamed_callsZ _ _ _ _ _ (Prog.Calls.call_one _)
    | check dig i e =>
      simp only [advB]
      refine ck_zero (Prog.Calls.call_zero rfl 0) fun σ => ?_
      split
      · split_ifs
        · exact Prog.Calls.call_one _
        · refine ck_zero (Prog.Calls.call_zero rfl 0) fun det => ?_
          split_ifs
          · refine ck_zero (Prog.Calls.call_zero rfl 0) fun _ => ?_
            split_ifs
            · exact (Prog.Calls.call_zero rfl 0).mono (Nat.zero_le _)
            · exact Prog.Calls.call_one _
          · exact Prog.Calls.call_one _
      · exact advNamed_callsZ _ _ _ _ _ (Prog.Calls.call_one _)
    | _ => exact Prog.Calls.call_one _

/-- The collision calls of a move: one for the adversary's call of `G`, and for a vote its digest, multipliers and the
checks of its notarization. -/
def wC (x : Move St) : ℕ := if x.isG then 1 else if x.isVote then St.N + 3 else 0

theorem touchL_callsC (a : Rho × Mat) (s : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) :
    (touchL a s i v M dig).Calls oC 1 := by
  simp only [touchL]
  split
  · simp only [lG, lH, digest, challengeOf]
    refine ck_one (m := 0) (Prog.Calls.call_one _) fun _ => ?_
    repeat (first
      | exact Prog.Calls.pure _ _
      | exact Prog.Calls.call_zero rfl _
      | refine ck_zero ?_ fun _ => ?_)
  · exact Prog.Calls.pure _ _

theorem passesL_callsC (s : State St) (v : ℕ) (M : Bytes) (dig : Dig) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) :
    (passesL s v M dig φ listed chks).Calls oC St.N := by
  simp only [passesL]
  have := Prog.Calls.each (o := oC) (n := St.N) (a := 1)
    (f := fun j => (call (LC.adv (.check dig j (Locks.evalRow φ (St.x j)))) >>= fun h => pure (chks j = h) : OL St Prop))
    (fun j => by simpa using ck_one (m := 0) (Prog.Calls.call_one (LC.adv _)) fun _ => Prog.Calls.pure _ 0)
  simpa using Prog.Calls.bind this fun _ => Prog.Calls.pure _ 0

/-- **The collision calls of a move.** -/
theorem stepL_callsC (a : Rho × Mat) (x : Move St) (s : State St) : (stepL St a x s).Calls oC (wC x) := by
  cases x with
  | hash y => exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  | oracle z => exact Prog.Calls.map (by simpa [wC, Move.isG] using Prog.Calls.call_one (o := oC) (LC.adv z))
  | key κ r o =>
    simp only [stepL]; split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | table κ g =>
    simp only [stepL]; split_ifs
    · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | entry i κ e ents =>
    simp only [stepL, lG]; split_ifs
    · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | deal v ψ =>
    simp only [stepL]; split_ifs
    · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | notarize i v M =>
    have hw : wC (St := St) (.notarize i v M) = St.N + 3 := by simp [wC, Move.isG, Move.isVote]
    rw [hw]
    refine ck_mono (a := 3) ?_ (by omega)
    simp only [stepL, lG]
    split
    · split_ifs
      · refine Prog.Calls.bind_le (a := 1) (b := 2) (Prog.Calls.call_one _) (fun _ => ?_) (by omega)
        refine Prog.Calls.bind_le (a := 1) (b := 1) (Prog.Calls.call_one _) (fun _ => ?_) (by omega)
        repeat (first
          | exact Prog.Calls.pure _ _
          | exact Prog.Calls.call_zero rfl _
          | exact ck_last (touchL_callsC _ _ _ _ _ _) fun _ => Prog.Calls.pure _ 0
          | exact ck_each0 fun _ => Prog.Calls.call_zero rfl 0
          | refine Prog.Calls.ite ?_ ?_
          | refine ck_zero ?_ fun _ => ?_)
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _
  | finalize i v M φ listed chks =>
    have hw : wC (St := St) (.finalize i v M φ listed chks) = St.N + 3 := by simp [wC, Move.isG, Move.isVote]
    rw [hw]
    refine ck_mono (a := 1 + St.N) ?_ (by omega)
    simp only [stepL, lG, lH, digest, challengeOf]
    split
    · split
      · split
        · split_ifs
          · refine Prog.Calls.bind_le (a := 1) (b := St.N) (Prog.Calls.call_one _) (fun _ => ?_) le_rfl
            refine ck_last (passesL_callsC _ _ _ _ _ _ _) fun ok => ?_
            refine Prog.Calls.ite ?_ (Prog.Calls.pure _ _)
            repeat (first
              | exact Prog.Calls.pure _ _
              | exact Prog.Calls.call_zero rfl _
              | refine ck_each0 fun _ => ?_
              | refine ck_zero ?_ fun _ => ?_)
          · exact Prog.Calls.pure _ _
        · exact Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · exact Prog.Calls.pure _ _

theorem wC_eq (x : Move St) : wC x = 1 * (Move.isG x).toNat + (St.N + 3) * (Move.isVote x).toNat := by
  cases x <;> simp [wC, Move.isG, Move.isVote]

theorem served_callsC (a : Rho × Mat) (𝒜 : Adversary St) (qG qV : ℕ) (hG : (𝒜 a).Calls Move.isG qG)
    (hV : (𝒜 a).Calls Move.isVote qV) (s : State St) :
    ((𝒜 a).serve (stepL St a) s).Calls oC (1 * qG + (St.N + 3) * qV) := by
  have := Prog.Calls.serve_sum (I := (univ : Finset Bool)) (fun b => if b then Move.isG else Move.isVote)
    (fun b => if b then 1 else St.N + 3) (o' := oC) (h := stepL St a)
    (fun x s => by simpa [Fintype.sum_bool, wC_eq, add_comm] using stepL_callsC a x s)
    (p := 𝒜 a) (m := fun b => if b then qG else qV) (fun b _ => by cases b <;> simpa) s
  simpa [Fintype.sum_bool, add_comm] using this

/-! ### The table digests of the honest parties -/
section Lv
variable {Q α β : Type} {R : Q → Type}
theorem hlv_bind_all {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h a
  | draw l f ih => exact fun b => ih b
  | ask x f ih => exact fun v => ih v
theorem hlv_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem hlv_ite {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if c then p else p') := by split <;> assumption
theorem hlv_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := by
  rw [← bind_pure_comp]; exact hlv_bind_all p fun a => h a

/-- Calls counted on each path, with a budget that each result leaves. -/
theorem calls_bind_leaves {o : Q → Bool} {q : Prog Q R β} {g : β → Prog Q R α} {a n : ℕ} {P : β → Prop} {B : β → ℕ}
    (hq : q.Calls o a) (hl : Leaves P q) (ha : a ≤ n) (hg : ∀ r, P r → (g r).Calls o (B r))
    (hB : ∀ r, P r → a + B r ≤ n) : (q >>= g).Calls o n := by
  induction q generalizing a n with
  | ret r => exact (hg r hl).mono (le_trans le_add_self (hB r hl))
  | draw l k ih => exact fun x => ih x (hq x) (hl x) ha hB
  | ask y k ih =>
    refine ⟨hq.1.trans ha, fun r => ?_⟩
    exact ih r (hq.2 r) (hl r) (Nat.sub_le_sub_right ha _) fun r' hr' => by have := hB r' hr'; have := hq.1; omega

theorem toNat_or_le (x y : Bool) : (x || y).toNat ≤ x.toNat + y.toNat := by cases x <;> cases y <;> decide

/-- Two marks count their union. -/
theorem calls_or {o1 o2 : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h1 : p.Calls o1 a) (h2 : p.Calls o2 b) :
    p.Calls (fun x => o1 x || o2 x) (a + b) := by
  induction p generalizing a b with
  | ret r => trivial
  | draw l k ih => exact fun x => ih x (h1 x) (h2 x)
  | ask y k ih =>
    have e1 := h1.1; have e2 := h2.1; have e3 := toNat_or_le (o1 y) (o2 y)
    refine ⟨by beta_reduce; omega, fun r => ?_⟩
    exact (ih r (h1.2 r) (h2.2 r)).mono (by beta_reduce; omega)
end Lv

/-- The key and the nonces stand only for keys below `U`. -/
def InvT (s : State St) : Prop :=
  (∀ κ, (s.keys κ).isSome → κ < St.U) ∧ ∀ κ n, (s.nonces κ n).isSome → (s.keys κ).isSome
/-- The parties and keys of the session whose table is not given yet. -/
def phiT (s : State St) : ℕ := (((univ : Finset (Fin St.N)) ×ˢ range St.U).filter fun p => s.tabs p.1 p.2 = none).card

theorem phiT_empty : phiT (St := St) .empty = St.N * St.U := by
  simp [phiT, State.empty, Finset.card_product]

/-- **A move gives at most one table's digest, and only by filling a party's table of a key.** -/
theorem stepL_tab (a : Rho × Mat) (x : Move St) (s : State St) (hs : InvT s) :
    ∃ c, c ≤ phiT s ∧ (stepL St a x s).Calls oTab c ∧
      Leaves (fun r => InvT r.2 ∧ phiT r.2 + c ≤ phiT s) (stepL St a x s) := by
  -- a move with no table call that keeps the tables
  have none0 : (stepL St a x s).Calls oTab 0 → Leaves (fun r => InvT r.2 ∧ phiT r.2 + 0 ≤ phiT s) (stepL St a x s) →
      ∃ c, c ≤ phiT s ∧ (stepL St a x s).Calls oTab c ∧
        Leaves (fun r => InvT r.2 ∧ phiT r.2 + c ≤ phiT s) (stepL St a x s) := fun h1 h2 => ⟨0, Nat.zero_le _, h1, h2⟩
  cases x with
  | hash y =>
    exact none0 (Prog.Calls.map (Prog.Calls.call_zero rfl _)) (hlv_map _ fun _ => ⟨hs, le_rfl⟩)
  | oracle z =>
    exact none0 (Prog.Calls.map (Prog.Calls.call_zero rfl _)) (hlv_map _ fun _ => ⟨hs, le_rfl⟩)
  | key κ r o =>
    refine none0 ?_ ?_
    · simp only [stepL]; split_ifs
      · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · simp only [stepL]; split_ifs with hc
      · refine hlv_bind_all _ fun sh => hlv_bind_all _ fun coins => hlv_pure ⟨⟨fun κ' h => ?_, fun κ' n h => ?_⟩, le_rfl⟩
        · by_cases e : κ' = κ
          · subst e; exact hc.1
          · simp only [update_of_ne e] at h; exact hs.1 κ' h
        · by_cases e : κ' = κ
          · subst e; simp
          · simp only [update_of_ne e]; exact hs.2 κ' n h
      · exact hlv_pure ⟨hs, le_rfl⟩
  | table κ g =>
    refine none0 ?_ ?_
    · simp only [stepL]; split_ifs
      · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · simp only [stepL]; split_ifs with hc
      · refine hlv_bind_all _ fun ys => hlv_bind_all _ fun coins => hlv_pure ⟨⟨hs.1, fun κ' n h => ?_⟩, le_rfl⟩
        by_cases e : κ' = κ
        · subst e; exact hc.1
        · simp only [update_of_ne e] at h; exact hs.2 κ' n h
      · exact hlv_pure ⟨hs, le_rfl⟩
  | deal v ψ =>
    refine none0 ?_ ?_
    · simp only [stepL]; split_ifs
      · exact ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ _
      · exact Prog.Calls.pure _ _
    · simp only [stepL]; split_ifs
      · exact hlv_bind_all _ fun _ => hlv_pure ⟨hs, le_rfl⟩
      · exact hlv_pure ⟨hs, le_rfl⟩
  | notarize i v M =>
    refine none0 ?_ ?_
    · simp only [stepL, lG, touchL, lH, digest, challengeOf]
      repeat (first
        | exact Prog.Calls.pure _ _
        | exact Prog.Calls.call_zero rfl _
        | exact ck_each0 fun _ => Prog.Calls.call_zero rfl 0
        | refine Prog.Calls.ite ?_ ?_
        | refine ck_zero ?_ fun _ => ?_
        | split)
    · simp only [stepL]
      repeat (first
        | exact hlv_pure ⟨hs, le_rfl⟩
        | refine hlv_ite ?_ ?_
        | refine hlv_bind_all _ fun _ => ?_
        | split)
  | finalize i v M φ listed chks =>
    refine none0 ?_ ?_
    · simp only [stepL, lG, lH, digest, challengeOf, passesL]
      repeat (first
        | exact Prog.Calls.pure _ _
        | exact Prog.Calls.call_zero rfl _
        | exact ck_each0 fun _ => ck_zero (Prog.Calls.call_zero rfl 0) fun _ => Prog.Calls.pure _ 0
        | exact ck_each0 fun _ => Prog.Calls.call_zero rfl 0
        | refine Prog.Calls.ite ?_ ?_
        | refine ck_zero ?_ fun _ => ?_
        | split)
    · simp only [stepL]
      repeat (first
        | exact hlv_pure ⟨hs, le_rfl⟩
        | refine hlv_ite ?_ ?_
        | refine hlv_bind_all _ fun _ => ?_
        | split)
  | entry i κ e ents =>
    simp only [stepL, lG]
    split_ifs with hc
    · -- the party's table of the key is given
      have hκ : κ < St.U := hs.1 κ (hs.2 κ 0 hc.2.1)
      have hmem : (i, κ) ∈ ((univ : Finset (Fin St.N)) ×ˢ range St.U).filter fun p => s.tabs p.1 p.2 = none := by
        simp [hκ, hc.2.2.1]
      refine ⟨1, Finset.card_pos.2 ⟨_, hmem⟩, ck_last (Prog.Calls.call_one _) fun _ => Prog.Calls.pure _ 0,
        hlv_bind_all _ fun tab => hlv_pure ⟨hs, ?_⟩⟩
      have hsub : (((univ : Finset (Fin St.N)) ×ˢ range St.U).filter fun p =>
          (update s.tabs i (update (s.tabs i) κ (some (tab, ents κ)))) p.1 p.2 = none) =
          (((univ : Finset (Fin St.N)) ×ˢ range St.U).filter fun p => s.tabs p.1 p.2 = none).erase (i, κ) := by
        ext ⟨i', κ'⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          ne_eq, Prod.mk.injEq]
        by_cases h1 : i' = i
        · subst h1
          by_cases h2 : κ' = κ
          · subst h2; simp
          · simp [h2]
        · simp [h1]
      show (Finset.filter _ _).card + 1 ≤ phiT s
      rw [hsub, Finset.card_erase_of_mem hmem]
      have := Finset.card_pos.2 (⟨(i, κ), hmem⟩ : (((univ : Finset (Fin St.N)) ×ˢ range St.U).filter fun p =>
        s.tabs p.1 p.2 = none).Nonempty)
      unfold phiT; omega
    · exact ⟨0, Nat.zero_le _, Prog.Calls.pure _ _, hlv_pure (P := fun r : Bool × State St => InvT r.2 ∧ phiT r.2 + 0 ≤ phiT s)
        ⟨hs, le_rfl⟩⟩

/-- **The honest parties' table digests are at most one for each party and key.** -/
theorem served_tab (a : Rho × Mat) (p : Prog (Move St) Move.Reply Forgery) :
    ∀ s, InvT s → (p.serve (stepL St a) s).Calls oTab (phiT s) := by
  induction p with
  | ret r => intro s _; trivial
  | draw l k ih => intro s hs x; exact ih x s hs
  | ask x k ih =>
    intro s hs
    obtain ⟨c, hc, h1, h2⟩ := stepL_tab a x s hs
    exact calls_bind_leaves h1 h2 hc (fun r hr => ih r.1 r.2 hr.1) (fun r hr => by omega)

/-- **The calls at digests, multipliers, checks and table digests.** The honest parties' table digests are at most
one for each party and key. -/
theorem served_callsCT (a : Rho × Mat) (𝒜 : Adversary St) (qG qV : ℕ) (hG : (𝒜 a).Calls Move.isG qG)
    (hV : (𝒜 a).Calls Move.isVote qV) :
    ((𝒜 a).serve (stepL St a) .empty).Calls (fun c => oC c || oTab c) (qG + (St.N + 3) * qV + St.N * St.U) := by
  have h1 := served_callsC a 𝒜 qG qV hG hV .empty
  have h2 := served_tab a (𝒜 a) .empty ⟨fun κ h => by simp [State.empty] at h, fun κ n h => by simp [State.empty] at h⟩
  rw [phiT_empty] at h2
  simpa using calls_or h1 h2

theorem psiC_start : psiC (St := St) (NB.empty, Lin.LState.empty) = 0 := by
  have h : pendCheck (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
    obtain ⟨-, -, -, -, h, -⟩ := hw; exact h rfl
  show ind (NB.empty : NB St).coll + ((pendCheck (NB.empty : NB St)).encard : ℝ≥0∞) * epsC = 0
  rw [h]
  simp [NB.empty, ind]

/-- **The named run's tables collide with chance at most a birthday bound.** -/
theorem coll_end (a : Rho × Mat) (𝒜 : Adversary St) (qG qV : ℕ) (hG : (𝒜 a).Calls Move.isG qG)
    (hV : (𝒜 a).Calls Move.isVote qV) :
    mean (lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty)) (fun r => ind r.2.1.coll) ≤
      ((qG + (St.N + 3) * qV + St.N * St.U : ℕ) : ℝ≥0∞) * deltaC (St := St) (qG + (St.N + 3) * qV + St.N * St.U) := by
  set m := qG + (St.N + 3) * qV + St.N * St.U
  have hc : ((𝒜 a).serve (stepL St a) .empty).Calls (fun c => oC c || oTab c) m := served_callsCT a 𝒜 qG qV hG hV
  have hz : (((𝒜 a).serve (stepL St a) .empty).via tB).Calls oZ m := by
    simpa using Prog.Calls.via (k := 1) (o := fun c => oC c || oTab c) (fun c => by simpa using tB_callsZ c) hc
  rw [lawWith_hNC]
  have := mean_lawWith_le_calls (h := Lin.both (hostNB St)) (Ψ := psiC) (δ := deltaC (St := St) m) (Inv := InvC m)
    (c := oZ) (o := oZ) (fun x s n hn hI r hr => invC_step m n x s hn hI r hr)
    (fun x s n _ hI => psiC_step m n x s hI) (Prog.Calls.law hz) (Prog.Calls.law hz)
    (s := (NB.empty, Lin.LState.empty)) (by
      have h1 : digKeys (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hb rfl
      have h2 : multKeys (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hb rfl
      have h3 : tabKeys (NB.empty : NB St) = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hb rfl
      simp [InvC, h1, h2, h3])
  rw [psiC_start, zero_add] at this
  refine le_trans (mean_mono _ fun r _ => ?_) this
  simp only [psiC]
  exact le_self_add

/-! ## The named run is rarely bad -/
theorem card_dig : (Fintype.card Dig : ℝ≥0∞) = 2 ^ 512 := by
  have : Fintype.card Dig = 2 ^ 512 := by
    show Fintype.card (Fin 64 → Fin 256) = 2 ^ 512
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  rw [this]; push_cast; rfl
theorem card_chk : (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card (Fin 32 → Fin 256) = (2 ^ 8) ^ 32 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  rw [this, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
theorem card_mult : (Fintype.card (Fin 2 → St.F) : ℝ≥0∞) = (Fintype.card St.F : ℝ≥0∞) ^ 2 := by
  simp [Fintype.card_fin]

/-- The loss of the locks as a sum in `ℝ≥0∞`. -/
theorem ofReal_lockLoss (Q : ℕ) : ENNReal.ofReal (lockLoss St Q) =
    2 * Q * (Fintype.card St.F : ℝ≥0∞)⁻¹ + (Q : ℝ≥0∞) ^ 2 * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ +
      Q * ((2 : ℝ≥0∞) ^ 255)⁻¹ + (Q : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
  have hF : (0 : ℝ) < Fintype.card St.F := by exact_mod_cast Fintype.card_pos
  unfold lockLoss
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [ENNReal.ofReal_div_of_pos hF, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_ofNat, div_eq_mul_inv]
  congr 2
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **The named run is bad with chance at most the loss of the locks.** -/
theorem ln_bad_core (𝒜 : Adversary St) (qG qV : ℕ) (hG : ∀ a, (𝒜 a).Calls Move.isG qG)
    (hVt : ∀ a, (𝒜 a).Calls Move.isVote qV) (a : Rho × Mat) :
    mean (lawWith (hLN St a) (𝒜 a) (lnStart St)) (fun r => ind (BadN r.2)) ≤
      ENNReal.ofReal (lockLoss St (gCalls St qG qV)) := by
  show mean _ (fun r : Forgery × LN St =>
    (fun t : NB St × Lin.LState St.F (Free St) ℕ => ind (t.1.coll ∨ ∃ v, 0 < t.2.hits v)) r.2.2) ≤ _
  rw [mean_hLN a 𝒜 (fun t => ind (t.1.coll ∨ ∃ v, 0 < t.2.hits v))]
  set L := lawWith hNC ((𝒜 a).serve (stepL St a) .empty) (NB.empty, Lin.LState.empty)
  set M := qG + (St.N + 3) * qV + St.N * St.U
  set m' := 2 * (qG + (St.N + 1) * qV)
  set Q := gCalls St qG qV
  have hMQ : M ≤ Q := by simp only [M, Q, gCalls]; nlinarith
  have hmQ : m' ≤ 2 * Q := by simp only [m', Q, gCalls]; nlinarith
  have hc := coll_end a 𝒜 qG qV (hG a) (hVt a)
  have hh := hits_end a 𝒜 qG qV (hG a) (hVt a)
  have hMQ' : (M : ℝ≥0∞) ≤ Q := by exact_mod_cast hMQ
  have hmQ' : (m' : ℝ≥0∞) ≤ 2 * Q := by exact_mod_cast hmQ
  rw [ofReal_lockLoss]
  calc mean L (fun r => ind (r.2.1.coll ∨ ∃ v, 0 < r.2.2.hits v))
      ≤ mean L (fun r => ind r.2.1.coll + ind (∃ v, 0 < r.2.2.hits v)) := mean_mono _ fun r _ => ind_or_le _ _
    _ = mean L (fun r => ind r.2.1.coll) + mean L (fun r => ind (∃ v, 0 < r.2.2.hits v)) := mean_add _ _ _
    _ ≤ (M : ℝ≥0∞) * deltaC (St := St) M + (m' : ℝ≥0∞) * (Fintype.card St.F : ℝ≥0∞)⁻¹ := add_le_add hc hh
    _ = M * M * ((2 : ℝ≥0∞) ^ 512)⁻¹ + M * M * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ + M * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
          m' * (Fintype.card St.F : ℝ≥0∞)⁻¹ := by
        simp only [deltaC, epsC, card_dig, card_mult, card_chk]; ring
    _ ≤ Q * Q * ((2 : ℝ≥0∞) ^ 512)⁻¹ + Q * Q * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ + Q * ((2 : ℝ≥0∞) ^ 255)⁻¹ +
          2 * Q * (Fintype.card St.F : ℝ≥0∞)⁻¹ := by
        have t1 : (M : ℝ≥0∞) * M * ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ Q * Q * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by gcongr
        have t2 : (M : ℝ≥0∞) * M * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ ≤ Q * Q * ((Fintype.card St.F : ℝ≥0∞) ^ 2)⁻¹ := by
          gcongr
        have t3 : (M : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ Q * ((2 : ℝ≥0∞) ^ 255)⁻¹ := by
          refine mul_le_mul' hMQ' (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        have t4 : (m' : ℝ≥0∞) * (Fintype.card St.F : ℝ≥0∞)⁻¹ ≤ 2 * Q * (Fintype.card St.F : ℝ≥0∞)⁻¹ := by
          exact mul_le_mul' hmQ' le_rfl
        exact add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = _ := by ring
end Freshet.Views
