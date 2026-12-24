import SeedEngine.Specified.Proof.HopsKnown
/-! The event that a named key under a label of another step meets pages that were laid out after the keys were named, and a potential
for it. -/
noncomputable section
namespace ExactSeeds.Joined.Specified.Proof.Later
open Finset Function Classical Common
open SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Proof SeedEngine.Specified.Streaming
open SeedEngine.Proof.Pages (dom card_update mean_mem)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} (F : S.short.Fn) (U : G.KeyName → S.Other → G.Dg → Prop)

/-- The key is named for a label under the name. -/
def Under (o : Option (S.short.Named × Y.Book)) (rid κ : G.Dg) : Prop :=
  ∃ n, o = some n ∧ ∃ a x k, U a x rid ∧ (n.1.at F (.inr (a, x))).1 k = κ
/-- The share of names under which the key is named. -/
def share (o : Option (S.short.Named × Y.Book)) (κ : G.Dg) : ℝ≥0∞ := mean (unif G.Dg) fun rid => ind (Under F U o rid κ)
/-- Pages were laid over other pages, or a name has a key whose pages have changed. -/
def Bad (b : Y.Book) (o : Option (S.short.Named × Y.Book)) (T : Tab (Hash.Ans G))
    (Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)) : Prop :=
  ¬ hopsLaid b T Td ∨ ∃ rid ∈ hopsNames T, ∃ κ ∈ hopsMoved b o, Under F U o rid κ
/-- The potential, while n calls are left. -/
def pot (ε : ℝ≥0∞) (n : ℕ) (b : Y.Book) (o : Option (S.short.Named × Y.Book)) (T : Tab (Hash.Ans G))
    (Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)) : ℝ≥0∞ :=
  ind (Bad F U b o T Td) + n * ∑ κ ∈ hopsMoved b o, share F U o κ + n * ε
/-- At most w labels stand under a name, each with at most `most` keys. -/
def Few (most w : ℕ) : Prop :=
  (∀ l, (S.reach l).keys ≤ most) ∧ ∀ rid, ∃ s : Finset (G.KeyName × S.Other), #s ≤ w ∧ ∀ a x, U a x rid → (a, x) ∈ s
/-- A call for a name. -/
def isName : G.Hash → Bool
  | .name _ => true
  | _ => false

variable {F U} {ε : ℝ≥0∞} {n m N most w : ℕ} {b : Y.Book} {o : Option (S.short.Named × Y.Book)} {T : Tab (Hash.Ans G)}
  {Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)}

theorem pot_mono (h : m ≤ n) : pot F U ε m b o T Td ≤ pot F U ε n b o T Td := by
  unfold pot; gcongr

/-- A call of the plain hash. -/
theorem pot_call (z : G.Hash) (hn : (isName z).toNat ≤ n) :
    mean (ro (Hash.law G) z T) (fun r => pot F U ε (n - (isName z).toNat) b o r.2 Td) ≤ pot F U ε n b o T Td := by
  have same (e : ∀ r ∈ (ro (Hash.law G) z T).support, (hopsNames r.2 : Set G.Dg) = hopsNames T) (good : ¬ Bad F U b o T Td) :
      mean (ro (Hash.law G) z T) (fun r => pot F U ε (n - (isName z).toNat) b o r.2 Td) ≤ pot F U ε n b o T Td := by
    have laid : hopsLaid b T Td := by_contra fun c => good (.inl c)
    refine mean_le _ fun r hr => le_trans ?_ (pot_mono (Nat.sub_le n (isName z).toNat))
    unfold pot
    gcongr
    refine ind_mono fun c => c.elim (fun c => absurd (laid.step hr) c) fun c => .inr ?_
    rwa [coe_injective (e r hr)] at c
  by_cases good : Bad F U b o T Td
  · refine mean_le _ fun r _ => le_trans ?_ (pot_mono (Nat.sub_le n (isName z).toNat))
    unfold pot
    gcongr
    exact (ind_le_one _).trans (ind_pos good).ge
  have laid : hopsLaid b T Td := by_contra fun c => good (.inl c)
  cases z with
  | name x =>
    cases e : T (.name x) with
    | some v => exact same (fun r hr => by rw [ro_some _ e, PMF.mem_support_pure_iff] at hr; rw [hr]) good
    | none =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hn)
      have one : mean (ro (Hash.law G) (.name x) T) (fun r => ind (Bad F U b o r.2 Td)) ≤ ∑ κ ∈ hopsMoved b o, share F U o κ := by
        refine (mean_ind_mono _ (E' := fun r => ∃ κ ∈ hopsMoved b o, Under F U o r.1 κ) fun r hr c => ?_).trans ?_
        · rcases c with c | ⟨rid, a, c⟩
          · exact absurd (laid.step hr) c
          · have : rid ∈ hopsAdd (hopsNames T) (.name x) r.1 := hops_names_step hr ▸ mem_coe.2 a
            rcases this with rfl | a
            exacts [c, absurd (.inr ⟨rid, a, c⟩) good]
        · rw [ro_none _ e, mean_map]
          exact mean_ind_exists_le _ _ _
      simp only [pot, mean_add_const, isName, Bool.toNat_true, Nat.add_sub_cancel]
      refine (add_le_add_left (add_le_add_left one _) _).trans ?_
      push_cast
      exact (le_self_add (b := ind (Bad F U b o T Td) + ε)).trans_eq (by ring)
  | _ => exact same (fun r hr => hops_names_step hr) good

/-- A program that calls the plain hash, with at most k calls for names. -/
theorem pot_prog {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {k : ℕ} (hp : p.Calls isName k) (hn : k ≤ n) :
    mean (lawWith (ro (Hash.law G)) p T) (fun r => pot F U ε (n - k) b o r.2 Td) ≤ pot F U ε n b o T Td := by
  induction p generalizing k n T with
  | ret a => exact (mean_pure ..).trans_le (pot_mono (Nat.sub_le ..))
  | draw l f ih =>
    simp only [lawWith, mean_bind]
    exact mean_le _ fun a _ => ih a (hp a) hn
  | ask z f ih =>
    simp only [lawWith, mean_bind]
    refine le_trans (mean_mono _ fun r _ => ?_) (pot_call z (hp.1.trans hn))
    have a := hp.1
    have := ih r.1 (T := r.2) (n := n - (isName z).toNat) (hp.2 r.1) (by omega)
    rwa [show n - (isName z).toNat - (k - (isName z).toNat) = n - k by omega] at this

theorem names_prog {α : Type} {p : Prog G.Hash (Hash.Ans G) α} {k : ℕ} (hp : p.Calls isName k) :
    ∀ r ∈ (lawWith (ro (Hash.law G)) p T).support, hopsNames T ⊆ hopsNames r.2 ∧ #(hopsNames r.2) ≤ #(hopsNames T) + k := by
  induction p generalizing k T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨Subset.rfl, le_self_add⟩
  | draw l f ih =>
    intro r hr
    obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih a (hp a) r ha
  | ask z f ih =>
    intro r hr
    obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have c := ih a.1 (hp.2 a.1) r hb
    have d := hops_names_card ha (w := (isName z).toNat) (by rintro x rfl; rfl)
    have e := hp.1
    refine ⟨Subset.trans (coe_subset.1 ?_) c.1, by omega⟩
    rw [hops_names_step ha]
    exact subset_hopsAdd _ _ _

/-- The naming of keys. -/
theorem pot_fix (good : ¬ Bad F U b o T Td) (k : S.short.Named) : pot F U ε n b (some (o.getD (k, b))) T Td ≤ pot F U ε n b o T Td := by
  cases o with
  | some v => exact le_rfl
  | none =>
    have e : hopsMoved b (some (k, b)) = ∅ := eq_empty_of_forall_notMem fun κ c => by
      obtain ⟨n, a, no, c⟩ := (mem_filter.1 c).2
      cases a
      exact c rfl
    simp only [pot, Option.getD_none, e, sum_empty, mul_zero, add_zero]
    rw [ind_neg fun c => c.elim (fun c => good (.inl c)) fun ⟨_, _, _, a, _⟩ => by rw [e] at a; cases a]
    exact add_le_add_left zero_le _

/-- A read under a name that the hash has given. -/
theorem read_same (C : Finset G.Sets) (g : S.long.Streams) {k : S.short.Named × Y.Book} (good : ¬ Bad F U b (some k) T Td)
    {a x} (hu : (S.reach (.inr x)).keys ≠ 0 → ∃ rid ∈ hopsNames T, U a x rid) :
    Specified.given C F b g k.1 (.inr (a, x)) = Specified.given C F k.2 g k.1 (.inr (a, x)) := by
  unfold Specified.given
  split_ifs
  · rfl
  refine Prod.ext (funext fun j => funext fun p => ?_) rfl
  obtain ⟨rid, m, u⟩ := hu fun c => (c ▸ j).elim0
  by_contra c
  exact good (.inr ⟨rid, m, _, mem_filter.2 ⟨mem_univ _, k, rfl, _, c⟩, k, rfl, a, x, j, u, rfl⟩)

theorem under_rare (hm : Few U most w) (rid : G.Dg) :
    mean (unif G.Dg) (fun κ => ind (Under F U o rid κ)) ≤ (most * w : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹ := by
  cases o with
  | none => exact (mean_le _ fun κ _ => (ind_neg fun ⟨_, a, _⟩ => by cases a).le).trans zero_le
  | some v =>
    obtain ⟨s, hs, all⟩ := hm.2 rid
    refine (mean_ind_mono _ (E' := fun κ => ∃ y ∈ s,
      ∃ k ∈ (univ : Finset (Fin (S.reach (.inr y.2)).keys)), κ = (v.1.at F (.inr y)).1 k) ?_).trans ?_
    · rintro κ - ⟨_, a, b, x, k, u, e⟩
      cases a
      exact ⟨(b, x), all _ _ u, k, mem_univ _, e.symm⟩
    refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (most * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) fun y _ => ?_).trans ?_)
    · refine (mean_ind_exists_le _ _ _).trans ?_
      simp only [mean_ind_eq, unif_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      exact hm.1 _
    · rw [nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact_mod_cast (Nat.mul_le_mul_right _ hs).trans (mul_comm _ _).le

theorem share_rare (hm : Few U most w) : mean (unif G.Dg) (share F U o) ≤ (most * w : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹ :=
  (mean_comm _ _ _).trans_le (mean_le _ fun rid _ => under_rare hm rid)

variable (Y) in
/-- The price of one call, among N calls. -/
def each (L N : ℕ) : ℝ≥0∞ := (Y.first.keys * (Y.first.keys + L) * N : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹

/-- A call that asks new keys of a first coin. -/
theorem pot_point (hm : Few U most w) (good : ¬ Bad F U b o T Td) {i : G.Dg × G.K.Λ} (hi : Td i = none)
    (names : #(hopsNames T) + (m + 1) ≤ N) (asked : #(dom Td) + (m + 1) ≤ N) :
    mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => mean (ro (Hash.law G) (.coin i.1 false i.2) T) fun r =>
      pot F U (each Y (most * w) N) m (bookLay Y.first κ (Y.join.symm r.1.2) b) o r.2 (update Td i (some κ))) ≤
    pot F U (each Y (most * w) N) (m + 1) b o T Td := by
  have laid : hopsLaid b T Td := by_contra fun c => good (.inl c)
  have moved (κ : Fin Y.first.keys → G.Dg) (w) : hopsMoved (bookLay Y.first κ w b) o ⊆ hopsMoved b o ∪ univ.image κ := fun y h => by
    by_cases c : ∃ k, κ k = y
    · exact mem_union_right _ (by simpa using c)
    · obtain ⟨v, a, no, e⟩ := (mem_filter.1 h).2
      rw [bookLay_off _ _ fun k e => c ⟨k, e⟩] at e
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, v, a, no, e⟩)
  refine (mean_mono _ (g' := fun κ => ∑ k, ind (κ k ∈ hopsAsked Td) + ∑ k, ∑ rid ∈ hopsNames T, ind (Under F U o rid (κ k)) +
    m * (∑ y ∈ hopsMoved b o, share F U o y + ∑ k, share F U o (κ k)) + m * each Y (most * w) N)
    fun κ _ => mean_le _ fun r hr => ?_).trans ?_
  · unfold pot
    gcongr
    · by_cases c : ∃ k, κ k ∈ hopsAsked Td
      · obtain ⟨k, c⟩ := c
        exact le_add_right ((ind_le_one _).trans ((ind_pos c).ge.trans
          (single_le_sum (f := fun k => ind (κ k ∈ hopsAsked Td)) (fun _ _ => zero_le) (mem_univ k))))
      refine le_add_left ((ind_mono (p' := ∃ k ∈ univ, ∃ rid ∈ hopsNames T, Under F U o rid (κ k)) fun a => ?_).trans
        ((ind_exists_mem_le _ _).trans (sum_le_sum fun k _ => ind_exists_mem_le _ _)))
      rcases a with a | ⟨rid, a, y, e, u⟩
      · refine absurd (fun j v e => ?_) a
        by_cases k : j = i
        · subst k
          rw [update_self] at e
          cases e
          exact ⟨r.1, by rw [(mem_ro _ hr).1, update_self], bookLay_idem ..⟩
        · rw [update_of_ne k] at e
          obtain ⟨a, t, l⟩ := laid j v e
          exact ⟨a, hops_tab_keep hr t, bookLay_apart _ l fun k k' q => c ⟨k', mem_filter.2 ⟨mem_univ _, j, v, k, e, q.symm⟩⟩⟩
      · have a' : rid ∈ hopsNames T := by
          have : rid ∈ hopsAdd (hopsNames T) (.coin i.1 false i.2) r.1 := hops_names_step hr ▸ mem_coe.2 a
          exact this
        rcases mem_union.1 (moved κ _ e) with e | e
        · exact absurd (.inr ⟨rid, a', y, e, u⟩) good
        · obtain ⟨k, -, rfl⟩ := mem_image.1 e
          exact ⟨k, mem_univ _, rid, a', u⟩
    · refine (sum_le_sum_of_subset (moved κ _)).trans ((le_self_add.trans_eq sum_union_inter).trans (add_le_add_right ?_ _))
      exact sum_image_le_of_nonneg fun _ _ => zero_le
  have e₁ : ∑ k : Fin Y.first.keys, mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => ind (κ k ∈ hopsAsked Td)) ≤
      Y.first.keys * ((N * Y.first.keys : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) := by
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [hops_mean_entry k fun y => ind (y ∈ hopsAsked Td)]
    refine (mean_mem _).trans ?_
    rw [div_eq_mul_inv]
    gcongr
    exact card_hopsAsked.trans (Nat.mul_le_mul_right _ (by omega))
  have e₂ : ∑ k : Fin Y.first.keys, ∑ rid ∈ hopsNames T,
      mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => ind (Under F U o rid (κ k))) ≤
      Y.first.keys * (#(hopsNames T) * ((most * w : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹)) := by
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine (sum_le_card_nsmul _ _ _ fun rid _ => ?_).trans_eq (nsmul_eq_mul ..)
    rw [hops_mean_entry k fun y => ind (Under F U o rid y)]
    exact under_rare hm rid
  have e₃ : ∑ k : Fin Y.first.keys, mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => share F U o (κ k)) ≤
      Y.first.keys * ((most * w : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) := by
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [hops_mean_entry k (share F U o)]
    exact share_rare hm
  simp only [mean_add, mean_mul, mean_sum, mean_const]
  have hN : (#(hopsNames T) : ℝ≥0∞) + m ≤ N := by exact_mod_cast (by omega : #(hopsNames T) + m ≤ N)
  unfold pot
  generalize ∑ y ∈ hopsMoved b o, share F U o y = x
  generalize most * w = L at *
  have last : Y.first.keys * ((N * Y.first.keys : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) + (#(hopsNames T) + m) *
      (Y.first.keys * ((L : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹)) ≤ each Y L N := by
    refine (add_le_add_right (mul_le_mul_left hN _) _).trans_eq ?_
    unfold each
    push_cast
    ring
  calc _ ≤ _ := add_le_add_left (add_le_add (add_le_add e₁ e₂) (mul_le_mul_right (add_le_add_right e₃ x) _)) _
    _ = m * x + m * each Y L N + (Y.first.keys * ((N * Y.first.keys : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) +
      (#(hopsNames T) + m) * (Y.first.keys * ((L : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹))) := by ring
    _ ≤ m * x + m * each Y L N + each Y L N := add_le_add_right last _
    _ ≤ _ := (le_self_add (b := ind (Bad F U b o T Td) + x)).trans_eq (by push_cast; ring)
end ExactSeeds.Joined.Specified.Proof.Later
