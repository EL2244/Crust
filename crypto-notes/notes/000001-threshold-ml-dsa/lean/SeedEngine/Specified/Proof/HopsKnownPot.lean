import SeedEngine.Specified.Proof.HopsKnownShape
/-! The event that a named key of a seed meets pages that were laid out after the keys were named, and a potential for it. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open SeedEngine.Proof.Pages (dom card_update mean_mem)
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y}

/-- The names that the hash has given. -/
def hopsNames (T : Tab (Hash.Ans G)) : Finset G.Dg := {rid | ∃ x, T (.name x) = some rid}

/-- The pages of each first coin whose keys were asked lie under these keys. -/
def hopsLaid (b : Y.Book) (T : Tab (Hash.Ans G)) (Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)) : Prop :=
  ∀ i κ, Td i = some κ → ∃ a : G.Expansion × G.Tail, T (.coin i.1 false i.2) = some a ∧ bookLay Y.first κ (Y.join.symm a.2) b = b

/-- The keys whose pages have changed since keys were named. -/
def hopsMoved (b : Y.Book) (o : Option (S.short.Named × Y.Book)) : Finset G.Dg :=
  {κ | ∃ n, o = some n ∧ ∃ no, b (κ, no) ≠ n.2 (κ, no)}

variable (F : S.short.Fn)

/-- The key is named for a seed under the name. -/
def hopsUnder (o : Option (S.short.Named × Y.Book)) (rid κ : G.Dg) : Prop :=
  ∃ n, o = some n ∧ ∃ U k, (n.1.at F (.inl (.seed rid U))).1 k = κ

/-- The share of names under which the key is named. -/
def hopsShare (o : Option (S.short.Named × Y.Book)) (κ : G.Dg) : ℝ≥0∞ := mean (unif G.Dg) fun rid => ind (hopsUnder F o rid κ)

/-- Pages were laid over other pages, or a name has a key whose pages have changed. -/
def hopsBad (b : Y.Book) (o : Option (S.short.Named × Y.Book)) (T : Tab (Hash.Ans G))
    (Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)) : Prop :=
  ¬ hopsLaid b T Td ∨ ∃ rid ∈ hopsNames T, ∃ κ ∈ hopsMoved b o, hopsUnder F o rid κ

/-- The potential, while n calls are left. -/
def hopsPot (ε : ℝ≥0∞) (n : ℕ) (b : Y.Book) (o : Option (S.short.Named × Y.Book)) (T : Tab (Hash.Ans G))
    (Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)) : ℝ≥0∞ :=
  ind (hopsBad F b o T Td) + n * ∑ κ ∈ hopsMoved b o, hopsShare F o κ + n * ε

variable {F} {ε : ℝ≥0∞} {n m : ℕ} {b : Y.Book} {o : Option (S.short.Named × Y.Book)} {T : Tab (Hash.Ans G)}
  {Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)} {z : G.Hash} {r : Hash.Ans G z × Tab (Hash.Ans G)}

theorem hopsPot_mono (h : m ≤ n) : hopsPot F ε m b o T Td ≤ hopsPot F ε n b o T Td := by
  unfold hopsPot; gcongr

theorem hops_tab_keep (hr : r ∈ (ro (Hash.law G) z T).support) {z' : G.Hash} {v} (e : T z' = some v) : r.2 z' = some v := by
  obtain ⟨a, c⟩ := mem_ro _ hr
  rw [a]
  by_cases k : z' = z
  · subst k; rw [update_self, c v e]
  · rw [update_of_ne k, e]

theorem hops_names_step (hr : r ∈ (ro (Hash.law G) z T).support) : (hopsNames r.2 : Set G.Dg) = hopsAdd (hopsNames T) z r.1 := by
  have other (hz : ∀ x, Hash.name x ≠ z) : (hopsNames r.2 : Set G.Dg) = hopsNames T := by
    rw [(mem_ro _ hr).1]
    ext rid
    simp only [hopsNames, coe_filter, update_of_ne (hz _)]
  cases z with
  | name x =>
    ext rid
    simp only [hopsNames, hopsAdd, coe_filter, mem_univ, true_and, Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x', e⟩ => ?_, fun e => ?_⟩
    · rw [(mem_ro _ hr).1] at e
      by_cases k : x' = x
      · subst k; rw [update_self] at e; exact .inl (Option.some.inj e).symm
      · rw [update_of_ne fun c => k (by cases c; rfl)] at e; exact .inr ⟨x', e⟩
    · rcases e with rfl | ⟨x', e⟩
      · exact ⟨x, by rw [(mem_ro _ hr).1, update_self]⟩
      · exact ⟨x', hops_tab_keep hr e⟩
  | _ => exact other nofun

theorem hopsLaid.step (h : hopsLaid b T Td) (hr : r ∈ (ro (Hash.law G) z T).support) : hopsLaid b r.2 Td := fun i κ e =>
  let ⟨a, c, k⟩ := h i κ e
  ⟨a, hops_tab_keep hr c, k⟩

/-- A call of the plain hash that lays out no pages. -/
theorem hopsPot_call (good : ¬ hopsBad F b o T Td) (z : G.Hash) {w : ℕ} (hw : ∀ x, z = .name x → w = 1) (hn : w ≤ n) :
    mean (ro (Hash.law G) z T) (fun r => hopsPot F ε (n - w) b o r.2 Td) ≤ hopsPot F ε n b o T Td := by
  have laid : hopsLaid b T Td := by_contra fun c => good (.inl c)
  have same (e : ∀ r ∈ (ro (Hash.law G) z T).support, (hopsNames r.2 : Set G.Dg) = hopsNames T) :
      mean (ro (Hash.law G) z T) (fun r => hopsPot F ε (n - w) b o r.2 Td) ≤ hopsPot F ε n b o T Td := by
    refine mean_le _ fun r hr => le_trans ?_ (hopsPot_mono (Nat.sub_le n w))
    unfold hopsPot
    gcongr
    refine ind_mono fun c => c.elim (fun c => absurd (laid.step hr) c) fun c => .inr ?_
    rwa [coe_injective (e r hr)] at c
  cases z with
  | name x =>
    cases e : T (.name x) with
    | some v => exact same fun r hr => by rw [ro_some _ e, PMF.mem_support_pure_iff] at hr; rw [hr]
    | none =>
      obtain rfl := hw x rfl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have one : mean (ro (Hash.law G) (.name x) T) (fun r => ind (hopsBad F b o r.2 Td)) ≤ ∑ κ ∈ hopsMoved b o, hopsShare F o κ := by
        refine (mean_ind_mono _ (E' := fun r => ∃ κ ∈ hopsMoved b o, hopsUnder F o r.1 κ) fun r hr c => ?_).trans ?_
        · rcases c with c | ⟨rid, a, c⟩
          · exact absurd (laid.step hr) c
          · have : rid ∈ hopsAdd (hopsNames T) (.name x) r.1 := hops_names_step hr ▸ mem_coe.2 a
            rcases this with rfl | a
            exacts [c, absurd (.inr ⟨rid, a, c⟩) good]
        · rw [ro_none _ e, mean_map]
          exact mean_ind_exists_le _ _ _
      simp only [hopsPot, mean_add_const, Nat.add_sub_cancel]
      refine (add_le_add_left (add_le_add_left one _) _).trans ?_
      push_cast
      exact (le_self_add (b := ind (hopsBad F b o T Td) + ε)).trans_eq (by ring)
  | _ => exact same fun r hr => hops_names_step hr

/-- The naming of keys. -/
theorem hopsPot_fix (good : ¬ hopsBad F b o T Td) (k : S.short.Named) :
    hopsPot F ε n b (some (o.getD (k, b))) T Td ≤ hopsPot F ε n b o T Td := by
  cases o with
  | some v => exact le_rfl
  | none =>
    have e : hopsMoved b (some (k, b)) = ∅ := eq_empty_of_forall_notMem fun κ c => by
      obtain ⟨n, a, no, c⟩ := (mem_filter.1 c).2
      cases a
      exact c rfl
    simp only [hopsPot, Option.getD_none, e, sum_empty, mul_zero, add_zero]
    rw [ind_neg fun c => c.elim (fun c => good (.inl c)) fun ⟨_, _, _, a, _⟩ => by rw [e] at a; cases a]
    exact add_le_add_left zero_le _

/-- A read under a name that the hash has given. -/
theorem hops_read_same (C : Finset G.Sets) (g : S.long.Streams) {k : S.short.Named × Y.Book} (good : ¬ hopsBad F b (some k) T Td)
    {u : G.Use} (hu : ∀ rid U, u = .seed rid U → rid ∈ hopsNames T) : given C F b g k.1 (.inl u) = given C F k.2 g k.1 (.inl u) := by
  unfold given
  split_ifs
  · rfl
  refine Prod.ext (funext fun j => funext fun p => ?_) rfl
  obtain ⟨rid, U, rfl⟩ := S.seeds u fun c => (c ▸ j).elim0
  by_contra c
  exact good (.inr ⟨rid, hu _ _ rfl, _, mem_filter.2 ⟨mem_univ _, k, rfl, _, c⟩, k, rfl, U, j, rfl⟩)

end SeedEngine.Specified.Proof
