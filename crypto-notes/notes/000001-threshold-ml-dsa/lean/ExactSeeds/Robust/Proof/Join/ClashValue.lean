import ExactSeeds.Robust.Proof.Join.ClashCalls
import LowerBounds.Exact.Proof.Law
/-! # A value that pays for each new name, digest and salt -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Clash
open Classical Finset Function Common Setup
open SeedEngine SeedEngine.Setting
open SlotBatch.Joined.Proof.Clash (nc)
open LowerBounds.Exact (law law_bind law_map law_pure law_ret law_sample)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

def used (d : J.Desk h) : Finset J.E.Dg := {g | Used d g}
theorem mem_used {d : J.Desk h} {g : J.E.Dg} : g ∈ used d ↔ Used d g := by simp [used]
/-- The number of names with a record whose batch has not gone on. -/
def pend (s : SlotBatch.Prep.State J.E (J.ρ h)) : ℕ := #{rid | s.1.records rid ≠ none ∧ s.2 rid = none}
def weight (d : J.Desk h) (φ : Flags J) : ℕ := #(used d) + #φ.salts + 2 * pend d.state
variable (J) in
def chance (N : ℕ) : ℝ≥0∞ := (2 * N : ℕ) / Fintype.card J.E.Dg
/-- The value of a state with the budget `m`, out of `N`. -/
def value (N : ℕ) (σ : J.Desk h × Flags J) (m : ℕ) : ℝ≥0∞ :=
  if weight σ.1 σ.2 + 2 * m ≤ 2 * N then ind σ.2.clash + (pend σ.1.state + m : ℕ) * chance J N else ⊤

variable {N m m' : ℕ} {d d' : J.Desk h} {φ φ' : Flags J}
theorem value_quiet (w : weight d' φ' + 2 * m' ≤ weight d φ + 2 * m) (p : pend d'.state + m' ≤ pend d.state + m)
    (c : φ'.clash → φ.clash) : value N (d', φ') m' ≤ value N (d, φ) m := by
  unfold value
  dsimp only
  by_cases k : weight d φ + 2 * m ≤ 2 * N
  · rw [if_pos k, if_pos (w.trans k)]
    gcongr
    exact ind_mono c
  · rw [if_neg k]; exact le_top
theorem value_risky {β : Type} (p : PMF β) (f : β → J.Desk h × Flags J) (hit : β → Prop)
    (w : ∀ b ∈ p.support, weight (f b).1 (f b).2 + 2 * m' ≤ weight d φ + 2 * m)
    (e : ∀ b ∈ p.support, pend (f b).1.state + m' + 1 ≤ pend d.state + m)
    (c : ∀ b ∈ p.support, (f b).2.clash → φ.clash ∨ hit b)
    (rare : weight d φ + 2 * m ≤ 2 * N → mean p (fun b => ind (hit b)) ≤ chance J N) :
    mean p (fun b => value N (f b) m') ≤ value N (d, φ) m := by
  by_cases k : weight d φ + 2 * m ≤ 2 * N
  swap
  · rw [value, if_neg k]; exact le_top
  obtain ⟨b₀, hb₀⟩ := p.support_nonempty
  obtain ⟨t, ht⟩ : ∃ t, pend d.state + m = t + 1 := ⟨pend d.state + m - 1, by have := e b₀ hb₀; omega⟩
  calc _ ≤ mean p fun b => ind (hit b) + (ind φ.clash + t * chance J N) := mean_mono _ fun b hb => by
        rw [value, if_pos ((w b hb).trans k), ← add_assoc]
        gcongr
        · exact (ind_mono fun x => (c b hb x).symm).trans (ind_or_le _ _)
        · have := e b hb; omega
    _ ≤ chance J N + (ind φ.clash + t * chance J N) := by rw [mean_add_const]; gcongr; exact rare k
    _ = _ := by rw [value, if_pos k]; dsimp only; rw [ht]; push_cast; ring
theorem rare_set (S : Finset J.E.Dg) (l : #S ≤ 2 * N) : mean (unif J.E.Dg) (fun g => ind (g ∈ S)) ≤ chance J N := by
  simpa [chance] using mean_unif_set (S : Set J.E.Dg) (2 * N) (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast l)

theorem pend_mono {s s' : SlotBatch.Prep.State J.E (J.ρ h)} (r : ∀ rid, s'.1.records rid ≠ none → s.1.records rid ≠ none)
    (v : ∀ rid, s'.2 rid = none → s.2 rid = none) : pend s' ≤ pend s :=
  card_le_card fun rid => by simpa using fun a b => ⟨r rid a, v rid b⟩
theorem pend_new {s s' : SlotBatch.Prep.State J.E (J.ρ h)} (x : J.E.Dg) (r : ∀ rid ≠ x, s'.1.records rid = s.1.records rid)
    (v : s'.2 = s.2) : pend s' ≤ pend s + 1 :=
  (card_le_card (t := insert x _) fun rid => by
    by_cases e : rid = x
    · simp [e]
    · simp [e, r rid e, v]).trans (card_insert_le _ _)
theorem used_same (t : d'.table = d.table) (w : d'.went = d.went) : used d' = used d := by
  ext g; rw [mem_used, mem_used, Used, Used, t, w]

section Low
variable {want : Option J.E.Dg} {c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)} {a : Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans c}
/-- A call that leaves the table, the digests of batches and the salts as they are. -/
theorem low_still (t : d'.table = d.table) (w : d'.went = d.went) (s : drawn c a = none)
    (p : pend d'.state + m' ≤ pend d.state + m) : value N (d', φ.low want c d a d') m' ≤ value N (d, φ) m := by
  refine value_quiet ?_ p fun k => ?_
  · simp only [weight, used_same t w, Flags.low, s, Option.toFinset_none, union_empty]; omega
  · simp only [Flags.low, t, w, s] at k
    rcases k with k | ⟨_, _, _, e, e', _⟩ | ⟨_, _, e, e', _⟩ | ⟨_, e, _⟩
    exacts [k, by simp [e] at e', by simp [e] at e', by simp at e]

/-- The new values that a new entry of the table brings. -/
theorem used_entry {z : J.E.Hash} {v : Setting.Hash.Ans J.E z} (t : d'.table = update d.table z (some v)) (w : d'.went = d.went) :
    used d' ⊆ used d ∪ ((outOf z v).toFinset ∪ (fieldOf z).toFinset) := fun g => by
  rw [mem_union, mem_union, mem_used, mem_used, Used, Used, t, w, Option.mem_toFinset, Option.mem_toFinset]
  rintro (⟨z', v', e, k⟩ | k)
  · by_cases q : z' = z
    · subst q
      rw [update_self] at e
      cases e
      exact .inr k
    · rw [update_of_ne q] at e
      exact .inl (.inl ⟨z', v', e, k⟩)
  · exact .inl (.inr k)
theorem clash_entry {z : J.E.Hash} {v : Setting.Hash.Ans J.E z} (t : d'.table = update d.table z (some v)) (w : d'.went = d.went)
    (s : drawn c a = none) (k : (φ.low want c d a d').clash) :
    φ.clash ∨ ∃ g ∈ outOf z v, g ∈ used d ∪ (fieldOf z).toFinset := by
  simp only [Flags.low, t, w, s] at k
  rcases k with k | ⟨z', v', g, e, e', o, u⟩ | ⟨_, _, e, e', _⟩ | ⟨_, e, _⟩
  · exact .inl k
  · by_cases q : z' = z
    · subst q
      rw [update_self] at e'
      cases e'
      exact .inr ⟨g, o, mem_union.2 (u.imp mem_used.2 Option.mem_toFinset.2)⟩
    · rw [update_of_ne q, e] at e'; cases e'
  · simp [e] at e'
  · simp at e
end Low

theorem card_opt {α : Type} (o : Option α) : #o.toFinset ≤ 1 := by cases o <;> simp
theorem not_nc {z : J.E.Hash} (k : nc z = false) (v : Setting.Hash.Ans J.E z) : outOf z v = none ∧ fieldOf z = none := by
  cases z <;> simp_all [nc, outOf, fieldOf]
/-- A new value of the oracle meets a set of digests with a small chance. -/
theorem fresh_rare (ends : ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (o : J.E.Dg → Option (J.Offer h)) (z : J.E.Hash)
    (S : Finset J.E.Dg) (l : #S ≤ 2 * N) :
    mean (law (fresh (truth J h) ends o z)) (fun y => ind (∃ g ∈ outOf z y.1, g ∈ S)) ≤ chance J N := by
  cases z with
  | name x => simpa [fresh, law_map, mean_map, outOf, Setting.Hash.law] using rare_set S l
  | chain r g e =>
    simp only [fresh]
    split
    · simpa [truth, law_bind, mean_bind, law_map, mean_map, outOf] using rare_set S l
    · simpa [law_map, mean_map, outOf, Setting.Hash.law, mean_unif_prod] using rare_set S l
  | _ => simp [outOf, ind]
/-- A program of the functionality under the oracle. -/
def run (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (d : J.Desk h) {α : Type}
    (p : Prog J.E.Hash (Setting.Hash.Ans J.E) (α × SlotBatch.Prep.State J.E (J.ρ h))) : Prog Empty (fun _ => Unit) (α × J.Desk h) :=
  (fun y => (y.1.1, { d with state := y.1.2, table := y.2.1, offers := y.2.2 })) <$>
    p.serve (answers (truth J h) ends) (d.table, d.offers)
/-- A call that makes one call of the oracle, and adds at most `e` records. -/
theorem low_hash {want : Option J.E.Dg} {c : J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)}
    (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (z : J.E.Hash)
    (k : Setting.Hash.Ans J.E z → Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans c × SlotBatch.Prep.State J.E (J.ρ h)) (e : ℕ)
    (s : ∀ a, drawn c a = none) (p : ∀ v, pend (k v).2 ≤ pend d.state + e) (l : (nc z).toNat + e ≤ m) :
    mean (law (run ends d (Prog.ask z fun v => .ret (k v))))
      (fun y => value N (y.2, φ.low want c d y.1 y.2) (m - ((nc z).toNat + e))) ≤ value N (d, φ) m := by
  rw [run, law_map, mean_map]
  show mean (law (answers (truth J h) ends z (d.table, d.offers) >>= fun r => .ret (k r.1, r.2))) _ ≤ _
  simp only [law_bind, mean_bind, law_ret, mean_pure, answers]
  cases t : d.table z with
  | some v =>
    simp only [law_pure, mean_pure]
    exact low_still rfl rfl (s _) (by have := p v; dsimp only; omega)
  | none =>
    simp only [law_map, mean_map]
    cases n : nc z with
    | false =>
      refine mean_le _ fun y _ => value_quiet ?_ (by have := p y.1; dsimp only; omega) fun x => ?_
      · have := card_le_card (used_entry (d := d) (d' := { d with
          state := (k y.1).2, table := update d.table z (some y.1), offers := y.2 }) rfl rfl)
        have q := p y.1
        simp only [(not_nc n y.1).1, (not_nc n y.1).2, Option.toFinset_none, union_empty] at this
        simp only [weight, Flags.low, s, Option.toFinset_none, union_empty, n, Bool.toNat_false] at l ⊢
        omega
      · refine (clash_entry (z := z) (v := y.1) (by rfl) (by rfl) (s _) x).resolve_right fun ⟨_, e, _⟩ => ?_
        cases (not_nc n y.1).1.symm.trans e
    | true =>
      rw [n] at l
      refine value_risky _ _ (fun y => ∃ g ∈ outOf z y.1, g ∈ used d ∪ (fieldOf z).toFinset) (fun y _ => ?_)
        (fun y _ => by have := p y.1; simp only [Bool.toNat_true] at l ⊢; omega) (fun y _ x => clash_entry (by rfl) (by rfl) (s _) x)
        fun w => fresh_rare _ _ _ _ ?_
      · have := (card_le_card (used_entry (d := d) (d' := { d with
          state := (k y.1).2, table := update d.table z (some y.1), offers := y.2 }) rfl rfl)).trans
          ((card_union_le _ _).trans (add_le_add_right (card_union_le _ _) _))
        have q := p y.1
        have q₁ := card_opt (outOf z y.1); have q₂ := card_opt (fieldOf z)
        simp only [weight, Flags.low, s, Option.toFinset_none, union_empty, Bool.toNat_true] at l ⊢
        omega
      · have := card_union_le (used d) (fieldOf z).toFinset
        have q₂ := card_opt (fieldOf z)
        simp only [weight, Bool.toNat_true] at w l
        omega
end ExactSeeds.Robust.Join.Proof.Clash
