import Ogive.Proof.Three.TidyBlocks
/-! # Lists stay tidy: List and Release -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ}

theorem TidyLists.lists' (t : TidyLists v β e) (g : Grows β e β' e') {i d l} (k : β.lists (i, d) = some l) :
    ∃ P ∈ β'.pools l.pid, Sits i P ∧ l.more.pid = l.pid ∧ l.more.S = P.S ∧ l.mu.length = 64 ∧ 1 ≤ l.places.length ∧ l.places.length ≤ 64 ∧
      l.places.map (fun x => (x.pid, x.j)) = l.more.places ∧ l.more.places.Nodup ∧ ∀ x ∈ l.places, Held β' e' i x ∧ ∃ P' ∈ β'.pools x.pid, P'.S = P.S :=
  let ⟨P, m, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h⟩ := t.lists i d l k
  ⟨P, g.pools _ _ m, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, fun x hx => let ⟨u, P', m', s⟩ := h x hx; ⟨u.mono g, P', g.pools _ _ m', s⟩⟩
theorem TidyLists.listed (t : TidyLists v β e) {y} (h : (β.gave y).isSome ∨ (e.lbs y).isSome ∨ β.stages y ≠ []) : (β.lists y).isSome := by
  by_contra k
  obtain ⟨h₁, h₂, -, -, -, h₃, -⟩ := t.empty y (Option.not_isSome_iff_eq_none.1 k)
  simp [h₁, h₂, h₃] at h
variable {i : Γ.Party} {d₁ : Hash} {P : Pool Γ}
section List
variable {r : Ask .three Γ} {places : List Attempt} {mu : Bytes}
theorem opens_other {l : Listed (Ask .three Γ)} {S d} (h : d ≠ d₁) : (noteList β i d₁ l).Opens S d ↔ β.Opens S d :=
  forall_congr' fun q => forall_congr' fun _ => by simp only [noteList]; rw [update_of_ne fun m => h (congrArg (·.2) m)]
theorem note_same {l : Listed (Ask .three Γ)} (same : SameList β i d₁ l) {i' l'} (h : (noteList β i d₁ l).lists (i', d₁) = some l') : l' = l :=
  (update_some h).elim (·.2) fun h => same.2 _ _ h.2
/-- The fields that do not read live. -/
theorem tidy_list (t : Tidy v β e) (pre : Pre β e (.list i r places)) (len : mu.length = 64) (same : SameList β i d₁ ⟨r.pid, mu, places, r⟩)
    {live placed} (g : Grows β e { noteList β i d₁ ⟨r.pid, mu, places, r⟩ with live := live } { e.unmark i r.places with placed := placed })
    (h₁ : ∀ d, (live d).isSome ↔ ∃ i' l, (noteList β i d₁ ⟨r.pid, mu, places, r⟩).lists (i', d) = some l ∧ (noteList β i d₁ ⟨r.pid, mu, places, r⟩).Opens l.more.S d)
    (h₂ : v.direct → ∀ i' d l y, (noteList β i d₁ ⟨r.pid, mu, places, r⟩).lists (i', d) = some l → live d = some y → y.length = l.places.length) :
    TidyLists v { noteList β i d₁ ⟨r.pid, mu, places, r⟩ with live := live } { e.unmark i r.places with placed := placed } := by
  have b := t.lists
  obtain ⟨h₃, h₄, h₅, -⟩ := b.empty _ same.1
  have old {i' d l} (k : (noteList β i d₁ ⟨r.pid, mu, places, r⟩).lists (i', d) = some l) (ne : β.stages (i', d) ≠ [] ∨ β.sealed (i', d) ≠ none) :
      β.lists (i', d) = some l := (update_some k).elim (fun m => by rw [m.1] at ne; exact (ne.elim (· h₃) (· h₅)).elim) (·.2)
  have full {x : Γ.Party × Hash} {t : ℕ} {y} (k : (β.stages x)[t]? = some y) : β.stages x ≠ [] := fun m => by rw [m] at k; cases k
  refine { b with
    lists := fun i' d l k => ?_, same := fun i' i'' d l l' k k' => ?_, live := h₁, verdicts := h₂, empty := fun y k => b.empty y ?_
    coined := fun i' d k => g.live.isSome (b.coined i' d k), stage := fun i' d l u y k m => b.stage i' d l u y (old k (.inl (full m))) m
    kits := fun i' d d' l l' u u' y y' k k' s m m' => b.kits i' d d' l l' u u' y y' (old k (.inl (full m))) (old k' (.inl (full m'))) s m m'
    sealed := fun i' d l k m => b.sealed i' d l (old k (.inr (Option.isSome_iff_ne_none.1 m))) m }
  · rcases update_some k with ⟨m, rfl⟩ | ⟨-, u⟩
    · cases m
      obtain ⟨P₀, m, s, S, u₁, u₂, u₃, u₄, u⟩ := pre
      exact ⟨P₀, m, s, rfl, S, len, u₁, u₂, u₃, u₄, fun x hx => ⟨((t.blocks.mark _ _ _ (u x hx).1).2).mono g, (u x hx).2⟩⟩
    · exact b.lists' g u
  · by_cases m : d = d₁
    · subst m; exact (note_same same k).trans (note_same same k').symm
    · simp only [noteList] at k k'
      rw [update_of_ne fun u => m (congrArg (·.2) u)] at k k'; exact b.same _ _ _ _ _ k k'
  · by_contra m
    obtain ⟨l, m⟩ := Option.ne_none_iff_exists'.1 m
    exact nomatch (g.lists _ _ m).symm.trans k
theorem live_other (t : TidyLists v β e) {l : Listed (Ask .three Γ)} {d} (m : d ≠ d₁) :
    (β.live d).isSome ↔ ∃ i' l', (noteList β i d₁ l).lists (i', d) = some l' ∧ (noteList β i d₁ l).Opens l'.more.S d := by
  rw [t.live d]
  refine exists_congr fun i' => exists_congr fun l' => and_congr ?_ (opens_other m).symm
  simp only [noteList]; rw [update_of_ne fun u => m (congrArg (·.2) u)]
theorem verdicts_other (t : TidyLists v β e) (dir : v.direct) {l : Listed (Ask .three Γ)} {i' d l' y} (m : d ≠ d₁)
    (k : (noteList β i d₁ l).lists (i', d) = some l') (u : β.live d = some y) : y.length = l'.places.length :=
  t.verdicts dir i' d l' y ((update_some k).elim (fun k => (m (congrArg (·.2) k.1)).elim) (·.2)) u
end List
section Release
variable {l : Listed (Ask .three Γ)} {n told pb z keys}
theorem tidy_release (t : Tidy v β e) (pre : Pre β e (.release i d₁ n told)) (h : β.at i d₁ = some (l, P)) {sealed gives lbs}
    (h₁ : ∀ x, x ≠ (i, d₁) → lbs x = e.lbs x)
    (h₂ : sealed = β.sealed ∨ ∃ s, sealed = (unsealed (noteGave β i d₁ ⟨n, told, pb, z, keys⟩) P d₁ s).sealed ∧
      ∀ q, P.S q ≠ Γ.u → ((noteGave β i d₁ ⟨n, told, pb, z, keys⟩).gave (P.S q, d₁)).isSome) :
    TidyLists v { noteGave β i d₁ ⟨n, told, pb, z, keys⟩ with sealed := sealed } { e with gives := gives, lbs := lbs } := by
  have b := t.lists
  obtain ⟨li, S, p, hu⟩ := at_facts b h
  have ext : Ext β.gave (noteGave β i d₁ ⟨n, told, pb, z, keys⟩).gave := .update pre.2.1 _
  refine { b with empty := fun y k => ?_, gave := fun x y k => ?_, sealed := fun i' d l' k m q hq => ?_, shown := fun x k => ext.isSome (b.shown x k) }
  · have ne : y ≠ (i, d₁) := fun m => by rw [m] at k; exact nomatch li.symm.trans k
    obtain ⟨u₁, u₂, u₃, u₄, u₅, u₆, u₇⟩ := b.empty y k
    refine ⟨u₁, (update_of_ne ne ..).trans u₂, ?_, u₄, u₅, (h₁ y ne).trans u₆, u₇⟩
    rcases h₂ with rfl | ⟨s, rfl, all⟩
    · exact u₃
    · refine (unsealed_at ?_).trans u₃
      by_contra m; push Not at m
      obtain ⟨m₁, m₂, q, m₃⟩ := m
      have := all q (m₃ ▸ m₂)
      rw [show (P.S q, d₁) = y from Prod.ext m₃ m₁.symm, show (noteGave β i d₁ _).gave y = β.gave y from update_of_ne ne .., u₂] at this
      cases this
  · rcases update_some k with ⟨rfl, rfl⟩ | ⟨-, u⟩
    exacts [pre.2.2, b.gave x y u]
  · rcases h₂ with rfl | ⟨s, rfl, all⟩
    · exact (b.sealed i' d l' k m q hq).imp_left ext.isSome
    · by_cases m' : d = d₁
      · subst m'
        obtain rfl := b.same _ _ _ _ _ li k
        rw [S] at hq ⊢
        exact ⟨all q hq, unsealed_some hq⟩
      · dsimp only at m ⊢
        rw [unsealed_at (.inl m')] at m ⊢
        exact (b.sealed i' d l' k m q hq).imp_left ext.isSome
/-- On the last Release on a label, all honest parties have sent. -/
theorem all_gave (t : Tidy v β e) (nm : ¬ v.named) (h : β.at i d₁ = some (l, P)) {lb y} (last : LastOn e d₁ P lb) (q) (hq : P.S q ≠ Γ.u) :
    ((noteGave β i d₁ y).gave (P.S q, d₁)).isSome := by
  obtain ⟨-, -, p, -⟩ := at_facts t.lists h
  simp only [noteGave]
  by_cases m : P.S q = i
  · rw [m, update_self]; rfl
  · rw [update_of_ne fun u => m (congrArg (·.1) u), ← (t.digests nm).label]
    have := last q (fun u => m (u ▸ p)) hq
    cases k : e.lbs (P.S q, d₁) <;> simp [k] at this ⊢
end Release
end Ogive.Three.Proof
