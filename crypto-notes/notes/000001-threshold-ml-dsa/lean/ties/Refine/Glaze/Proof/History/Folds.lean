import Refine.Glaze.Proof.History.Order
import Refine.Glaze.Proof.Pack
/-! # What the folds of Commit and Score give at each attempt -/
noncomputable section
namespace Refine.Glaze.History
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {p : Pool}

theorem snoc_get {α : Type} [Inhabited α] {l : List α} {x : α} {n k : ℕ} (hl : l.length = n) (hk : k < n + 1) :
    (k < n ∧ (l ++ [x])[k]! = l[k]!) ∨ (k = n ∧ (l ++ [x])[k]! = x) := by
  subst hl
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
  · exact .inl ⟨h, by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]⟩
  · exact .inr ⟨rfl, by simp⟩

theorem drawFold_each {t f b} : ∀ {n drawn j}, drawFold O Γ κ p t f b n = some (drawn, j) → drawn.length = n ∧
    ∀ k < n, ∃ i i', p.attempt O κ t.seed f (b * Γ.perBlock + k) i = some (drawn[k]!, i') := by
  intro n
  induction n with
  | zero => rintro _ _ ⟨⟩; simp
  | succ n ih =>
    intro drawn j h
    unfold drawFold at h
    rw [List.range_succ, List.foldlM_append] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, List.foldlM_cons, List.foldlM_nil, Option.pure_def,
      Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨d, i⟩, h1, _, ⟨⟨x, i'⟩, h2, rfl⟩, h3⟩ := h
    cases h3
    obtain ⟨l, e⟩ := ih h1
    refine ⟨by simp [l], fun k hk => ?_⟩
    rcases snoc_get (x := x) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
    · exact e k hk
    · exact ⟨i, i', h2⟩

theorem drawFold_chain {t f b} : ∀ {n drawn j}, drawFold O Γ κ p t f b n = some (drawn, j) → ∃ place : ℕ → ℕ, place 0 = 32 ∧
    place n = j ∧ ∀ k < n, p.attempt O κ t.seed f (b * Γ.perBlock + k) (place k) = some (drawn[k]!, place (k + 1)) := by
  intro n
  induction n with
  | zero => rintro _ _ ⟨⟩; exact ⟨fun _ => 32, rfl, rfl, by simp⟩
  | succ n ih =>
    intro drawn j h
    unfold drawFold at h
    rw [List.range_succ, List.foldlM_append] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, List.foldlM_cons, List.foldlM_nil, Option.pure_def,
      Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨d, i⟩, h1, _, ⟨⟨x, i'⟩, h2, rfl⟩, h3⟩ := h
    cases h3
    obtain ⟨place, e0, en, e⟩ := ih h1
    have l := (drawFold_each h1).1
    refine ⟨fun k => if k ≤ n then place k else i', by simp [e0], by simp, fun k hk => ?_⟩
    rcases snoc_get (x := x) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
    · simpa [hk.le, Nat.succ_le_of_lt hk] using e k hk
    · simpa [en] using h2

theorem sentScore_inv {c lat e f i o j} (h : (Pool.sentScore O Γ κ c lat e f i).run = some (.ok (o, j))) :
    ∃ units : ℤ, O.dithered (O.padded (intProduct κ.kappa c) lat) f i = some (units, j) ∧ o = e + units := by
  unfold Pool.sentScore at h
  simp only [run_bind, run_option, run_pure] at h
  obtain ⟨_, -, ⟨u, j'⟩, h1, h⟩ := h
  cases h
  exact ⟨u, h1, rfl⟩
theorem scoreFold_each {picks drawn f b} : ∀ {n scores j}, (scoreFold O Γ κ p picks drawn f b n).run = some (.ok (scores, j)) →
    scores.length = n ∧ ∀ k < n, ∀ pick, picks[k]! = some pick → ∃ (units : ℤ) (i i' : ℕ),
      O.dithered (O.padded (intProduct κ.kappa pick.c) drawn[k]!.1) f i = some (units, i') ∧
      scores[k]! = p.coins[b * Γ.perBlock + k]!.e + units := by
  intro n
  induction n with
  | zero => intro _ _ h; cases run_pure.1 h; simp
  | succ n ih =>
    intro scores j h
    unfold scoreFold at h
    rw [List.range_succ, List.foldlM_append] at h
    simp only [run_bind, List.foldlM_cons, List.foldlM_nil, run_pure] at h
    obtain ⟨⟨d, i⟩, h1, _, h2, rfl⟩ := h
    obtain ⟨l, e⟩ := ih h1
    dsimp only at h2
    split at h2
    · rename_i hn
      cases run_pure.1 h2
      refine ⟨by simp [l], fun k hk pick hp => ?_⟩
      rcases snoc_get (x := (0 : F)) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
      · exact e k hk pick hp
      · rw [hn] at hp; cases hp
    · rename_i pk hn
      simp only [run_bind, run_pure] at h2
      obtain ⟨⟨o, i'⟩, h2, h3⟩ := h2
      cases h3
      refine ⟨by simp [l], fun k hk pick hp => ?_⟩
      rcases snoc_get (x := o) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
      · exact e k hk pick hp
      · rw [hn] at hp; cases hp
        obtain ⟨u, h4, h5⟩ := sentScore_inv h2
        exact ⟨u, i, _, h4, h5⟩

theorem scoreFold_chain {picks drawn f b} : ∀ {n scores j}, (scoreFold O Γ κ p picks drawn f b n).run = some (.ok (scores, j)) →
    ∃ place : ℕ → ℕ, place 0 = 0 ∧ place n = j ∧ ∀ k < n, (picks[k]! = none → place (k + 1) = place k) ∧
      ∀ pick, picks[k]! = some pick → ∃ units : ℤ,
        O.dithered (O.padded (intProduct κ.kappa pick.c) drawn[k]!.1) f (place k) = some (units, place (k + 1)) ∧
        scores[k]! = p.coins[b * Γ.perBlock + k]!.e + units := by
  intro n
  induction n with
  | zero => intro _ _ h; cases run_pure.1 h; exact ⟨fun _ => 0, rfl, rfl, by simp⟩
  | succ n ih =>
    intro scores j h
    unfold scoreFold at h
    rw [List.range_succ, List.foldlM_append] at h
    simp only [run_bind, List.foldlM_cons, List.foldlM_nil, run_pure] at h
    obtain ⟨⟨d, i⟩, h1, _, h2, rfl⟩ := h
    obtain ⟨place, e0, en, e⟩ := ih h1
    have l := (scoreFold_each h1).1
    dsimp only at h2
    split at h2
    · rename_i hn
      cases run_pure.1 h2
      refine ⟨fun k => if k ≤ n then place k else j, by simp [e0], by simp, fun k hk => ?_⟩
      rcases snoc_get (x := (0 : F)) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
      · simpa [hk.le, Nat.succ_le_of_lt hk] using e k hk
      · exact ⟨fun _ => by simp [en], fun pick hp => by rw [hn] at hp; cases hp⟩
    · rename_i pk hn
      simp only [run_bind, run_pure] at h2
      obtain ⟨⟨o, i'⟩, h2, h3⟩ := h2
      cases h3
      refine ⟨fun k => if k ≤ n then place k else i', by simp [e0], by simp, fun k hk => ?_⟩
      rcases snoc_get (x := o) l hk with ⟨hk, z⟩ | ⟨rfl, z⟩ <;> rw [z]
      · simpa [hk.le, Nat.succ_le_of_lt hk] using e k hk
      · refine ⟨fun c => (by rw [hn] at c; cases c), fun pick hp => ?_⟩
        rw [hn] at hp; cases hp
        obtain ⟨u, h4, h5⟩ := sentScore_inv h2
        exact ⟨u, by simpa [en] using h4, h5⟩
/-- The form of Scores, for the share that the pool holds. -/
theorem scoreFold_places {picks drawn f b n scores j} (h : (scoreFold O Γ κ p picks drawn f b n).run = some (.ok (scores, j)))
    {k} (hk : k < n) : ∃ place : ℕ → ℕ, place 0 = 0 ∧
    (∀ m < k, if picks[m]! = none then place (m + 1) = place m else ∃ θ u, O.dithered θ f (place m) = some (u, place (m + 1))) ∧
    ∀ pick ∈ picks[k]!, ∃ units : ℤ, O.dithered (O.padded (intProduct κ.kappa pick.c) drawn[k]!.1) f (place k) =
      some (units, place (k + 1)) ∧ scores[k]! = p.coins[b * Γ.perBlock + k]!.e + units := by
  obtain ⟨place, e0, -, e⟩ := scoreFold_chain h
  refine ⟨place, e0, fun m hm => ?_, fun pick hp => (e k hk).2 pick hp⟩
  split
  · exact (e m (hm.trans hk)).1 ‹_›
  · obtain ⟨pick, hp⟩ := Option.ne_none_iff_exists'.1 ‹_›
    obtain ⟨u, h1, -⟩ := (e m (hm.trans hk)).2 pick hp
    exact ⟨_, u, h1⟩

theorem attempt_inv {seed f k i x j} (h : p.attempt O κ seed f k i = some (x, j)) : ∃ rot ∈ O.expand seed κ.id k, ∃ i',
    O.latent p.fixed[k]! (shifts O.H seed κ.id k) rot f i = some (x.1, i') ∧ O.nonce (x.1.g.take 256) f i' = some (x.2, j) := by
  unfold Pool.attempt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨rot, h1, ⟨lat, i'⟩, h2, ⟨nonce, j'⟩, h3, h⟩ := h
  cases h
  exact ⟨rot, h1, i', h2, h3⟩

/-- Part k of strings of one length W, after a head. -/
theorem part_of {α : Type} (head : List α) (g : ℕ → List α) (W n k : ℕ) (hk : k < n) (hg : ∀ i < n, (g i).length = W) :
    ((head ++ (List.range n).flatMap g).drop (head.length + k * W)).take W = g k := by
  have len : ∀ m ≤ n, ((List.range m).flatMap g).length = m * W := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]; simp [hg m hm, Nat.succ_mul]
  obtain ⟨r, rfl⟩ : ∃ r, n = k + 1 + r := ⟨n - (k + 1), by omega⟩
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, ← len k (by omega), ← List.length_append,
    List.append_assoc, ← List.append_assoc, List.drop_left, List.flatMap_singleton, ← hg k hk, List.take_left]

theorem opens_each {made commits} (h : p.opens made commits = .ok ()) : ∀ l < p.set.length, made[l]! = commits[l]! := by
  unfold Pool.opens at h
  split at h
  · rename_i e
    intro l hl
    simpa using List.find?_eq_none.1 e l (List.mem_range.2 hl)
  · cases h

/-- Wiping block b leaves the coins of the other blocks. -/
theorem wipe_coins {b b' k : ℕ} (n : b ≠ b') (hk : k < Γ.perBlock) :
    (p.wipe Γ b).coins[b' * Γ.perBlock + k]! = p.coins[b' * Γ.perBlock + k]! := by
  have out : ¬ (b * Γ.perBlock ≤ b' * Γ.perBlock + k ∧ b' * Γ.perBlock + k < (b + 1) * Γ.perBlock) := by
    rintro ⟨h1, h2⟩
    rcases Nat.lt_or_gt_of_ne n with h | h
    · have := Nat.mul_le_mul_right Γ.perBlock (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
    · have := Nat.mul_le_mul_right Γ.perBlock (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one, Nat.add_mul] at this; omega
  simp only [Pool.wipe, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx]
  cases p.coins[b' * Γ.perBlock + k]? <;> simp [out]

end Refine.Glaze.History
