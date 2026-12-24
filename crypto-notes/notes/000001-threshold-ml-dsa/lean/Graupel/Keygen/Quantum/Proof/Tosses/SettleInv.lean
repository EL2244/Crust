import Graupel.Keygen.Quantum.Proof.Tosses.SettleBase
/-! # What the box and the ideal form have in common -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted.Settle
open Common Common.Hop Classical Function Finset
variable {P : Plan} {Φ : Strings P} (g : Tables Φ)

/-- The piece of holder i, and the total of all pieces. -/
def pieceOf (z : State P) (s : P.S) (k : P.κ) (i : P.Id) : P.M := P.enc.symm ((P.list s k i).2 -
  if i ∈ P.late s then (vals g z (.commit s i (((z.vowed (s, i)).bind (·.2)).getD default))).2 else cells g (.pad s i (P.list s k i).1))
def totalOf (z : State P) (s : P.S) (k : P.κ) : P.M := (((P.who s).sort (· ≤ ·)).map (pieceOf g z s k)).sum
theorem pieceOf_congr {z z' : State P} {s k i} (a : i ∈ P.late s → z.vowed (s, i) = z'.vowed (s, i)) (b : ∀ r, z.com (s, i, r) = z'.com (s, i, r)) :
    pieceOf g z s k i = pieceOf g z' s k i := by
  unfold pieceOf
  split_ifs with h
  · rw [a h]; simp only [vals, b]
  · rfl
theorem totalOf_congr {z z' : State P} {s k} (a : ∀ i ∈ P.late s, z.vowed (s, i) = z'.vowed (s, i)) (b : ∀ i r, z.com (s, i, r) = z'.com (s, i, r)) :
    totalOf g z s k = totalOf g z' s k := congrArg List.sum (List.map_congr_left fun i _ => pieceOf_congr g (a i) (b i))
/-- The state after the last opening, with v and u at the total m. -/
def settled (z : State P) (s : P.S) (k : P.κ) (m : P.M) (v : P.V) (u : P.U) : State P :=
  { z with toss := update z.toss (s, m) (some v), crs := if P.seeded s then update z.crs m (some u) else z.crs
           done := update z.done s (some (k, v, if P.seeded s then u else default)) }
structure Good (n₀ n : ℕ) (z : State P) (t : Box Φ) (z' : State P) : Prop where
  room : t.1 + n ≤ n₀
  com : z.com = z'.com
  vowed : z.vowed = z'.vowed
  opened : z.opened = z'.opened
  toss : ∀ s m, z'.toss (s, m) = (t.2 (.inl (s, m))).map Φ.a
  crs : ∀ m, z'.crs m = (t.2 (.inr m)).map Φ.b
  seeds : {m | t.2 (.inr m) ≠ none}.encard ≤ t.1
  pending : ∀ s j c, z'.vowed (s, j) = some (c, none) → j ∈ P.late s
  unwritten : ∀ s j r, j ∉ P.late s → z'.com (s, j, r) = none
  written : ∀ s j c r, j ∈ P.late s → z'.vowed (s, j) = some (c, some r) → (z'.com (s, j, r)).isSome
  shown : ∀ s i k, z'.opened (s, i) = some k → ∃ c r, z'.vowed (s, i) = some (c, some r)
  done : ∀ s k v, z'.done s = some (k, v) → (∀ i ∈ P.late s, ∃ r, z'.vowed (s, i) = some (P.list s k i, some r)) ∧
    expands (vals g z') s (totalOf g z' s k) = v ∧ (P.seeded s → t.2 (.inr (totalOf g z' s k)) ≠ none)
variable {g} {n₀ n n' : ℕ} {z z' : State P} {t : Box Φ} {s : P.S} {j : P.Id} {k : P.κ} {c : P.Fp × P.W}
theorem vowing_self {r} : (vowing z s j c r).vowed (s, j) = some (c, r) := by simp [vowing]
theorem vowing_ne {r p} (h : p ≠ (s, j)) : (vowing z s j c r).vowed p = z.vowed p := by simp [vowing, h]
theorem vowed_self {y} : (wrote z s j k c y).vowed (s, j) = some (c, some y.1) := by simp [wrote]
theorem vowed_ne {y p} (h : p ≠ (s, j)) : (wrote z s j k c y).vowed p = z.vowed p := by simp [wrote, h]
theorem opened_self {y} : (wrote z s j k c y).opened (s, j) = some k := by simp [wrote]
theorem opened_ne {y p} (h : p ≠ (s, j)) : (wrote z s j k c y).opened p = z.opened p := by simp [wrote, h]
theorem com_self {y} : (wrote z s j k c y).com (s, j, y.1) = some (c.1, y.2) := by simp [wrote]
theorem com_ne {y p} (h : p ≠ (s, j, y.1)) : (wrote z s j k c y).com p = z.com p := by simp [wrote, h]
theorem Good.less (e : Good g n₀ n z t z') (l : n' ≤ n) : Good g n₀ n' z t z' := { e with room := by have := e.room; omega }
theorem Good.vowing (e : Good g n₀ n z t z') (new : z'.vowed (s, j) = none) {r : Option P.Rnd} (late : r = none ↔ j ∈ P.late s) :
    Good g n₀ n (vowing z s j c r) t (vowing z' s j c r) := by
  have keep {p y} (h : z'.vowed p = some y) : (Lifted.vowing z' s j c r).vowed p = some y :=
    (vowing_ne (by rintro rfl; rw [new] at h; cases h)).trans h
  have back {p y} (h : (Lifted.vowing z' s j c r).vowed p = some y) : z'.vowed p = some y ∨ p = (s, j) ∧ y = (c, r) := by
    by_cases a : p = (s, j)
    · subst a; exact .inr ⟨rfl, (Option.some.inj (vowing_self.symm.trans h)).symm⟩
    · exact .inl ((vowing_ne a).symm.trans h)
  refine { e with vowed := congrArg (update · _ _) e.vowed, pending := fun s' j' c' h => ?_, written := fun s' j' c' r' l h => ?_
                  shown := fun s' i k h => ?_, done := fun s' k v h => ?_ }
  · rcases back h with h | ⟨a, b⟩
    · exact e.pending _ _ _ h
    · cases a; exact late.1 (Prod.mk.inj b).2.symm
  · rcases back h with h | ⟨a, b⟩
    · exact e.written _ _ _ _ l h
    · cases a; cases (Prod.mk.inj b).2.trans (late.2 l)
  · obtain ⟨c', r', h⟩ := e.shown s' i k h
    exact ⟨c', r', keep h⟩
  · obtain ⟨a, b⟩ := e.done s' k v h
    rw [totalOf_congr g (z := Lifted.vowing z' s j c r) (z' := z') (fun i hi => let ⟨_, h⟩ := a i hi; (keep h).trans h.symm) fun _ _ => rfl]
    exact ⟨fun i hi => let ⟨r, h⟩ := a i hi; ⟨r, keep h⟩, b⟩
theorem Good.wrote (e : Good g n₀ n z t z') (old : z'.vowed (s, j) = some (c, none)) (y : P.Rnd × P.W) :
    Good g n₀ n (wrote z s j k c y) t (wrote z' s j k c y) := by
  have late := e.pending _ _ _ old
  have keep {p c' r'} (h : z'.vowed p = some (c', some r')) : (Lifted.wrote z' s j k c y).vowed p = some (c', some r') :=
    (vowed_ne (by rintro rfl; rw [old] at h; cases h)).trans h
  refine { e with com := congrArg (update · _ _) e.com, vowed := congrArg (update · _ _) e.vowed, opened := congrArg (update · _ _) e.opened
                  pending := fun s' j' c' h => ?_, unwritten := fun s' j' r l => ?_, written := fun s' j' c' r' l h => ?_
                  shown := fun s' i k' h => ?_, done := fun s' k' v h => ?_ }
  · by_cases a : (s', j') = (s, j)
    · cases a; exact late
    · exact e.pending _ _ _ ((vowed_ne a).symm.trans h)
  · exact (com_ne (by rintro ⟨⟩; exact l late)).trans (e.unwritten _ _ _ l)
  · by_cases a : (s', j', r') = (s, j, y.1)
    · cases a; exact Option.isSome_iff_exists.2 ⟨_, com_self⟩
    · refine (congrArg Option.isSome (com_ne a)).trans (e.written _ _ c' _ l ((vowed_ne ?_).symm.trans h))
      rintro ⟨⟩
      cases vowed_self.symm.trans h
      exact a rfl
  · by_cases a : (s', i) = (s, j)
    · cases a; exact ⟨c, y.1, vowed_self⟩
    · obtain ⟨c', r', h⟩ := e.shown s' i k' ((opened_ne a).symm.trans h)
      exact ⟨c', r', keep h⟩
  · obtain ⟨a, b⟩ := e.done s' k' v h
    have ne : s' ≠ s := by rintro rfl; obtain ⟨r, h⟩ := a j late; rw [old] at h; cases h
    rw [totalOf_congr g (z := Lifted.wrote z' s j k c y) (z' := z') (fun i hi => let ⟨_, h⟩ := a i hi; (keep h).trans h.symm)
      fun _ _ => com_ne (by rintro ⟨⟩; exact ne rfl)]
    exact ⟨fun i hi => let ⟨r, h⟩ := a i hi; ⟨r, keep h⟩, b⟩
/-- The table of the box after a write at the total m. -/
def marked (T : Spot P → Option Φ.Y) (s : P.S) (m : P.M) (y y' : Φ.Y) : Spot P → Option Φ.Y :=
  if P.seeded s then update (update T (.inl (s, m)) (some y)) (.inr m) (some y') else update T (.inl (s, m)) (some y)
theorem Good.settle (e : Good g n₀ (n + 1) z t z')
    (last : ∀ i ∈ P.late s, z'.opened (s, i) = some k ∧ (z'.vowed (s, i)).map (·.1) = some (P.list s k i))
    (fresh : P.seeded s → t.2 (.inr (totalOf g z' s k)) = none) (y y' : Φ.Y) :
    Good g n₀ n z (t.1 + 1, marked t.2 s (totalOf g z' s k) y y') (settled z' s k (totalOf g z' s k) (Φ.a y) (Φ.b y')) := by
  generalize em : totalOf g z' s k = m at fresh
  have tosses (s' m') : marked t.2 s m y y' (.inl (s', m')) = if (s', m') = (s, m) then some y else t.2 (.inl (s', m')) := by
    unfold marked; split_ifs <;> simp_all
  have seeds (m') : marked t.2 s m y y' (.inr m') = if P.seeded s ∧ m' = m then some y' else t.2 (.inr m') := by
    unfold marked; by_cases P.seeded s <;> simp [update_apply, *]
  refine { e with room := by have := e.room; dsimp only; omega, toss := fun s' m' => ?_, crs := fun m' => ?_, seeds := ?_
                  done := fun s' k' v h => ?_ }
  · simp only [settled, tosses, update_apply]
    split_ifs
    exacts [rfl, e.toss ..]
  · simp only [settled, seeds]
    by_cases P.seeded s <;> by_cases m' = m <;> simp [e.crs, *]
  · refine (Set.encard_le_encard (t := insert m {m | t.2 (.inr m) ≠ none}) fun m' h => ?_).trans
      ((Set.encard_insert_le ..).trans (by push_cast; exact add_le_add_left e.seeds 1))
    by_cases a : m' = m
    exacts [.inl a, .inr fun b => h (by simp only [seeds, a, and_false, if_false]; exact b)]
  · rw [show totalOf g (settled z' s k m (Φ.a y) (Φ.b y')) s' k' = totalOf g z' s' k' from totalOf_congr g (fun _ _ => rfl) fun _ _ => rfl]
    by_cases a : s' = s
    · subst a
      obtain ⟨rfl, rfl⟩ : k = k' ∧ (Φ.a y, if P.seeded s' then Φ.b y' else default) = v := by simpa [settled] using h
      refine ⟨fun i hi => ?_, ?_, fun b => ?_⟩
      · obtain ⟨c, r, h⟩ := e.shown _ _ _ (last i hi).1
        have := (last i hi).2
        rw [h] at this
        exact ⟨r, h.trans (by rw [← Option.some.inj this])⟩
      · rw [em]; by_cases b : P.seeded s' <;> simp [expands, vals, settled, b]
      · simp [em, seeds, b]
    · obtain ⟨all, same, set⟩ := e.done s' k' v (by simpa [settled, a] using h)
      have apart (b : P.seeded s') : ¬ (P.seeded s ∧ totalOf g z' s' k' = m) := fun x => set b (x.2 ▸ fresh x.1)
      refine ⟨all, .trans ?_ same, fun b => by dsimp only; rw [seeds, if_neg (apart b)]; exact set b⟩
      have one : (settled z' s k m (Φ.a y) (Φ.b y')).toss (s', totalOf g z' s' k') = z'.toss (s', totalOf g z' s' k') := by
        simp [settled, a]
      simp only [expands, vals, one]
      split_ifs with b
      · have := apart b
        by_cases x : P.seeded s <;> simp_all [settled]
      · rfl
/-- A read that passes with no second opening finds the total of the last opening. -/
theorem Good.read (e : Good g n₀ n z t z') {r : P.Id → P.Rnd} {m v} (pass : sums (vals g z') s k r ((P.who s).sort (· ≤ ·)) 0 = some m)
    (done : z'.done s = some (k, v)) (once : ¬ Twice z s k r) : expands (vals g z') s m = v := by
  obtain ⟨all, same, -⟩ := e.done s k v done
  obtain ⟨tests, rfl⟩ := sums_eq pass
  rw [← same, zero_add, totalOf]
  refine congrArg (fun l : List P.M => expands _ s l.sum) (List.map_congr_left fun i hi => ?_)
  unfold pieceOf
  split_ifs with late
  · obtain ⟨r₀, h⟩ := all i late
    have : r i = r₀ := by_contra fun ne => once ⟨i, late, _, r₀, e.vowed ▸ h, rfl, ne⟩
    rw [h, this]; rfl
  · have := tests i hi
    simp only [vals, e.unwritten s i _ late, Option.getD_none] at this ⊢
    rw [this]
end MoulinUnaided.EngineWire.Tosses.Lifted.Settle
