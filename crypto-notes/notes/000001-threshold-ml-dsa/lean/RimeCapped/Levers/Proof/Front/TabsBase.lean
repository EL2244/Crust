import RimeCapped.Levers.Proof.Front.Below
/-! # Facts on records, states and single cells -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {b b' k h : ℕ} {t : St ρ} {ω ω' : Hidden ρ} {T T' S : Table D} {g : Dig}
  {u : Rec ρ} {σ : Secret ρ} {z : Spot ρ}

/-! ## The party's state -/
theorem slots_fill (σ : Secret ρ) (u : Rec ρ) : (u.fill σ).slots = u.slots := by cases u <;> rfl
theorem real_get (hk : t.handles[h]? = some k) : (t.real ω).sessions.getD h .gone = (t.log k).fill (ω k) := by
  simp [St.real, List.getD_eq_getElem?_getD, hk]
theorem real_get_none (hk : t.handles[h]? = none) : (t.real ω).sessions.getD h .gone = .gone ∧
    ∀ v, (t.real ω).sessions.set h v = (t.real ω).sessions := by
  refine ⟨by simp [St.real, List.getD_eq_getElem?_getD, hk], fun v => List.set_eq_of_length_le ?_⟩
  simpa [St.real] using hk
theorem put_log_self (t : St ρ) (k : ℕ) (u : Rec ρ) : (t.put k u).log k = u := update_self ..
theorem put_log_ne {k' : ℕ} (e : k' ≠ k) (t : St ρ) (u : Rec ρ) : (t.put k u).log k' = t.log k' := update_of_ne e ..
theorem real_set (hs : t.Shape) (hk : t.handles[h]? = some k) (u : Rec ρ) :
    (t.real ω).sessions.set h (u.fill (ω k)) = ((t.put k u).real ω).sessions := by
  refine List.ext_getElem? fun n => ?_
  show ((t.handles.map _).set h _)[n]? = (t.handles.map fun k' => ((t.put k u).log k').fill (ω k'))[n]?
  obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.1 hk
  by_cases e : h = n
  · subst e; simp [hl, hv, put_log_self]
  · rw [List.getElem?_set_ne e, List.getElem?_map, List.getElem?_map]
    rcases hn : t.handles[n]? with _ | k'
    · rfl
    · obtain ⟨hl', hv'⟩ := List.getElem?_eq_some_iff.1 hn
      have : k' ≠ k := fun c => e ((hs.nodup.getElem_inj_iff (hi := hl) (hj := hl')).1 (by rw [hv, hv', c]))
      simp [put_log_ne this]
theorem St.Shape.lt_count (hs : t.Shape) (hk : t.handles[h]? = some k) : k < t.count := hs.lt k (List.mem_of_getElem? hk)

/-! ## Facts under growth -/
theorem Digests.grows {pk msg mu} (h : Digests T pk msg mu) (hg : Grows T S) : Digests S pk msg mu :=
  let ⟨o, o', h1, h2, h3⟩ := h; ⟨o, o', hg _ _ h1, hg _ _ h2, h3⟩
theorem Challenged.grows {y c} (h : Challenged T y c) (hg : Grows T S) : Challenged S y c :=
  let ⟨o, o', h1, h2, h3⟩ := h; ⟨o, o', hg _ _ h1, hg _ _ h2, h3⟩
theorem Aimed.grows {v pads j n w} (h : Aimed T v pads j n w) (hg : Grows T S) : Aimed S v pads j n w :=
  ⟨fun S' b e e' => let ⟨c, h1, h2⟩ := h.1 S' b e e'; ⟨c, fun m => (h1 m).grows hg, h2⟩, h.2⟩
theorem Holds.grows (h : Holds i a g σ T u) (hg : Grows T S) : Holds i a g σ S u := by
  cases u with
  | committed => exact ⟨hg _ _ h.1, hg _ _ h.2⟩
  | opened =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, hg _ _ h2, hg _ _ h3, fun o e => let ⟨p, q, r⟩ := h4 o e; ⟨p, fun l c => hg _ _ (q l c), fun j => hg _ _ (r j)⟩⟩
  | refined => exact ⟨h.1, h.2.1, hg _ _ h.2.2⟩
  | revealed => exact fun sds e => let ⟨p, n, q, r⟩ := h sds e; ⟨p, n, fun l => hg _ _ (q l), fun j => ⟨hg _ _ (r j).1, (r j).2.grows hg⟩⟩
  | flagged => trivial
  | gone => trivial
theorem Unread.hides {gid} (h : Unread i σ u z) : Hides i gid σ u z := by
  rcases z with y | c | d
  · exact h
  · cases c <;> first | exact h | exact h.1 | exact h.elim
  · exact h
/-- Hides reads a record through its two bits alone. -/
theorem hides_congr {gid} {u' : Rec ρ} (h : u'.shown = u.shown) (h' : u'.shown' = u.shown') : Hides i gid σ u' z ↔ Hides i gid σ u z := by
  rcases z with y | c | d
  · rfl
  · cases c <;> simp only [Hides, h, h']
  · rfl
/-- A record that has shown more hides less. -/
theorem Hides.of_less {gid} {u' : Rec ρ} (c : Hides i gid σ u' z) (h : u'.shown = false → u.shown = false)
    (h' : u'.shown' = false → u.shown' = false) : Hides i gid σ u z := by
  rcases z with y | c' | d
  · exact c
  · cases c' <;> first | exact c | exact ⟨c.1, c.2.1, c.2.2.1, h c.2.2.2⟩ | exact ⟨c.1, c.2.1, c.2.2.1, h' c.2.2.2⟩ | exact ⟨c.1, h c.2⟩ | exact ⟨c.1, h' c.2⟩
  · exact c
theorem hides_put {gid k'} (e : u.shown = (t.log k).shown) (e' : u.shown' = (t.log k).shown') :
    Hides i gid σ ((t.put k u).log k') z ↔ Hides i gid σ (t.log k') z := by
  by_cases c : k' = k
  · subst c; rw [put_log_self]; exact hides_congr e e'
  · rw [put_log_ne c]
theorem keyed_put (e : u.shown = (t.log k).shown) (e' : u.shown' = (t.log k).shown') : Keyed i (t.put k u) ω z ↔ Keyed i t ω z :=
  or_congr_right (exists_congr fun _ => and_congr_right fun _ => hides_put e e')

/-! ## Secrets that agree -/
theorem Rec.Same.hides {gid σ'} (h : u.Same σ σ') : Hides i gid σ u z ↔ Hides i gid σ' u z := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  rcases z with y | c | d
  · rfl
  · cases c <;> simp only [Hides, h1, h2]
    · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun s => by rw [h3 s]
    · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun s => by rw [h4 s]
    · exact and_congr_left fun s => by rw [h3 s]
    · exact and_congr_left fun s => by rw [h4 s]
  · rfl
theorem Rec.Same.unread {σ'} (h : u.Same σ σ') : Unread i σ u z ↔ Unread i σ' u z := by
  obtain ⟨-, h2, h3, h4, -⟩ := h
  rcases z with y | c | d
  · rfl
  · cases c <;> simp only [Unread, h2]
    · exact and_congr_left fun s => by rw [h3 s]
    · exact and_congr_left fun s => by rw [h4 s]
  · rfl
theorem Rec.Same.fill {σ'} (h : u.Same σ σ') : u.fill σ = u.fill σ' := by
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  cases u with
  | committed => simp only [Rec.fill, h2, h3 rfl, h4 rfl, h5.1, h5.2]
  | opened => simp only [Rec.fill, h2, h4 rfl, show σ.fine = σ'.fine from h5]
  | refined u => simp only [Rec.fill, h2, h4 rfl, show fines u σ.fine = fines u σ'.fine from h5]
  | revealed => simp only [Rec.fill, h2]
  | flagged => rfl
  | gone => rfl
theorem Rec.Same.holds {σ'} (h : u.Same σ σ') (c : Holds i a g σ T u) : Holds i a g σ' T u := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  cases u with
  | committed => simpa only [Holds, h3 rfl, h4 rfl, h5.1, h5.2] using c
  | opened => simpa only [Holds, h4 rfl, show σ.fine = σ'.fine from h5] using c
  | refined u => simpa only [Holds, h4 rfl, show fines u σ.fine = fines u σ'.fine from h5] using c
  | revealed => exact c
  | flagged => trivial
  | gone => trivial
theorem Agree.keyed (e : Agree t ω ω') : Keyed i t ω z ↔ Keyed i t ω' z :=
  or_congr_right (exists_congr fun k => and_congr_right fun hk => (e k hk).hides)

/-! ## One new cell -/
theorem of_update {v : Val D z} {y : Spot ρ} {o : Val D y} (h : update T z (some v) y = some o) :
    T y = some o ∨ (⟨y, o⟩ : Σ z, Val D z) = ⟨z, v⟩ := by
  by_cases c : y = z
  · subst c; rw [update_self] at h; cases h; exact .inr rfl
  · rw [update_of_ne c] at h; exact .inl h
theorem Clean.update (h : Clean T) {v : Val D z} (hv : ∀ m z' v', mark z v = some m → T z' = some v' → mark z' v' ≠ some m) :
    Clean (update T z (some v)) := by
  intro y y' o o' m e e' c c'
  rcases of_update e with e | e <;> rcases of_update e' with e' | e'
  · exact h y y' o o' m e e' c c'
  · cases e'; exact (hv m y o c' e c).elim
  · cases e; exact (hv m y' o' c e' c').elim
  · exact (congrArg Sigma.fst e).trans (congrArg Sigma.fst e').symm
theorem Guard.update (h : Guard g T u) {v : Val D z} (hv : ∀ m, mark z v = some m → u.watch z ≠ some m) :
    Guard g (update T z (some v)) u := by
  cases u with
  | opened u =>
    refine fun sds c => h sds fun l => ?_
    obtain ⟨p, e⟩ := c l
    rcases of_update e with e | e
    · exact ⟨p, e⟩
    · cases e; exact (hv _ rfl rfl).elim
  | revealed u =>
    refine fun sds c => h sds fun l => ?_
    obtain ⟨p, e⟩ := c l
    rcases of_update e with e | e
    · exact ⟨p, e⟩
    · cases e; exact (hv _ rfl rfl).elim
  | _ => trivial
end RimeCapped.Levers.Mid
