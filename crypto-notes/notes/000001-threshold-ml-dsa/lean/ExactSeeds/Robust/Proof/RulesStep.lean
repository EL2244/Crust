import ExactSeeds.Robust.Proof.RulesTail
/-! # Which view gives which step

Each step of a run fixes the form of the view before it. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Common
variable {Γ : Profile} {r : Request Γ} {e : ℕ → Vec 6 ℤ} {u u' v w : List Reply} {a a' g g' : ℕ} {k : Check}
  {w1 w1' : ℕ → Tops} {s : Step}

theorem mem_unmarked {φs : List (ℕ → PerSlot (ZMod 2))} :
    a ∈ r.unmarked φs ↔ a < r.attempts.length ∧ ∀ φ ∈ φs, φ a = 0 := by simp [Request.unmarked]
theorem nodup_unmarked (φs : List (ℕ → PerSlot (ZMod 2))) : (r.unmarked φs).Nodup := List.nodup_range.filter _
theorem unmarked_ne_nil {φ : ℕ → PerSlot (ZMod 2)} : r.unmarked [φ] ≠ [] ↔ ∃ a < r.attempts.length, φ a = 0 := by
  rw [← List.length_pos_iff, List.length_pos_iff_exists_mem]; simp [mem_unmarked]
theorem short_length (h : r.short = true) : r.attempts.length = 1 := by simp [Request.short] at h; exact h.2

/-- The attempt and the gate that a step names, by their positions. -/
def spot : Step → Option (ℕ × ℕ)
  | .levels a g | .commit _ a g | .reveal _ a g | .low a g | .band a g _ => some (a, g)
  | _ => none
/-- The steps after the last Mark, but for a stop. -/
def Late : Step → Prop
  | .top | .shift _ | .mark _ | .stop => False
  | _ => True
/-- The view holds the five replies up to the last Mark, and the attempt at position `a` has no mark and lies in the slot of gate `g`. -/
def Shape (r : Request Γ) (v : List Reply) (a g : ℕ) : Prop :=
  ∃ w1 s1 φ s2 φ' rest, v = .tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: rest ∧
    g < r.gates.length ∧ a < r.attempts.length ∧ φ a = 0 ∧ φ' a = 0 ∧ (r.short = true → a = 0) ∧ r.gateSlot g = r.slot a
/-- The view up to the moment at which the checks start on attempt `a` with gate `g`. -/
def At (r : Request Γ) (e : ℕ → Vec 6 ℤ) (base : List Reply) (w1 : ℕ → Tops) (a g : ℕ) : Prop :=
  ∃ s1 φ s2 φ' bs k rest, base = .tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: bs ∧
    Blocks r w1 e (r.unmarked [φ, φ']) (List.range r.gates.length) bs k rest ∧ (r.unmarked [φ, φ'])[k]? = some a ∧
    pick r rest a = some g

theorem Head.late {B short w e h} (H : Head B short w e a g h s) : Late s := by cases H <;> trivial
theorem Head.spot {B short w e h} (H : Head B short w e a g h s) (hs : spot s = some (a', g')) : a' = a ∧ g' = g := by
  cases H <;> simp_all [Proof.spot]
theorem step_five (w1 s1 φ s2 φ') (v : List Reply) :
    r.step e (.tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: v) =
      r.tail w1 e (r.unmarked [φ, φ']) (List.range r.gates.length) v := rfl
/-- The forms of a view that does not stop. -/
theorem step_cases (v : List Reply) : v = [] ∨ (∃ w, v = [.tops w]) ∨ (∃ w s, v = [.tops w, .shifts s]) ∨
    (∃ w s φ, v = [.tops w, .shifts s, .marks φ]) ∨ (∃ w s φ s', v = [.tops w, .shifts s, .marks φ, .shifts s']) ∨
    (∃ w s φ s' φ' rest, v = .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest) ∨
    r.step e v = .stop := by
  unfold Request.step; split <;> simp
theorem step_five_late (w1 s1 φ s2 φ') (v : List Reply) :
    r.step e (.tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: v) = .stop ∨
      Late (r.step e (.tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: v)) := by
  rw [step_five]
  by_cases h : r.tail w1 e (r.unmarked [φ, φ']) (List.range r.gates.length) v = .stop
  · exact .inl h
  · obtain ⟨_, _, _, _, _, _, -, -, -, -, H⟩ := tail_split h; exact .inr H.late
theorem step_three (w s φ) : r.step e [.tops w, .shifts s, .marks φ] =
    if r.unmarked [φ] = [] then .stop else .shift true := rfl
theorem step_four (w s φ s') : r.step e [.tops w, .shifts s, .marks φ, .shifts s'] =
    if r.unmarked [φ] = [] then .stop else .mark true := rfl
/-- The view at each step up to the last Mark. -/
theorem step_early (hs : r.step e v = s) (h : ¬ Late s) : s = .stop ∨ (v = [] ∧ s = .top) ∨
    (∃ w, v = [.tops w] ∧ s = .shift false) ∨ (∃ w x, v = [.tops w, .shifts x] ∧ s = .mark false) ∨
    (∃ w x φ, v = [.tops w, .shifts x, .marks φ] ∧ r.unmarked [φ] ≠ [] ∧ s = .shift true) ∨
    ∃ w x φ x', v = [.tops w, .shifts x, .marks φ, .shifts x'] ∧ r.unmarked [φ] ≠ [] ∧ s = .mark true := by
  subst hs
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (r := r) (e := e) v
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨w, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨w, x, rfl, rfl⟩)))
  · by_cases c : r.unmarked [φ] = []
    · exact .inl (by rw [step_three, if_pos c])
    · exact .inr (.inr (.inr (.inr (.inl ⟨w, x, φ, rfl, c, by rw [step_three, if_neg c]⟩))))
  · by_cases c : r.unmarked [φ] = []
    · exact .inl (by rw [step_four, if_pos c])
    · exact .inr (.inr (.inr (.inr (.inr ⟨w, x, φ, x', rfl, c, by rw [step_four, if_neg c]⟩))))
  · exact .inl ((step_five_late w x φ x' φ' rest).resolve_right h)
  · exact .inl h'
theorem step_top : r.step e v = .top ↔ v = [] :=
  ⟨fun h => by simpa using step_early h id, fun h => h ▸ rfl⟩
theorem step_shift_false : r.step e v = .shift false ↔ ∃ w, v = [.tops w] :=
  ⟨fun h => by simpa using step_early h id, fun ⟨_, h⟩ => h ▸ rfl⟩
theorem step_mark_false : r.step e v = .mark false ↔ ∃ w x, v = [.tops w, .shifts x] :=
  ⟨fun h => by simpa using step_early h id, fun ⟨_, _, h⟩ => h ▸ rfl⟩
theorem step_shift_true : r.step e v = .shift true ↔
    ∃ w x φ, v = [.tops w, .shifts x, .marks φ] ∧ ∃ a < r.attempts.length, φ a = 0 :=
  ⟨fun h => by simpa [unmarked_ne_nil, ← ne_eq] using step_early h id,
    fun ⟨_, _, _, h, c⟩ => by rw [h, step_three, if_neg (unmarked_ne_nil.2 c)]⟩
theorem step_mark_true : r.step e v = .mark true ↔
    ∃ w x φ x', v = [.tops w, .shifts x, .marks φ, .shifts x'] ∧ ∃ a < r.attempts.length, φ a = 0 :=
  ⟨fun h => by simpa [unmarked_ne_nil, ← ne_eq] using step_early h id,
    fun ⟨_, _, _, _, h, c⟩ => by rw [h, step_four, if_neg (unmarked_ne_nil.2 c)]⟩
/-- At a view of three replies a run stops or sends Fetch and Shift on the nonce. -/
theorem step_length_three (h : v.length = 3) : r.step e v = .stop ∨ r.step e v = .shift true := by
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (r := r) (e := e) v <;> try simp at h
  · rw [step_three]; split <;> simp
  · exact .inl h'

/-! ## The steps after the last Mark -/

theorem step_at (h : Late (r.step e v)) : ∃ base hd w1 a g, v = base ++ hd ∧ At r e base w1 a g ∧
    Head Γ.setting.B r.short (w1 a) (e a) a g hd (r.step e v) := by
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (r := r) (e := e) v
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · rw [step_three] at h; split at h <;> exact h.elim
  · rw [step_four] at h; split at h <;> exact h.elim
  · rw [step_five] at h ⊢
    obtain ⟨bs, hd, a, g, k, fr, rfl, hb, hk, hl, H⟩ := tail_split (v := rest) fun c => by rw [c] at h; exact h
    exact ⟨_, hd, w, a, g, rfl, ⟨x, φ, x', φ', bs, k, fr, rfl, hb, hk, hl⟩, H⟩
  · rw [h'] at h; exact h.elim
theorem At.step {base hd} (h : At r e base w1 a g) (H : Head Γ.setting.B r.short (w1 a) (e a) a g hd s) :
    r.step e (base ++ hd) = s := by
  obtain ⟨x, φ, x', φ', bs, k, fr, rfl, hb, hk, hl⟩ := h
  exact blocks_tail hb hk hl H
/-- After a closed block the run stops or takes the first step on another attempt. -/
theorem At.closed {base blk} (h : At r e base w1 a g) (H : Closed Γ.setting.B r.short (w1 a) (e a) blk) :
    r.step e (base ++ blk) = .stop ∨ ∃ a g, r.step e (base ++ blk) = .levels a g ∨ r.step e (base ++ blk) = .reveal .early a g := by
  obtain ⟨x, φ, x', φ', bs, k, fr, rfl, hb, hk, hl⟩ := h
  have := (hb.snoc hk hl H).drop []
  simp only [List.append_nil] at this
  simp only [List.cons_append, step_five, this]
  exact tail_start
theorem At.shape {base} (h : At r e base w1 a g) (hd : List Reply) : Shape r (base ++ hd) a g := by
  obtain ⟨x, φ, x', φ', bs, k, fr, rfl, hb, hk, hl⟩ := h
  have m := mem_unmarked.1 (List.mem_of_getElem? hk)
  exact ⟨w1, x, φ, x', φ', bs ++ hd, rfl, List.mem_range.1 (hb.sublist.subset (pick_mem hl)), m.1, m.2 _ (by simp), m.2 _ (by simp),
    fun c => by have := short_length c; omega, pick_slot hl⟩
theorem At.head {base} (h : At r e base w1 a g) (hd : List Reply) : (base ++ hd).head? = some (.tops w1) := by
  obtain ⟨x, φ, x', φ', bs, k, fr, rfl, -⟩ := h; rfl
/-- In Table 2 the checks start right after the last Mark, under the first gate in the slot of the attempt. -/
theorem At.short {base} (h : At r e base w1 a g) (c : r.short = true) :
    base.length = 5 ∧ pick r (List.range r.gates.length) a = some g := by
  obtain ⟨x, φ, x', φ', bs, k, fr, rfl, hb, hk, hl⟩ := h
  have l : (r.unmarked [φ, φ']).length ≤ 1 := by
    simpa [Request.unmarked, short_length c] using List.length_filter_le _ (List.range r.attempts.length)
  obtain rfl : k = 0 := by have := (List.getElem?_eq_some_iff.1 hk).1; omega
  obtain ⟨rfl, rfl⟩ := blocks_zero hb
  exact ⟨rfl, hl⟩
theorem At.length {base} (h : At r e base w1 a g) (c : r.short = true) : base.length = 5 := (h.short c).1
theorem late_of_spot (h : spot s = some (a, g)) : Late s := by cases s <;> simp_all [spot, Late]
theorem step_at' (hs : r.step e v = s) (h : Late s) : ∃ base hd w1 a g, v = base ++ hd ∧ At r e base w1 a g ∧
    Head Γ.setting.B r.short (w1 a) (e a) a g hd s := by subst hs; exact step_at h
/-- The view at the levels, a commit, a reveal, Low or Band. -/
theorem step_tail (h : spot (r.step e v) = some (a, g)) : Shape r v a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at (late_of_spot h)
  obtain ⟨rfl, rfl⟩ := H.spot h
  exact A.shape hd
theorem step_levels (h : r.step e v = .levels a g) : r.short = false ∧ ∃ w1, At r e v w1 a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | levels c => exact ⟨c, w1, by simpa using A⟩
/-- In Table 2 the commit of check 1 is no step of its own. -/
theorem step_commit_early : r.step e v ≠ .commit .early a g := fun h => by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H
/-- The commit of check 1 follows the levels. -/
theorem step_commit_first (h : r.step e v = .commit .first a g) :
    r.short = false ∧ ∃ u, v = u ++ [.tick] ∧ r.step e u = .levels a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | commit c => exact ⟨c, base, rfl, by simpa using A.step (.levels c)⟩
/-- The reveal of check 1 follows its levels and its commit. -/
theorem step_reveal_first (h : r.step e v = .reveal .first a g) : r.short = false ∧
    ∃ u, v = u ++ [.tick, .tick] ∧ r.step e u = .levels a g ∧ r.step e (u ++ [.tick]) = .commit .first a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | first c => exact ⟨c, base, rfl, by simpa using A.step (.levels c), A.step (.commit c)⟩
theorem step_first (h : r.step e v = .reveal .first a g) : r.short = false := (step_reveal_first h).1
theorem step_early_short (h : r.step e v = .reveal .early a g) : r.short = true ∧ v.length = 5 := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | early c => exact ⟨c, by simp [A.length c]⟩
/-- Low follows a pass of the check before it. -/
theorem step_low (h : r.step e v = .low a g) : ∃ u, v = u ++ [.pass] ∧
    r.step e u = .reveal (if r.short then .early else .first) a g ∧ (r.short = true → u.length = 5) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H
  cases c : r.short
  · exact ⟨base ++ [.tick, .tick], by simp [pre], A.step (.first c), by simp⟩
  · exact ⟨base ++ [], by simp [pre], A.step (.early c), fun _ => by simp [A.length c]⟩
/-- The commit of check 2 follows a reply to Low that passes the count. -/
theorem step_commit_second (h : r.step e v = .commit .second a g) : ∃ u V w1, v = u ++ [.low V] ∧ r.step e u = .low a g ∧
    u.head? = some (.tops w1) ∧ ¬ Shut Γ.setting.B (w1 a) (e a) (lift V) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | count V c => exact ⟨base ++ pre _, V, w1, by simp, A.step .low, A.head _, c⟩
/-- The reveal of check 2 follows its commit. -/
theorem step_second (h : r.step e v = .reveal .second a g) : ∃ u V w1, v = u ++ [.low V, .tick] ∧ r.step e u = .low a g ∧
    r.step e (u ++ [.low V]) = .commit .second a g ∧ u.head? = some (.tops w1) ∧ ¬ Shut Γ.setting.B (w1 a) (e a) (lift V) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | second V c =>
    exact ⟨base ++ pre _, V, w1, by simp, A.step .low, by simpa using A.step (.count V c), A.head _, c⟩
/-- Band follows a pass of the second check, on the places in doubt. -/
theorem step_band {D} (h : r.step e v = .band a g D) : ∃ u V w1, v = u ++ [.low V, .tick, .pass] ∧ r.step e u = .low a g ∧
    r.step e (u ++ [.low V]) = .commit .second a g ∧ r.step e (u ++ [.low V, .tick]) = .reveal .second a g ∧
    u.head? = some (.tops w1) ∧ Banded Γ.setting.B (w1 a) (e a) (lift V) ∧ D = doubt Γ.setting.B (w1 a) (e a) (lift V) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | band V c d =>
    exact ⟨base ++ pre _, V, w1, by simp, A.step .low, by simpa using A.step (.count V c), by simpa using A.step (.second V c),
      A.head _, ⟨c, d⟩, rfl⟩
/-- The commit of check 3 follows a reply to Band that passes. -/
theorem step_commit_third (h : r.step e v = .commit .third a g) : ∃ u V m w1, v = u ++ [.low V, .tick, .pass, .band m] ∧
    r.step e u = .low a g ∧ r.step e (u ++ [.low V]) = .commit .second a g ∧
    r.step e (u ++ [.low V, .tick]) = .reveal .second a g ∧
    r.step e (u ++ [.low V, .tick, .pass]) = .band a g (doubt Γ.setting.B (w1 a) (e a) (lift V)) ∧
    u.head? = some (.tops w1) ∧ Banded Γ.setting.B (w1 a) (e a) (lift V) ∧
    BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | passes V m c d p =>
    exact ⟨base ++ pre _, V, m, w1, by simp, A.step .low, by simpa using A.step (.count V c), by simpa using A.step (.second V c),
      by simpa using A.step (.band V c d), A.head _, ⟨c, d⟩, p⟩
/-- The reveal of check 3 follows its commit. -/
theorem step_third (h : r.step e v = .reveal .third a g) : ∃ u V m w1, v = u ++ [.low V, .tick, .pass, .band m, .tick] ∧
    r.step e u = .low a g ∧ r.step e (u ++ [.low V]) = .commit .second a g ∧
    r.step e (u ++ [.low V, .tick]) = .reveal .second a g ∧
    r.step e (u ++ [.low V, .tick, .pass]) = .band a g (doubt Γ.setting.B (w1 a) (e a) (lift V)) ∧
    r.step e (u ++ [.low V, .tick, .pass, .band m]) = .commit .third a g ∧
    u.head? = some (.tops w1) ∧ Banded Γ.setting.B (w1 a) (e a) (lift V) ∧
    BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | third V m c d p =>
    exact ⟨base ++ pre _, V, m, w1, by simp, A.step .low, by simpa using A.step (.count V c), by simpa using A.step (.second V c),
      by simpa using A.step (.band V c d), by simpa using A.step (.passes V m c d p), A.head _, ⟨c, d⟩, p⟩
/-- Release follows a pass of the second check with the count decided, or a pass of the third. -/
theorem step_release (h : r.step e v = .release a) : ∃ u V w1 g, r.step e u = .low a g ∧
    r.step e (u ++ [.low V]) = .commit .second a g ∧ r.step e (u ++ [.low V, .tick]) = .reveal .second a g ∧
    u.head? = some (.tops w1) ∧ ¬ Shut Γ.setting.B (w1 a) (e a) (lift V) ∧
    ((v = u ++ [.low V, .tick, .pass] ∧ Decided Γ.setting.B (w1 a) (e a) (lift V)) ∨
      ∃ m, v = u ++ [.low V, .tick, .pass, .band m, .tick, .pass] ∧ ¬ Decided Γ.setting.B (w1 a) (e a) (lift V) ∧
        r.step e (u ++ [.low V, .tick, .pass]) = .band a g (doubt Γ.setting.B (w1 a) (e a) (lift V)) ∧
        r.step e (u ++ [.low V, .tick, .pass, .band m]) = .commit .third a g ∧
        r.step e (u ++ [.low V, .tick, .pass, .band m, .tick]) = .reveal .third a g ∧
        BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m)) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with
  | decided V c d =>
    exact ⟨base ++ pre _, V, w1, g', A.step .low, by simpa using A.step (.count V c), by simpa using A.step (.second V c),
      A.head _, c, .inl ⟨by simp, d⟩⟩
  | banded V m c d p =>
    exact ⟨base ++ pre _, V, w1, g', A.step .low, by simpa using A.step (.count V c), by simpa using A.step (.second V c),
      A.head _, c, .inr ⟨m, by simp, d, by simpa using A.step (.band V c d), by simpa using A.step (.passes V m c d p),
        by simpa using A.step (.third V m c d p), p⟩⟩
theorem step_tail_release (h : r.step e v = .release a) : ∃ g, Shape r v a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H <;> exact ⟨_, A.shape _⟩
/-- Each reveal but the one in Table 2 follows the commit of its check. -/
theorem step_reveal (h : r.step e v = .reveal k a g) (c : k ≠ .early) : ∃ u, v = u ++ [.tick] ∧ r.step e u = .commit k a g := by
  cases k
  · obtain ⟨-, u, rfl, -, h⟩ := step_reveal_first h; exact ⟨_, by simp, h⟩
  · exact (c rfl).elim
  · obtain ⟨u, V, -, rfl, -, h, -⟩ := step_second h; exact ⟨_, by simp, h⟩
  · obtain ⟨u, V, m, -, rfl, -, -, -, -, h, -⟩ := step_third h; exact ⟨_, by simp, h⟩

theorem Shape.shift (h : Shape r v a g) : r.step e (v.take 3) = .shift true := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, -, l, z, -⟩ := h
  exact step_shift_true.2 ⟨w, x, φ, rfl, a, l, z⟩
theorem Shape.mark (h : Shape r v a g) : r.step e (v.take 4) = .mark true := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, -, l, z, -⟩ := h
  exact step_mark_true.2 ⟨w, x, φ, x', rfl, a, l, z⟩
theorem Shape.length (h : Shape r v a g) : 5 ≤ v.length := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, -⟩ := h; simp
theorem Shape.append (h : Shape r u a g) (p : u <+: v) : Shape r v a g := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, h⟩ := h
  obtain ⟨t, rfl⟩ := p
  exact ⟨w, x, φ, x', φ', rest ++ t, rfl, h⟩
end ExactSeeds.Robust.Proof
