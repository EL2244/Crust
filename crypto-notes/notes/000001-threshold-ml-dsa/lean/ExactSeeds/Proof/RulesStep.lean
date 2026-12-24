import ExactSeeds.Proof.RulesTail
/-! # Which view gives which step

Each step of a run fixes the form of the view before it. On one chain of views a check, Low or Band comes once for an attempt,
and attempts and gates correspond. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
variable {N : ℕ} {Γ : Profile} {r : RunReq N} {e : ℕ → Vec 6 ℤ} {u u' v w : List Reply} {a a' g g' : ℕ} {k : Check}
  {w1 w1' : ℕ → Tops} {s : Step}

theorem mem_unmarked {φs : List (ℕ → PerSlot (ZMod 2))} :
    a ∈ unmarked r φs ↔ a < r.attempts.length ∧ ∀ φ ∈ φs, φ a = 0 := by simp [unmarked]
theorem nodup_unmarked (φs : List (ℕ → PerSlot (ZMod 2))) : (unmarked r φs).Nodup := List.nodup_range.filter _
theorem unmarked_ne_nil {φ : ℕ → PerSlot (ZMod 2)} : unmarked r [φ] ≠ [] ↔ ∃ a < r.attempts.length, φ a = 0 := by
  rw [← List.length_pos_iff, List.length_pos_iff_exists_mem]; simp [mem_unmarked]
theorem short_length (h : Γ.short r = true) : r.attempts.length = 1 := by simp [Profile.short] at h; exact h.2

/-- The attempt and the gate that a step names, by their positions. -/
def spot : Step → Option (ℕ × ℕ)
  | .levels a g | .verdict _ a g | .low a g | .band a g _ => some (a, g)
  | _ => none
/-- The steps after the last Mark, but for a stop. -/
def Late : Step → Prop
  | .top | .shift _ | .mark _ | .stop => False
  | _ => True
/-- The view holds the five replies up to the last Mark, and the attempt at position `a` has no mark and takes gate `g`. -/
def Shape (Γ : Profile) (r : RunReq N) (v : List Reply) (a g : ℕ) : Prop :=
  ∃ w1 s1 φ s2 φ' rest, v = .tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: rest ∧
    (unmarked r [φ, φ'])[g]? = some a ∧ g < r.gates.length ∧ a < r.attempts.length ∧ φ a = 0 ∧ φ' a = 0 ∧
    (Γ.short r = true → a = 0 ∧ g = 0)
/-- The view up to the moment at which the checks start on attempt `a` with gate `g`. -/
def At (Γ : Profile) (r : RunReq N) (e : ℕ → Vec 6 ℤ) (base : List Reply) (w1 : ℕ → Tops) (a g : ℕ) : Prop :=
  ∃ s1 φ s2 φ' bs, base = .tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: bs ∧
    Blocks Γ.setting.B (Γ.short r) w1 e (unmarked r [φ, φ']) bs g ∧ (unmarked r [φ, φ'])[g]? = some a ∧ g < r.gates.length

theorem Head.late {B short w e h} (H : Head B short w e a g h s) : Late s := by cases H <;> trivial
theorem Head.spot {B short w e h} (H : Head B short w e a g h s) (hs : spot s = some (a', g')) : a' = a ∧ g' = g := by
  cases H <;> simp_all [Proof.spot]
theorem step_five (w1 s1 φ s2 φ') (v : List Reply) :
    step Γ r e (.tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: v) =
      tail Γ r.gates.length (Γ.short r) w1 e (unmarked r [φ, φ']) 0 v := rfl
/-- The forms of a view that does not stop. -/
theorem step_cases (v : List Reply) : v = [] ∨ (∃ w, v = [.tops w]) ∨ (∃ w s, v = [.tops w, .shifts s]) ∨
    (∃ w s φ, v = [.tops w, .shifts s, .marks φ]) ∨ (∃ w s φ s', v = [.tops w, .shifts s, .marks φ, .shifts s']) ∨
    (∃ w s φ s' φ' rest, v = .tops w :: .shifts s :: .marks φ :: .shifts s' :: .marks φ' :: rest) ∨
    step Γ r e v = .stop := by
  unfold step; split <;> simp
theorem step_five_late (w1 s1 φ s2 φ') (v : List Reply) :
    step Γ r e (.tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: v) = .stop ∨
      Late (step Γ r e (.tops w1 :: .shifts s1 :: .marks φ :: .shifts s2 :: .marks φ' :: v)) := by
  rw [step_five]
  by_cases h : tail Γ r.gates.length (Γ.short r) w1 e (unmarked r [φ, φ']) 0 v = .stop
  · exact .inl h
  · obtain ⟨_, _, _, _, -, -, -, -, H⟩ := tail_split h; exact .inr H.late
theorem step_three (w s φ) : step Γ r e [.tops w, .shifts s, .marks φ] =
    if unmarked r [φ] = [] then .stop else .shift true := rfl
theorem step_four (w s φ s') : step Γ r e [.tops w, .shifts s, .marks φ, .shifts s'] =
    if unmarked r [φ] = [] then .stop else .mark true := rfl
/-- The view at each step up to the last Mark. -/
theorem step_early (hs : step Γ r e v = s) (h : ¬ Late s) : s = .stop ∨ (v = [] ∧ s = .top) ∨
    (∃ w, v = [.tops w] ∧ s = .shift false) ∨ (∃ w x, v = [.tops w, .shifts x] ∧ s = .mark false) ∨
    (∃ w x φ, v = [.tops w, .shifts x, .marks φ] ∧ unmarked r [φ] ≠ [] ∧ s = .shift true) ∨
    ∃ w x φ x', v = [.tops w, .shifts x, .marks φ, .shifts x'] ∧ unmarked r [φ] ≠ [] ∧ s = .mark true := by
  subst hs
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (Γ := Γ) (r := r) (e := e) v
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨w, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨w, x, rfl, rfl⟩)))
  · by_cases c : unmarked r [φ] = []
    · exact .inl (by rw [step_three, if_pos c])
    · exact .inr (.inr (.inr (.inr (.inl ⟨w, x, φ, rfl, c, by rw [step_three, if_neg c]⟩))))
  · by_cases c : unmarked r [φ] = []
    · exact .inl (by rw [step_four, if_pos c])
    · exact .inr (.inr (.inr (.inr (.inr ⟨w, x, φ, x', rfl, c, by rw [step_four, if_neg c]⟩))))
  · exact .inl ((step_five_late w x φ x' φ' rest).resolve_right h)
  · exact .inl h'
theorem step_top : step Γ r e v = .top ↔ v = [] :=
  ⟨fun h => by simpa using step_early h id, fun h => h ▸ rfl⟩
theorem step_shift_false : step Γ r e v = .shift false ↔ ∃ w, v = [.tops w] :=
  ⟨fun h => by simpa using step_early h id, fun ⟨_, h⟩ => h ▸ rfl⟩
theorem step_mark_false : step Γ r e v = .mark false ↔ ∃ w x, v = [.tops w, .shifts x] :=
  ⟨fun h => by simpa using step_early h id, fun ⟨_, _, h⟩ => h ▸ rfl⟩
theorem step_shift_true : step Γ r e v = .shift true ↔
    ∃ w x φ, v = [.tops w, .shifts x, .marks φ] ∧ ∃ a < r.attempts.length, φ a = 0 :=
  ⟨fun h => by simpa [unmarked_ne_nil, ← ne_eq] using step_early h id,
    fun ⟨_, _, _, h, c⟩ => by rw [h, step_three, if_neg (unmarked_ne_nil.2 c)]⟩
theorem step_mark_true : step Γ r e v = .mark true ↔
    ∃ w x φ x', v = [.tops w, .shifts x, .marks φ, .shifts x'] ∧ ∃ a < r.attempts.length, φ a = 0 :=
  ⟨fun h => by simpa [unmarked_ne_nil, ← ne_eq] using step_early h id,
    fun ⟨_, _, _, _, h, c⟩ => by rw [h, step_four, if_neg (unmarked_ne_nil.2 c)]⟩
/-- At a view of three replies the step is a stop or Shift on the nonce. -/
theorem step_length_three (h : v.length = 3) : step Γ r e v = .stop ∨ step Γ r e v = .shift true := by
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (Γ := Γ) (r := r) (e := e) v <;> try simp at h
  · rw [step_three]; split <;> simp
  · exact .inl h'

/-! ## The steps after the last Mark -/

theorem step_at (h : Late (step Γ r e v)) : ∃ base hd w1 a g, v = base ++ hd ∧ At Γ r e base w1 a g ∧
    Head Γ.setting.B (Γ.short r) (w1 a) (e a) a g hd (step Γ r e v) := by
  obtain rfl | ⟨w, rfl⟩ | ⟨w, x, rfl⟩ | ⟨w, x, φ, rfl⟩ | ⟨w, x, φ, x', rfl⟩ | ⟨w, x, φ, x', φ', rest, rfl⟩ | h' :=
    step_cases (Γ := Γ) (r := r) (e := e) v
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · rw [step_three] at h; split at h <;> exact h.elim
  · rw [step_four] at h; split at h <;> exact h.elim
  · rw [step_five] at h ⊢
    obtain ⟨bs, hd, a, k, rfl, hb, hk, hl, H⟩ := tail_split (v := rest) fun c => by rw [c] at h; exact h
    rw [Nat.zero_add] at hl H
    exact ⟨_, hd, w, a, k, rfl, ⟨x, φ, x', φ', bs, rfl, hb, hk, hl⟩, H⟩
  · rw [h'] at h; exact h.elim
theorem At.step {base hd} (h : At Γ r e base w1 a g) (H : Head Γ.setting.B (Γ.short r) (w1 a) (e a) a g hd s) :
    step Γ r e (base ++ hd) = s := by
  obtain ⟨x, φ, x', φ', bs, rfl, hb, hk, hl⟩ := h
  exact blocks_tail (g := 0) hb hk (by omega) (by rwa [Nat.zero_add])
theorem At.shape {base} (h : At Γ r e base w1 a g) (hd : List Reply) : Shape Γ r (base ++ hd) a g := by
  obtain ⟨x, φ, x', φ', bs, rfl, -, hk, hl⟩ := h
  have m := mem_unmarked.1 (List.mem_of_getElem? hk)
  refine ⟨w1, x, φ, x', φ', bs ++ hd, rfl, hk, hl, m.1, m.2 _ (by simp), m.2 _ (by simp), fun c => ?_⟩
  have l : (unmarked r [φ, φ']).length ≤ 1 := by
    simpa [unmarked, short_length c] using List.length_filter_le _ (List.range r.attempts.length)
  have := (List.getElem?_eq_some_iff.1 hk).1
  have := short_length c
  omega
theorem At.head {base} (h : At Γ r e base w1 a g) (hd : List Reply) : (base ++ hd).head? = some (.tops w1) := by
  obtain ⟨x, φ, x', φ', bs, rfl, -⟩ := h; rfl
theorem At.length {base} (h : At Γ r e base w1 a g) (c : Γ.short r = true) : base.length = 5 := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, z⟩ := h.shape []
  obtain ⟨x, φ, x', φ', bs, rfl, hb, -⟩ := h
  obtain ⟨-, rfl⟩ := z c
  simp [blocks_zero hb]
theorem late_of_spot (h : spot s = some (a, g)) : Late s := by cases s <;> simp_all [spot, Late]
theorem step_at' (hs : step Γ r e v = s) (h : Late s) : ∃ base hd w1 a g, v = base ++ hd ∧ At Γ r e base w1 a g ∧
    Head Γ.setting.B (Γ.short r) (w1 a) (e a) a g hd s := by subst hs; exact step_at h
/-- The view at the levels, a Verdict, Low or Band. -/
theorem step_tail (h : spot (step Γ r e v) = some (a, g)) : Shape Γ r v a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at (late_of_spot h)
  obtain ⟨rfl, rfl⟩ := H.spot h
  exact A.shape hd
theorem step_first (h : step Γ r e v = .verdict .first a g) : Γ.short r = false := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H; assumption
theorem step_early_short (h : step Γ r e v = .verdict .early a g) : Γ.short r = true ∧ v.length = 5 := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | early c => exact ⟨c, by simp [A.length c]⟩
/-- Low follows a pass of the check before it. -/
theorem step_low (h : step Γ r e v = .low a g) : ∃ u, v = u ++ [.pass] ∧
    step Γ r e u = .verdict (if Γ.short r then .early else .first) a g ∧ (Γ.short r = true → u.length = 5) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H
  cases c : Γ.short r
  · exact ⟨base ++ [.tick], by simp [pre], A.step (.first c), by simp⟩
  · exact ⟨base ++ [], by simp [pre], A.step (.early c), fun _ => by simp [A.length c]⟩
/-- The second check follows a reply to Low that passes the count. -/
theorem step_second (h : step Γ r e v = .verdict .second a g) : ∃ u V w1, v = u ++ [.low V] ∧ step Γ r e u = .low a g ∧
    u.head? = some (.tops w1) ∧ ¬ Shut Γ.setting.B (w1 a) (e a) (lift V) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | second V c => exact ⟨base ++ pre _, V, w1, by simp, A.step .low, A.head _, c⟩
/-- Band follows a pass of the second check, on the places in doubt. -/
theorem step_band {D} (h : step Γ r e v = .band a g D) : ∃ u V w1, v = u ++ [.low V] ++ [.pass] ∧ step Γ r e u = .low a g ∧
    step Γ r e (u ++ [.low V]) = .verdict .second a g ∧ u.head? = some (.tops w1) ∧
    Banded Γ.setting.B (w1 a) (e a) (lift V) ∧ D = doubt Γ.setting.B (w1 a) (e a) (lift V) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | band V c d =>
    exact ⟨base ++ pre _, V, w1, by simp, A.step .low, by rw [List.append_assoc]; exact A.step (.second V c), A.head _,
      ⟨c, d⟩, rfl⟩
/-- The third check follows a reply to Band that passes. -/
theorem step_third (h : step Γ r e v = .verdict .third a g) : ∃ u V m w1, v = u ++ [.low V] ++ [.pass] ++ [.band m] ∧
    step Γ r e u = .low a g ∧ step Γ r e (u ++ [.low V]) = .verdict .second a g ∧
    step Γ r e (u ++ [.low V] ++ [.pass]) = .band a g (doubt Γ.setting.B (w1 a) (e a) (lift V)) ∧
    u.head? = some (.tops w1) ∧ Banded Γ.setting.B (w1 a) (e a) (lift V) ∧
    BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with | third V m c d p =>
    exact ⟨base ++ pre _, V, m, w1, by simp, A.step .low, by rw [List.append_assoc]; exact A.step (.second V c),
      by simpa using A.step (.band V c d), A.head _, ⟨c, d⟩, p⟩
/-- Release follows a pass of the second check with the count decided, or a pass of the third. -/
theorem step_release (h : step Γ r e v = .release a) : ∃ u V w1 g, step Γ r e u = .low a g ∧
    step Γ r e (u ++ [.low V]) = .verdict .second a g ∧ u.head? = some (.tops w1) ∧
    ¬ Shut Γ.setting.B (w1 a) (e a) (lift V) ∧
    ((v = u ++ [.low V] ++ [.pass] ∧ Decided Γ.setting.B (w1 a) (e a) (lift V)) ∨
      ∃ m, v = u ++ [.low V] ++ [.pass] ++ [.band m] ++ [.pass] ∧ ¬ Decided Γ.setting.B (w1 a) (e a) (lift V) ∧
        step Γ r e (u ++ [.low V] ++ [.pass]) = .band a g (doubt Γ.setting.B (w1 a) (e a) (lift V)) ∧
        step Γ r e (u ++ [.low V] ++ [.pass] ++ [.band m]) = .verdict .third a g ∧
        BandPasses Γ.setting.B (w1 a) (e a) (lift V) (lift m)) := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H with
  | decided V c d =>
    exact ⟨base ++ pre _, V, w1, g', A.step .low, by rw [List.append_assoc]; exact A.step (.second V c), A.head _, c,
      .inl ⟨by simp, d⟩⟩
  | banded V m c d p =>
    exact ⟨base ++ pre _, V, w1, g', A.step .low, by rw [List.append_assoc]; exact A.step (.second V c), A.head _, c,
      .inr ⟨m, by simp, d, by simpa using A.step (.band V c d), by simpa using A.step (.third V m c d p), p⟩⟩
theorem step_tail_release (h : step Γ r e v = .release a) : ∃ g, Shape Γ r v a g := by
  obtain ⟨base, hd, w1, a', g', rfl, A, H⟩ := step_at' h trivial
  cases H <;> exact ⟨_, A.shape _⟩

theorem Shape.shift (h : Shape Γ r v a g) : step Γ r e (v.take 3) = .shift true := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, -, -, l, z, -⟩ := h
  exact step_shift_true.2 ⟨w, x, φ, rfl, a, l, z⟩
theorem Shape.mark (h : Shape Γ r v a g) : step Γ r e (v.take 4) = .mark true := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, -, -, l, z, -⟩ := h
  exact step_mark_true.2 ⟨w, x, φ, x', rfl, a, l, z⟩
theorem Shape.length (h : Shape Γ r v a g) : 5 ≤ v.length := by
  obtain ⟨w, x, φ, x', φ', rest, rfl, -⟩ := h; simp

/-! ## One chain of views -/

/-- On one chain of views, attempts and gates correspond. -/
theorem Shape.match (h : Shape Γ r u a g) (h' : Shape Γ r u' a' g') (p : u <+: w) (p' : u' <+: w) : a = a' ↔ g = g' := by
  obtain ⟨_, _, φ, _, φ', _, rfl, hk, -⟩ := h
  obtain ⟨_, _, ψ, _, ψ', _, rfl, hk', -⟩ := h'
  obtain ⟨y, rfl⟩ := p
  obtain ⟨y', p'⟩ := p'
  simp only [List.cons_append, List.cons.injEq, Reply.marks.injEq] at p'
  obtain ⟨-, -, rfl, -, rfl, -⟩ := p'
  refine ⟨fun c => ?_, fun c => by subst c; simpa [hk] using hk'⟩
  subst c
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 hk).1 (nodup_unmarked _)).1 (hk.trans hk'.symm)
theorem At.unique {b b'} (h : At Γ r e b w1 a g) (h' : At Γ r e b' w1' a' g') (p : b <+: w) (p' : b' <+: w)
    (c : a = a' ∨ g = g') : b = b' ∧ w1 = w1' ∧ a = a' ∧ g = g' := by
  have m := (h.shape []).match (h'.shape []) (by simpa using p) (by simpa using p')
  obtain ⟨rfl, rfl⟩ : a = a' ∧ g = g' := by tauto
  obtain ⟨_, φ, _, φ', bs, rfl, hb, -⟩ := h
  obtain ⟨_, ψ, _, ψ', bs', rfl, hb', -⟩ := h'
  obtain ⟨y, rfl⟩ := p
  obtain ⟨y', p'⟩ := p'
  simp only [List.cons_append, List.cons.injEq, Reply.marks.injEq, Reply.tops.injEq, Reply.shifts.injEq] at p'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, p'⟩ := p'
  rw [blocks_unique hb hb' (List.prefix_append _ y) ⟨y', p'⟩]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem spot_match (h : spot (step Γ r e u) = some (a, g)) (h' : spot (step Γ r e u') = some (a', g')) (p : u <+: w)
    (p' : u' <+: w) : a = a' ↔ g = g' := (step_tail h).match (step_tail h') p p'
theorem prefix_eq_of_length {α : Type} {u u' w : List α} (p : u <+: w) (p' : u' <+: w) (l : u.length = u'.length) : u = u' :=
  (List.prefix_of_prefix_length_le p p' l.le).eq_of_length l
/-- On one chain of views, Low comes once for an attempt and once for a gate. -/
theorem low_unique (h : step Γ r e u = .low a g) (h' : step Γ r e u' = .low a' g') (p : u <+: w) (p' : u' <+: w)
    (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  cases H; cases H'
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨rfl, rfl, rfl⟩
/-- On one chain of views, each check comes once for an attempt and once for a gate. -/
theorem verdict_unique (h : step Γ r e u = .verdict k a g) (h' : step Γ r e u' = .verdict k a' g') (p : u <+: w)
    (p' : u' <+: w) (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  obtain ⟨rfl, rfl⟩ := H.spot rfl
  obtain ⟨rfl, rfl⟩ := H'.spot rfl
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨prefix_eq_of_length p p' (by cases H <;> cases H' <;> simp), rfl, rfl⟩
/-- On one chain of views, Band comes once for an attempt and once for a gate. -/
theorem band_unique {D D'} (h : step Γ r e u = .band a g D) (h' : step Γ r e u' = .band a' g' D') (p : u <+: w)
    (p' : u' <+: w) (c : a = a' ∨ g = g') : u = u' ∧ a = a' ∧ g = g' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  obtain ⟨rfl, rfl⟩ := H.spot rfl
  obtain ⟨rfl, rfl⟩ := H'.spot rfl
  obtain ⟨rfl, -, rfl, rfl⟩ := A.unique A' ((List.prefix_append _ _).trans p) ((List.prefix_append _ _).trans p') c
  exact ⟨prefix_eq_of_length p p' (by cases H; cases H'; simp), rfl, rfl⟩
/-- On one chain of views, Release comes once. -/
theorem release_unique (h : step Γ r e u = .release a) (h' : step Γ r e u' = .release a) (p : u <+: w) (p' : u' <+: w) :
    u = u' := by
  obtain ⟨b, hd, w1, _, _, rfl, A, H⟩ := step_at' h trivial
  obtain ⟨b', hd', w1', _, _, rfl, A', H'⟩ := step_at' h' trivial
  have q := (List.prefix_append _ _).trans p
  have q' := (List.prefix_append _ _).trans p'
  cases H <;> cases H' <;> obtain ⟨rfl, rfl, -, rfl⟩ := A.unique A' q q' (.inl rfl)
  · exact prefix_eq_of_length p p' (by simp)
  · obtain ⟨y, rfl⟩ := p; obtain ⟨y', p'⟩ := p'; simp_all
  · obtain ⟨y, rfl⟩ := p; obtain ⟨y', p'⟩ := p'; simp_all
  · exact prefix_eq_of_length p p' (by simp)
end ExactSeeds.Proof
