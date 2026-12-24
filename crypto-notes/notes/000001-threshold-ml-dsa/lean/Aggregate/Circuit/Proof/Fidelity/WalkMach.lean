import Aggregate.Circuit.Statement.Fidelity.Walk

open Classical

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {salt : ℕ → K} {tag : K}

def Fed (X : Model K R) (salt : ℕ → K) (tag : K) (m : Mach K) (ws : List K) (m' : Mach K) : Prop :=
  Reach X salt tag m → Reach X salt tag m' ∧ m'.ended = m.ended ∧ m'.since = m.since ++ ws ∧
    (m.called = true → m'.called = true)

theorem Fed.refl (m : Mach K) : Fed X salt tag m [] m := fun h => ⟨h, rfl, by simp, id⟩

theorem Fed.trans {m a m₁ b m₂} (h : Fed X salt tag m a m₁) (h' : Fed X salt tag m₁ b m₂) :
    Fed X salt tag m (a ++ b) m₂ := fun r => by
  obtain ⟨r₁, e₁, s₁, c₁⟩ := h r
  obtain ⟨r₂, e₂, s₂, c₂⟩ := h' r₁
  exact ⟨r₂, e₂.trans e₁, by rw [s₂, s₁, List.append_assoc], fun c => c₂ (c₁ c)⟩

theorem Fed.foldl {ι : Type} (g : Mach K → ι → Mach K) (f : ι → List K) (l : List ι)
    (h : ∀ i ∈ l, ∀ m, Fed X salt tag m (f i) (g m i)) (m : Mach K) :
    Fed X salt tag m (l.flatMap f) (l.foldl g m) := by
  induction l generalizing m with
  | nil => exact .refl m
  | cons i l ih =>
    exact (h i List.mem_cons_self m).trans (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _)

theorem absorbAll_pend (m : Mach K) {ws : List K} (h : ws ≠ []) : (m.absorbAll X ws).pend ≠ [] := by
  obtain ⟨l, w, rfl⟩ := (List.eq_nil_or_concat ws).resolve_left h
  simp [Mach.absorbAll, Mach.absorb]

omit [Field K] in
theorem tile (ws : List K) (a c : ℕ) :
    (List.range c).flatMap (fun b => (ws.drop (a * b)).take a) = ws.take (a * c) := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]

theorem tile_range (n c : ℕ) : (List.range c).flatMap
    (fun b => List.range' (16 * b) (min n (16 * b + 16) - 16 * b)) = List.range (min n (16 * c)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
    by_cases h : n ≤ 16 * c
    · rw [min_eq_left h, min_eq_left (by omega), min_eq_left (by omega), Nat.sub_eq_zero_of_le h]; simp
    · rw [min_eq_right (by omega), List.range_eq_range', List.range_eq_range',
        show min n (16 * (c + 1)) = 16 * c + (min n (16 * c + 16) - 16 * c) by omega,
        ← List.range'_append_1]
      simp

section
variable (hR : RoundStmt)
include hR

theorem fed_absorb (m : Mach K) (w : K) : Fed X salt tag m [w] (m.absorb X w) := fun r =>
  have h := ((hR K R X salt tag).1 m r).1 w
  ⟨.absorb w r, h.1, h.2, fun c => by unfold Mach.absorb; dsimp only; split_ifs <;> simp [Mach.call, c]⟩

theorem fed_call {m : Mach K} (hp : m.pend ≠ []) : Fed X salt tag m [] (m.call X) := fun r =>
  have h := ((hR K R X salt tag).1 m r).2.1 hp
  ⟨.call r hp, h.1, by simp [h.2], fun _ => rfl⟩

theorem fed_all (m : Mach K) (ws : List K) : Fed X salt tag m ws (m.absorbAll X ws) := by
  simpa [Mach.absorbAll] using Fed.foldl (Mach.absorb X) (fun w => [w]) ws (fun w _ m => fed_absorb hR m w) m

theorem fed_block (m : Mach K) {ws : List K} (h : ws ≠ []) :
    Fed X salt tag m ws ((m.absorbAll X ws).call X) := by
  simpa using (fed_all hR m ws).trans (fed_call hR (absorbAll_pend m h))

theorem fed_boundary (m : Mach K) : Fed X salt tag m [] (m.boundary X) := by
  unfold Mach.boundary; split_ifs with h
  exacts [fed_call hR (List.length_pos_iff.1 h), .refl m]

theorem fed_element (m : Mach K) (e : List K) : Fed X salt tag m e (m.element X e) := by
  unfold Mach.element; split_ifs with h
  · simpa using (fed_call hR (List.length_pos_iff.1 (by omega))).trans (fed_all hR _ e)
  · exact fed_all hR m e

theorem fed_digests (m : Mach K) {n : ℕ} {ws : List K} (h : ws.length = 7 * n) :
    Fed X salt tag m ws (m.digests X n ws) := by
  have := (fed_boundary hR (X := X) (salt := salt) (tag := tag) m).trans (Fed.foldl
    (fun m b => (m.absorbAll X ((ws.drop (14 * b)).take 14)).call X)
    (fun b => (ws.drop (14 * b)).take 14) (List.range ((n + 1) / 2)) (fun b hb m => fed_block hR m (by
      have := List.mem_range.1 hb
      rw [← List.length_pos_iff, List.length_take, List.length_drop]; omega)) _)
  rwa [tile, List.nil_append, List.take_of_length_le (by omega)] at this

theorem fed_list (m : Mach K) {n : ℕ} {ws : List K} (h : ws.length = 4 * n) :
    Fed X salt tag m ws (m.list X n fun l i => ws.getD (n * l + i) 0) := by
  have := (fed_boundary hR (X := X) (salt := salt) (tag := tag) m).trans (Fed.foldl _
    (fun l => (ws.drop (n * l)).take n) (List.range 4) (fun l hl m => by
      have hl := List.mem_range.1 hl
      have t := Fed.foldl (X := X) (salt := salt) (tag := tag) (fun m b => (m.absorbAll X
          ((List.range' (16 * b) (min n (16 * b + 16) - 16 * b)).map
            fun i => ws.getD (n * l + i) 0)).call X) _ (List.range ((n + 15) / 16))
        (fun b hb m => fed_block hR m (by
          have := List.mem_range.1 hb
          rw [← List.length_pos_iff, List.length_map, List.length_range']; omega)) m
      have e : (List.range n).map (fun i => ws.getD (n * l + i) 0) = (ws.drop (n * l)).take n := by
        have : n * l + n ≤ ws.length := by rw [h]; nlinarith
        refine List.ext_getElem (by simp; omega) fun i h₁ _ => ?_
        have hi : i < n := by simpa using h₁
        simp [List.getElem?_eq_getElem (show n * l + i < ws.length by omega)]
      rwa [← List.map_flatMap, tile_range, min_eq_left (by omega), e] at t) _)
  rwa [tile, List.nil_append, List.take_of_length_le (by omega)] at this

theorem fed_op (o : Op) (m : Mach K) {ws : List K} (h : ws.length = o.len) :
    Fed X salt tag m ws (o.run X m ws) := by
  cases o with
  | k n => exact fed_all hR m ws
  | e n =>
    have := Fed.foldl (X := X) (salt := salt) (tag := tag) _ (fun i => (ws.drop (4 * i)).take 4)
      (List.range n) (fun i _ m => fed_element hR m _) m
    rwa [tile, List.take_of_length_le (i := 4 * n) h.le] at this
  | boundary => obtain rfl := List.length_eq_zero_iff.1 h; exact fed_boundary hR m
  | list n => exact fed_list hR m h
  | digests n => exact fed_digests hR m h

theorem fed_absorbs (ops : List Op) (m : Mach K) {ws : List K} (h : ws.length = lens ops) :
    Fed X salt tag m ws (absorbs X ops m ws) := by
  induction ops generalizing m ws with
  | nil => obtain rfl := List.length_eq_zero_iff.1 h; exact .refl m
  | cons o os ih =>
    have h' : ws.length = o.len + lens os := by simpa [lens] using h
    simpa [absorbs] using (fed_op hR o m (ws := ws.take o.len) (by simp; omega)).trans
      (ih _ (ws := ws.drop o.len) (by simp; omega))

end

theorem squeeze_after {m m' : Mach K} {n ws} (h : m.squeeze X n = some (ws, m')) :
    m'.called = true ∧ m'.since = [] := by
  unfold Mach.squeeze at h; dsimp only at h
  split_ifs at h with a b c d <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  · simp [Mach.call, Mach.since]
  all_goals simpa [Mach.since, and_comm] using b

theorem fresh_place {m : Mach K} (r : Reach X salt tag m) (hp : m.pend = []) (hs : m.since ≠ []) :
    m.j = 0 ∧ m.sq = 0 := by
  cases r with
  | init => simp [Mach.init, Mach.since] at hs
  | absorb => simp [Mach.absorb] at hp
  | call => exact ⟨rfl, rfl⟩
  | squeeze _ h => exact absurd (squeeze_after h).2 hs

theorem squeeze_new {m : Mach K} (r : Reach X salt tag m) (hs : m.since ≠ []) {n ws m'}
    (h : m.squeeze X n = some (ws, m')) : m'.j = 0 ∧ m'.sq = n := by
  unfold Mach.squeeze at h; dsimp only at h
  split_ifs at h with a b c d <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  · simp [Mach.call]
  all_goals
    have := fresh_place r (by simpa using (not_or.1 b).1) hs
  · omega
  · simp [this]

theorem squeeze_in_run {m : Mach K} (hc : m.called = true) (hs : m.since = []) {n : ℕ}
    (hn : 1 ≤ n ∧ n ≤ 7) (hj : 7 < m.sq + n → m.j < 31) : ∃ ws m', m.squeeze X n = some (ws, m') ∧
      m'.j = (if 7 < m.sq + n then m.j + 1 else m.j) ∧ m'.sq = if 7 < m.sq + n then n else m.sq + n := by
  have hp : m.pend = [] := (List.append_eq_nil_iff.1 hs).2
  unfold Mach.squeeze; dsimp only
  rw [if_neg (not_not.2 hn), if_neg (by simp [hp, hc])]
  by_cases h : 7 < m.sq + n
  · rw [if_pos ⟨h, hj h⟩]; exact ⟨_, _, rfl, by simp [h], by simp [h]⟩
  · rw [if_neg (fun t => h t.1), if_neg h]; exact ⟨_, _, rfl, by simp [h], by simp [h]⟩

theorem squeezes_two (a b : List ℕ) (m : Mach K) : squeezes X (a ++ b) m =
    (squeezes X a m).bind fun x => (squeezes X b x.2).map fun y => (x.1 ++ y.1, y.2) := by
  induction a generalizing m with
  | nil => cases h : squeezes X b m <;> simp [squeezes, h]
  | cons n a ih =>
    simp only [List.cons_append, squeezes, ih]
    cases m.squeeze X n with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases squeezes X a x.2 with
      | none => rfl
      | some y => cases h : squeezes X b y.2 <;> simp [h]

variable (hR : RoundStmt)
include hR

theorem squeezes_keep {l : List ℕ} {m m' : Mach K} {ws} (r : Reach X salt tag m)
    (hc : m.called = true) (hs : m.since = []) (h : squeezes X l m = some (ws, m')) :
    Reach X salt tag m' ∧ m'.called = true ∧ m'.since = [] ∧ m'.ended = m.ended := by
  induction l generalizing m ws with
  | nil => obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨r, hc, hs, rfl⟩
  | cons n l ih =>
    simp only [squeezes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, m₁⟩, h₁, ⟨b, m₂⟩, h₂, e⟩ := h
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    obtain ⟨_, _, _, -, -, -, -, -, -, -, t⟩ := ((hR K R X salt tag).1 m r).2.2.2.2.2.2 n a m₁ h₁
    rw [if_pos ⟨hs, hc⟩] at t
    obtain ⟨x, y, z, w⟩ := ih (.squeeze r h₁) (squeeze_after h₁).1 (squeeze_after h₁).2 h₂
    exact ⟨x, y, z, w.trans t.1⟩

theorem squeezes_on {l : List ℕ} {m : Mach K} {c older} (r : Reach X salt tag m)
    (hc : m.called = true) (hs : m.since = []) (he : m.ended = c :: older)
    (hl : ∀ n ∈ l, 1 ≤ n ∧ n ≤ 7) (hp : ∀ p ∈ spots m.j m.sq l, p < 224) :
    ∃ m', squeezes X l m = some ((spots m.j m.sq l).map
      (stream X (cv X (ivFs X salt tag) older) c), m') := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons n l ih =>
    have hn := hl n List.mem_cons_self
    obtain ⟨a, m₁, h₁, hj, hq⟩ := squeeze_in_run (X := X) hc hs hn fun h => by
      have := hp (7 * (m.j + 1)) (by simp [spots, h]; omega)
      omega
    obtain ⟨c', older', p, e, -, ha, hpl, -, -, -, t⟩ :=
      ((hR K R X salt tag).1 m r).2.2.2.2.2.2 n a m₁ h₁
    rw [if_pos ⟨hs, hc⟩] at t
    obtain ⟨rfl, rfl⟩ := List.cons.inj (e.symm.trans (t.1.trans he))
    have hsp : spots m.j m.sq (n :: l) = List.range' p n ++ spots m₁.j m₁.sq l := by
      unfold Mach.place at hpl
      rw [spots]; split_ifs at hj hq ⊢ <;> rw [hj, hq] at hpl ⊢ <;> congr 2 <;> omega
    rw [hsp] at hp ⊢
    obtain ⟨m', h'⟩ := ih (.squeeze r h₁) (squeeze_after h₁).1 (squeeze_after h₁).2 e
      (fun k hk => hl k (List.mem_cons_of_mem _ hk)) fun q hq => hp q (List.mem_append_right _ hq)
    exact ⟨m', by simp [squeezes, h₁, h', ha]⟩

theorem draw_round {now later : List ℕ} {m m₁ : Mach K} {ws} (r : Reach X salt tag m)
    (hs : m.since ≠ []) (h0 : now ≠ []) (hl : ∀ n ∈ now ++ later, 1 ≤ n ∧ n ≤ 7)
    (hp : ∀ p ∈ spots 0 0 (now ++ later), p < 224) (h : squeezes X now m = some (ws, m₁)) :
    Reach X salt tag m₁ ∧ m₁.called = true ∧ m₁.since = [] ∧ ∃ c, m₁.ended = c :: m.ended ∧
      c.reverse.flatten = m.since ∧ ws ++ ahead X later m₁ = (spots 0 0 (now ++ later)).map
        (stream X (cv X (ivFs X salt tag) m.ended) c) := by
  obtain ⟨n, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  simp only [squeezes, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, m₀⟩, h₁, ⟨b, m₂⟩, h₂, e⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨c, older, p, e, -, ha, -, -, -, -, t⟩ := ((hR K R X salt tag).1 m r).2.2.2.2.2.2 n a m₀ h₁
  rw [if_neg fun t => hs t.1] at t
  obtain ⟨rfl, hc, rfl⟩ := t
  have r₀ := Reach.squeeze r h₁
  obtain ⟨hj, hq⟩ := squeeze_new r hs h₁
  have hn := hl n (by simp)
  have hsp : spots 0 0 (n :: l ++ later) = List.range' 0 n ++ spots m₀.j m₀.sq (l ++ later) := by
    rw [List.cons_append, spots, if_neg (by omega), hj, hq]; simp
  rw [hsp] at hp ⊢
  obtain ⟨m', h'⟩ := squeezes_on hR r₀ (squeeze_after h₁).1 (squeeze_after h₁).2 e
    (l := l ++ later) (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    fun q hq => hp q (List.mem_append_right _ hq)
  obtain ⟨x, y, z, w⟩ := squeezes_keep hR r₀ (squeeze_after h₁).1 (squeeze_after h₁).2 h₂
  refine ⟨x, y, z, c, w.trans e, hc, ?_⟩
  rw [squeezes_two, h₂, Option.bind_some, Option.map_eq_some_iff] at h'
  obtain ⟨u, hu, e'⟩ := h'
  rw [List.map_append, ← ha, ← (Prod.mk.inj e').1, ahead, hu]
  simp

end Aggregate.Iop.Fidelity.Walk
