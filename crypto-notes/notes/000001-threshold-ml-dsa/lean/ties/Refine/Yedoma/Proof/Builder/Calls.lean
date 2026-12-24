import Refine.Yedoma.Proof.Gives
/-! # The calls of the circuits on the engine -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire Public)
variable [X : Engine] {E : Sight} {V : Values} {u u' : Built} {n : ℕ}

/-- A new vector of bits with its rule. -/
theorem is_of {w x f} (h : u.net.node w = some x) (r : x.ring = .Bit) (c : x.count = n) (hn : n < lanes) (l : x.ready ≤ u.net.last)
    (v : ∀ i < n, x.rule.at u.net V.list V.bit V.shownBit (V.bit w i) i = f i) : (reading E V).Is u w n f :=
  ⟨⟨x, h, r, c, hn, l⟩, fun g i hi => (Values.Agree.bit g h r (c ▸ hi)).trans (v i hi)⟩
theorem later_within {k t} (h : (reading E V).Later k t u u') : u.net.Within u'.net := h.2.2.1.1
omit X in
theorem Net.Adds.last {n n' : Net} {w x} (h : n.Adds w x n') : n'.last = n.last := by rw [h.2]; rfl
omit X in
theorem Net.Shows.last {n n' : Net} {w x} (h : n.Shows w x n') : n'.last = n.last := by rw [h.2]; rfl
omit X in
theorem mem_wires {l : List (Wire × Wire)} {a : Option Wire} {w} : w ∈ Net.wires l a ↔ (∃ p ∈ l, w = p.1 ∨ w = p.2) ∨ a = some w := by
  simp [Net.wires, eq_comm]
theorem formed_bits {l a} (h : (reading E V).Formed u l a n) : ∀ w ∈ Net.wires l a, u.net.Bits w n := fun w m => by
  rcases mem_wires.1 m with ⟨p, m', rfl | rfl⟩ | e
  exacts [(h.2.2.1 p m').1, (h.2.2.1 p m').2, h.2.2.2 w e]
omit X in
/-- The kept vector of a form on vectors of n bits. -/
theorem kept_of {N : Net} {l a} (h0 : Net.wires l a ≠ []) (h : ∀ w ∈ Net.wires l a, N.Bits w n) :
    (N.kept l a).ring = .Bit ∧ (N.kept l a).count = n ∧ n < lanes ∧ (N.kept l a).ready ≤ N.last + 1 := by
  have m : (Net.wires l a).head! ∈ Net.wires l a := List.head!_mem_self h0
  exact ⟨(h _ m).ring, (h _ m).count, (h _ m).lt, Nat.succ_le_succ (Net.ready_last fun w m => ⟨n, h w m⟩)⟩
omit X in
theorem wires_ne {l : List (Wire × Wire)} {a} (h : l ≠ []) : Net.wires l a ≠ [] := by cases l <;> simp_all [Net.wires]

variable (B : Builds E)
include B
theorem clear_concat' {l} (h1 : l.length < lanes) (h2 : (l.map (·.2.2)).sum < lanes) (h3 : ∀ x ∈ l, ∃ n, u.net.Bits x.1 n ∧ x.2.1 + x.2.2 ≤ n) :
    (reading E V).Gives 64 u (on (Build.concat l)) fun w u' => (reading E V).Is u' w (l.map (·.2.2)).sum (joined V.bit l) ∧ u.Beside u' ∧
      u'.net.calls = u.net.calls + 1 :=
  (gives_on (B.concat _ l h1 h2 fun x m => by obtain ⟨n, a, b⟩ := h3 x m; have := a.lt; exact ⟨a.has, by omega⟩)
    fun _ _ s => ⟨0, by omega, s.step0 nofun⟩).imp fun w u' _ s => ⟨is_of s.1.node rfl rfl h2 (by
      rw [s.1.last]
      exact Net.ready_last fun w m => by obtain ⟨x, m', rfl⟩ := List.mem_map.1 m; exact (h3 x m').imp fun _ h => h.1) fun _ _ => rfl, s.2,
      (s.1.step0 nofun).calls⟩
theorem clear_concat {l} (h1 : l.length < lanes) (h2 : (l.map (·.2.2)).sum < lanes) (h3 : ∀ x ∈ l, ∃ n, u.net.Bits x.1 n ∧ x.2.1 + x.2.2 ≤ n) :
    (reading E V).Gives 64 u (on (Build.concat l)) fun w u' => (reading E V).Is u' w (l.map (·.2.2)).sum (joined V.bit l) ∧ u.Beside u' :=
  (clear_concat' B h1 h2 h3).imp fun _ _ _ s => ⟨s.1, s.2.1⟩
theorem clear_keep {l a U} (h0 : l ≠ []) (h1 : l.length < 256) (h : ∀ w ∈ Net.wires l a, u.net.Bits w n) :
    (reading E V).Gives (64 + ((l.length + 1) * (n + 1) + n / 64)) u (on (Build.keep l a U)) fun w u' => (reading E V).Is u' w n (formAt V.bit l a) ∧
      (∃ x ∈ u'.net.node w, x.made = .kept) ∧ u.Beside u' := gives_sound fun s _ => by
  obtain ⟨k1, k2, k3, k4⟩ := kept_of (wires_ne h0) h
  have := s.small
  exact ((gives_keep B ⟨wires_ne h0, h1, fun w m => (h w m).has⟩ (by omega)).more (by simp [Node.price, span, k1, k2])).imp fun w u' _ t =>
    ⟨is_of t.1.node k1 k2 k3 (by rw [t.1.last]; exact le_max_right _ _) fun _ _ => rfl, ⟨_, t.1.node, rfl⟩, t.2⟩
theorem clear_open {a r} (h : u.net.Bits a n) (hr : r ≤ u.net.last) : (reading E V).Gives (64 + (2 * (n + 1) + n / 64)) u (Builder.open a r) fun p u' =>
    (reading E V).Opens u' p n (V.bit a) ∧ ∃ x ∈ u'.net.shown p, x.ready = max (u.net.ready [a]) r + 1 := gives_sound fun s _ => by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := h
  have := s.small
  refine ((gives_opens B e (by omega) (h2 ▸ h3)).more (by simp [span, h1, h2])).imp fun p u' _ t => ⟨⟨⟨_, t.shown, h1, h2, h2 ▸ h3, rfl, ?_, Nat.succ_pos _⟩, fun g i hi => ?_⟩, _, t.shown, ?_⟩
  · rw [t.last]; exact le_max_right _ _
  · simpa [Rule.at, formAt, reading] using Values.Agree.shownBit g t.shown h1 (h2 ▸ hi)
  · simp [Net.ready, show u.net.node a = some x from e]
theorem clear_count {s w} (hs : (reading E V).Holds s u) (h : u.net.Bits w n) :
    Builder.gates.count w s = some n ∧ n < lanes ∧ Builder.gates.ready w s ≠ none := by
  obtain ⟨x, e, -, rfl, h1, h2⟩ := h
  have := hs.2.2.1.small
  have := late_big
  obtain ⟨c, a, ec⟩ := (B.node _ _ _ w x hs.2.1 e).1 h1
  obtain ⟨r, b, -⟩ := (B.node _ _ _ w x hs.2.1 e).2 (by omega)
  exact ⟨by simp [Builder.gates, a, ec], h1, by simp [Builder.gates, b]⟩
theorem clear_xor {a b} (ha : u.net.Bits a n) (hb : u.net.Bits b n) :
    (reading E V).Gives 64 u (on (Build.xor a b)) fun w u' => (reading E V).Is u' w n (V.bit a + V.bit b) := by
  have r : u.net.ready [a, b] ≤ u.net.last := Net.ready_last (by simpa using ⟨⟨n, ha⟩, n, hb⟩)
  refine (gives_on (B.xor _ a b ha.has hb.has) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩).imp fun w u' _ s => ?_
  exact is_of s.1.node rfl ha.count ha.lt (s.1.last ▸ r) fun _ _ => by simp [Rule.at]
theorem clear_not {a} (ha : u.net.Bits a n) : (reading E V).Gives 64 u (on (Build.not a)) fun w u' => (reading E V).Is u' w n (1 + V.bit a) := by
  have r : u.net.ready [a] ≤ u.net.last := Net.ready_last (by simpa using ⟨n, ha⟩)
  refine (gives_on (B.not _ a ha.has) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩).imp fun w u' _ s => ?_
  exact is_of s.1.node rfl ha.count ha.lt (s.1.last ▸ r) fun _ _ => rfl
/-- The product with a public vector, which may be a reply or given. -/
theorem clear_and {a p x} (ha : u.net.Bits a n) (e : u.net.shown p = some x) (h1 : x.count = n) (h3 : x.ready ≤ u.net.last) :
    (reading E V).Gives 64 u (on (Build.and a p)) fun w u' => (reading E V).Is u' w n (V.bit a * V.shownBit p) := by
  have r : u.net.ready [a] ≤ u.net.last := Net.ready_last (by simpa using ⟨n, ha⟩)
  refine (gives_and B ha.has e).imp fun w u' _ s => ?_
  exact is_of s.1.node rfl h1 ha.lt (s.1.last ▸ max_le r h3) fun _ _ => rfl
theorem clear_zeros (h : n < lanes) : (reading E V).Gives 64 u (on (Build.zeros n)) fun w u' => (reading E V).Is u' w n 0 := by
  refine (gives_on (B.zeros _ n h) fun _ _ s => ⟨0, by omega, s.step0 nofun⟩).imp fun w u' _ s => ?_
  exact is_of s.1.node rfl rfl h (Nat.zero_le _) fun _ _ => rfl
theorem clear_dot {a b : Side Wire} {z m U} (ha : u.net.Bits a.wire m) (hb : u.net.Bits b.wire n) (h : Bounded a b z) (hz : z.cols ≤ 256) :
    (reading E V).Gives (64 + z.price) u (on (Build.keepDot a b z U 0)) fun w u' =>
      (reading E V).Is u' w (z.rows * z.cols * z.outer) (dotAt V.bit a b z m n) := gives_sound fun s _ => by
  have := s.small
  have r : u.net.ready [a.wire, b.wire] ≤ u.net.last := Net.ready_last (by simpa using ⟨⟨m, ha⟩, n, hb⟩)
  have c : ∀ w ∈ (Rule.dot a b z none).counted, u.net.Has w := by simpa [Rule.counted] using ⟨ha.has, hb.has⟩
  refine (gives_on (B.keepDot _ a b z U 0 ⟨ha.has, hb.has, h, by simpa [ha.ring] using hz⟩ (by simp [late])) fun _ _ t =>
    ⟨max (u.net.ready [a.wire, b.wire]) 0 + 1, by omega, t.step c⟩).imp fun w u' l t => ?_
  refine is_of t.1.node ha.ring rfl h.2.1 (by rw [t.1.last]; exact le_max_right _ _) fun _ _ => ?_
  simp [Rule.at, ((later_within l).bits ha).count, ((later_within l).bits hb).count]
/-- The calls of the circuits, with any step k in the place of keepTop. -/
theorem clear_with (k : List (Wire × Wire) → Option Wire → Makes Wire)
    (top : ∀ u l a n, (reading E V).Formed u l a n → l.length = 1 → (reading E V).Tops u n →
      (reading E V).Gives (4 * n + 2 ^ 13) u (k l a) (fun w u' => (reading E V).Is u' w n (formAt V.bit l a)) ([·])) :
    Clear { Builder.gates with keepTop := k } (reading E V) where
  refl u := ⟨.refl _, List.prefix_rfl, rfl, rfl, le_rfl⟩
  trans _ _ _ a b := ⟨a.1.trans b.1, a.2.1.trans b.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1, a.2.2.2.2.trans b.2.2.2.2⟩
  count _ _ _ _ := clear_count B
  xor _ _ _ _ := clear_xor B
  not _ _ _ := clear_not B
  and _ _ _ _ ha := fun ⟨_, e, _, h1, _, _, h3, _⟩ => clear_and B ha e h1 h3
  zeros _ _ := clear_zeros B
  concat _ _ h1 h2 h3 := (clear_concat B h1 h2 h3).imp fun _ _ _ s => s.1
  keep _ _ _ _ h := fun b hb => (clear_keep B (U := b.preparers) h.1 h.2.1 (formed_bits h)).imp (fun _ _ _ s => s.1) b hb
  keepTop := top
  dot _ _ _ _ _ _ ha hb _ _ h hz := fun b => clear_dot B (U := b.preparers) ha hb h hz b
  «open» _ _ _ h := (clear_open B h (Nat.zero_le _)).imp fun _ _ _ s => s.1
end Refine.Yedoma
