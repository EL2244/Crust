import Aggregate.Circuit.Proof.Fidelity.TranscriptRound
import Aggregate.Circuit.Proof.Fidelity.WalkMain
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
open Aggregate.Iop.Inner

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.WalkGame
open Aggregate.Iop.Fields (K E4)

def Spread {T : Sorts} (ts : List (Shape T)) (all : ℕ) : Prop :=
  (∃ t₀ t₁ rest, ts = t₀ :: t₁ :: rest ∧ t₀.round = 0 ∧ t₀.first = 0 ∧ t₁.round = 0 ∧
    t₁.first = 2 ^ t₀.capLog ∧ (∀ t ∈ rest, t.first = 0 ∧ 0 < t.round ∧ t.round < all) ∧
    (rest.map Shape.round).Nodup) ∧ ∀ t ∈ ts, ∀ a ∈ t.steps, a ≤ 2

theorem boundaryAt_mono (Z : Statement) {l l' : ℕ} (h : l ≤ l') :
    boundaryAt Z l ≤ boundaryAt Z l' := by
  unfold boundaryAt
  apply Nat.add_le_add_left
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem boundaryAt_lt (Z : Statement) {l l' : ℕ} (h : l < l') (hl : l < Z.pins.levels.length) :
    boundaryAt Z l < boundaryAt Z l' := by
  unfold boundaryAt
  apply Nat.add_lt_add_left
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show l + d + 1 = l + (d + 1) by omega, List.take_add, List.map_append, List.sum_append]
  apply Nat.lt_add_of_pos_right
  have hne : (List.take (d + 1) (List.drop l Z.pins.levels)) ≠ [] := by
    simp only [ne_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff, not_or]; omega
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx]; simp

theorem spread {T : Sorts} (b : Labels T) (Z : Statement) : Spread (trees b Z) (innerRounds Z) := by
  have hfb : 2 * Z.pins.n + 12 < firstBoundary Z := by unfold firstBoundary; omega
  have hb0 : firstBoundary Z = boundaryAt Z 0 := by simp [boundaryAt]
  have hend : ∀ l ≤ Z.pins.levels.length, boundaryAt Z l < innerRounds Z := fun l hl => by
    unfold innerRounds
    have := boundaryAt_mono Z hl
    omega
  have hlow : ∀ l, 2 * Z.pins.n + 12 < boundaryAt Z l := fun l =>
    hfb.trans_le (hb0 ▸ boundaryAt_mono Z (Nat.zero_le l))
  have hidx : ∀ x ∈ (Z.pins.levels.zip (Z.pins.bounds.filterMap Boundary.next)).zipIdx,
      x.2 < Z.pins.levels.length := fun x hx => by
    have := List.snd_lt_of_mem_zipIdx hx
    simp only [List.length_zip] at this
    omega
  have h0 := (hlow 0).trans (hend 0 (Nat.zero_le _))
  refine ⟨⟨_, _, proofTree b (Z.pins.n + 4) 0 Z.pins.c₁ Z.M.ids₂.card ::
    proofTree b (2 * Z.pins.n + 12) 0 Z.pins.c₁ Z.M.ids₃.card ::
    (Z.pins.levels.zip (Z.pins.bounds.filterMap Boundary.next)).zipIdx.map fun x =>
      proofTree b (boundaryAt Z x.2) 0 x.1.2 (4 * 2 ^ x.1.1.fold), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | rfl | ⟨x, hx, rfl⟩
    · exact ⟨rfl, by simp only [proofTree]; omega, by simp only [proofTree]; omega⟩
    · exact ⟨rfl, by simp only [proofTree]; omega, h0⟩
    · exact ⟨rfl, (Nat.zero_le _).trans_lt (hlow x.2), hend _ (hidx x hx).le⟩
  · have e : ∀ l : List ((Level × Code) × ℕ), (l.map fun x =>
        proofTree b (boundaryAt Z x.2) 0 x.1.2 (4 * 2 ^ x.1.1.fold)).map Shape.round =
        (l.map Prod.snd).map (boundaryAt Z) := fun l => by simp [proofTree]
    rw [List.map_cons, List.map_cons, e, List.zipIdx_map_snd]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩⟩
    · simp only [proofTree, List.mem_cons, List.mem_map]
      rintro (h | ⟨l, -, h⟩)
      · omega
      · have := hlow l; omega
    · simp only [proofTree, List.mem_map]
      rintro ⟨l, -, h⟩
      have := hlow l; omega
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (List.nodup_range' ..)
      simp only [List.mem_range'_1, List.length_zip] at hx hy
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy (boundaryAt_lt Z h (by omega)).ne
      · exact h
      · exact absurd hxy (boundaryAt_lt Z h (by omega)).ne'
  · intro t ht a ha
    simp only [trees, List.cons_append, List.mem_cons, List.nil_append, List.mem_map] at ht
    rcases ht with rfl | rfl | rfl | rfl | ⟨x, -, rfl⟩
    · simp only [List.mem_append, List.mem_replicate] at ha; omega
    all_goals simp only [proofTree, List.mem_replicate] at ha; omega

section Chain
variable {X : Model K Q} {D : Compressed.DB (Cell sorts) sorts.Val} {s : sorts.Salt} {tag : K}
  {ch : Chain sorts} {rs : List (List (List K))}

theorem Lists.start (h : Lists X s tag ch rs) :
    ch.start.salt = s ∧ ch.start.tag = tag ∧ ch.round + 1 = rs.length := by
  induction h with
  | first m r hm => exact ⟨rfl, rfl, rfl⟩
  | next k m _ _ _ _ ih => exact ⟨ih.1, ih.2.1, by simp [Chain.round, ih.2.2]⟩

theorem length_cells (iv : List K) : ∀ rs : List (List (List K)), (cells X iv rs).length = rs.length
  | [] => rfl
  | _ :: older => by simp [cells, length_cells iv older]

theorem filled (X : Model K Q) (cap : List K) (r : List (List K)) :
    enter X cap (r.map fill) = enter X cap r ∧ stream X cap (r.map fill) = stream X cap r :=
  (rounds_chain K Q X 0 0).2 cap r

noncomputable def calls (X : Model K Q) (iv : List K) : List (List (List K)) → List (List (List K) × (Fin 224 → K))
  | [] => []
  | r :: older => calls X iv older ++ [(r.reverse, fun p : Fin 224 => stream X (cv X iv older) r p)]

theorem cells_by_calls (iv : List K) : ∀ rs : List (List (List K)),
    cells X iv rs = (calls X iv rs).map fun a => (a.1.flatten, a.2)
  | [] => rfl
  | _ :: older => by simp [cells, calls, cells_by_calls iv older]

theorem calls_fst (iv : List K) : ∀ rs : List (List (List K)),
    (calls X iv rs).map Prod.fst = rs.reverse.map List.reverse
  | [] => rfl
  | _ :: older => by simp [calls, calls_fst iv older]

theorem Lists.last (h : Lists X s tag ch rs) (hA : Agrees X D ch.last) :
    ∃ v, D ch.last = some v ∧ List.ofFn v.1 = cv X (ivFs X (wide s) tag) rs ∧
      ∀ p, v.2 p = stream X (cv X (ivFs X (wide s) tag) rs.tail) (rs.headD []) p := by
  cases h with
  | first m r hm =>
    obtain ⟨v, hv, h1, h2⟩ := hA
    refine ⟨v, hv, ?_, fun p => ?_⟩
    · rw [h1]; dsimp only; rw [hm, (filled X _ _).1]; rfl
    · rw [h2 p]; dsimp only; rw [hm, (filled X _ _).2]; rfl
  | next k m r h' hk hm =>
    obtain ⟨v, hv, h1, h2⟩ := hA
    refine ⟨v, hv, ?_, fun p => ?_⟩
    · rw [h1, hk, hm, (filled X _ _).1]; rfl
    · rw [h2 p, hk, hm, (filled X _ _).2]; rfl

theorem Lists.short (h : Lists X s tag ch rs) : ∀ r ∈ rs, ∀ b ∈ r, b.length ≤ 16 := by
  have one : ∀ (m : sorts.Msg) (r : List (List K)), m.1 = r.map fill → ∀ b ∈ r, b.length ≤ 16 :=
    fun m r hm b hb => by
      have := m.2.2 (fill b) (hm ▸ List.mem_map_of_mem hb)
      rw [fill, List.length_append] at this
      omega
  induction h with
  | first m r hm => simpa using one m r hm
  | next k m r _ _ hm ih => exact List.forall_mem_cons.2 ⟨one m r hm, ih⟩

theorem Lists.mem_prefixes : ∀ {c : Chain sorts}, c ∈ c.prefixes
  | .first _ => List.mem_singleton_self _
  | .next _ _ _ => List.mem_cons_self

theorem Lists.linked (h : Lists X s tag ch rs) (hA : ∀ c ∈ ch.prefixes, Agrees X D c.last)
    {G : Game sorts} (hG : ∀ v, G.cv v = v.1) : G.Linked D ch := by
  induction h with
  | first m r hm => trivial
  | @next ch older k m r' h' hk hm ih =>
    have hA' : ∀ c ∈ ch.prefixes, Agrees X D c.last := fun c hc => hA c (List.mem_cons_of_mem _ hc)
    refine ⟨ih hA', ?_⟩
    obtain ⟨v, hv, h1, -⟩ := h'.last (hA' ch Lists.mem_prefixes)
    exact ⟨v, hv, by rw [hG]; exact List.ofFn_injective (h1.trans hk.symm)⟩

theorem Lists.past {S : Type} (h : Lists X s tag ch rs) (hA : ∀ c ∈ ch.prefixes, Agrees X D c.last)
    (c : Reading sorts (List (List K)) (Fin 224 → K) S) (hi : ∀ m i, c.items m i = m.1.reverse)
    (hs : ∀ v, c.stream v = v.2) {v : sorts.Val} (hv : D ch.last = some v) :
    c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream v)] =
      (calls X (ivFs X (wide s) tag) rs).map fun a =>
        ((fun _ => a.1.map fill : ℕ → List (List K)), a.2) := by
  induction h generalizing v with
  | first m r hm =>
    obtain ⟨v', hv', -, h2⟩ := (Lists.first (X := X) (s := s) (tag := tag) m r hm).last
      (hA _ Lists.mem_prefixes)
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    simp only [Reading.past, List.nil_append, calls, List.map_nil,
      List.map_cons, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨funext fun i => (hi _ i).trans (by simp [lastMsg, hm]), funext fun p => ?_⟩
    rw [hs, h2]; rfl
  | @next ch older k m r h' hk hm ih =>
    have hA' : ∀ c ∈ ch.prefixes, Agrees X D c.last := fun c hc => hA c (List.mem_cons_of_mem _ hc)
    obtain ⟨u, hu, -, -⟩ := h'.last (hA' ch Lists.mem_prefixes)
    obtain ⟨v', hv', -, h2⟩ := (Lists.next k m r h' hk hm).last (hA _ Lists.mem_prefixes)
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    have e : c.past (.next ch k m) ((Chain.next ch k m).vals D) =
        c.past ch (ch.vals D) ++ [(c.items (lastMsg ch), c.stream u)] := by
      simp [Reading.past, Chain.vals, hu]
    rw [e, ih hA' hu]
    simp only [calls, List.map_append, List.map_cons, List.map_nil, List.append_cancel_left_eq,
      List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨funext fun i => (hi _ i).trans (by simp [lastMsg, hm]), funext fun p => ?_⟩
    rw [hs, h2]; rfl

theorem Lists.msg (h : Lists X s tag ch rs) {r : ℕ} (hr : r ≤ ch.round) :
    ∃ pre ∈ ch.prefixes, pre.round = r ∧ pre.start = ch.start ∧
      ∃ a ∈ rs.reverse[r]?, (lastMsg pre).1 = a.map fill := by
  induction h generalizing r with
  | first m r' hm =>
    obtain rfl : r = 0 := by simpa [Chain.round] using hr
    exact ⟨_, List.mem_singleton_self _, rfl, rfl, r', rfl, hm⟩
  | @next ch older k m r' h' hk hm ih =>
    have hl := (h'.start).2.2
    by_cases e : r = ch.round + 1
    · subst e
      exact ⟨_, List.mem_cons_self, rfl, rfl, r', by simp [hl], hm⟩
    · have hr' : r ≤ ch.round := by simp [Chain.round] at hr; omega
      obtain ⟨pre, hp, h1, h2, a, h3, h4⟩ := ih hr'
      refine ⟨pre, List.mem_cons_of_mem _ hp, h1, h2, a, ?_, h4⟩
      rw [List.reverse_cons, Option.mem_def, List.getElem?_append_left (by simp; omega)]
      exact h3

theorem Lists.msg_zero (h : Lists X s tag ch rs) : Chain.first ch.start ∈ ch.prefixes ∧
    ∃ a ∈ rs.reverse[0]?, ch.start.msg.1 = a.map fill := by
  obtain ⟨pre, hp, h1, h2, h3⟩ := h.msg (Nat.zero_le _)
  cases pre with
  | first st => obtain rfl : st = ch.start := h2; exact ⟨hp, h3⟩
  | next _ _ _ => cases h1

end Chain

theorem cells_head {R : Type} [Field R] [Algebra K R] (X : Model K R) (iv : List K) :
    ∀ {rs : List (List (List K))} {x : List K × (Fin 224 → K)} {rest},
      cells X iv rs = x :: rest → ∃ r, rs.getLast? = some r ∧ x.1 = r.reverse.flatten
  | [], _, _, h => by simp [cells] at h
  | [r], _, _, h => by simp [cells] at h; exact ⟨r, rfl, by rw [← h.1]⟩
  | r :: r' :: older, x, rest, h => by
    rw [cells] at h
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show cells X iv (r' :: older) ≠ [] by
      simp [cells])
    rw [hy, List.cons_append, List.cons.injEq] at h
    obtain ⟨r₀, h1, h2⟩ := cells_head X iv hy
    exact ⟨r₀, by rw [List.getLast?_cons_cons]; exact h1, h.1 ▸ h2⟩

theorem first_round {R Row S C : Type} [Field R] [Algebra K R] {X : Model K R} {salt : ℕ → K}
    {tag : K} {e : Trees K Row} {μ : PMF C} {k : C → Iop Row S} {ss : List (Step K)}
    {m m' : Mach K} {s : S} (h : RunsQ X e (.chal C μ k) ss m s m') (hr : Reach X salt tag m)
    (he : m.ended = []) (hn : m.since ≠ []) (hs : Sound m.since.length ss) (hl : (lead ss).1 = 0) :
    ∃ r, m'.ended.getLast? = some r ∧ r.reverse.flatten = m.since := by
  suffices aux : ∀ {p : Iop Row S} {ss m s m'}, RunsQ X e p ss m s m' →
      (∃ C μ k, p = .chal C μ k) → Reach X salt tag m → m.ended = [] → m.since ≠ [] →
      Sound m.since.length ss → (lead ss).1 = 0 →
      ∃ r, m'.ended.getLast? = some r ∧ r.reverse.flatten = m.since from
    aux h ⟨C, μ, k, rfl⟩ hr he hn hs hl
  intro p ss m s m' h
  induction h with
  | ret => rintro ⟨_, _, _, h⟩; cases h
  | @skip p ops ss m s m' ws hlen _ ih =>
    intro hp hr he hn hs hl
    have h0 : lens ops = 0 := by simp [lead] at hl; omega
    obtain rfl : ws = [] := List.length_eq_zero_iff.1 (hlen.trans h0)
    obtain ⟨r₁, e₁, s₁, -⟩ := fed_absorbs rounds_chain ops m hlen hr
    rw [List.append_nil] at s₁
    rw [← s₁]
    exact ih hp r₁ (e₁.trans he) (s₁ ▸ hn) (by rw [s₁]; simpa [Sound, h0] using hs)
      (by simpa [lead, h0] using hl)
  | more _ _ _ =>
    intro _ _ _ hn hs
    exact absurd (List.length_eq_zero_iff.1 hs.1) hn
  | msg => rintro ⟨_, _, _, h⟩; cases h
  | cap => rintro ⟨_, _, _, h⟩; cases h
  | read => rintro ⟨_, _, _, h⟩; cases h
  | @draw C μ k now later dec ss m ws m₁ s m' h₁ hrest _ =>
    intro _ hr he hn hs _
    obtain ⟨h0, hnow, hl', hp, hs'⟩ := hs
    obtain ⟨r₁, c₁, s₁, a, e₁, ha, -⟩ := draw_round rounds_chain hr hn hnow hl' hp h₁
    obtain ⟨c, w⟩ := walked rounds_chain hrest r₁ (fun _ => c₁) (by rw [s₁]; exact hs')
    have hc := w.cells
    rw [e₁, he, cells] at hc
    simp only [cells, List.nil_append, List.singleton_append] at hc
    obtain ⟨r, hr', hx⟩ := cells_head X _ hc
    exact ⟨r, hr', by rw [← hx, ha]⟩

end Aggregate.Iop.Fidelity.Shown
