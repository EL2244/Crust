import Refine.MoulinUnaided.Proof.Program.Staged
import Refine.MoulinUnaided.Proof.Program.Noise
import Refine.MoulinUnaided.Proof.Program.Steps
/-! # A batch: the plan's order, loops over attempts, and the sets of rows by number -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Bat
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable {V : View} {R : Run} {p p' : program.Program} {ls ms : List Lab} {h c d n nb a : ℕ}

theorem _root_.Refine.MoulinUnaided.Prog.Go.ahead {p'' d'} (g : Go V R p p' ls [] h c d) (g' : Go V R p' p'' ls ms h (c + d) d') :
    Go V R p p'' ls ms h c (d + d') := by simpa using g.trans (by simpa using g')

/-! ## Lists of labels -/
theorem each_succ (f : ℕ → List Lab) : each (n + 1) f = each n f ++ f n := by simp [each, List.range_succ]
theorem each_zero (f : ℕ → List Lab) : each 0 f = [] := rfl
theorem each_nil : each n (fun _ => []) = [] := by simp [each]
theorem each_prefix (f : ℕ → List Lab) (ha : a < n) : each a f ++ f a <+: each n f := by
  rw [← each_succ]
  obtain ⟨k, rfl⟩ : ∃ k, n = a + 1 + k := ⟨n - (a + 1), by omega⟩
  unfold each
  rw [List.range_add (n := a + 1), List.flatMap_append]
  exact List.prefix_append _ _
theorem mem_each {f : ℕ → List Lab} {l} : l ∈ each n f ↔ ∃ a < n, l ∈ f a := by simp [each]
theorem pre_each {f : ℕ → List Lab} {t} (hp : ls ++ each n f <+: t) (ha : a < n) : ls ++ each a f ++ f a <+: t := by
  rw [List.append_assoc]; exact ((List.prefix_append_right_inj ls).2 (each_prefix f ha)).trans hp
theorem pre_left {t : List Lab} (hp : ls ++ ms <+: t) : ls <+: t := (List.prefix_append _ _).trans hp
theorem before_succ (hn : 4 ≤ n) : before V (n + 1) = before V n ++ round V n := by
  rw [before, before, show n + 1 - 4 = n - 4 + 1 by omega, List.range'_concat, List.flatMap_append]
  simp [show 4 + (n - 4) = n by omega]
theorem before_mono {m : ℕ} (hn : 4 ≤ n) (hm : n ≤ m) : before V n <+: before V m := by
  induction m, hm using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih => rw [before_succ (by omega)]; exact ih.trans (List.prefix_append _ _)
theorem mem_before (hk : V.k.Valid) {l} : l ∈ before V n ↔ V.Shows l ∧ 4 ≤ l.round V.k ∧ l.round V.k < n := by
  simp only [before, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, hm⟩
    obtain ⟨s, rfl⟩ := (mem_round hk h1 l).1 hm
    exact ⟨s, h1, by omega⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨_, ⟨h1, by omega⟩, (mem_round hk h1 l).2 ⟨s, rfl⟩⟩
theorem fresh (hk : V.k.Valid) (hp : ls ++ ms <+: plan V) {l} (hl : l ∈ ms) : l ∉ ls := fun e =>
  (List.nodup_append.1 (hp.sublist.nodup (plan_nodup hk))).2.2 l e l hl rfl
/-- The place of a label that lies at place i of the plan. -/
theorem spot_eq (hk : V.k.Valid) (hp : ls <+: plan V) {i l} (hi : ls[i]? = some l) : spotOf V ls l = (shownOf V.k).length + i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  rw [spotOf, List.Nodup.idxOf_getElem (hp.sublist.nodup (plan_nodup hk))]
theorem spot_prefix {t : List Lab} (hp : ls <+: t) {l} (hl : l ∈ ls) : spotOf V t l = spotOf V ls l := by
  obtain ⟨r, rfl⟩ := hp
  rw [spotOf, spotOf, List.idxOf_append_of_mem hl]
theorem get_inside {pre t : List Lab} (hp : pre ++ ms <+: t) {i l} (hi : ms[i]? = some l) : t[pre.length + i]? = some l := by
  obtain ⟨r, rfl⟩ := hp
  have := (List.getElem?_eq_some_iff.1 hi).1
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hi]

/-! ## Labels that tie to no row -/
theorem _root_.Refine.MoulinUnaided.Prog.NoRows.nil : NoRows [] := ⟨fun _ _ => List.not_mem_nil, fun _ _ _ => List.not_mem_nil⟩
theorem _root_.Refine.MoulinUnaided.Prog.NoRows.of (h : ∀ l ∈ ms, ∀ m, l = .tie m → (∀ r i, m ≠ .mask r i) ∧ ∀ r u j, m ≠ .key r u j) : NoRows ms :=
  ⟨fun r i e => (h _ e _ rfl).1 r i rfl, fun r u j e => (h _ e _ rfl).2 r u j rfl⟩
theorem _root_.Refine.MoulinUnaided.Prog.NoRows.each {f : ℕ → List Lab} (h : ∀ a, NoRows (f a)) : NoRows (each n f) :=
  ⟨fun r i e => let ⟨a, _, m⟩ := mem_each.1 e; (h a).1 r i m, fun r u j e => let ⟨a, _, m⟩ := mem_each.1 e; (h a).2 r u j m⟩
theorem _root_.Refine.MoulinUnaided.Prog.NoRows.ties {m : ℕ → Mask} (h : ∀ i, (∀ r j, m i ≠ .mask r j) ∧ ∀ r u j, m i ≠ .key r u j) : NoRows (ties n m) :=
  .of fun _ e _ e' => by
    obtain ⟨i, -, rfl⟩ := mem_ties.1 e
    cases e'; exact h i
theorem noRows_twins (τ) : NoRows (twinTies n τ) := .ties fun i => by split_ifs <;> exact ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩
theorem noRows_pairs (x) : NoRows (pairTies x) := .ties fun _ => ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩
theorem noRows_round (cs r) : NoRows (roundTies cs r) := .of fun _ e _ e' => by
  obtain ⟨x, -, e⟩ := List.mem_flatMap.1 e
  obtain ⟨i, -, rfl⟩ := mem_ties.1 e
  cases e'; exact ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩
theorem noRows_joins (a j) : NoRows (joinTies a j) := .of fun _ e _ e' => by
  simp only [joinTies, List.mem_flatMap, List.mem_map] at e
  obtain ⟨_, -, _, -, _, -, rfl⟩ := e
  cases e'; exact ⟨fun _ _ => nofun, fun _ _ _ => nofun⟩

/-! ## The sets of rows by number -/
theorem triples {α : Type} (f g k : ℕ → α) (t : List α) : ∀ n, ((List.range n).flatMap fun a => [f a, g a, k a]).length = 3 * n ∧
    ∀ a < n, ((List.range n).flatMap (fun a => [f a, g a, k a]) ++ t)[3 * a]? = some (f a) ∧
      ((List.range n).flatMap (fun a => [f a, g a, k a]) ++ t)[3 * a + 1]? = some (g a) ∧
      ((List.range n).flatMap (fun a => [f a, g a, k a]) ++ t)[3 * a + 2]? = some (k a) := by
  intro n
  induction n generalizing t with
  | zero => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have e : (List.range (n + 1)).flatMap (fun a => [f a, g a, k a]) =
        (List.range n).flatMap (fun a => [f a, g a, k a]) ++ [f n, g n, k n] := by simp [List.range_succ]
    have len := (ih t).1
    refine ⟨by rw [e, List.length_append, len]; rfl, fun a ha => ?_⟩
    rw [e, List.append_assoc]
    by_cases lt : a < n
    · exact (ih _).2 a lt
    · obtain rfl : a = n := by omega
      refine ⟨?_, ?_, ?_⟩ <;> rw [List.getElem?_append_right (by omega), len] <;> simp
variable (hV : V.k = .batch nb) (ha : a < 4 * nb)
include hV ha
theorem set_gate {j} (hj : j = 1 + 3 * a) : (setsOf V.k)[j]? = some (1, 3201, fun _ => .gate (tn a)) := by
  rw [hV, hj, Nat.add_comm]; exact ((triples _ _ _ _ _).2 a ha).1
theorem set_cell {j} (hj : j = 2 + 3 * a) : (setsOf V.k)[j]? = some (1, 120, fun _ => .cell (tn a)) := by
  rw [hV, hj, Nat.add_comm]; exact ((triples _ _ _ _ _).2 a ha).2.1
theorem set_digit {j} (hj : j = 3 + 3 * a) : (setsOf V.k)[j]? = some (256, 3, fun r => .digit (tn a) (.ofNat _ r)) := by
  rw [hV, hj, Nat.add_comm]; exact ((triples _ _ _ _ _).2 a ha).2.2
theorem set_cover {j} (hj : j = 2 + 3 * (4 * nb) + a) :
    (setsOf V.k)[j]? = some (429, 1, fun r => .cover (tn a) (.ofNat _ r)) := by
  rw [hV, hj, show 2 + 3 * (4 * nb) + a = 3 * (4 * nb) + (a + 1) + 1 by omega]
  simp only [setsOf, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [(triples _ _ _ [] _).1]; omega), (triples _ _ _ [] _).1, Nat.add_sub_cancel_left]
  simp [ha]
omit hV ha

/-! ## Gadgets in a vector -/
/-- The list has n entries, and entry a meets P a. -/
def All {α : Type} [Inhabited α] (n : ℕ) (l : List α) (P : ℕ → α → Prop) : Prop := l.length = n ∧ ∀ a < n, P a l[a]!
theorem All.imp {α : Type} [Inhabited α] {l : List α} {P Q : ℕ → α → Prop} (h : All n l P) (e : ∀ a < n, ∀ x, P a x → Q a x) :
    All n l Q := ⟨h.1, fun a ha => e a ha _ (h.2 a ha)⟩
theorem All.push {α : Type} [Inhabited α] {l : List α} {P : ℕ → α → Prop} (h : All n l P) {x} (hx : P n x) :
    All (n + 1) (l ++ [x]) P := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases e : i = n
  · subst e
    rw [show (l ++ [x])[i]! = x by rw [← h.1]; simp]; exact hx
  · rw [prefix_get (List.prefix_append l [x]) (by rw [h.1]; omega)]; exact h.2 i (by omega)
section Noise
variable {N : gadgets.Noise} {paired : Bool} {cs : List Cmp} {r level : ℕ} {rw rc : Prop}
theorem _root_.Refine.MoulinUnaided.Prog.NoiseIs.bare (x : NoiseIs V R p N a paired cs r level rw rc ls) (hm : Lab.good (.try (tn a) 0) ∉ ms) :
    NoiseIs V R p N a paired cs r level rw rc ms := { x with range := fun e => absurd e hm }
theorem _root_.Refine.MoulinUnaided.Prog.NoiseIs.longer (x : NoiseIs V R p N a paired cs r level rw rc ls) (hp : ls <+: ms)
    (hl : ∀ j, Lab.good (.try (tn a) j) ∈ ls) : NoiseIs V R p N a paired cs r level rw rc ms :=
  { x with range := fun _ => by rw [spot_prefix hp (hl 0), spot_prefix hp (hl 1)]; exact ⟨hp.subset (hl 1), (x.range (hl 0)).2⟩ }
theorem _root_.Refine.MoulinUnaided.Prog.NoiseIs.shorter (x : NoiseIs V R p N a paired cs r level rw rc ms) (hp : ls <+: ms)
    (hl : ∀ j, Lab.good (.try (tn a) j) ∈ ls) : NoiseIs V R p N a paired cs r level rw rc ls :=
  { x with range := fun _ => by rw [← spot_prefix hp (hl 0), ← spot_prefix hp (hl 1)]; exact ⟨hl 1, (x.range (hp.subset (hl 0))).2⟩ }
end Noise
theorem no_good (hk : V.k.Valid) (hp : ls <+: before V 10) (x) : Lab.good x ∉ ls := fun e =>
  absurd ((mem_before hk).1 (hp.subset e)).2.2 (Nat.lt_irrefl 10)

variable [Ext]
/-- A loop over the numbers below n, whose turn a opens f a. -/
theorem sweep {σ : Type} (body : Span × σ × program.Program → Result (ControlFlow (Span × σ × program.Program) (σ × program.Program)))
    (J : ℕ → σ → program.Program → Prop) (f : ℕ → List Lab) (d : ℕ) {b : Usize} (hb : b.val = n) {x : σ}
    (s : St V R p ls h c) (h0 : J 0 x p)
    (hs : ∀ (i : Usize) it it' x p', i.val < n → nextOf it = ok (some i, it') → St V R p' (ls ++ each i f) h (c + i * d) →
      Later R p p' → J i x p' → body (it, x, p') ⦃ r => ∃ x' p'', r = .cont (it', x', p'') ∧
        Go V R p' p'' (ls ++ each i f) (f i) h (c + i * d) d ∧ J (i + 1) x' p'' ⦄)
    (hd : ∀ it it' x p', nextOf it = ok (none, it') → body (it, x, p') = ok (.done (x, p'))) :
    loop body (⟨0#usize, b⟩, x, p) ⦃ r => Go V R p r.2 ls (each n f) h c (n * d) ∧ J n r.1 r.2 ⦄ := by
  refine index_loop body (fun i y => Go V R p y.2 ls (each i f) h c (i * d) ∧ J i y.1 y.2) _ _ b (x, p) (by simp)
    ⟨by simpa [each_zero] using Go.refl s, h0⟩ ?_ ?_
  · rintro i it it' ⟨y, q⟩ hi e ⟨g, j⟩
    refine spec_mono (hs i it it' y q (hb ▸ hi) e g.st g.later j) ?_
    rintro _ ⟨x', p'', rfl, g', j'⟩
    exact ⟨_, rfl, by rw [each_succ, Nat.succ_mul]; exact g.trans g', j'⟩
  · rintro it it' ⟨y, q⟩ e w
    rw [hd it it' y q e]; exact spec.ret ⟨_, rfl, hb ▸ w⟩
/-- The same, where turn a calls step on entry a of a vector. -/
theorem vec_sweep {α σ : Type} [Inhabited α] (put : alloc.vec.Vec α → σ)
    (body : Span × σ × program.Program → Result (ControlFlow (Span × σ × program.Program) (σ × program.Program)))
    (step : α → program.Program → Result (α × program.Program)) (P Q : ℕ → α → program.Program → Prop) (f : ℕ → List Lab) (d : ℕ)
    {b : Usize} (hb : b.val = n) {v : alloc.vec.Vec α} (s : St V R p ls h c) (h0 : All n v.val (P · · p))
    (mP : ∀ a x p p', P a x p → Later R p p' → P a x p') (mQ : ∀ a x p p', Q a x p → Later R p p' → Q a x p')
    (hs : ∀ a < n, ∀ x p', St V R p' (ls ++ each a f) h (c + a * d) → P a x p' →
      step x p' ⦃ y => Go V R p' y.2 (ls ++ each a f) (f a) h (c + a * d) d ∧ Q a y.1 y.2 ⦄)
    (hc : ∀ it it' (i : Usize) v p', nextOf it = ok (some i, it') → body (it, put v, p') =
      (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i >>= fun y =>
        step y.1 p' >>= fun z => ok (.cont (it', put (y.2 z.1), z.2))))
    (hd : ∀ it it' x p', nextOf it = ok (none, it') → body (it, x, p') = ok (.done (x, p'))) :
    loop body (⟨0#usize, b⟩, put v, p) ⦃ r => ∃ v', r.1 = put v' ∧ Go V R p r.2 ls (each n f) h c (n * d) ∧
      All n v'.val (Q · · r.2) ⦄ := by
  refine spec_mono (sweep body (fun i x q => ∃ v, x = put v ∧ All n v.val fun a y => if a < i then Q a y q else P a y q) f d hb s
    ⟨v, rfl, h0.imp fun a _ y e => by simpa using e⟩ ?_ hd) ?_
  · rintro i it it' _ q hi e st - ⟨v, rfl, all⟩
    rw [hc it it' i v q e]
    refine spec_bind (vec_cell v (all.1 ▸ hi)) fun y ⟨e1, e2⟩ => ?_
    have hp : P i y.1 q := by simpa [e1] using all.2 i hi
    refine spec_bind (hs i hi _ q st hp) fun z ⟨g, hq⟩ => spec.ret ⟨_, _, rfl, g, _, rfl, by rw [e2]; simp [all.1], fun a ha => ?_⟩
    have old := all.2 a ha
    beta_reduce at old ⊢
    by_cases e : i.val = a
    · subst e; rw [if_pos (Nat.lt_succ_self _), e2, get_set, if_pos ⟨rfl, all.1 ▸ hi⟩]; exact hq
    · rw [show (y.2 z.1).val[a]! = v.val[a]! by rw [e2, get_set, if_neg fun z => e z.1]]
      by_cases lt : a < i.val
      · rw [if_pos lt] at old; rw [if_pos (by omega)]; exact mQ _ _ _ _ old g.later
      · rw [if_neg lt] at old; rw [if_neg (by omega)]; exact mP _ _ _ _ old g.later
  · rintro r ⟨g, v', e, all⟩
    exact ⟨v', e, g, all.imp fun a ha y e => by simpa [ha] using e⟩
end Refine.MoulinUnaided.Prog.Bat
