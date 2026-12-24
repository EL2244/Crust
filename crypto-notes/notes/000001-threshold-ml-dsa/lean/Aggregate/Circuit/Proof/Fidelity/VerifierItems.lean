import Aggregate.Circuit.Proof.Fidelity.Transcript
import Aggregate.Circuit.Proof.Fidelity.VerifierAux
import Aggregate.Circuit.Proof.Fidelity.WalkLaws
open Aggregate.Iop.Inner

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}

theorem Words.congr {l : List (Lc R)} {n f g} (h : Words σ l n f) (e : ∀ i < n, f i = g i) :
    Words σ l n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩

theorem words_of_isWord {l : List (Lc R)} {n} (hl : l.length = n) (h : ∀ a ∈ l, IsWord σ a) :
    Words σ l n fun w => (l.map (vk σ)).getD w 0 := by
  refine ⟨hl, fun i hi => ?_⟩
  have hi' : i < l.length := hl ▸ hi
  dsimp only
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
  exact h _ (List.getElem_mem _)

variable (σ) in
def Item (y : List (Lc R) × List (Lc R)) (n : ℕ) (f : Fin 2 → ℕ → K) : Prop :=
  Words σ y.1 n (f 0) ∧ Words σ y.2 n (f 1)

theorem Item.congr {y : List (Lc R) × List (Lc R)} {n n' f g} (h : Item σ y n f) (hn : n' = n)
    (e : ∀ π, ∀ i < n, g π i = f π i) : Item σ y n' g := by
  subst hn; exact ⟨h.1.congr fun i hi => (e 0 i hi).symm, h.2.congr fun i hi => (e 1 i hi).symm⟩

theorem Item.fits {y : List (Lc R) × List (Lc R)} {n n' f} {t : Items K} {k} (h : Item σ y n f)
    (hn : n' = n) (e : ∀ π, ∀ i < n, t π k i = f π i) :
    Words σ y.1 n' (t 0 k) ∧ Words σ y.2 n' (t 1 k) := h.congr (g := fun π => t π k) hn e

theorem ItemsAre.append {p : Top.Pins} {a b : Both R} {lo n t} (ha : ItemsAre σ p a lo t)
    (hn : a.length = n) (hb : ItemsAre σ p b (lo + n) t) : ItemsAre σ p (a ++ b) lo t := by
  subst hn
  intro i hi
  by_cases h : i < a.length
  · rw [List.getD_append _ _ _ _ h]; exact ha i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← add_assoc]
    exact hb j (by simpa using hi)

theorem getD_shift {α} {a b : List α} {n i : ℕ} (h : a.length = n) (d : α) :
    (a ++ b).getD (n + i) d = b.getD i d := by
  rw [List.getD_append_right _ _ _ _ (by omega), h, Nat.add_sub_cancel_left]

theorem t_drawn : SpecT X σ (drawn X.O) fun m r m' => ∃ (x : List (Lc R)) (ws : List K), r = [(x, x)] ∧
    ws.length = 9 ∧ squeezes X [7, 2] m = some (ws, m') ∧ Words σ x 9 fun w => ws.getD w 0 := by
  refine SpecT.mono (SpecT.bind (SpecT.bind (spec_squeeze 7) fun a =>
    SpecT.bind (spec_squeeze 2) fun b => SpecT.pure (a ++ b)) fun x => SpecT.pure [(x, x)]) ?_
  rintro m _ _ - ⟨_, _, ⟨a, m₁, ⟨a1, a2, a3⟩, b, m₂, ⟨b1, b2, b3⟩, rfl, rfl⟩, rfl, rfl⟩
  have hl : (a ++ b).length = 9 := by simp [a1, b1]
  refine ⟨_, (a ++ b).map (vk σ), rfl, by simpa using hl, ?_, words_of_isWord hl ?_⟩
  · rw [List.map_append]; exact squeezes_cons a3 (squeezes_one b3)
  · simpa only [List.mem_append, or_imp, forall_and] using ⟨a2, b2⟩

theorem drawn_thread {ι} {l : List ι} {m m'} {r : List (Both R)}
    (h : Thread (fun _ m (r : Both R) m' => ∃ (x : List (Lc R)) (ws : List K), r = [(x, x)] ∧
      ws.length = 9 ∧ squeezes X [7, 2] m = some (ws, m') ∧ Words σ x 9 fun w => ws.getD w 0) l m r m') :
    ∃ ws : List K, ws.length = 9 * l.length ∧
      squeezes X (List.replicate l.length [7, 2]).flatten m = some (ws, m') ∧
      r.flatten.length = l.length ∧ ∀ j < l.length,
        Item σ (r.flatten.getD j ([], [])) 9 fun _ w => ws.getD (9 * j + w) 0 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl, by simp⟩
  | cons h _ ih =>
    obtain ⟨x, vs, rfl, h1, h2, h3⟩ := h
    obtain ⟨ws, g1, g2, g3, g4⟩ := ih
    refine ⟨vs ++ ws, by simp [h1, g1]; omega, squeezes_append h2 g2, by simpa using g3, fun j hj => ?_⟩
    cases j with
    | zero =>
      refine Item.congr (f := fun _ w => vs.getD w 0) ⟨h3, h3⟩ rfl fun _ i hi => ?_
      rw [mul_zero, zero_add, List.getD_append _ _ _ _ (by omega)]
    | succ j =>
      refine (g4 j (by simpa using hj)).congr rfl fun _ i _ => ?_
      rw [show 9 * (j + 1) + i = 9 + (9 * j + i) by ring, getD_shift h1]

theorem point_nine (ws : List K) (j : ℕ) {w : ℕ} (h : w < 9) :
    point (nine ws j) w = ws.getD (9 * j + w) 0 := by
  simp [point, h, nine, wordVec, List.getD_eq_getElem?_getD]

theorem read_thread {ι} {l : List ι} {m m'} {r : List (List (Lc R))}
    (h : Thread (fun _ => ReadKs X σ 5) l m r m') : ∃ ws : List K, ws.length = 5 * l.length ∧
      m' = m.absorbAll X ws ∧ r.length = l.length ∧
      ∀ j < l.length, Words σ (r.getD j []) 5 fun w => ws.getD (5 * j + w) 0 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, rfl, by simp⟩
  | @cons _ _ _ _ _ a _ h _ ih =>
    obtain ⟨h1, h2, rfl⟩ := h
    obtain ⟨ws, g1, rfl, g3, g4⟩ := ih
    have hl : (a.map (vk σ)).length = 5 := by simpa using h1
    refine ⟨a.map (vk σ) ++ ws, by simp [h1, g1]; omega, by simp [Mach.absorbAll], by simpa using g3,
      fun j hj => ?_⟩
    cases j with
    | zero =>
      refine (words_of_isWord h1 h2).congr fun i hi => ?_
      rw [mul_zero, zero_add, List.getD_append _ _ _ _ (by omega)]
    | succ j =>
      refine (g4 j (by simpa using hj)).congr fun i _ => ?_
      rw [show 5 * (j + 1) + i = 5 + (5 * j + i) by ring, getD_shift hl]

variable (X σ) in
def Reading (a b : ℕ) (m : Mach K) (r : Both R) (m' : Mach K) : Prop :=
  ∃ v : Read K a b, (∀ (S : Type) (k : Read K a b → Prot S) ss s m'', Runs X (k v) ss m' s m'' →
      Runs X (.send _ k) (readS a b :: ss) m s m'') ∧
    r.length = a ∧ ∀ j < a, Item σ (r.getD j ([], [])) 5 fun π => v.items π j

theorem t_readAB {a b : ℕ} (hb : b ≤ a) : SpecT X σ (readAB X.O a b) (Reading X σ a b) := by
  refine SpecT.mono (SpecT.bind (spec_seqT _ _ _ fun _ _ => spec_readKs 5) fun x =>
    SpecT.bind spec_boundary fun _ => SpecT.bind (spec_seqT _ _ _ fun _ _ => spec_readKs 5)
      fun y => SpecT.pure _) ?_
  rintro m _ _ - ⟨x, m₁, hx, _, _, rfl, y, m₂, hy, rfl, rfl⟩
  obtain ⟨ws, a1, rfl, a3, a4⟩ := read_thread hx
  obtain ⟨vs, b1, rfl, b3, b4⟩ := read_thread hy
  rw [List.length_range] at a1 a3 a4 b1 b3 b4
  have hl : (y ++ List.replicate (a - b) (List.replicate 5 ([] : Lc R))).length = a := by
    simp [b3]; omega
  refine ⟨(fun j w => (ws ++ vs).getD (5 * j + w) 0, fun j w => (ws ++ vs).getD (5 * a + 5 * j + w) 0),
    fun S k ss s m'' h => .msg (ws ++ vs) (by simp [Op.len, a1, b1]) ?_, by rw [List.length_zip, a3, hl, min_self],
    fun j hj => ?_⟩
  · rw [absorbs_cons (by simpa [Op.len] using a1)]
    simpa [absorbs, Op.len, Op.run, ← b1] using h
  · rw [List.getD_eq_getElem _ _ (by rwa [List.length_zip, a3, hl, min_self]), List.getElem_zip]
    constructor
    · have := a4 j hj
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      refine this.congr fun i hi => ?_
      simp only [Read.items, point, hj, hi, if_true, dif_pos]
      rw [List.getD_append _ _ _ _ (by omega)]
    · by_cases h : j < b
      · have := b4 j h
        rw [List.getD_eq_getElem _ _ (by omega)] at this
        rw [List.getElem_append_left (by omega)]
        refine this.congr fun i hi => ?_
        simp only [Read.items, point, h, hi, dif_pos, one_ne_zero, if_false]
        rw [add_assoc, getD_shift a1]
      · rw [List.getElem_append_right (by omega), List.getElem_replicate]
        refine ⟨rfl, fun i hi => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
        simp [Read.items, point, h]

variable (X σ) in
def Round (g a b : ℕ) (m : Mach K) (r : Both R) (m' : Mach K) : Prop :=
  ∃ (v : Read K a b) (x : Fin 9 → K),
    (∀ (S : Type) (k : Read K a b → (Fin 9 → K) → Prot S) ss s m'', Runs X (k v x) ss m' s m'' →
      Runs X (.send _ fun v => ground g _ (k v)) (roundS X g a b ++ ss) m s m'') ∧
    r.length = a + 1 ∧ ∀ j < a + 1, Item σ (r.getD j ([], [])) (if j = a then 9 else 5)
      fun π => if j = a then point x else v.items π j

theorem t_readDraw (N : Named X φ) (g : ℕ) {a b : ℕ} (hb : b ≤ a) :
    SpecT X σ (readDraw X.O a b g) (Round X σ g a b) := by
  refine SpecT.mono (SpecT.bind (t_readAB hb) fun v => SpecT.bind (spec_grind g) fun _ =>
    SpecT.bind t_drawn fun x => SpecT.pure _) ?_
  rintro m _ _ - ⟨r, m₁, ⟨v, h1, h2, h3⟩, _, m₂, hg, _, m₃, ⟨x, ws, rfl, w1, w2, w3⟩, rfl, rfl⟩
  refine ⟨v, nine ws 0, fun S k ss s m'' h => h1 S _ _ s m'' (Runs.ground N hg w2 w1 h),
    by simp [h2], fun j hj => ?_⟩
  split_ifs with h
  · subst h
    rw [show (r ++ [(x, x)]).getD j ([], []) = (x, x) from getD_shift (i := 0) h2 _]
    exact Item.congr (f := fun _ w => ws.getD w 0) ⟨w3, w3⟩ rfl fun _ i hi => by
      rw [point_nine _ _ hi, mul_zero, zero_add]
  · rw [List.getD_append _ _ _ _ (by omega)]; exact h3 j (by omega)

theorem rounds_thread {ι} {g a b : ℕ} {l : List ι} {m m'} {r : List (Both R)}
    (h : Thread (fun _ => Round X σ g a b) l m r m') (s₀ : Inner.Rounds K) : ∃ s : Inner.Rounds K,
      Runs X (roundsTree g a b l.length s₀) (l.flatMap fun _ => roundS X g a b) m s m' ∧
      (∀ c, l.length ≤ c → s.1 c = s₀.1 c ∧ s.2 c = s₀.2 c) ∧ r.flatten.length = (a + 1) * l.length ∧
      ∀ i < (a + 1) * l.length, Item σ (r.flatten.getD i ([], [])) (if i % (a + 1) = a then 9 else 5)
        fun π => if i % (a + 1) = a then s.2 (l.length - 1 - i / (a + 1))
          else s.1 (l.length - 1 - i / (a + 1)) π (i % (a + 1)) := by
  induction h generalizing s₀ with
  | nil => exact ⟨s₀, .ret _ _, fun _ _ => ⟨rfl, rfl⟩, rfl, by simp⟩
  | @cons _ l _ _ _ y r h _ ih =>
    obtain ⟨v, x, h1, h2, h3⟩ := h
    obtain ⟨s, g1, g2, g3, g4⟩ := ih
      (Function.update s₀.1 l.length v.items, Function.update s₀.2 l.length (point x))
    refine ⟨s, h1 _ (fun v x => roundsTree g a b l.length
      (Function.update s₀.1 l.length v.items, Function.update s₀.2 l.length (point x))) _ _ _ g1,
      fun c hc => ?_, by rw [List.flatten_cons, List.length_append, h2, g3, List.length_cons]; ring,
      fun i hi => ?_⟩
    · have hc' : c ≠ l.length := by rw [List.length_cons] at hc; omega
      simpa [hc'] using g2 c (by rw [List.length_cons] at hc; omega)
    · rw [List.flatten_cons, List.length_cons, Nat.add_sub_cancel]
      by_cases hi' : i < a + 1
      · rw [List.getD_append _ _ _ _ (by omega), Nat.mod_eq_of_lt hi', Nat.div_eq_of_lt hi',
          Nat.sub_zero, (g2 _ le_rfl).1, (g2 _ le_rfl).2]
        simpa using h3 i hi'
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi')
        rw [getD_shift h2, Nat.add_mod_left, add_comm (a + 1) j, Nat.add_div_right _ (Nat.succ_pos a), Nat.sub_add_eq, Nat.sub_right_comm]
        exact g4 j (by rw [List.length_cons, mul_add] at hi; omega)

end Aggregate.Iop.Fidelity.Top
