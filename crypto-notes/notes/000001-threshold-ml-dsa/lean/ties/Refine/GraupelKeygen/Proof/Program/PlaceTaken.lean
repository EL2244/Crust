import Refine.GraupelKeygen.Proof.Program.Sites
/-! # src/placement.rs: what is taken, and regions -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Place
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust graupel_keygen moulin_mpc Finset Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog.Pl Layout
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new)

deriving instance Inhabited for placement.Set, placement.Square, placement.Region

/-- The vector marks the numbers in p, and ends at the last of them. -/
structure Tk (t : placement.Taken) (p : ℕ → Prop) : Prop where
  mark : ∀ a, t.val[a]! = true ↔ p a
  tight : ∀ b, (∀ a, p a → a < b) → t.val.length ≤ b
variable {t : placement.Taken} {p q : ℕ → Prop}
theorem Tk.none : Tk (alloc.vec.Vec.new Bool) fun _ => False := ⟨by simp, by simp⟩
theorem Tk.congr (h : Tk t p) (e : ∀ a, p a ↔ q a) : Tk t q := (funext fun a => propext (e a) : p = q) ▸ h
theorem Tk.lt (h : Tk t p) {a : ℕ} (ha : p a) : a < t.val.length := by
  by_contra c
  have := (h.mark a).2 ha
  rw [getElem!_neg t.val a c] at this
  cases this

theorem free_spec (h : Tk t p) (a : Usize) : placement.Taken.free t a ⦃ b => b = true ↔ ¬ p a ⦄ := by
  unfold placement.Taken.free
  dsimp only
  split_ifs with c
  · exact (spec_ok _).2 ⟨fun _ ha => by have := h.lt ha; scalar_tac, fun _ => rfl⟩
  · refine spec_bind (vec_at t (by scalar_tac)) fun b hb => (spec_ok _).2 ?_
    rw [← h.mark, hb]; simp
theorem take_spec (h : Tk t p) {a : Usize} (fresh : ¬ p a) (small : a.val < 2 ^ 31) :
    placement.Taken.take t a ⦃ t' => Tk t' fun x => p x ∨ x = a ⦄ := by
  unfold placement.Taken.take
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Bool => (∀ x : ℕ, v.val[x]! = t.val[x]!) ∧ v.val.length = max t.val.length (a + 1)) ?_ ?_
  · unfold placement.Taken.take_loop
    refine loop.spec_decr_nat (fun v : placement.Taken => a.val + 1 - v.val.length) (fun v => (∀ x : ℕ, v.val[x]! = t.val[x]!) ∧
      t.val.length ≤ v.val.length ∧ v.val.length ≤ max t.val.length (a + 1)) _ _ _ ?_ ⟨fun _ => rfl, le_rfl, le_max_left ..⟩
    rintro v ⟨h1, h2, h3⟩
    unfold placement.Taken.take_loop.body
    dsimp only
    split_ifs with c
    · have c' : v.val.length ≤ a.val := by scalar_tac
      refine spec_bind (push_is v false (by omega)) fun w hw => (spec_ok _).2 ⟨⟨fun x => ?_, ?_, ?_⟩, ?_⟩
      · rw [hw, ← h1, bang_push]
        split_ifs with e
        · rw [getElem!_neg v.val x (by omega)]; rfl
        · rfl
      all_goals simp [hw]; omega
    · have c' : a.val < v.val.length := by scalar_tac
      exact (spec_ok _).2 ⟨h1, by omega⟩
  · rintro v ⟨h1, h2⟩
    have lt : a.val < v.val.length := by omega
    refine spec_bind (vec_at v lt) fun b hb => ?_
    refine spec_bind (assert_ok (by rw [hb, h1, h.mark]; exact fresh)) fun _ _ => ?_
    refine spec_bind (vec_put v lt) ?_
    rintro ⟨_, back⟩ hk
    refine (spec_ok _).2 ⟨fun x => ?_, fun b hb => ?_⟩
    · rw [hk, bang_set lt, ← h.mark, ← h1]
      split_ifs with e <;> simp [e]
    · rw [hk, List.length_set, h2]
      exact max_le (h.tight b fun x hx => hb x (.inl hx)) (hb a (.inr rfl))
/-- The rising list g names the free numbers from f on. -/
theorem first_spec (h : Tk t p) {f c : Usize} {g : ℕ → ℕ} (mono : StrictMono g) (names : ∀ a, f.val ≤ a ∧ ¬ p a ↔ ∃ i, g i = a)
    (small : ∀ i < c.val, g i + 1 < 2 ^ 31) :
    placement.Taken.first t f c ⦃ r => nats r.1.val = (List.range c.val).map g ∧ Tk r.2 fun x => p x ∨ ∃ i < c.val, g i = x ⦄ := by
  unfold placement.Taken.first placement.Taken.first_loop
  refine loop.spec_decr_nat (fun x : placement.Taken × alloc.vec.Vec U32 × Usize => 2 ^ 31 - x.2.2.val)
    (fun x => ∃ m ≤ c.val, f.val ≤ x.2.2.val ∧ (m < c.val → x.2.2.val ≤ g m) ∧ (∀ i < m, g i < x.2.2.val) ∧
      nats x.2.1.val = (List.range m).map g ∧ Tk x.1 fun x => p x ∨ ∃ i < m, g i = x) _ _ _ ?_
    ⟨0, Nat.zero_le _, le_rfl, fun _ => ((names _).2 ⟨0, rfl⟩).1, by simp, rfl, h.congr (by simp)⟩
  rintro ⟨u, found, a⟩ ⟨m, hm, h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5 ⊢
  have len := nats_len h4
  unfold placement.Taken.first_loop.body
  dsimp only
  split_ifs with lt
  · have lt' : m < c.val := by scalar_tac
    have s := small m lt'; have le := h2 lt'
    refine spec_bind (free_spec h5 a) fun b hb => ?_
    refine spec_bind (Pₘ := fun y => ∃ m' ≤ c.val, (m' < c.val → a.val + 1 ≤ g m') ∧ (∀ i < m', g i < a.val + 1) ∧
      nats y.2.val = (List.range m').map g ∧ Tk y.1 fun x => p x ∨ ∃ i < m', g i = x) ?_ ?_
    · split_ifs with fr
      · obtain ⟨i, hi⟩ := (names a).1 ⟨h1, fun x => hb.1 fr (.inl x)⟩
        have e : g m = a := by
          have : ¬ i < m := fun x => hb.1 fr (.inr ⟨i, x, hi⟩)
          have := mono.monotone (show m ≤ i by omega)
          omega
        refine spec_bind (take_spec h5 (hb.1 fr) (by omega)) fun u' hu => ?_
        refine spec_bind (to_u32 (by omega)) fun w hw => ?_
        have := mono.le_apply (x := m)
        refine spec_bind (push_is found w (by omega)) fun found' hf => (spec_ok _).2
          ⟨m + 1, lt', fun _ => ?_, fun i hi => ?_, hf ▸ nats_push h4 (by omega), hu.congr fun x => ?_⟩
        · have := mono (show m < m + 1 by omega); omega
        · have := mono.monotone (show i ≤ m by omega); omega
        · constructor
          · rintro ((x | ⟨i, hi, x⟩) | rfl)
            exacts [.inl x, .inr ⟨i, by omega, x⟩, .inr ⟨m, by omega, e⟩]
          · rintro (x | ⟨i, hi, x⟩)
            · exact .inl (.inl x)
            · by_cases c : i = m
              · exact .inr (by rw [← x, c, e])
              · exact .inl (.inr ⟨i, by omega, x⟩)
      · refine (spec_ok _).2 ⟨m, hm, fun _ => ?_, fun i hi => (h3 i hi).trans (by omega), h4, h5⟩
        refine lt_of_le_of_ne le fun e => fr (hb.2 ?_)
        rintro (x | ⟨i, hi, x⟩)
        · exact ((names _).2 ⟨m, rfl⟩).2 (e ▸ x)
        · have := h3 i hi; omega
    · rintro ⟨u', found'⟩ ⟨m', a1, a2, a3, a4, a5⟩
      refine spec_bind (add_is (n := a + 1) rfl (by omega)) fun a' ha' => (spec_ok _).2 ⟨⟨m', a1, ?_, ?_, ?_, a4, a5⟩, ?_⟩ <;>
        dsimp only <;> rw [ha']
      exacts [by omega, a2, a3, by omega]
  · have e : m = c.val := by scalar_tac
    exact (spec_ok _).2 (e ▸ ⟨h4, h5⟩)
/-- The numbers from a on, n of them, that are not in p. -/
def room (p : ℕ → Prop) (a n : ℕ) : ℕ := #{c ∈ range n | ¬ p (a + c)}
theorem room_le (p : ℕ → Prop) (a n : ℕ) : room p a n ≤ n := (card_filter_le _ _).trans (card_range n).le
theorem room_succ (p : ℕ → Prop) (a n : ℕ) : room p a (n + 1) = room p a n + if p (a + n) then 0 else 1 := by
  unfold room
  rw [range_add_one, filter_insert]
  split_ifs with c
  · rfl
  · rw [card_insert_of_notMem (by simp)]
theorem empty_spec (h : Tk t p) {j : Usize} (hj : j.val < 1000) :
    placement.Taken.empty t j ⦃ n => n.val = room p (16384 * j) 16384 ⦄ := by
  unfold placement.Taken.empty
  refine spec_bind (mul_is (n := 16384 * j) (by rw [slots_val]) (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := j + 1) rfl (by omega)) fun j' hj' => ?_
  refine spec_bind (mul_is (n := 16384 * j + 16384) (by rw [slots_val, hj']; ring) (by omega)) fun b hb => ?_
  unfold placement.Taken.empty_loop
  refine index_loop _ (fun i (n : Usize) => a.val ≤ i ∧ n.val = room p a (i - a)) _ _ _ _ (by omega) ⟨le_rfl, by simp [room]⟩ ?_ ?_
  · rintro i it it' n hi e ⟨h1, h2⟩
    have e' := room_succ p a (i - a)
    have := room_le p a (i - a)
    rw [show a.val + (i - a) = i by omega, show i.val - a + 1 = i + 1 - a by omega] at e'
    simp only [placement.Taken.empty_loop.body, e, bind_tc_ok]
    refine spec_bind (free_spec h i) fun fr hf => ?_
    split_ifs with c
    · rw [if_neg (hf.1 c)] at e'
      exact spec_bind (add_is (n := n + 1) rfl (by omega)) fun n' hn => (spec_ok _).2 ⟨_, rfl, by omega, by omega⟩
    · rw [if_pos (by by_contra x; exact c (hf.2 x))] at e'
      exact (spec_ok _).2 ⟨_, rfl, by omega, by omega⟩
  · rintro it it' n e ⟨-, h2⟩
    simp only [placement.Taken.empty_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, ha, hb]; simp⟩

/-- Region i of the n regions holds the values from st i on, and sq gives the kind of each value. -/
structure Regions (l : List placement.Region) (n : ℕ) (st : ℕ → ℕ) (sq : ℕ → placement.Square) : Prop where
  len : l.length = n
  zero : st 0 = 0
  next : ∀ i < n, st (i + 1) = st i + l[i]!.count.val
  kind : ∀ i < n, ∀ v, st i ≤ v → v < st (i + 1) → sq v = l[i]!.square
  small : ∀ i ≤ n, st i < 2 ^ 30
  few : n < 2 ^ 30
variable {l : Slice placement.Region} {n : ℕ} {st : ℕ → ℕ} {sq : ℕ → placement.Square}
theorem total_spec (h : Regions l.val n st sq) : placement.total l ⦃ s => s.val = st n ⦄ := by
  have hl : l.len.val = n := by simpa using h.len
  unfold placement.total placement.total_loop
  refine index_loop _ (fun i (s : Usize) => s.val = st i) _ _ _ _ (by simp) h.zero.symm ?_ ?_
  · rintro i it it' s hi e hs
    rw [hl] at hi
    simp only [placement.total_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at l (h.len ▸ hi)) fun r hr => ?_
    have := h.small (i + 1) hi
    exact spec_bind (add_is (n := st (i + 1)) (by rw [h.next i hi, hs, hr]) (by omega)) fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
  · rintro it it' s e hs
    simp only [placement.total_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ hs⟩
theorem starts_spec (h : Regions l.val n st sq) : placement.starts l ⦃ s => nats s.val = (List.range n).map st ⦄ := by
  have hl : l.len.val = n := by simpa using h.len
  unfold placement.starts placement.starts_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = (List.range i).map st ∧ x.2.val = st i)
    _ _ _ _ (by simp) ⟨rfl, h.zero.symm⟩ ?_ ?_
  · rintro i it it' ⟨v, s⟩ hi e ⟨h1, h2⟩
    rw [hl] at hi
    have := h.small (i + 1) hi; have := h.few
    simp only [placement.starts_loop.body, e, bind_tc_ok]
    refine spec_bind (push_is v s (by rw [nats_len h1]; omega)) fun v' hv => ?_
    refine spec_bind (slice_at l (h.len ▸ hi)) fun r hr => ?_
    exact spec_bind (add_is (n := st (i + 1)) (by rw [h.next i hi, ← h2, hr]) (by omega)) fun s' hs' =>
      (spec_ok _).2 ⟨_, rfl, hv ▸ nats_push h1 h2, hs'⟩
  · rintro it it' ⟨v, s⟩ e ⟨h1, -⟩
    simp only [placement.starts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h1⟩
theorem square_eq (a b : placement.Square) :
    placement.Square.Insts.CoreCmpPartialEqSquare.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;> exact (spec_ok _).2 (by simp [read_discriminant, placement.Square.read_discriminant]; try decide)
theorem lt_succ_or {P : ℕ → Prop} {n : ℕ} : (∃ v < n + 1, P v) ↔ (∃ v < n, P v) ∨ P n := Nat.exists_lt_succ_right
theorem st_mono (h : Regions l.val n st sq) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : st i ≤ st j := by
  induction hij with
  | refl => rfl
  | step _ ih => rw [h.next _ hj]; exact (ih (by omega)).trans (Nat.le_add_right _ _)
end Refine.GraupelKeygen.Program.Place
