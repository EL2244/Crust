import Refine.MoulinMajorityFull.Proof.CircuitSetsBase
open Moulin MoulinMajority
open _root_.Rust moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Refine.MoulinMajorityFull.Prog Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

variable {x : circuit.Coin} {s : ℕ → Ys → ℕ → Fp} {D : List ℕ} {st : alloc.vec.Vec (Usize × Usize)}
attribute [local irreducible] setsOf
theorem get_set {α : Type} [Inhabited α] {N : Usize} (a : Array α N) (i : Usize) (v : α) (k : ℕ) (hi : i.val < N.val) :
    (a.set i v).val[k]! = if k = i.val then v else a.val[k]! := by
  split
  · next e => subst e; simp_lists
  · simp_lists
theorem two : CANDIDATES.val = 2 := by unfold CANDIDATES; rfl
theorem factors_loop_spec (r : Reads D (twos st.val)) (n : st.val.length ≤ 105)
    (hw : ∀ k < 2, ∀ y ∈ D, setWire x.sets.val[k]! y < 2 ^ 32 - 1) :
    circuit.Coin.joins_loop1 ⟨0#usize, CANDIDATES⟩ x st (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) ⦃ x' xs ys => x' = x ∧
      let z := joinFacs (twos st.val) (setWire x.sets.val[0]!) ++ joinFacs (twos st.val) (setWire x.sets.val[1]!)
      nats xs.val = z.map (·.1) ∧ nats ys.val = z.map (·.2) ⦄ := by
  unfold circuit.Coin.joins_loop1
  refine span_loop _ (fun k (p : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    let z := (List.range k).flatMap fun j => joinFacs (twos st.val) (setWire x.sets.val[j]!)
    nats p.1.val = z.map (·.1) ∧ nats p.2.val = z.map (·.2)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨p, q⟩ _ hi e ⟨h1, h2⟩
    have hi : i.val < 2 := two ▸ hi
    have l : ((List.range i.val).flatMap fun j => joinFacs (twos st.val) (setWire x.sets.val[j]!)).length ≤ 105 := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with e | e <;> simp [e, joinFacs, twos, n]
    have l1 := congrArg List.length h1
    have l2 := congrArg List.length h2
    simp only [nats_length, List.length_map] at l1 l2
    unfold circuit.Coin.joins_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ha : a = x.sets.val[i.val]! := by rw [ha, getElem!_pos x.sets.val i.val]
    step with join_factors_spec a st.deref p q (by
      rw [deref_val, ha]
      exact fun z hz => ⟨(r.1 z hz).2.2.1, (r.1 z hz).2.2.2.1, hw _ hi _ (r.1 z hz).1, hw _ hi _ (r.1 z hz).2.1⟩)
      (by simp only [alloc.vec.Vec.length, Slice.length, deref_val]; omega) as ⟨p', q', e1, e2⟩
    rw [deref_val, ha] at e1 e2
    refine ⟨_, rfl, ?_⟩
    simp only [List.range_succ, List.flatMap_append, List.map_append, List.flatMap_singleton]
    exact ⟨by rw [e1, h1], by rw [e2, h2]⟩
  · rintro it it' ⟨p, q⟩ e hs
    unfold circuit.Coin.joins_loop1.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    simpa [two, List.range_succ] using hs
theorem products_loop_spec (h : Is c m) {w : program.Wires} {b : ℕ} (hw : wv w = Wv.run b (2 * st.val.length))
    (mw : m.Made (Wv.run b (2 * st.val.length))) (r : Reads D (twos st.val)) (n : st.val.length ≤ 105) :
    circuit.Coin.joins_loop2 ⟨0#usize, CANDIDATES⟩ x c st w ⦃ x' => x' = { x with sets := x'.sets } ∧ ∀ k < 2, ∀ y,
      setWire x'.sets.val[k]! y = joinEnd (twos st.val) (setWire x.sets.val[k]!) (b + st.val.length * k + ·) y ⦄ := by
  unfold circuit.Coin.joins_loop2
  have := big
  refine span_loop _ (fun j (x' : circuit.Coin) => x' = { x with sets := x'.sets } ∧ ∀ k < 2, ∀ y, setWire x'.sets.val[k]! y =
    if k < j then joinEnd (twos st.val) (setWire x.sets.val[k]!) (b + st.val.length * k + ·) y else setWire x.sets.val[k]! y)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' u _ hi e ⟨h1, h2⟩
    have hi : i.val < 2 := two ▸ hi
    have le : st.val.length * i.val ≤ st.val.length := by
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with e | e <;> simp [e]
    unfold circuit.Coin.joins_loop2.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    have hj : j.val = st.val.length * i.val := by simpa using hj
    step as ⟨a, back, ha, hb⟩
    have ha : a = u.sets.val[i.val]! := by rw [ha, getElem!_pos u.sets.val i.val]
    step with join_products_spec h hw mw j st.deref (by rwa [deref_val]) (by rw [deref_val]; omega) (by omega) a as ⟨a', e1⟩
    rw [deref_val, ha, hj] at e1
    have old : setWire u.sets.val[i.val]! = setWire x.sets.val[i.val]! := funext fun y => by rw [h2 _ hi, if_neg (lt_irrefl _)]
    refine ⟨_, rfl, by rw [h1], fun k hk y => ?_⟩
    subst hb
    have e2 := get_set u.sets i a' k (by simpa using hi)
    refine (congrArg (setWire · y) e2).trans ?_
    by_cases q : k = i.val
    · subst q
      rw [if_pos rfl, if_pos (by omega), ← old, ← e1]
    · rw [if_neg q, h2 k hk]
      exact if_congr (by omega) rfl rfl
  · rintro it it' u e ⟨h1, h2⟩
    unfold circuit.Coin.joins_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun k hk y => by rw [h2 k hk, two, if_pos hk]⟩
def joinsTail (x : circuit.Coin) (c : program.Program) (st : alloc.vec.Vec (Usize × Usize)) : Result (circuit.Coin × program.Program) := do
  let (x1, xs, ys) ← circuit.Coin.joins_loop1 ⟨0#usize, CANDIDATES⟩ x st (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32)
  let (xs1, c2) ← program.Program.list c xs.deref
  let (ys1, c3) ← program.Program.list c2 ys.deref
  let (products, c4) ← program.Program.times c3 xs1 ys1
  let x2 ← circuit.Coin.joins_loop2 ⟨0#usize, CANDIDATES⟩ x1 c4 st products
  ok (x2, c4)
theorem tail_spec (h : Is c m) (f : m.Fine pts) {g : List (ℕ × ℕ)} {n : ℕ} (hst : twos st.val = setsOf g) (r : Reads D (setsOf g))
    (hn : (setsOf g).length = n) (small : n ≤ 105) (hs : CoinSets m x D s) (w : CoinSetsFree m x D) (t : m.PreTake false (2 * n))
    (fit : m.Fits (8 * n)) (hc : m.Spare (2 * n)) :
    joinsTail x c st ⦃ x' c' => ∃ m' s', Went pts c m c' m' (8 * n) ∧ m.Takes m' (2 * n) ∧ x' = { x with sets := x'.sets } ∧
      CoinSets m' x' (D ++ (setsOf g).map union) s' ∧
      ∀ ys, Steps pts ys m m' [monomials g (s 0 ys), monomials g (s 1 ys)] [.done (s' 0 ys), .done (s' 1 ys)] ⦄ := by
  unfold joinsTail
  have ln : st.val.length = n := by rw [← hn, ← hst]; simp [twos]
  step with factors_loop_spec (D := D) (hst ▸ r) (by omega) (fun k hk y hy => lt_missing h ((hs k hk).2 y hy).1) as ⟨x1, xs, ys, e0, e1, e2⟩
  subst e0
  rw [hst] at e1 e2
  obtain ⟨g1, f1, tk, s', hs', steps⟩ := joins_calls (w := fun k => setWire x1.sets.val[k]!) f hs r (hn ▸ t)
  rw [hn] at g1 tk hs'
  set z := joinFacs (setsOf g) (setWire x1.sets.val[0]!) ++ joinFacs (setsOf g) (setWire x1.sets.val[1]!) with hz
  have lz : z.length = 2 * n := by simp [hz, joinFacs, hn]; omega
  have all : ∀ y ∈ z, (y.1 < m.wires ∧ m.wait y.1 = false) ∧ y.2 < m.wires ∧ m.wait y.2 = false := by
    simp only [hz, joinFacs, List.mem_append, List.mem_map]
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> obtain ⟨a, b, -⟩ := r.1 y hy
    · exact ⟨⟨((hs 0 (by omega)).2 _ a).1, w 0 (by omega) _ a⟩, ((hs 0 (by omega)).2 _ b).1, w 0 (by omega) _ b⟩
    · exact ⟨⟨((hs 1 (by omega)).2 _ a).1, w 1 (by omega) _ a⟩, ((hs 1 (by omega)).2 _ b).1, w 1 (by omega) _ b⟩
  have ex : xs.deref.val.map (·.val) = z.map (·.1) := by rw [deref_val]; exact e1
  have ey : ys.deref.val.map (·.val) = z.map (·.2) := by rw [deref_val]; exact e2
  have := fit.1
  have := fit.2
  step with list_spec h xs.deref (by rw [ex, PreList, List.length_map]; omega) as ⟨u1, c1, i1, w1, x1'⟩
  rw [ex] at i1 w1
  step with list_spec i1 ys.deref (by rw [ey]; simp only [PreList, list, List.length_map, List.length_append]; omega) as ⟨u2, c2, i2, w2, x2⟩
  rw [ey] at i2 w2
  have a1 := list_adds f (z.map (·.1))
  have a2 := list_adds a1.fine (z.map (·.2))
  have hx : (m.list (z.map (·.1))).2.Has _ z.length fun ys i => m.val ys (z.getD i 0).1 :=
    list_has (by simp) fun i hi => by simpa [Val, hi] using (all _ (List.getElem_mem hi)).1.1
  have hy : ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.Has _ z.length fun ys i => m.val ys (z.getD i 0).2 :=
    list_has (by simp) fun i hi => by simpa [Val, hi, list] using (all _ (List.getElem_mem hi)).2.1
  have rx := hx.ready a2.grows (list_ready (by simp only [List.mem_map]; rintro _ ⟨y, hy, rfl⟩; exact (all y hy).1.2))
  have ry : ¬ ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.Waits _ :=
    list_ready (m := (m.list (z.map (·.1))).2) (l := z.map (·.2)) (by simp only [List.mem_map]; rintro _ ⟨y, hy, rfl⟩; exact (all y hy).2.2)
  have t' : ((m.list (z.map (·.1))).2.list (z.map (·.2))).2.PreTake false (m.list (z.map (·.1))).1.len := by rw [hx.len, lz]; exact t
  have sp := hc.quiet (a1.trans a2).quiet
  step with times_spec i2 (w1.ext x2) w2 t' (fresh a2.fine t') (hx.len.trans hy.len.symm)
    ⟨(hx.grows a2.grows).made, hy.made, (none_ready _).1, rx, ry, (none_ready _).2⟩ (by rw [hx.len]; simp only [PreNode, list]; omega)
    ((Nat.le_add_right ..).trans_lt sp.1) (by rw [hx.len, lz]; exact ⟨sp.1.trans (by norm_num), sp.2⟩) as ⟨u3, c3, i3, w3, x3⟩
  have run : wv u3 = Wv.run m.wires (2 * st.val.length) := by rw [← w3.1, times_base, hx.len, lz, ln]; rfl
  have made : (m.multiply z).2.Made (Wv.run m.wires (2 * st.val.length)) := fun i hi => by
    rw [get_run]
    exact ((multiply_calls f (fun y hy => ⟨(all y hy).1.1, (all y hy).2.1⟩) (lz ▸ t)).2.2.2 0).2 i (by rw [lz, ← ln]; exact hi) |>.1
  step with products_loop_spec (D := D) (x := x1) (m := (m.multiply z).2) i3 run made (hst ▸ r) (by omega) as ⟨x4, e3, e4⟩
  rw [hst, ln] at e4
  exact ⟨_, s', ⟨i3, (x1'.trans x2).trans x3, g1, f1⟩, tk, e3, fun k hk => (hs' k hk).congr fun y _ => e4 k hk y, steps⟩
end Refine.MoulinMajorityFull.Circ
