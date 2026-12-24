import Refine.GlazeLevers.Proof.Layout.Raw
/-! # Units and their slots -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow Classical Layout
open Glaze (Words64)

theorem units_raw (w : Words64) (l : layout.Layout) (L : Layout) (e1 : L.chain = l.chain.val) (e2 : L.index = l.index.val) (e3 : L.tree = l.tree)
    (hc : 4 ≤ L.chain ∧ L.chain ≤ 23) (hi : L.index = 6 ∨ L.index = 7) : l.units ⦃ r => twos r.val = L.units ⦄ := by
  have := big w
  have : 3 ≤ l.index.val := by omega
  unfold layout.Layout.units layout.Layout.units_loop
  step as ⟨i, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨y0, hy0⟩
  step as ⟨half, hh⟩
  refine index_loop _ (fun k (s : Bool × alloc.vec.Vec (Std.Array Usize 2#usize)) => 1 ≤ k ∧ s.1 = L.tree ∧ s.2.val.length ≤ k + 1 ∧
    twos s.2.val = (L.chain + 3, L.index - 3) :: (L.chain, 3) :: ((List.range' 1 (k - 1)).filter L.Ends).map fun i => (i - 1, 2)) _ _ _ _ (by scalar_tac)
    ⟨le_rfl, e3.symm, by simp [hy0, alloc.slice.Slice.into_vec, Array.make], by simp [hy0, twos, alloc.slice.Slice.into_vec, Array.make, h0, h1, e1, e2]⟩ ?_ ?_
  · rintro k it it' ⟨b, out⟩ hk nx ⟨k1, eb, lo, eo⟩
    dsimp only at eb lo eo
    simp only [layout.Layout.units_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have r : List.range' 1 (k.val + 1 - 1) = List.range' 1 (k.val - 1) ++ [k.val] := by
      rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, List.range'_concat]; congr 2; omega
    refine spec_bind (Pₘ := fun (j : Usize) => j.val = if k.val < (L.chain + 1) / 2 then k.val else k.val - (L.chain + 1) / 2) ?_ fun j hj => ?_
    · split
      · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
      · step as ⟨y, hy⟩; rw [if_neg (by scalar_tac)]; scalar_tac
    have yes (b') (hb : b' = L.tree) (en : L.Ends k.val) : (do
        let i1 ← k - 1#usize
        let out1 ← alloc.vec.Vec.push out (Array.make 2#usize [ i1, 2#usize ] : Std.Array Usize 2#usize)
        ok (cont (it', b', out1)) : Result (ControlFlow (Span × Bool × _) (alloc.vec.Vec (Std.Array Usize 2#usize)))) ⦃ r => ∃ s', r = cont (it', s') ∧ 1 ≤ k.val + 1 ∧ s'.1 = L.tree ∧
          s'.2.val.length ≤ k.val + 1 + 1 ∧ twos s'.2.val = (L.chain + 3, L.index - 3) :: (L.chain, 3) ::
            ((List.range' 1 (k.val + 1 - 1)).filter L.Ends).map fun i => (i - 1, 2) ⦄ := by
      step as ⟨y, hy⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by omega, hb, by simp [ho]; omega, ?_⟩
      rw [r, List.filter_append, List.map_append, ho, twos, List.map_append, ← twos, eo]
      simp [en, hy, Array.make]
    have no (b') (hb : b' = L.tree) (en : ¬ L.Ends k.val) : ∃ s', (cont (it', b', out) : ControlFlow (Span × Bool × _) (alloc.vec.Vec (Std.Array Usize 2#usize))) = cont (it', s') ∧
        1 ≤ k.val + 1 ∧ s'.1 = L.tree ∧ s'.2.val.length ≤ k.val + 1 + 1 ∧ twos s'.2.val = (L.chain + 3, L.index - 3) :: (L.chain, 3) ::
            ((List.range' 1 (k.val + 1 - 1)).filter L.Ends).map fun i => (i - 1, 2) :=
      ⟨_, rfl, by omega, hb, by dsimp only; omega, by rw [r, List.filter_append, eo]; simp [en]⟩
    split
    · exact yes b eb (.inl (by rw [← hj]; scalar_tac))
    rename_i n1
    have n1 : j.val ≠ 1 := by scalar_tac
    split
    · rename_i t
      step as ⟨m, hm⟩
      split
      · exact yes true (t ▸ eb) (.inr ⟨eb ▸ t, by rw [← hj]; scalar_tac⟩)
      · exact (spec_ok _).2 (no true (t ▸ eb) (by unfold Ends; dsimp only; rw [← hj]; scalar_tac))
    · rename_i t
      exact (spec_ok _).2 (no false (by rw [← eb]; simpa using t) (by unfold Ends; dsimp only; rw [← hj, ← eb]; simp [t, n1]))
  · rintro it it' ⟨b, out⟩ nx ⟨-, -, -, eo⟩
    simp only [layout.Layout.units_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [eo, units, e1]⟩
theorem units_spec (w : Words64) {l : layout.Layout} {L : Layout} (h : LayoutIs l L) : l.units ⦃ r => twos r.val = L.units ⦄ :=
  units_raw w l L (by rw [h.shape]) (by rw [h.shape]) (by rw [h.shape]) ⟨h.fits.1.2.2.2.2.1, h.fits.1.2.2.2.2.2.1⟩ h.fits.1.2.2.2.2.2.2.1

/-- The pairs (x, a) before (X, A). -/
def Before (L : Layout) (X A x a : ℕ) : Prop := (x < X ∧ a < L.size x) ∨ (x = X ∧ a < A)
def mark (L : Layout) (x a b : ℕ) : ℕ := 16 * ((L.seat x).1 / 256) + 4 * ((L.seat x).2 + a) + (L.seat x).2 + b
/-- The state after all pairs before (X, A). -/
def Seated (L : Layout) (X A : ℕ) (s : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec Bool) : Prop :=
  (s.1.val.length = L.values ∧ ∀ v < L.values, (∀ x a, Before L X A x a → v = key L x a → s.1.val[v]!.val = spot L x a) ∧
    ((∀ x a, Before L X A x a → v ≠ key L x a) → s.1.val[v]!.val = Usize.max)) ∧
  (s.2.1.val.length = 16 * L.fours ∧ ∀ i < 16 * L.fours, s.2.1.val[i]!.val ≠ Usize.max ↔ ∃ x a b, Before L X A x a ∧ a < b ∧ b < L.size x ∧ i = mark L x a b) ∧
  s.2.2.val.length = 256 * L.samples ∧ ∀ i < 256 * L.samples, s.2.2.val[i]! = true ↔ ∃ x a, Before L X A x a ∧ i = spot L x a

theorem marks_spec (w : Words64) (v : alloc.vec.Vec Usize) (first four a from' size : Usize) (n : ℕ) (hv : v.val.length = n) (hs : from'.val ≤ size.val)
    (hn : 16 * four.val + 4 * (first.val + a.val) + first.val + size.val ≤ n) (small : n ≤ 2 ^ 20) :
    layout.Layout.fours_loop0_loop0_loop0 ⟨from', size⟩ v first four a ⦃ r => r.val.length = n ∧ ∀ i < n, r.val[i]!.val ≠ Usize.max ↔
      v.val[i]!.val ≠ Usize.max ∨ ∃ b, from'.val ≤ b ∧ b < size.val ∧ i = 16 * four.val + 4 * (first.val + a.val) + first.val + b ⦄ := by
  have := big w
  unfold layout.Layout.fours_loop0_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => from'.val ≤ k ∧ r.val.length = n ∧ ∀ i < n, r.val[i]!.val ≠ Usize.max ↔
      v.val[i]!.val ≠ Usize.max ∨ ∃ b, from'.val ≤ b ∧ b < k ∧ i = 16 * four.val + 4 * (first.val + a.val) + first.val + b) _ _ _ _ hs
    ⟨le_rfl, hv, fun i _ => ⟨.inl, fun c => c.elim id fun ⟨b, h1, h2, _⟩ => by omega⟩⟩ ?_ ?_
  · rintro b it it' r hb nx ⟨b1, lr, hr⟩
    simp only [layout.Layout.fours_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    step as ⟨x, back, _, hb'⟩
    refine ⟨_, rfl, by omega, by simp [hb', lr], fun j hj => ?_⟩
    by_cases c : j = i5.val
    · subst c
      have : (back 0#usize).val[i5.val]! = 0#usize := by simp [hb', lr, hj]
      rw [this]; exact ⟨fun _ => .inr ⟨b.val, b1, by omega, by omega⟩, fun _ => by simp; omega⟩
    · have : (back 0#usize).val[j]! = r.val[j]! := by simp [hb', List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
      rw [this, hr j hj]
      exact or_congr_right ⟨fun ⟨y, y1, y2, y3⟩ => ⟨y, y1, by omega, y3⟩, fun ⟨y, y1, y2, y3⟩ => ⟨y, y1, by omega, y3⟩⟩
  · rintro it it' r nx ⟨-, lr, hr⟩
    simp only [layout.Layout.fours_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lr, hr⟩

theorem key_inj {L : Layout} (h : L.Fits) {x a x' a'} (hx : x < L.coins * L.units.length) (ha : a < L.size x) (hx' : x' < L.coins * L.units.length) (ha' : a' < L.size x')
    (e : key L x a = key L x' a') : spot L x a = spot L x' a' :=
  congrArg (·.2) (List.inj_on_of_nodup_map (keys_nodup h) (mem_placed.2 ⟨x, hx, a, ha, rfl⟩) (mem_placed.2 ⟨x', hx', a', ha', rfl⟩) e)
theorem set_at {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (y : α) (hi : i < l.length) : (l.set i y)[j]! = if j = i then y else l[j]! := by
  split
  · subst j; simp [hi]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

variable (w : Words64) {l : layout.Layout} {L : Layout} (s : Shape l L) (h : L.Fits)
include w s h
theorem seats_spec (X : ℕ) (hX : X < L.coins * L.units.length) (k at' first four source size : Usize) (v1 v2 taken)
    (e : (k.val = (L.owner X).1 ∧ at'.val = (L.seat X).1 ∧ first.val = (L.seat X).2) ∧ four.val = (L.seat X).1 / 256 ∧
      source.val = L.units[(L.owner X).2]!.1 ∧ size.val = L.size X) (h0 : Seated L X 0 (v1, v2, taken)) :
    layout.Layout.fours_loop0_loop0 ⟨0#usize, size⟩ l.per_block l.blocks l.groups l.chain l.index l.tree l.class l.asked l.masks v1 l.samples v2 l.last taken k at' first four
      source size ⦃ r => Seated L (X + 1) 0 r ⦄ := by
  have := big w; have := degree_val; have vl := values_le h
  obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := e
  unfold layout.Layout.fours_loop0_loop0
  refine index_loop _ (fun A r => Seated L X A r) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro a it it' ⟨u1, u2, u3⟩ ha nx ⟨⟨l1, p1⟩, ⟨l2, p2⟩, l3, p3⟩
    dsimp only at l1 p1 l2 p2 l3 p3
    have ha : a.val < L.size X := by omega
    obtain ⟨q1, q2, -⟩ := seat_of h hX ha
    obtain ⟨-, q3, -⟩ := seat_of h hX (a := L.size X - 1) (by omega)
    have pl := placed_lt h _ (mem_placed.2 ⟨X, hX, a.val, ha, rfl⟩)
    have sl := source_lt h hX ha; have z := sizes h
    dsimp only at pl
    simp only [layout.Layout.fours_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i8, h8⟩; step as ⟨i9, h9⟩; step as ⟨i10, h10⟩; step as ⟨i11, h11⟩; step as ⟨i12, h12⟩; step as ⟨slot, hs⟩; step as ⟨i13, h13⟩
    have es : slot.val = spot L X a.val := by unfold spot sample; scalar_tac
    have ek : L.value k.val i13.val = key L X a.val := by rw [key, e1, h13, e5]
    refine spec_bind (value_raw w (l := ⟨l.per_block, l.blocks, l.groups, l.chain, l.index, l.tree, l.class, l.asked, l.masks, u1, l.samples, u2, l.last⟩) s h k i13 (by omega))
      fun value hv => ?_
    rw [ek] at hv
    step as ⟨x1, back, _, b1⟩
    step as ⟨x2, back', _, b2⟩
    step as ⟨i14, h14⟩
    refine spec_bind (marks_spec w u2 first four a i14 size _ l2 (by omega) (by omega) (by omega)) fun u4 ⟨l4, p4⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have nb {x b} : Before L X (a.val + 1) x b ↔ Before L X a.val x b ∨ (x = X ∧ b = a.val) := by unfold Before; omega
    have lt {x b} (c : Before L X a.val x b) : x < L.coins * L.units.length ∧ b < L.size x := by
      rcases c with c | ⟨rfl, c⟩ <;> omega
    refine ⟨⟨by simp [b1, l1], fun v hv' => ?_⟩, ⟨l4, fun i hi => ?_⟩, by simp [b2, l3], fun i hi => ?_⟩
    · simp only [b1, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (show value.val < u1.val.length by omega)]
      refine ⟨fun x b c ev => ?_, fun c => ?_⟩
      · split
        · rename_i ev'
          rw [es]
          rcases nb.1 c with c | ⟨rfl, rfl⟩
          · exact key_inj h hX ha (lt c).1 (lt c).2 (by omega)
          · rfl
        · rcases nb.1 c with c | ⟨rfl, rfl⟩
          · exact (p1 v hv').1 x b c ev
          · omega
      · rw [if_neg (by rw [hv]; exact c X a.val (nb.2 (.inr ⟨rfl, rfl⟩)))]
        exact (p1 v hv').2 fun x b d => c x b (nb.2 (.inl d))
    · rw [p4 i hi, p2 i hi]
      constructor
      · rintro (⟨x, b, c, d, f⟩ | ⟨b, d1, d2, d3⟩)
        · exact ⟨x, b, c, nb.2 (.inl d), f⟩
        · exact ⟨X, a.val, b, nb.2 (.inr ⟨rfl, rfl⟩), by omega, by omega, by unfold mark; omega⟩
      · rintro ⟨x, b, c, d, f1, f2, f3⟩
        rcases nb.1 d with d | ⟨rfl, rfl⟩
        · exact .inl ⟨x, b, c, d, f1, f2, f3⟩
        · exact .inr ⟨c, by omega, by omega, by unfold mark at f3; omega⟩
    · simp only [b2, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (show slot.val < u3.val.length by omega)]
      split
      · exact ⟨fun _ => ⟨X, a.val, nb.2 (.inr ⟨rfl, rfl⟩), by omega⟩, fun _ => rfl⟩
      · rw [p3 i hi]
        exact ⟨fun ⟨x, b, c, d⟩ => ⟨x, b, nb.2 (.inl c), d⟩, fun ⟨x, b, c, d⟩ => (nb.1 c).elim (fun c => ⟨x, b, c, d⟩) fun ⟨c1, c2⟩ => by subst c1 c2; omega⟩
  · rintro it it' ⟨u1, u2, u3⟩ nx p
    simp only [layout.Layout.fours_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have eb : Before L (X + 1) 0 = Before L X size.val := by
      funext x a; refine propext ?_; unfold Before
      by_cases c : x = X
      · subst c; omega
      · omega
    exact (spec_ok _).2 ⟨_, rfl, by unfold Seated at p ⊢; rw [eb]; exact p⟩

theorem all_seats (units : alloc.vec.Vec (Std.Array Usize 2#usize)) (hu : twos units.val = L.units) (coins pairs n : Usize) (hc : coins.val = L.coins) (hp : pairs.val = L.pairs)
    (hn : n.val = L.coins * L.units.length) (v1 v2 taken) (h0 : Seated L 0 0 (v1, v2, taken)) :
    layout.Layout.fours_loop0 ⟨0#usize, n⟩ l.per_block l.blocks l.groups l.chain l.index l.tree l.class l.asked l.masks v1 l.samples v2 l.last units coins taken pairs
      ⦃ r => Seated L (L.coins * L.units.length) 0 r ⦄ := by
  have := big w; have := degree_val; have z := sizes h; have pp := pairs_le h
  have lu : units.val.length = L.units.length := by rw [← hu]; simp [twos]
  have bn : L.coins * L.units.length ≤ 65536 * 24 := Nat.mul_le_mul (by omega) (by omega)
  unfold layout.Layout.fours_loop0
  refine index_loop _ (fun X r => Seated L X 0 r) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro x it it' ⟨u1, u2, u3⟩ hx nx p
    have hx : x.val < L.coins * L.units.length := by omega
    have ow := owner_of h hx
    simp only [layout.Layout.fours_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i8, h8⟩
    refine spec_bind (Pₘ := fun (y : Usize × Usize × Usize × Usize) => y.1.val = (L.owner x.val).1 ∧ y.2.1.val = (L.owner x.val).2 ∧ y.2.2.1.val = (L.seat x.val).1 ∧
      y.2.2.2.val = (L.seat x.val).2) ?_ fun ⟨k, u, at', first⟩ ⟨g1, g2, g3, g4⟩ => ?_
    · unfold owner seat
      split
      · have c : x.val < 2 * L.coins := by scalar_tac
        step as ⟨a, ha⟩; step as ⟨b, hb⟩
        simp [c, ha, hb, hc]
      · have c : ¬ x.val < 2 * L.coins := by scalar_tac
        step as ⟨a1, k1⟩; step as ⟨y, k2⟩; step as ⟨a3, k3⟩; step as ⟨a4, k4⟩
        have := Nat.mod_lt y.val pp.1
        step as ⟨a5, k5⟩; step as ⟨a6, k6⟩; step as ⟨a7, k7⟩; step as ⟨a8, k8⟩; step as ⟨a9, k9⟩; step as ⟨a10, k10⟩
        have ey : y.val = x.val - 2 * L.coins := by omega
        simp only [c, if_false]
        exact ⟨by rw [k3, ey, hp], by rw [k5, k4, ey, hp], by omega, by omega⟩
    dsimp only at g1 g2 g3 g4 ⊢
    step as ⟨four, hf⟩
    step as ⟨a, ha⟩
    step as ⟨source, hs⟩
    step as ⟨size, hz⟩
    have eu : L.units[(L.owner x.val).2]! = (source.val, size.val) := by
      rw [← hu, ← g2, twos, getElem!_pos _ _ (by simp; omega), List.getElem_map, ← ha, hs, hz]; simp
    refine spec_bind (seats_spec w s h x.val hx k at' first four source size u1 u2 u3 ⟨⟨g1, g3, g4⟩, by scalar_tac, by rw [eu], by rw [Layout.size, eu]⟩ p)
      fun ⟨r1, r2, r3⟩ q => (spec_ok _).2 ⟨_, rfl, q⟩
  · rintro it it' ⟨u1, u2, u3⟩ nx p
    simp only [layout.Layout.fours_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ p⟩

omit s in
theorem numbers_spec (v : alloc.vec.Vec Usize) (next : Usize) (hn : next.val = L.samples) (lv : v.val.length = 16 * L.fours)
    (hv : ∀ i < 16 * L.fours, v.val[i]!.val ≠ Usize.max ↔ L.Crossed (within i)) :
    layout.Layout.fours_loop1 ⟨0#usize, v.len⟩ v next ⦃ r => nats r.val = (List.range (16 * L.fours)).map fun x =>
      if L.Crossed (within x) then L.products.idxOf (within x) else Usize.max ⦄ := by
  have := big w; have := none_val; have vl := values_le h
  let below (k : ℕ) := (((List.range k).map within).filter L.Crossed).length
  have le (k) : below k ≤ k := (List.length_filter_le ..).trans (by simp)
  have idx (k) (hk : k < 16 * L.fours) (c : L.Crossed (within k)) : L.products.idxOf (within k) = L.samples + below k := by
    have split : List.range (16 * L.fours) = List.range k ++ k :: List.range' (k + 1) (16 * L.fours - (k + 1)) := by
      rw [List.range_eq_range', List.range_eq_range', ← List.range'_succ, show 16 * L.fours = k + (16 * L.fours - (k + 1) + 1) by omega, ← List.range'_append_1]
      congr 2 <;> omega
    have n1 : within k ∉ (List.range L.samples).map fun j => (j, j) := fun m => by
      obtain ⟨j, -, e⟩ := List.mem_map.1 m
      have := (crossed_lt h c).1; rw [← e] at this; omega
    have n2 : within k ∉ ((List.range k).map within).filter L.Crossed := fun m => by
      obtain ⟨j, hj, e⟩ := List.mem_map.1 (List.mem_filter.1 m).1
      have := List.mem_range.1 hj
      simp only [within, Prod.mk.injEq] at e; omega
    rw [products, List.idxOf_append_of_notMem n1, split, List.map_append, List.filter_append, List.idxOf_append_of_notMem n2, List.map_cons,
      List.filter_cons_of_pos (by simpa using c), List.idxOf_cons_self]
    simp [below]
  unfold layout.Layout.fours_loop1
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × Usize) => s.2.val = L.samples + below k ∧ s.1.val.length = 16 * L.fours ∧ ∀ i < 16 * L.fours,
    s.1.val[i]!.val = if i < k then (if L.Crossed (within i) then L.products.idxOf (within i) else Usize.max) else v.val[i]!.val) _ _ _ _ (by simp)
    ⟨by simp [below, hn], lv, by simp⟩ ?_ ?_
  · rintro x it it' ⟨u, m⟩ hx nx ⟨em, lu, p⟩
    dsimp only at em lu p
    have hx : x.val < 16 * L.fours := by rw [← lv]; simpa using hx
    have sb : below (x.val + 1) = below x.val + if L.Crossed (within x.val) then 1 else 0 := by
      simp only [below, List.range_succ, List.map_append, List.filter_append, List.length_append]
      split <;> simp [*]
    have := le x.val
    simp only [layout.Layout.fours_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have ei : i.val = v.val[x.val]!.val := by rw [hi, ← getElem!_pos u.val x.val (by omega), p _ hx, if_neg (by omega)]
    split
    · rename_i c
      have c : L.Crossed (within x.val) := (hv _ hx).1 (by rw [← ei]; intro e; simp at c; exact c (by scalar_tac))
      step as ⟨m1, h1⟩
      step as ⟨y, back, _, hb⟩
      refine ⟨_, rfl, by dsimp only; rw [sb, if_pos c]; omega, by simp [hb, lu], fun j hj => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (show x.val < u.val.length by omega)]
      split
      · subst j; rw [if_pos (by omega), if_pos c, idx _ hx c, em]
      · rw [p j hj]; by_cases d : j < x.val
        · rw [if_pos d, if_pos (show j < x.val + 1 by omega)]
        · rw [if_neg d, if_neg (show ¬ j < x.val + 1 by omega)]
    · rename_i c
      have e : i.val = Usize.max := by simp at c; rw [c]; assumption
      have c : ¬ L.Crossed (within x.val) := fun d => (hv _ hx).2 d (ei ▸ e)
      refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [sb, if_neg c]; omega, lu, fun j hj => ?_⟩
      dsimp only
      rw [p j hj]
      by_cases d : j < x.val
      · rw [if_pos d, if_pos (show j < x.val + 1 by omega)]
      · by_cases d' : j = x.val
        · subst d'; rw [if_neg d, if_pos (by omega), if_neg c, ← ei, e]
        · rw [if_neg d, if_neg (show ¬ j < x.val + 1 by omega)]
  · rintro it it' ⟨u, m⟩ nx ⟨-, lu, p⟩
    simp only [layout.Layout.fours_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simpa using lu) fun i h1 h2 => ?_⟩
    have hi : i < 16 * L.fours := by simpa using h2
    have := p i hi
    dsimp only at this lu
    rw [if_pos (by simp; omega), getElem!_pos _ _ (by omega)] at this
    simp [nats, this]

theorem values_raw : l.values ⦃ r => r.val = L.values ⦄ := by
  have := big w; have z := sizes h; have := lanes_val; have := link_val
  have eg : L.groups = l.groups.val := by rw [s.1]
  have eb : L.blocks = l.blocks.val := by rw [s.1]
  have := h.2.2.2.1
  unfold layout.Layout.values
  step with coins_raw w s h as ⟨c, hc⟩
  step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
  have e : L.value i2.val i3.val = L.values := by rw [value, values, h2, h3, hc, h1]; simp [*]
  exact spec_mono (value_raw w s h i2 i3 (by omega)) fun r hr => hr.trans e

theorem fours_spec (hs : l.samples.val = L.samples) (n : Usize) (hn : n.val = L.fours) : l.fours n ⦃ r => ∃ v x, r.2 = { l with slots := v, crosses := x } ∧
    r.1.val = ((List.range (256 * L.samples)).map fun i => decide (i ∈ L.placed.map (·.2))) ∧
    nats v.val = ((List.range L.values).map fun i => (L.placed.lookup i).getD Usize.max) ∧
    nats x.val = (List.range (16 * L.fours)).map fun x => if L.Crossed (within x) then L.products.idxOf (within x) else Usize.max ⦄ := by
  have := big w; have := degree_val; have := none_val; have z := sizes h; have pp := pairs_le h; have vl := values_le h
  have bn : L.coins * L.units.length ≤ 65536 * 24 := Nat.mul_le_mul (by omega) (by omega)
  unfold layout.Layout.fours
  step with units_raw w l L (by rw [s.1]) (by rw [s.1]) (by rw [s.1]) ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩ h.2.2.2.2.2.2.1 as ⟨units, hu⟩
  have lu : units.val.length = L.units.length := by rw [← hu]; simp [twos]
  step with coins_raw w s h as ⟨coins, hc⟩
  step as ⟨i, hi⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ i rfl) fun taken ⟨et, lt⟩ => ?_
  step with values_raw w s h as ⟨i1, h1⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ i1 rfl) fun v ⟨ev, lv⟩ => ?_
  step as ⟨i2, h2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ i2 rfl) fun v1 ⟨ev1, lv1⟩ => ?_
  step as ⟨pairs, hp⟩
  have : coins.val * units.val.length ≤ 65536 * 24 := by rw [hc, lu]; exact bn
  step as ⟨i5, h5⟩
  have nb {x a} : ¬ Before L 0 0 x a := by unfold Before; omega
  refine spec_bind (all_seats w s h units hu coins pairs i5 hc (by scalar_tac) (by simp [h5, hc, lu]) v v1 taken
    ⟨⟨by simp [ev, h1], fun j hj => ⟨fun _ _ c => (nb c).elim, fun _ => by simp [*]⟩⟩, ⟨by simp [ev1, h2, hn], fun j hj => by simp [ev1, h2, hn, hj, nb, none_val]⟩,
      by simp [et, hi, hs, degree_val], fun j hj => by simp [et, hi, hs, degree_val, hj, nb]⟩) fun ⟨v2, v3, t1⟩ ⟨⟨l1, p1⟩, ⟨l2, p2⟩, l3, p3⟩ => ?_
  dsimp only at l1 p1 l2 p2 l3 p3 ⊢
  have bf {x a} : Before L (L.coins * L.units.length) 0 x a ↔ x < L.coins * L.units.length ∧ a < L.size x := by unfold Before; omega
  refine spec_bind (numbers_spec w h v3 l.samples hs l2 fun j hj => (p2 j hj).trans ⟨fun ⟨x, a, b, c, ab, hb, e⟩ => ?_, fun ⟨x, hx, a, b, ab, hb, e⟩ => ?_⟩) fun v4 h4 =>
    (spec_ok _).2 ⟨v2, v4, rfl, List.ext_getElem (by simp [l3]) fun j g1 g2 => ?_, List.ext_getElem (by simp [l1]) fun j g1 g2 => ?_, h4⟩
  · have := seat_of h (bf.1 c).1 hb
    exact ⟨x, (bf.1 c).1, a, b, ab, hb, by unfold mark at e; unfold within sample; congr 1 <;> omega⟩
  · have := seat_of h hx hb
    simp only [within, sample, Prod.mk.injEq] at e
    exact ⟨x, a, b, bf.2 ⟨hx, by omega⟩, ab, hb, by unfold mark; omega⟩
  · have hj : j < 256 * L.samples := by simpa using g2
    have := p3 j hj
    rw [getElem!_pos t1.val j (by omega)] at this
    rw [List.getElem_map, List.getElem_range, Bool.eq_iff_iff, this, decide_eq_true_eq, List.mem_map]
    exact ⟨fun ⟨x, a, c, e⟩ => ⟨_, mem_placed.2 ⟨x, (bf.1 c).1, a, (bf.1 c).2, rfl⟩, e.symm⟩, fun ⟨y, m, e⟩ => by
      obtain ⟨x, hx, a, ha, rfl⟩ := mem_placed.1 m; exact ⟨x, a, bf.2 ⟨hx, ha⟩, e.symm⟩⟩
  · have hj : j < L.values := by simpa using g2
    have e0 : (nats v2.val)[j] = v2.val[j]!.val := by simp [nats, l1, hj]
    rw [e0, List.getElem_map, List.getElem_range]
    by_cases c : ∃ y ∈ L.placed, y.1 = j
    · obtain ⟨y, m, rfl⟩ := c
      rw [lookup_mem (keys_nodup h) y m]
      obtain ⟨x, hx, a, ha, rfl⟩ := mem_placed.1 m
      exact (p1 _ hj).1 x a (bf.2 ⟨hx, ha⟩) rfl
    · rw [(p1 j hj).2 fun x a d e => c ⟨_, mem_placed.2 ⟨x, (bf.1 d).1, a, (bf.1 d).2, rfl⟩, e.symm⟩, List.lookup_eq_none_iff.2 fun y m => by
        simpa using fun e => c ⟨y, m, e.symm⟩]
      rfl

end Refine.GlazeLevers.Lay
