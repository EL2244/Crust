import NistP.Small.Aeneas.Glue.Comb
import NistP.Small.Aeneas.Writers.Other
/-! # The tables of another method -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

abbrev Kit.swap (K : Kit C) : Kit C := { K with D := K.D.swap }

def fineWindows (D : Dump) : Prop := let g := D.chain.tables; let z := 32 / g
  2 < D.combs.length ∧ (D.comb 4).at' = (List.range (g + 1)).map (· * (z * D.form.entry)) ∧ (D.comb 4).shape.count = g ∧ g ∈ [1, 2, 4] ∧ D.extra.length = 27 ∧ D.tabling ≠ [] ∧
  (D.tabled ≤ 10000 ∧ ∀ j < 32, inside D (D.tabled + j) ∧ inside D (D.tabled + 32 + j)) ∧ D.form.entry ≤ 22 ∧ D.form.entry = 2 * D.form.limbs ∧ 0 < D.form.limbs ∧ D.form.bits < 1000 ∧
  (if g = 1 then (D.comb 2).at' = (D.comb 4).at' else Expect.windowPlaces D.consts = (List.range 32).map fun p => (p % g, z - 1 - p / g)) ∧
  (∀ m < g, ∀ h < 2, ∀ c ∈ D.form.half ((D.comb 4).at'.getD m 0) z h, c < Seam.words D 4) ∧ ∀ i < 3, D.consts.extra i = Shadow.value ((D.extra.drop (9 * i)).take 9)
instance (D) : Decidable (fineWindows D) := by unfold fineWindows; dsimp only; infer_instance
omit [Routines] in
theorem swap_comb {D : Dump} (h : 2 < D.combs.length) : D.swap.comb 2 = D.comb 4 := by simp [Dump.swap, Dump.comb, h]

omit [Routines] in
theorem new_tables (m bits : Usize) (h : 0 < m.val ∧ m.val ≤ 10) (hb : bits.val < 1000) : windows.Windows.new m bits ⦃ w => w.tables.val = (Chain.all.getD (m.val - 1) default).tables ⦄ := by
  have all : ∀ m < 10, chains.CHAINS.val[m]!.val[0]!.val = (Chain.all.getD m default).tables ∧ chains.CHAINS.val[m]!.val[1]!.val ∈ [(4 : ℤ), 5, 6] ∧ (Chain.all.getD m default).tables ∈ [1, 2, 4] := by
    unfold chains.CHAINS; decide +kernel
  obtain ⟨a, b, c⟩ := all (m.val - 1) (by omega)
  unfold windows.Windows.new windows.TABLES windows.TEETH
  step as ⟨i, ei⟩; step as ⟨ch, ec⟩; step as ⟨x, ex⟩
  have ec : ch = chains.CHAINS.val[m.val - 1]! := by rw [getElem!_pos _ _ (by simp; omega)]; simp [ec, ei]
  have vx : x.val = (Chain.all.getD (m.val - 1) default).tables := by rw [← a, ← ec, ex]; simp
  have tx := Shadow.hcast_val x (by omega)
  simp only [lift, bind_tc_ok]
  step as ⟨j, ej⟩; step as ⟨y, ey⟩
  have vy : y.val ∈ [(4 : ℤ), 5, 6] := by rw [← ec] at b; simpa [ey, ej] using b
  have ty := Shadow.hcast_val y (by simp at vy; omega)
  generalize IScalar.hcast .Usize x = t at *
  generalize IScalar.hcast .Usize y = u at *
  have : t.val ∈ [1, 2, 4] ∧ u.val ∈ [4, 5, 6] ∧ t.val = (Chain.all.getD (m.val - 1) default).tables := by simp at *; omega
  obtain ⟨t1, u1, t2⟩ := this
  have pr : 0 < t.val * u.val ∧ t.val * u.val ≤ 24 := by simp at t1 u1; rcases t1 with e | e | e <;> rw [e] <;> omega
  step as ⟨k, ek⟩
  refine spec_bind (div_ceil_spec bits k (by omega)) fun cl hcl => ?_
  have : cl.val < 1100 := by rw [hcl]; exact (Nat.div_le_self ..).trans_lt (by omega)
  have : u.val * cl.val ≤ 6 * 1100 := Nat.mul_le_mul (by simp at u1; omega) (by omega)
  refine spec_bind (Pₘ := fun _ => True) (by simp at u1; split <;> step*) fun _ _ => ?_
  split <;> step*

theorem windows_tables (g : K.Good) (f : Fine K) (fo : fineOnce K.D) (fw : fineWindows K.D) (z : K.D.method ≠ 0) {s} (hs : Shaped K.D 2 1 s) (m) (t : Slice U64) (w : 32 * K.D.form.entry ≤ t.length)
    {x : windows.Windows} (hx : x.tables.val = K.D.chain.tables) {made : Usize} (hm : made.val = K.D.tabled) {l : List (C.F × C.F)} (len : l.length = 32)
    (h : ∀ j (hj : j < 32), El K m K.D.form.entryClass (K.D.tabled + j) l[j].1 ∧ El K m K.D.form.entryClass (K.D.tabled + 32 + j) l[j].2) :
    windows.Field.write_windows K.f m x s t made ⦃ t' => Done K.swap 2 t.val ((Expect.windowPlaces K.D.consts).zip l) t'.val ⦄ := by
  obtain ⟨sw, ats, cnt, g3, -, -, room, e22, e2, lp, -, pl, -⟩ := fw
  have en := f.entry
  replace sw : K.swap.D.comb 2 = K.D.comb 4 := swap_comb sw
  have wd : Seam.words K.swap.D 2 = 32 * K.D.form.entry := by
    rw [Seam.words, sw, ats]; simp at g3; rcases g3 with e | e | e <;> simp [e, List.range_succ] <;> omega
  unfold windows.Field.write_windows
  split <;> rename_i one
  · have one : K.D.chain.tables = 1 := by rw [← hx, one]; rfl
    rw [if_pos one] at pl
    have a : (K.swap.D.comb 2).at' = (K.D.comb 2).at' := by rw [sw, pl]
    have c : (K.swap.D.comb 2).shape.count = (K.D.comb 2).shape.count := by rw [sw, cnt, one, fo.1]
    have w2 : Seam.words K.swap.D 2 = Seam.words K.D 2 := by rw [Seam.words, a]; rfl
    have sz : Seam.size K.swap.D 2 = Seam.size K.D 2 := by funext k; rw [Seam.size, a]; rfl
    refine spec_mono (once_tables g f fo hs m t (by rw [← w2, wd]; exact w) hm room len.ge h) fun t' d => ?_
    have p : Seam.places K.swap.D 2 = Seam.places K.D 2 := by simp only [Seam.places, c, sz, true_or, if_true]
    have e : Seam.entry K.swap.D K.split 2 = Seam.entry K.D K.split 2 := by funext u q; simp only [Seam.entry, Seam.cells, a, sz]; rfl
    rw [Expect.windowPlaces, if_pos (show K.D.consts.chain.tables = 1 from one)]
    simpa only [Done, w2, p, e, Expect.places, if_true] using d
  have one : K.D.chain.tables ≠ 1 := fun e => one (UScalar.eq_of_val_eq (hx.trans e))
  rw [if_neg one] at pl
  generalize hg : K.D.chain.tables = G at *
  have g2 : G = 2 ∨ G = 4 := by simp at g3; omega
  have : x.tables.val ≠ 0 := by omega
  step as ⟨size, hz⟩
  rw [hx] at hz
  have at' (k) (hk : k ≤ G) : (K.swap.D.comb 2).at'.getD k 0 = k * (size.val * K.D.form.entry) := by rw [sw, ats, hz]; simp [Nat.lt_succ_of_le hk]
  have sz (k) (hk : k < G) : Seam.size K.swap.D 2 k = size.val := by
    rw [Seam.size, at' _ hk, at' _ hk.le, Nat.succ_mul, Nat.add_sub_cancel_left]; exact Nat.mul_div_cancel _ (show 0 < K.D.form.entry by omega)
  let Z (k : ℕ) : Entry C := ((ends k % G, size.val - 1 - ends k / G), l.getD (ends k) (0, 0))
  have fresh : ∀ G ∈ [2, 4], ∀ k < 32, ∀ j < k, (ends j % G, 32 / G - 1 - ends j / G) ≠ (ends k % G, 32 / G - 1 - ends k / G) := by decide +kernel
  unfold windows.Field.write_windows_loop
  refine loop.spec_decr_nat (fun x => 32 - x.1.start.val) (fun x => x.1.end = 32#usize ∧ x.1.start.val ≤ 32 ∧ Done K.swap 2 t.val ((List.range x.1.start.val).map Z) x.2.val) _ _ _ ?_
    ⟨rfl, by simp, rfl, rfl, by simp⟩
  rintro ⟨it, u⟩ ⟨e, le, d⟩
  dsimp only at e le d ⊢
  unfold windows.Field.write_windows_loop.body
  by_cases c : it.start.val < it.end.val
  · have lt : it.start.val < 32 := by simpa [e] using c
    have ul := d.1
    step as ⟨o, it', ho, he⟩
    obtain ⟨rfl, hi⟩ : o = some it.start ∧ it'.start.val = it.start.val + 1 := by simpa [c] using ho
    refine spec_bind (Pₘ := fun z : Usize => z.val = ends it.start.val) (by unfold ends comb.from_ends; step; split <;> step* <;> split <;> scalar_tac) fun p hp => ?_
    have p32 : p.val < 32 := hp ▸ (ends_at.1 _ lt).1
    have s16 : size.val * G = 32 ∧ size.val ≤ 16 ∧ p.val / G < size.val ∧ p.val % G < G := by rcases g2 with rfl | rfl <;> omega
    step as ⟨i1, h1⟩
    rw [hx] at h1
    have : i1.val * size.val ≤ 4 * 16 := Nat.mul_le_mul (by omega) s16.2.1
    step as ⟨i2, h2⟩
    have : i2.val * K.f.entry.val ≤ 64 * 22 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, h3⟩
    have off : i3.val = (K.swap.D.comb 2).at'.getD i1.val 0 := by rw [at' _ (by omega), h3, h2, en, mul_assoc]
    have ol : i3.val ≤ Seam.words K.swap.D 2 := by
      rw [wd, h3, h2, en, ← s16.1]; exact Nat.mul_le_mul_right _ (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
    have : i3.val ≤ u.length := by simp only [Slice.length] at *; omega
    step as ⟨s1, back, e1, _, hb⟩
    have := room.1
    step as ⟨a, ha⟩; unfold comb.run; simp only [bind_tc_ok]
    step as ⟨b0, hb0⟩; step as ⟨b, hb1⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    rw [hx] at h8
    step as ⟨q, hq⟩
    obtain ⟨hu, hv⟩ := h p.val p32
    have q32 : q.val < Seam.size K.swap.D 2 i1.val := by rw [sz _ (by omega)]; omega
    have item : Z it.start.val = ((i1.val, q.val), l[p.val].1, l[p.val].2) := by simp only [Z, ← hp, h1, hq, h7, h8]; rw [List.getD_eq_getElem _ _ (len ▸ p32)]
    refine spec_bind (lay_step (K := K.swap) (g.wide z) (i := 2) (u := l[p.val].1) (v := l[p.val].2) (by decide) d (wd ▸ w) (k := i1.val) (by rw [sw, ats]; simp; omega) (e := q) (x := ⟨a, 1#usize⟩) (n := ⟨b, 1#usize⟩) q32 (sz _ (by omega)).symm rfl rfl
      (inside_of (by rw [ha, hm]; exact (room.2 _ p32).1)) (inside_of (by rw [hb1, hb0, hm]; exact (room.2 _ p32).2)) (off ▸ ol)
      (fun _ hz' y => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz'
        exact absurd (y.trans (congrArg (·.1) item).symm) (by simpa only [Z, hz] using fresh G (by simp; omega) _ lt j (List.mem_range.1 hj)))
      (off ▸ e1) (by rw [ha, hm]; exact hu) (by rw [hb1, hb0, hm]; exact hv)) fun s2 ⟨l2, _, d2⟩ => (spec_ok _).2 ⟨he.trans e, by dsimp only; omega, ?_, by dsimp only; omega⟩
    dsimp only
    rw [hi, List.range_succ, List.map_append, List.map_singleton, item, hb, setSlice_tail _ _ (by rw [show s2.val.length = s1.val.length from l2, e1, List.length_drop]), off]
    exact d2 fun _ => Seam.mem_places (by rw [sw, cnt]; omega) q32
  · step*
    refine ⟨d.1, d.2.1, fun x hx => d.2.2 x ?_⟩
    rw [pl] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have j32 : j < 32 := by simp at hj; omega
    obtain ⟨k, hk, rfl⟩ := ends_at.2 j j32
    exact List.mem_map.2 ⟨k, List.mem_range.2 (by scalar_tac), by simp [Z, hz, j32, len]⟩

omit [Routines] in
theorem given_windows (ly : Lays C K.D.swap K.X K.f K.split) (fw : fineWindows K.D) {pl : List (ℕ × ℕ)} {l : List (C.F × C.F)} (len : l.length = pl.length)
    (all : ∀ m < K.D.chain.tables, ∀ e < 32 / K.D.chain.tables, (m, e) ∈ pl) {t0 tb : List U64} (w : 32 * K.D.form.entry ≤ t0.length) (d : Done K.swap 2 t0 (pl.zip l) tb) {ι}
    (ds : Describes K.D.chain.tables ι (laidOut pl K.D.chain.tables (32 / K.D.chain.tables) l)) : Given K ι 4 tb := by
  obtain ⟨sw, ats, cnt, g3, -, -, -, -, e2, lp, -, -, ins, -⟩ := fw
  replace sw : K.D.swap.comb 2 = K.D.comb 4 := swap_comb sw
  generalize K.D.chain.tables = G at *
  have at' (k) (hk : k ≤ G) : (K.D.comb 4).at'.getD k 0 = k * (32 / G * K.D.form.entry) := by rw [ats]; simp [Nat.lt_succ_of_le hk]
  have wd : Seam.words K.D 4 = 32 * K.D.form.entry := by
    rw [Seam.words, ats]; simp at g3; rcases g3 with e | e | e <;> simp [e, List.range_succ] <;> omega
  have room : Seam.words K.D 4 ≤ tb.length := by rw [wd, d.1]; exact w
  refine ⟨room, fun pre rest pos e => tablesGiven_holds fun m hm j hj => ?_⟩
  have hm : m < G := by simpa [ats] using hm
  have z0 : 0 < 32 / G := by simp at g3; rcases g3 with rfl | rfl | rfl <;> decide
  have sz : Seam.size K.D.swap 2 m = 32 / G := by
    rw [Seam.size, sw, at' _ hm, at' _ hm.le, Nat.succ_mul, Nat.add_sub_cancel_left]; exact Nat.mul_div_cancel _ (show 0 < K.D.form.entry by omega)
  have len' : ((wl tb).take (Seam.words K.D 4)).length = Seam.words K.D 4 := by simpa [wl] using room
  intro size
  have es : size = 32 / G := by
    show (_ - _) / 2 / _ = _
    rw [at' _ hm, at' _ hm.le, Nat.succ_mul, Nat.add_sub_cancel_left, e2, Nat.div_div_eq_div_mul]; exact Nat.mul_div_cancel _ (by omega)
  have z3 := ins m hm j hj
  rw [es, half_shift, words_mid _ _ _ e (by rwa [len']), Format.has, if_neg z0.ne',
    show words (List.take _ _) _ = words (wl tb) _ from List.map_congr_left fun c hc => by simp [List.getD_eq_getElem?_getD, List.getElem?_take, z3 c hc]]
  have one (e) (he : e < 32 / G) := d.2.2 ((m, e), l.getD (pl.idxOf (m, e)) (0, 0)) (by
    have lt := List.idxOf_lt_length_of_mem (all m hm e he)
    exact List.mem_iff_getElem.2 ⟨pl.idxOf (m, e), by simp [lt, len], by simp [len, lt]⟩)
  have H := fun (v : List ℕ) => ly.halves 2 (by simp) m j (wl tb) v
  rw [sz, sw] at H
  have row : (laidOut pl G (32 / G) l).getD m [] = (List.range (32 / G)).map fun e => l.getD (pl.idxOf (m, e)) (0, 0) := by simp [laidOut, hm]
  obtain ⟨d0, d1⟩ := ds m hm
  rw [row] at d0 d1
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [Nat.add_zero, d0]
    refine H _ (fun e he => (one e (by simpa using he)).1 0 (by decide)) (by simp) fun e he => ?_
    have he : e < 32 / G := by simpa using he
    simpa [he] using (one e he).2.1
  · rw [show 100 + 2 * m + 1 = 101 + 2 * m by omega, d1]
    refine H _ (fun e he => (one e (by simpa using he)).1 1 (by decide)) (by simp) fun e he => ?_
    have he : e < 32 / G := by simpa using he
    simpa [he] using (one e he).2.2

theorem window_run (g : K.Good) (z : K.D.method ≠ 0) (t3 : K.D.has 3 = false) {prog : Slice U64} (hp : K.D.tabling <+: nl prog.val) {m} (tb) {a b out : Slice U8} (ho : out.val = []) (hc : Constant K.D m K.free) (hb : Both K m)
    (hf : 0 < slotOf m 19 ∧ slotOf m 19 < C.p) {P : C.Point} (hP : P ≠ 0) {σ η t H} (pl : InPlane K m σ η t H) (en : Opened K.D.consts P σ η t H) :
    system.Field.run K.f prog m tb (a, b) out ⦃ y => Constant K.D y.2.1 K.free ∧ ∃ (Z : C.F) (l : List (C.F × C.F)), Z ≠ 0 ∧
      List.Forall₂ (fun x q => Over Z (K.D.consts.chain.entry P x.1 x.2) q) (Expect.windowPlaces K.D.consts) l ∧ El K y.2.1 1 10 (Z ^ 2) ∧ El K y.2.1 1 11 (Z ^ 3) ∧
      ∃ len : l.length = 32, ∀ j (hj : j < 32), El K y.2.1 K.D.form.entryClass (K.D.tabled + j) l[j].1 ∧ El K y.2.1 K.D.form.entryClass (K.D.tabled + 32 + j) l[j].2 ⦄ := by
  let ι := laid [(40, [σ.val]), (41, [η.val]), (42, [t.val]), (43, [H.val])] fun _ => [slotOf m 19]
  have fa : Factor C ι 2 := fun _ => ⟨_, rfl, hf⟩
  have zz : ¬ K.D.consts.method = 0 := z
  have me : Meets C K.D.consts ι 17 := fun h => by
    obtain ⟨_, _, _, _, e⟩ := (if_neg zz).mp (h []) P _ _ _ _ hP en ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fa
    cases e
  refine spec_mono (run_items (i := 17) (g.obeys.runs 17 (by unfold Dump.count; split_ifs <;> simp_all)) (kp := Dump.both) (bef := Dump.both ++ K.D.plane ++ [.number 2])
    (aft := (List.range 32).flatMap (fun j => [Dump.Item.element (K.D.tabled + j) K.D.form.entryClass 0, .element (K.D.tabled + 32 + j) K.D.form.entryClass 0]) ++ Dump.scale.drop 2) (cmb := none) (n0 := 0) (n1 := 0) (no := 0) (sec := false) (by simp only [Dump.run, Dump.plain, z, if_false]; try rfl) hp ι hc
    (by by_cases c : K.D.windows = 0 <;> simpa [c, Dump.both, Dump.plane, In, ι, laid, List.lookup, Both, InPlane, and_assoc, -CharP.cast_eq_zero] using And.intro hb pl) nofun (.inl rfl) (.inl rfl) (by simp [ho]) (.inl me)
    (zero_high (by decide)) (by simp) id (fun _ _ _ _ => rfl) fun _ => id) fun y ⟨l, s, k, v, _⟩ => ⟨k rfl, ?_⟩
  obtain ⟨v, o, e⟩ := v me
  obtain ⟨Z, l', z0, hl, e⟩ := (if_neg zz).mp e P _ _ _ _ hP en ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fa
  rw [List.length_eq_zero_iff.1 (show y.2.2.val.length = 0 by simpa [ho] using l)] at e
  have len : l'.length = 32 := hl.length_eq.symm.trans ((g.ok.of false).places z).1
  obtain rfl : v = listed l' ++ [[(Z ^ 2).val], [(Z ^ 3).val]] := (List.cons.inj e).2.trans (by simp [listed])
  obtain ⟨x, _, _, e1, h1, _, _, rfl, h2, -⟩ := out_pairs (List.range _) l' (len.trans List.length_range.symm) o
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e1, e2, -⟩ := e1
  refine ⟨Z, _, z0, hl, ZMod.val_injective _ e1 ▸ h1, ZMod.val_injective _ e2 ▸ h2, len, fun j hj => ?_⟩
  simpa using x.get (i := j) (by simpa using hj) (len ▸ hj)

end NistP.Small.Aeneas
