import Refine.OutsideTables.Proof.Draw.Adds
/-! # One slot -/
noncomputable section
namespace Refine.OutsideTables.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P Fp room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Roots (sget vget vmut vget' vmut' rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Refine.Frazil (Source Seeded Serves IsModulus WeighsG residues planes inSlot deg ringBits)
open Refine.Frazil.Draw (nth Near WordsAt Ahead inP wadd64 wmul64 wadd128 wmul128 nats_ext map_at sset)
open Refine.Frazil.Draw.Add (nth_eq nth_get nth_lt nth_set nth_take nth_drop from_mut slice_to)
open Refine.Frazil.Sources (D whole)
open Refine.Frazil.Draw (Keeps inSlot_iff coords_of)
variable {σ : Source} {p : Profile} {o : Order}

def here (p : Profile) (o : Order) (s : ℕ) : ℕ := inSlot p.inner (count o 0) s
def kits (p : Profile) (o : Order) : ℕ := count o 1 / slots p
def slotRuns (p : Profile) (o : Order) (s : ℕ) : List (ℕ × ℕ) := ((List.range (here p o s)).map fun i => (64 * (slots p * i + s), 64)) ++
  (List.range (kits p o)).map fun i => (kitAt (slots p * i + s), each p / 2)
/-- Slot s after a sets. -/
structure InSlot (σ : Source) (p : Profile) (o : Order) (s a : ℕ) (x : draw.Slot) : Prop where
  ring : WeighsG σ.keys s x.ring
  here : x.here.val = here p o s
  runs : runsOf x.runs.val = slotRuns p o s
  tried : Tried σ p s x.here.val (fun _ => a) x.planes.val x.long.val
  kitted : Kitted σ p s (kits p o) (fun _ => a) x.sums.val x.scaled.val
  words : x.words.val.length = 128 * x.here.val + each p * kits p o
theorem Good.slots (G : Good σ p) : p.inner.slots.val = slots p := inner_slots G.words G.row
theorem Good.deg (G : Good σ p) : σ.deg = deg p.inner := G.serves.deg
theorem here_iff (G : Good σ p) {s i : ℕ} (hs : s < slots p) : i < here p o s ↔ slots p * i + s < count o 0 := by
  rw [← G.slots] at hs ⊢; exact inSlot_iff hs
theorem counts (G : Good σ p) (f : Fits p o) {s : ℕ} (hs : s < slots p) : here p o s ≤ 128 ∧ kits p o ≤ 512 ∧ slots p * kits p o = count o 1 :=
  ⟨(Frazil.Draw.inSlot_le (G.slots ▸ hs) _).trans f.1, (Nat.div_le_self ..).trans f.2.1, Nat.mul_div_cancel' f.2.2.2.2.1⟩
theorem ahead_map {t : Tape} {l : List U64} {f : ℕ → ℕ} {c : ℕ} {rest} : ∀ {n a i₀}, Ahead t l a (((List.range' i₀ n).map fun i => (f i, c)) ++ rest) →
    (∀ i < n, WordsAt t l (a + 2 * c * i) (f (i₀ + i)) c) ∧ Ahead t l (a + 2 * c * n) rest
  | 0, _, _, h => ⟨by simp, h⟩
  | n + 1, a, i₀, h => by
    rw [List.range'_succ, List.map_cons, List.cons_append] at h
    obtain ⟨q, r⟩ := ahead_map h.2
    refine ⟨fun i hi => ?_, by rwa [Nat.mul_succ, Nat.add_comm (2 * c * n), ← Nat.add_assoc]⟩
    cases i with
    | zero => exact h.1
    | succ i => rw [Nat.mul_succ, Nat.add_comm (2 * c * i), ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm i₀]; exact q i (by omega)
theorem WordsAt.keeps {t : Tape} {l l' : List U64} {n a b c : ℕ} (h : WordsAt t l a b c) (k : Keeps n l' l) (hn : n ≤ a) : WordsAt t l' a b c :=
  ⟨k.1 ▸ h.1, fun j hj => by rw [← h.2 j hj, nth_eq, nth_eq, k.2 _ (by omega)]⟩
theorem runBytes_length (t : Tape) : ∀ runs, (runBytes t runs).length = 16 * blocksIn runs
  | [] => rfl
  | r :: rs => by
    have := runBytes_length t rs
    simp only [runBytes, List.flatMap_cons, List.length_append, blocksIn, List.map_cons, List.sum_cons, Mldsa.read, List.length_ofFn] at this ⊢
    omega
theorem update_lt (g a i : ℕ) : Function.update (fun j => if j < g then a + 1 else a) g (a + 1) i = if i < g + 1 then a + 1 else a := by
  by_cases e : i = g
  · subst e; simp
  · rw [Function.update_of_ne e]; exact if_congr (by omega) rfl rfl

variable [X : Ext] {aes : Cipher}
theorem add_set_spec (R : Standard X aes) (ea : σ.aes = aes) (G : Good σ p) (f : Fits p o) (t : draw.Task) (ht : Ready σ p t) (a s : Usize)
    (ha : a.val < σ.keys.sets.val.length) (hs : s.val < slots p) (x : draw.Slot) (hx : InSlot σ p o s.val a.val x) :
    draw.Task.add_set t a s x ⦃ t' x' => Ready σ p t' ∧ InSlot σ p o s.val (a.val + 1) x' ⦄ := by
  have sz := sizes G.row
  obtain ⟨c1, c2, c3⟩ := counts G f hs
  have H := (Frazil.Sources.hands G.words X.toFrazil.toSeedEngine aes R.cipher σ.keys G.fit).2 _ _ ht.pieces
  obtain ⟨eU, lU⟩ := set_at G.fit ha
  have eh := hx.here
  have e2 : 2 * (each p / 2) = each p := by unfold each; omega
  have e154 : each p ≤ 154 := by unfold each; omega
  have blocks : 2 * blocksIn (slotRuns p o s.val) = 128 * here p o s.val + each p * kits p o := by
    simp only [blocksIn, slotRuns, List.map_append, List.map_map, Function.comp_def, List.sum_append, List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul]
    rw [Nat.mul_add, Nat.mul_left_comm 2 (kits p o), e2]; ring
  have b3 : each p * kits p o ≤ 154 * 512 := Nat.mul_le_mul e154 c2
  unfold draw.Task.add_set
  refine spec_bind H.1 fun sets es => ?_
  rw [sget sets a (by rw [es]; exact ha), es, bind_tc_ok]
  refine spec_bind (hx.ring _ (eU ▸ lU)) fun w hw => ?_
  have l := ht.weights.1
  step as ⟨ws, hws⟩
  refine spec_bind (own_spec (ht.weights.2 s.val ws (by rw [hws]; exact List.getElem?_eq_getElem _)) _ eU lU) fun own ho => ?_
  refine spec_bind ((H.2.2 a ha).1 _ x.words (by
    rw [deref_val, hx.runs]
    refine ⟨fun r hr => ?_, by omega⟩
    rcases List.mem_append.1 hr with h | h <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h <;> have := List.mem_range.1 hi <;>
      have : slots p * i ≤ 9 * 512 := Nat.mul_le_mul (by omega) (by omega)
    · dsimp only; omega
    · simp only [kitAt]; omega) (by rw [deref_val, hx.runs, blocks, hx.words, eh])) fun ⟨pc, v⟩ ⟨op, ev⟩ => ?_
  rw [deref_val, hx.runs] at ev
  have lv : v.val.length = x.words.val.length := by
    have := congrArg List.length ev
    simp only [nats_length, List.length_append, wordsOf, List.length_map, List.length_range, runBytes_length, List.length_drop] at this
    have := hx.words; omega
  have ahead := Frazil.Draw.ahead_of_words (t := σ.tape a.val) (l := v.val) [] _ (by rw [Source.tape, ea]; exact ev)
  rw [slotRuns, List.range_eq_range', List.range_eq_range' (n := kits p o)] at ahead
  obtain ⟨w1, ahead⟩ := ahead_map ahead
  obtain ⟨w2, -⟩ := ahead_map (rest := []) (by simpa using ahead)
  simp only [List.length_nil, Nat.zero_add, e2] at w1 w2
  have ring : InRing σ s.val a.val w := by have := hw.2 32 le_rfl; rwa [eU] at this
  simp only [Std.uncurry_apply_pair]
  have ready : Ready σ p { t with pieces := pc } := ⟨op, ht.weights, ht.big, ht.small, ht.fixed⟩
  refine spec_bind (Pₘ := fun u : draw.Task => Ready σ p u ∧ (0 < x.here.val → Weighed σ p a.val u.weights)) ?_ fun u ⟨hu, uw⟩ => ?_
  · split
    · exact spec_mono (weigh_spec G _ ready ha _ eU) fun r h => ⟨h.1, fun _ => h.2⟩
    · exact (spec_ok _).2 ⟨ready, fun h => absurd h (by scalar_tac)⟩
  unfold draw.Task.add_set_loop0 draw.Task.add_set_loop1
  refine spec_bind (index_loop _ (fun g (y : draw.Task × draw.Slot) => Ready σ p y.1 ∧ y.1.weights = u.weights ∧
      y.2 = { x with words := v, planes := y.2.planes, long := y.2.long } ∧
      Tried σ p s.val x.here.val (fun j => if j < g then a.val + 1 else a.val) y.2.planes.val y.2.long.val)
    (fun y : draw.Task × draw.Slot => Ready σ p y.1 ∧ y.2 = { x with words := v, planes := y.2.planes, long := y.2.long } ∧
      Tried σ p s.val x.here.val (fun _ => a.val + 1) y.2.planes.val y.2.long.val) _ _ _ (by simp)
    ⟨hu, rfl, rfl, hx.tried.congr (by simp)⟩ ?_ ?_) fun ⟨t2, x2⟩ ⟨h2, e2', tried⟩ => ?_
  · rintro g it it' ⟨t1, x1⟩ hg nx ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have eh1 : x1.here = x.here := by rw [h3]
    simp only [draw.Task.add_set_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_attempt_spec G t1 h1 ha (h2 ▸ uw (by omega)) g w ring x1 (eh1 ▸ hg) (by rw [eh1]; omega) (eh1 ▸ h4) (by simp)
      (by rw [h3]; exact w1 g.val (by omega))) fun ⟨t2, x2⟩ ⟨k1, k2, k3, k4⟩ => (spec_ok _).2 ⟨_, rfl, k1, k2.trans h2, by rw [k3, h3], ?_⟩
    exact (eh1 ▸ k4).congr fun i _ => (update_lt ..).symm
  · rintro it it' ⟨t1, x1⟩ nx ⟨h1, -, h3, h4⟩
    simp only [draw.Task.add_set_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h3, h4.congr fun i hi => (if_pos hi).symm⟩
  dsimp only at h2 e2' tried
  have nl : (alloc.vec.Vec.len x2.sums).val = kits p o := by rw [e2']; simpa using hx.kitted.sums.1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun g (y : draw.Slot) => y = { x2 with sums := y.sums, scaled := y.scaled, words := y.words } ∧
      Keeps (128 * x.here.val + each p * g) y.words.val v.val ∧
      Kitted σ p s.val (kits p o) (fun j => if j < g then a.val + 1 else a.val) y.sums.val y.scaled.val)
    (fun y : draw.Slot => y = { x2 with sums := y.sums, scaled := y.scaled, words := y.words } ∧ y.words.val.length = v.val.length ∧
      Kitted σ p s.val (kits p o) (fun _ => a.val + 1) y.sums.val y.scaled.val) _ _ _ (by simp)
    ⟨rfl, by rw [e2']; exact ⟨rfl, fun _ _ => rfl⟩, by rw [e2']; exact hx.kitted.congr (by simp)⟩ ?_ ?_) fun x3 ⟨e3, l3, kitted⟩ => (spec_ok _).2 ?_
  · rintro g it it' x1 hg nx ⟨h1, h2', h3⟩
    rw [nl] at hg
    have eh1 : x1.here = x.here := by rw [h1, e2']
    have er : x1.runs = x.runs := by rw [h1, e2']
    simp only [draw.Task.add_set_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_kit_spec R ea G t2 h2 a g ha w ring own ho x1 hg ⟨by rw [eh1]; omega, c2, hs⟩ h3 (by simp) ?_
      (by rw [eh1]; exact WordsAt.keeps (eh ▸ w2 g.val hg) h2' le_rfl)) fun y ⟨k1, k2, k3⟩ =>
        (spec_ok _).2 ⟨_, rfl, by rw [k1, h1], ⟨k2.1.trans h2'.1, fun j hj => ?_⟩, k3.congr fun i _ => (update_lt ..).symm⟩
    · have := congrArg (·[x.here.val + g.val]?) hx.runs
      simp only [runsOf, List.getElem?_map, slotRuns] at this
      rw [List.getElem?_append_right (by simp [eh]), List.getElem?_map, List.getElem?_range (by simp [eh, hg])] at this
      obtain ⟨r, e1, e2⟩ := Option.map_eq_some_iff.1 this
      exact ⟨r, by rw [er, eh1]; exact e1, by simpa [eh] using congrArg (·.1) e2⟩
    · rw [eh1] at k2
      rw [k2.2 j hj, h2'.2 j (by rw [Nat.mul_succ] at hj; omega)]
  · rintro it it' x1 nx ⟨h1, h2', h3⟩
    simp only [draw.Task.add_set_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2'.1, h3.congr fun i hi => (if_pos (nl ▸ hi)).symm⟩
  rw [e2'] at e3
  exact ⟨h2, by rw [e3]; exact hx.ring, by rw [e3]; exact eh, by rw [e3]; exact hx.runs, by rw [e3]; exact tried, kitted,
    by rw [l3, lv, e3]; exact hx.words⟩

omit X in
theorem kit_words_spec (G : Good σ p) : draw.kit_words p ⦃ r => r.val = each p ⦄ := by
  have := umax G.words
  have sz := sizes G.row
  unfold draw.kit_words
  refine spec_bind (wires_spec G.words G.row) fun a ha => ?_
  have a0 : (a.val[0]!).val = 5 + 8 * keepers p := by rw [← nats_at, ha]; rfl
  rw [aget a 0#usize (by simp), bind_tc_ok]
  refine spec_bind (Usize.add_spec (x := a.val[0]!) (y := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)) fun i1 e1 => ?_
  refine spec_bind (wires_spec G.words G.row) fun b hb => ?_
  have b1 : (b.val[1]!).val = 1 + 2 * keepers p := by rw [← nats_at, hb]; rfl
  rw [aget b 1#usize (by simp), bind_tc_ok]
  refine spec_bind (Usize.mul_spec (x := 4#usize) (y := b.val[1]!) (by simp only [UScalar.ofNatCore_val_eq]; omega)) fun i3 e3 => ?_
  simp only [UScalar.ofNatCore_val_eq] at e1 e3
  step as ⟨r, hr⟩
  unfold each; omega

omit X in
theorem slot_new (G : Good σ p) (f : Fits p o) (s : Usize) (hs : s.val < slots p) : draw.Slot.new σ.keys p o s ⦃ InSlot σ p o s.val 0 ⦄ := by
  have := umax G.words
  have hb : System.Platform.numBits = 64 := G.words
  have sz := sizes G.row
  obtain ⟨c1, c2, c3⟩ := counts G f hs
  have d8 := (deg_le G.fit).2
  have e154 : each p ≤ 154 := by unfold each; omega
  have L := G.row.base.1
  unfold draw.Slot.new
  refine spec_bind (slots_spec G.words G.row) fun κ hκ => spec_bind (Frazil.Proof.small_spec L) fun e he =>
    spec_bind (kit_words_spec G) fun n hn => ?_
  have em : e.m.val = σ.deg := G.deg ▸ he.2.1
  obtain rfl : κ = p.inner.slots := UScalar.eq_of_val_eq (hκ.trans G.slots.symm)
  have a0 : (o.counts.val[0]!).val = count o 0 := (nats_at ..).symm
  have a1 : (o.counts.val[1]!).val = count o 1 := (nats_at ..).symm
  rw [aget o.counts 0#usize (by simp), bind_tc_ok]
  refine spec_bind (Frazil.Proof.in_slot_spec o.counts.val[0]! s L (by have := f.1; omega) (hκ ▸ hs)) fun h eh => ?_
  rw [a0] at eh
  rw [aget o.counts 1#usize (by simp), bind_tc_ok]
  refine spec_bind (Usize.div_spec (x := o.counts.val[1]!) (y := p.inner.slots) (by omega)) fun k ek => ?_
  rw [a1, hκ] at ek
  replace eh : h.val = here p o s.val := eh
  replace ek : k.val = kits p o := ek
  unfold draw.Slot.new_loop0 draw.Slot.new_loop1
  refine spec_bind (index_loop _ (fun g (r : alloc.vec.Vec (Usize × Usize)) => runsOf r.val = (List.range g).map fun i => (64 * (slots p * i + s.val), 64))
    (fun r => runsOf r.val = (List.range h.val).map fun i => (64 * (slots p * i + s.val), 64)) _ _ _ (by simp) rfl ?_ ?_) fun runs hr => ?_
  · intro g it it' r hg nx q
    have l : r.val.length = g.val := by simpa [runsOf] using congrArg List.length q
    have b : p.inner.slots.val * g.val ≤ 9 * 128 := Nat.mul_le_mul (by omega) (by omega)
    simp only [draw.Slot.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨r', hr'⟩
    exact ⟨_, rfl, by rw [hr', Frazil.Draw.runsOf_push, q, List.range_succ, List.map_append, e3, e2, e1, hκ]; rfl⟩
  · intro it it' r nx q
    simp only [draw.Slot.new_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
  have rl : runs.val.length = h.val := by simpa [runsOf] using congrArg List.length hr
  refine spec_bind (index_loop _ (fun g (y : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec draw.Sums) => runsOf y.1.val = runsOf runs.val ++
      ((List.range g).map fun i => (kitAt (slots p * i + s.val), each p / 2)) ∧ y.2.val.length = g ∧ ∀ z ∈ y.2.val, Summing σ.deg (wireLens p) z 0 0)
    (fun y : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec draw.Sums => runsOf y.1.val = slotRuns p o s.val ∧ y.2.val.length = kits p o ∧
      ∀ z ∈ y.2.val, Summing σ.deg (wireLens p) z 0 0) _ _ _ (by simp) ⟨by simp, rfl, by simp⟩ ?_ ?_) fun ⟨runs1, sums⟩ ⟨r1, l1, q1⟩ => ?_
  · rintro g it it' ⟨r, v⟩ hg nx ⟨q, l, z⟩
    have lr : r.val.length = h.val + g.val := by simpa [runsOf, rl] using congrArg List.length q
    have b : p.inner.slots.val * g.val ≤ 9 * 512 := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨c, ec, hc⟩ : ∃ c : Usize, draw.KITS = ok (c, 128#usize) ∧ c.val = 2 ^ 30 := by
      unfold draw.KITS
      obtain ⟨c, e, hc⟩ := spec_imp_exists (show (1#usize <<< 30#i32 : Result Usize) ⦃ c => c.val = 2 ^ 30 ⦄ by
        step as ⟨c, hc⟩; rw [hc]; simp [Usize.size, Usize.numBits, UScalarTy.numBits, hb])
      exact ⟨c, by rw [e, bind_tc_ok], hc⟩
    dsimp only at l
    simp only [draw.Slot.new_loop1.body, nx, ec, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨r', hr'⟩
    refine spec_bind (wires_spec G.words G.row) fun a ha => spec_bind (sums_new G.words σ.deg (l := wireLens p) a ha (by simp [wireLens]; omega)) fun y hy => ?_
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, by simp [hv', l], fun w hw => ?_⟩
    · rw [hr', Frazil.Draw.runsOf_push, q, List.range_succ, List.map_append, List.append_assoc, e11, e10, e9, e8, e12, hc, hκ, hn]; rfl
    · rcases List.mem_append.1 (hv' ▸ hw) with c | c
      exacts [z w c, List.mem_singleton.1 c ▸ hy]
  · rintro it it' ⟨r, v⟩ nx ⟨q, l, z⟩
    simp only [draw.Slot.new_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [q, hr, slotRuns, eh, ek], l.trans ek, z⟩
  have b1 : h.val * e.m.val ≤ 128 * 8 := Nat.mul_le_mul (by omega) (by omega)
  have b2 : e.m.val * k.val ≤ 8 * 512 := Nat.mul_le_mul (by omega) (by omega)
  have b3 : n.val * k.val ≤ 154 * 512 := Nat.mul_le_mul (by omega) (by omega)
  simp only [Std.uncurry_apply_pair]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun pl hpl => ?_
  step as ⟨i4, e4⟩
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun lg hlg => ?_
  step as ⟨i5, e5⟩
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun sc hsc => ?_
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun wd hwd => ?_
  refine spec_bind (Frazil.Draw.ringWeights_holds G.words σ.keys G.fit s (G.serves.2.2 ▸ hκ ▸ hs)) fun ring hring => (spec_ok _).2
    ⟨hring, eh, r1, ⟨⟨?_, fun i _ j _ => ?_⟩, ?_, fun i _ j _ => ?_⟩, ⟨⟨l1, fun i z hz => ?_⟩, ?_, fun i _ => ?_⟩, ?_⟩
  · rw [hpl, List.length_replicate, e3, e2, em]
  · simp only [hpl, Frazil.Draw.nth_zeros (show (0#u32).val = 0 from rfl), Frazil.Draw.along_zero]
    exact (sumTo_zero ..).symm
  · rw [hlg, List.length_replicate, e4]
  · rw [hlg, Frazil.Draw.nth_zeros rfl, secondTo, sumTo_zero]; exact Frazil.Draw.near_zero _
  · rw [pointsTo_zero]; exact q1 z (List.mem_of_getElem? hz)
  · rw [hsc, List.length_replicate, e5, em, ek]
  · simp only [hsc, Frazil.Draw.nth_zeros (show (0#u32).val = 0 from rfl), Frazil.Draw.along_zero]
    exact (sumTo_zero ..).symm
  · rw [hwd, List.length_replicate, e8, e7, e6, hn, ek]

end Refine.OutsideTables.Proof.Draw
