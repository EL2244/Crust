import Refine.LargeEngine.Proof.Relay.Places.Hand
import Refine.LargeEngine.Proof.Relay.Places.Roots
import Refine.LargeEngine.Proof.Program.Code
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof Calls Finset
namespace Places

variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ]
/-- The map from all points to what a place keeps in the slots. -/
def seatReader (t : Terms) (W : Ring) (aim : To) : Mat :=
  if Widens aim then interp W (pointsOf t W) (slotsAt W (if aim = .Level then 1 else t.slots.val)) else seats t W aim (allWeights t W)
/-- The planes of the values of the new wires. -/
def seatRows (t : Terms) (aim : To) : ℕ := (if aim = .Level then 1 else t.slots.val) * if Widens aim then 8 else 1
theorem seatReader_shape {t : Terms} (h : Valid t) {W : Ring} (ne : W ≠ .Q) (aim : To) :
    (seatReader t W aim).rows = seatRows t aim ∧ (seatReader t W aim).cols = t.n.val * coords W := by
  have sz := Supply.sizes h
  have w8 : coords W = 8 := by cases W <;> first | rfl | exact absurd rfl ne
  unfold seatReader seatRows
  split
  · have e : ∀ k, (weightTable (pointsOf t W) (slotsAt W k)).length = k * t.n.val := fun k => by
      simp [weightTable, slotsAt, pointsOf, List.length_flatMap, Function.comp_def]
    have n : (pointsOf t W).length = t.n.val := by simp [pointsOf]
    rw [interp, expand_rows, expand_cols, e, n, Nat.mul_div_cancel _ (by omega), w8]
    exact ⟨rfl, rfl⟩
  · rename_i c
    simp only [seats, if_neg c, expand_cols, allWeights_length, Nat.mul_div_cancel_left _ h.slots.1, mul_one, and_self]
theorem elems_loop (f : Usize → Result Element) (y : ℕ → Pt ρ) (n : Usize) (hn : n.val ≤ 256) (hf : ∀ j : Usize, j.val < n.val → f j ⦃ a => IsElem ρ a (y j.val) ⦄)
    (body : Span × alloc.vec.Vec Element → Result (ControlFlow (Span × alloc.vec.Vec Element) (alloc.vec.Vec Element)))
    (hs : ∀ j it it' v, nextOf it = ok (some j, it') → body (it, v) = (do let a ← f j; let v' ← v.push a; ok (cont (it', v'))))
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (done v)) (v : alloc.vec.Vec Element) (hv : v.val = []) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => AreElems ρ r.deref.val ((List.range n.val).map y) ⦄ := by
  refine index_loop _ (fun i (v : alloc.vec.Vec Element) => AreElems ρ v.val ((List.range i).map y)) _ _ _ _ (by simp) (by simp [hv, AreElems])
    (fun j it it' v hj nx h => ?_) fun it it' v nx h => ?_
  · have l : v.val.length = j.val := by simpa using h.length_eq
    rw [hs j it it' v nx]
    step with hf j hj as ⟨a, ha⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv', List.range_succ, List.map_append]
    exact List.rel_append h (.cons ha .nil)
  · rw [hd it it' v nx, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem seat_reader_spec (t : Terms) (h : Valid t) (aim : To) (ne : ρ ≠ .Q) (hh : ρ = .Huge → Widens aim) :
    relay.seat_reader B t aim ⦃ m => IsMat ρ m (seatReader t ρ aim) ⦄ := by
  have W := words64 B
  have sz := Supply.sizes h
  unfold relay.seat_reader seatReader
  rw [Build.wide_eq]
  by_cases c : Widens aim
  · simp only [c, decide_true, bind_tc_ok, if_true, Build.toEq, relay.seat_reader_loop0, relay.seat_reader_loop1]
    refine spec_bind (elems_loop (Terms.point B t) (pointAt t ρ) t.n (by omega) (fun j hj => Terms.point_spec B t j (Supply.point_lt h hj)) _
      (fun j it it' v nx => by simp only [relay.seat_reader_loop0.body, nx, bind_tc_ok, Build.unc])
      (fun it it' v nx => by simp only [relay.seat_reader_loop0.body, nx, bind_tc_ok, Build.unc]) _
      (by simp [alloc.vec.Vec.with_capacity])) fun a ha => ?_
    obtain ⟨k, e, hk⟩ : ∃ k : Usize, (if decide (aim = .Level) = true then ok 1#usize else ok t.slots) = ok k ∧
        k.val = if aim = .Level then 1 else t.slots.val := by
      by_cases u : aim = .Level <;> simp [u]
    have k256 : k.val ≤ 256 := by rw [hk]; split <;> omega
    rw [e, bind_tc_ok, ← hk]
    refine spec_bind (elems_loop (Terms.slot B t) (slotAt ρ) k k256 (fun j hj => Terms.slot_spec B t j (by
        rw [hk] at hj; split at hj <;> omega)) _
      (fun j it it' v nx => by simp only [relay.seat_reader_loop1.body, nx, bind_tc_ok, Build.unc])
      (fun it it' v nx => by simp only [relay.seat_reader_loop1.body, nx, bind_tc_ok, Build.unc]) _ rfl) fun b hb => ?_
    exact points.map_spec B _ _ (pointsOf t ρ) (slotsAt ρ k.val) ha hb (by simp [pointsOf]; omega) (by simp [pointsOf]; omega)
      (by simp [slotsAt]; omega)
  · simp only [c, decide_false, bind_tc_ok, if_false, Bool.false_eq_true]
    have nh : ρ ≠ .Huge := fun e => c (hh e)
    step with ((weighs_holds B ρ t h).2.2 nh).2.1 as ⟨v, hv⟩
    exact spec_mono ((carried_holds.2 B ρ nh aim).2 ne t v.deref _ t.n.val h (by simpa using hv) (allWeights_length t ρ) (by omega) (by omega))
      fun _ h => h.1

theorem block_iff {c n j s : ℕ} (hj : j < n) : (s * (8 * n) ≤ c * n + j ∧ c * n + j < s * (8 * n) + 8 * n) ↔ c / 8 = s := by
  refine ⟨fun ⟨a, b⟩ => ?_, fun e => ?_⟩
  · have : c < 8 * s + 8 := Nat.lt_of_mul_lt_mul_right (a := n) (by nlinarith)
    have : 8 * s < c + 1 := Nat.lt_of_mul_lt_mul_right (a := n) (by nlinarith)
    omega
  · have : 8 * s * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
    have : (c + 1) * n ≤ (8 * s + 8) * n := Nat.mul_le_mul_right _ (by omega)
    constructor <;> nlinarith
/-- The elements with these traces, in the slots under s. -/
def traced (g : Grid) (s : ℕ) : Grid :=
  { g with val := fun c k => if c < 8 * s then ∑ e ∈ range 8, duals.val (c % 8) e * g.val (8 * (c / 8) + e) k else g.val c k }
theorem from_traces_spec (x : Planes Self (UScalar ty)) (g : Grid) (hx : Holds ρ x g) (wide : Bool)
    (hw : wide = true → (ρ = .Wide ∨ ρ = .Huge)) :
    relay.from_traces B x wide ⦃ r => Holds ρ r (traced g (if wide then g.planes / 8 else 0)) ⦄ := by
  have W := words64 B
  have wd := Calls.wide
  have cap := hx.caps
  have p := hx.planes
  unfold relay.from_traces relay.from_traces_loop
  step as ⟨a, ha⟩
  have one : (UScalar.cast_fromBool .Usize wide).val = if wide then 1 else 0 := by cases wide <;> simp
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast_fromBool .Usize wide = b at one
  have e : a.val * b.val = if wide then g.planes / 8 else 0 := by rw [one, ha, p]; split <;> simp
  have : a.val * b.val ≤ g.planes / 8 := by rw [e]; split <;> omega
  step as ⟨n, hn⟩
  rw [← e, ← hn]
  refine spec_bind (index_loop _ (fun s v => Holds ρ ({ x with data := v } : Planes Self (UScalar ty)) (traced g s))
    (fun v => Holds ρ ({ x with data := v } : Planes Self (UScalar ty)) (traced g n.val)) _ _ _ (by simp)
    (hx.congr_int rfl rfl (by simp [traced])) (fun s it it' v hs nx hv => ?_) fun it it' v nx hv => ?_) fun v hv => (spec_ok _).2 hv
  · have two : ρ = .Wide ∨ ρ = .Huge := hw (by by_contra c; rw [if_neg c] at e; omega)
    have one : per ρ = 1 := by rcases two with rfl | rfl <;> rfl
    have wf : wordsFor ρ g.count = g.count := by rw [wordsFor, one]; simp
    have len : v.val.length = g.planes * g.count := wf ▸ hv.length
    have room : (s.val + 1) * (8 * g.count) ≤ g.planes * g.count := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have big : g.planes * g.count < 2 ^ 60 := len ▸ hv.small
    simp only [relay.from_traces_loop.body, nx, bind_tc_ok]
    step as ⟨m, m1, m2⟩
    have hm : IsMat ρ m duals := by rcases two with rfl | rfl <;> assumption
    step as ⟨i, hi⟩
    step with Calls.Planes.rows_spec B _ _ hv i 8#usize (show _ ≤ g.planes by scalar_tac) as ⟨u, hu⟩
    step with Matrix.times_spec B m _ hm u _ hu rfl as ⟨y, hy⟩
    step with Calls.Planes.words_spec B _ _ hv as ⟨w, hw'⟩
    have hw' : w.val = g.count := hw'.trans wf
    step as ⟨l, hl⟩
    rw [hw'] at hl
    have : s.val * l.val ≤ (s.val + 1) * l.val := Nat.mul_le_mul_right _ (by omega)
    step as ⟨i4, h4⟩
    · rw [hl] at this ⊢; omega
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    · rw [hl, h5]; omega
    rw [h5] at h6
    have h6' : i6.val = i4.val + l.val := by rw [h6, h4]; ring
    have yl : y.data.val.length = l.val := by rw [hy.length, hl]; exact congrArg _ wf
    step as ⟨s1, back, q1, q2, q3⟩
    · rw [h6, hl]; simp; omega
    step as ⟨s3, h3⟩
    · simp [q2, yl]; omega
    refine ⟨_, rfl, ?_⟩
    have e3 : (back s3).val = v.val.setSlice! i4.val y.data.val := by rw [q3, h3]; simp [alloc.vec.Vec.setSlice!]; rfl
    have fit : i4.val + y.data.val.length ≤ v.val.length := by rw [yl, ← h6', h6, hl, len]; exact room
    refine holds_of_see p hx.count cap (by dsimp only; rw [e3, List.length_setSlice!]; exact hv.length)
      (by dsimp only; rw [e3]; exact hv.reduced.setSlice hy.reduced _) fun c hc j hj => ?_
    have s1 := hv.see (c := c) hc hj
    have hj : j < g.count := by rwa [one, one_mul, show wordsFor ρ (traced g _).count = g.count from wf] at hj
    replace s1 := s1.trans (if_pos hj)
    refine Eq.trans ?_ (if_pos hj).symm
    dsimp only [traced] at hc s1 ⊢
    rw [e3, see_setSlice _ _ fit, yl]
    simp only [one, wf, one_mul] at s1 ⊢
    rw [h4, hl]
    by_cases z : c / 8 = s.val
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 8, c = 8 * s.val + k := ⟨c % 8, by omega, by omega⟩
      have s2 := hy.see (c := k) hk (i := j) (by rw [one, one_mul]; exact wf.symm ▸ hj)
      replace s2 := s2.trans (if_pos hj)
      rw [one, one_mul, times_count, rows_count, show wordsFor ρ (traced g s.val).count = g.count from wf] at s2
      rw [if_pos ((block_iff hj).2 z), show (8 * s.val + k) * g.count + j - s.val * (8 * g.count) = k * g.count + j by
        rw [Nat.add_mul, Nat.add_assoc, show 8 * s.val * g.count = s.val * (8 * g.count) by ring, Nat.add_sub_cancel_left], s2,
        if_pos (by omega), times_val, z, show (8 * s.val + k) % 8 = k by omega]
      congr 1
      refine sum_congr rfl fun e he => ?_
      simp only [rows_val, traced, hi]
      rw [if_neg (by omega)]
    · rw [if_neg fun k => z ((block_iff hj).1 k), s1]
      congr 1
      split_ifs <;> first | rfl | omega
  · simp only [relay.from_traces_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, hv⟩

theorem sum_pairs (f : ℕ → ℕ → ℤ) (a n : ℕ) : ∑ j ∈ range (a * n), f (j / n) (j % n) = ∑ v ∈ range a, ∑ i ∈ range n, f v i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, add_zero]
/-- The first j values of the sums, each at its seat. -/
def placed (ρ : Ring) (aim : To) (g : Grid) (rows count j : ℕ) : Grid := ⟨rows, count, fun c k => ∑ i ∈ range j,
  if seat aim g.count (i / g.count) (i % g.count) = (c, k) then (low ρ (bitsOf ρ) (g.val (i / g.count) (i % g.count)) : ℤ) else 0⟩
variable (H : base.Held Self (UScalar ty)) [HeldLaws H ρ] {Self' : Type} {ty' : UScalarTy} (H' : base.Held Self' (UScalar ty')) {W : Ring}
  [HeldLaws H' W]
theorem seated_loop_spec (nh : ρ ≠ .Huge) (ne : W ≠ .Q) (aim : To) (sum : Planes Self (UScalar ty)) (g : Grid) (hs : Holds ρ sum g)
    (more : Planes Self' (UScalar ty')) (rows count : ℕ) (hm : Holds W more (.zero rows count)) (n : Usize) (hn : n.val = g.planes * g.count)
    (hp : ∀ p, aim = .Coordinates p → 1 ≤ p.val)
    (fit : ∀ v < g.planes, ∀ i < g.count, (seat aim g.count v i).1 < rows ∧ (seat aim g.count v i).2 < count) :
    relay.Relay.seated_loop H H' ⟨0#usize, n⟩ aim sum.planes sum.count sum.data more ⦃ r => Holds W r (placed ρ aim g rows count n.val) ⦄ := by
  have Wd := words64 H.BaseInst
  have cap := hs.caps
  have c := hs.count
  unfold relay.Relay.seated_loop
  refine index_loop _ (fun j x => Holds W x (placed ρ aim g rows count j)) _ _ _ _ (by simp) (hm.congr_int rfl rfl (by simp [placed]))
    (fun j it it' x hj nx hx => ?_) fun it it' x nx hx => ?_
  · rw [hn] at hj
    have pos : 0 < g.count := Nat.pos_of_mul_pos_left (by omega : 0 < g.planes * g.count)
    simp only [relay.Relay.seated_loop.body, nx, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    step as ⟨t, ht⟩
    rw [c] at hv ht
    have v1 : v.val < g.planes := hv ▸ (Nat.div_lt_iff_lt_mul pos).2 hj
    have t1 : t.val < g.count := ht ▸ Nat.mod_lt _ pos
    obtain ⟨f1, f2⟩ := fit _ v1 _ t1
    have key := (carried_holds.1 Wd.out).2 aim sum.count v t hp (by omega) (by omega) (by omega)
    obtain ⟨⟨plane, wire⟩, e, k⟩ := spec_imp_exists key
    rw [c] at k
    rw [← k] at f1 f2
    simp only [e, bind_tc_ok]
    step with Calls.Planes.plane_mut_spec H'.BaseInst x _ hx plane f1 as ⟨a, back, ha, hb⟩
    step with Calls.Planes.plane_spec H.BaseInst sum g hs v v1 as ⟨s, hs1⟩
    step with get_lane H.BaseInst s t hs1 t1 as ⟨y, hy⟩
    step as ⟨σ, hσ⟩
    step as ⟨b, hb'⟩
    rw [hσ] at hb'
    have bits : 1 ≤ bitsOf ρ ∧ bitsOf ρ ≤ 64 := by cases ρ <;> first | exact absurd rfl nh | simp [bitsOf]
    step with mask_spec b (by omega) (by omega) as ⟨u, hu⟩
    step with put_lane H'.BaseInst ne a wire (y &&& u) ha f2 as ⟨a', ha'⟩
    refine ⟨_, rfl, (hb _ _ ha').congr_int rfl rfl fun c' _ l _ => ?_⟩
    have val : (y &&& u).val = low ρ (bitsOf ρ) (g.val v.val t.val) := by
      rw [UScalar.val_and, hu, Nat.and_two_pow_sub_one_eq_mod, hy, hb', low, low, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ bits.2)]
    simp only [setPlane_val, placed, sum_range_succ, ← hv, ← ht, ← k, val, pairOf, Prod.mk.injEq]
    by_cases z : c' = plane.val
    · subst z; simp [eq_comm]
    · simp [z, Ne.symm z]
  · simp only [relay.Relay.seated_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
theorem seated_spec {r : relay.Relay} {d : Desk} {texts : List Text} {replies : Slice Text} {z : Table} {calls lanes : ℕ} {k : Usize}
    (h : Scene r d texts replies.val z calls lanes k.val) (nh : ρ ≠ .Huge) (ne : W ≠ .Q) (aim : To) (w : Words) (node : Node)
    (sum : Planes Self (UScalar ty)) (g : Grid) (hs : Holds ρ sum g) (wide : Widens aim → W = .Wide ∨ W = .Huge) (hh : W = .Huge → Widens aim)
    (sp : Spare d.plan w (.Source W node.shape) node.count.val) (hc : 1 ≤ node.count.val)
    (rows : seatRows d.plan.terms aim = (unknowns d.plan.terms W (.Wire node.shape) []).length) (hp : ∀ p, aim = .Coordinates p → 1 ≤ p.val)
    (fit : ∀ v < g.planes, ∀ i < g.count, (seat aim g.count v i).1 < seatRows d.plan.terms aim ∧ (seat aim g.count v i).2 < node.count.val) :
    relay.Relay.seated H H' r (aim, w, node) sum k replies ⦃ r' replies' => r'.view = r.view ∧ OnTable r' d texts replies'.val
      (d.handed z W (.Aimed node.shape) node.count.val (d.round + k.val) (some (wordsIn z.held w 0 node.count.val))
        (some (d.seated ρ W aim g (wordsIn z.held w 0 node.count.val)))) (calls + 1) (lanes + node.count.val) ⦄ := by
  have Wd := words64 H.BaseInst
  have wd := Calls.wide
  have sized := spare_sized h.held sp hc (ρ := W) (κ := .Wire node.shape) rfl
  have xp : _ = d.plan.terms.n.val * coords W := words_planes (count := node.count.val) sized
  obtain ⟨s1, s2⟩ := seatReader_shape h.plan.terms ne aim
  have code : CodeOk d.plan.terms.slots.val (.Source W node.shape) := sp.1.2.1 ▸ (h.plan.pools.2 _ sp.1.1).1
  have : sum.planes.val * sum.count.val < 2 ^ 60 := by
    rw [hs.planes, hs.count]; exact (Nat.mul_lt_mul'' hs.caps.1 hs.caps.2).trans_le (by norm_num)
  unfold relay.Relay.seated
  step with part_spec H' r z.held w 0#usize node.count _ _ h.table.held sized sp.1.2.2 as ⟨x, hx⟩
  rw [h.table.names.1]
  step with seat_reader_spec H'.BaseInst _ h.plan.terms aim ne hh as ⟨m, hm⟩
  step with Matrix.times_spec H'.BaseInst m _ hm x _ hx (xp.trans s2.symm) as ⟨out, ho⟩
  step with Calls.Planes.new_spec H'.BaseInst m.rows node.count (hm.rows ▸ hm.caps.1) hx.caps.2 as ⟨more, hmore⟩
  step as ⟨n, hn⟩
  rw [hs.planes, hs.count] at hn
  rw [hm.rows, s1] at hmore
  step with seated_loop_spec H H' nh ne aim sum g hs more _ _ hmore n hn hp fit as ⟨m1, h1⟩
  rw [Build.wide_eq, bind_tc_ok]
  step with from_traces_spec H'.BaseInst m1 _ h1 (decide (Widens aim)) (fun e => wide (of_decide_eq_true e)) as ⟨m2, h2⟩
  step with Calls.Planes.add_scaled_spec H'.BaseInst out _ ho m2 _ h2 1#u64 1 (isScalar_one W) rfl s1.le as ⟨o, h3⟩
  have h4 : Holds W o (d.seated ρ W aim g (wordsIn z.held w 0 node.count.val)) := h3.congr_int rfl rfl fun c hc i _ => by
    have hc : c < seatRows d.plan.terms aim := s1 ▸ hc
    simp only [Desk.seated, addScaled_val]
    refine congrArg₂ _ rfl (congrArg _ ?_)
    have pairs := fun p => sum_pairs (fun v i => if seat aim g.count v i = p then (low ρ (bitsOf ρ) (g.val v i) : ℤ) else 0) g.planes g.count
    simp only [traced, placed, hn, pairs]
    by_cases e : Widens aim
    · rw [if_pos e, if_pos (by simp only [seatRows, e, if_true, decide_true] at hc ⊢; omega)]
    · rw [if_neg e, if_neg (by simp [e])]
  exact hand_spec H' h node.shape (x := some x) (g := some _) hx h4 code (fun a ha => by cases ha; exact ⟨xp, rfl⟩) (s1.trans rows)

end Places
end Refine.LargeEngine
