import Refine.SeedEngine.Proof.Ring.Mix
import Refine.SeedEngine.Proof.Ring.Cross3
import Refine.SeedEngine.Proof.Ring.Cross4
/-! # The products of the blocks of groups -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
open Refine.SeedEngine.Batch.Check.Proof (upto_le le_mul_upto mul_upto_lt)

/-- The cells T hold the products D on the diagonal, and their sums at pairs. -/
def Crossed (T D : ℕ → ℕ → R) : Prop := (∀ k < 8, T k k = D k k) ∧ ∀ o < 8, ∀ k < o, T k o + T o k = D k o + D o k
/-- The products at the first n places. -/
def upToPlace (x : R) (ω : ℕ → R) (p : ℕ → ℕ → R) (es : List check.Entry) (size n k o : ℕ) : R :=
  ∑ i ∈ range n, if i < size then atPlace x ω p es size i k o else 0
theorem Crossed.run {T T' : ℕ → ℕ → R} {D G : ℕ → ℕ → ℕ → R} {n : ℕ} (h : Crossed T fun k o => ∑ i ∈ range n, D i k o)
    (hG : ∀ l < 8, Crossed (G l) (D (n + l))) (e : ∀ k < 8, ∀ o < 8, T' k o = T k o + ∑ l ∈ range 8, G l k o) :
    Crossed T' fun k o => ∑ i ∈ range (n + 8), D i k o := by
  refine ⟨fun k hk => ?_, fun o ho k hk => ?_⟩ <;> beta_reduce
  · rw [e k hk k hk, h.1 k hk]
    beta_reduce
    rw [sum_range_add, sum_congr rfl fun l hl => (hG l (mem_range.1 hl)).1 k hk]
  · have := h.2 o ho k hk
    beta_reduce at this
    have h2 : ∑ l ∈ range 8, (G l k o + G l o k) = ∑ l ∈ range 8, (D (n + l) k o + D (n + l) o k) :=
      sum_congr rfl fun l hl => (hG l (mem_range.1 hl)).2 o ho k hk
    simp only [sum_add_distrib] at h2
    rw [e k (by omega) o ho, e o ho k (by omega), sum_range_add, sum_range_add]
    linear_combination this + h2
/-- One lane of a run. -/
theorem lane_paired {z : R} {m size i : ℕ} {cnt s es ω} {sq : Bool} {u v : List (Poly W)} {w : ℕ → R}
    (h : i < size → Col φ (onLeft R cnt s) es m size i 8 u ∧ Col φ (onRight R cnt s) es m size i 8 v)
    (hs : sq = true → i < size → Squares es size i 8) (hw : ∀ k < 8, w k = if i < size then weightAt ω es (k * size + i) else 0) :
    Crossed (laneGain sq w (meet φ x z m u v)) fun k o => if i < size then atPlace x ω (pts z m cnt s) es size i k o else 0 := by
  by_cases c : i < size
  · have Q : ∀ k < 8, ∀ o < 8, meet φ x z m u v k o =
        sm x 256 fun a => laneL (pts z m cnt s) es (k * size + i) a * laneR (pts z m cnt s) es (o * size + i) a := fun k hk o ho =>
      sm_congr fun a ha => by rw [(h c).1.left hk ha, (h c).2.right ho ha]
    refine gain_pair (sq := sq) (ω := w) (Q := meet φ x z m u v) (D := fun k o => if i < size then atPlace x ω (pts z m cnt s) es size i k o else 0)
      (fun k hk o ho => ?_) fun b k hk o ho => ?_
    · beta_reduce
      rw [if_pos c, hw k hk, if_pos c, Q k hk o ho, atPlace]
    · rw [Q k hk o ho, Q o ho k hk]
      exact congrArg _ (sm_congr fun a _ => by rw [(hs b c).lane _ hk, (hs b c).lane _ ho, mul_comm])
  · exact gain_pair (sq := sq) (ω := w) (Q := meet φ x z m u v) (D := fun k o => if i < size then atPlace x ω (pts z m cnt s) es size i k o else 0)
      (fun k hk o _ => by beta_reduce; rw [if_neg c, hw k hk, if_neg c, zero_mul]) fun _ k hk o _ => by rw [hw k hk, if_neg c, zero_mul, zero_mul]

variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

theorem totals_spec' (sums : alloc.vec.Vec (Long W)) (h : 64 ≤ sums.val.length) (out : alloc.vec.Vec (Poly W)) (ho : out.val = []) :
    check.ring.Side.cross_loop1 I ⟨0#usize, 64#usize⟩ sums out ⦃ r => r.val.length = 64 ∧
      ∀ j < 64, rd (ev φ x) r.val j = ∑ l ∈ range 8, rd (ev (cell φ l) x) sums.val j ⦄ := by
  unfold check.ring.Side.cross_loop1
  refine index_loop _ (fun K (r : alloc.vec.Vec (Poly W)) => r.val.length = K ∧
    ∀ j < K, rd (ev φ x) r.val j = ∑ l ∈ range 8, rd (ev (cell φ l) x) sums.val j) _ _ _ _ (by simp) ⟨by simp [ho], fun _ h => by simp at h⟩ ?_ ?_
  · rintro k it it' r hk nx ⟨lr, g⟩
    have hk : k.val < 64 := hk
    simp only [check.ring.Side.cross_loop1.body, nx, bind_tc_ok]
    refine spec_bind (vec_at sums k (by omega)) fun a ha => spec_bind (total_spec L root a) fun t ht => ?_
    refine spec_bind (push_ok w64' r t (by omega)) fun r1 e1 => (spec_ok _).2 ⟨_, rfl, by simp [e1, lr], fun j hj => ?_⟩
    rw [e1, rd_push, lr]
    split
    · next c => rw [ht, c]; exact sum_congr rfl fun l _ => (ha.rd _).symm
    · exact g j (by omega)
  · rintro it it' r nx g
    simp only [check.ring.Side.cross_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem runs_spec {z : R} {m : ℕ} (c : check.ring.Side W) (hp : Powers φ x z m c.e c.powers.val) (s : store.Store) (cnt : ℕ → ℕ)
    (hl : c.entries.val.length < 2 ^ 40) (he : ∀ e ∈ c.entries.val, Named s m cnt c.weights.val.length e) (stop : Usize)
    (hstop : stop.val = upto (upto c.entries.val.length 8) 8) (room : lam.eight.Room W) (hr : Roomy room) (u v : alloc.vec.Vec (Poly W))
    (p q ws fs ps : alloc.vec.Vec (Eight W)) (sums : alloc.vec.Vec (Long W)) (lu : u.val.length = 8 * m) (lv : v.val.length = 8 * m)
    (lp : p.val.length = 8 * m) (lq : q.val.length = 8 * m) (lw : ws.val.length = 8) (lf : fs.val.length = 8 * m) (lps : ps.val.length = m)
    (hps : ∀ l < 8, ∀ j < m, rd (ev (cell φ l) x) ps.val j = z ^ j) (ls : sums.val.length = 65) (h0 : ∀ l j, rd (ev (cell φ l) x) sums.val j = 0) :
    check.ring.Side.cross_loop0 I c ⟨0#usize, stop⟩ c.e.m c.e.low c.weights c.entries s room u v p q ws fs ps sums ⦃ _ _ _ _ r =>
      r.val.length = 65 ∧ Crossed (fun k o => ∑ l ∈ range 8, rd (ev (cell φ l) x) r.val (k * 8 + o))
        (upToPlace x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (upto c.entries.val.length 8) (8 * stop.val)) ⦄ := by
  have hm : 2 ≤ m ∧ m ≤ 8 := by rcases hp.small.1 with h | h | h <;> omega
  have em := hp.small.2.1
  unfold check.ring.Side.cross_loop0
  refine index_loop _ (fun K (r : lam.eight.Room W × alloc.vec.Vec (Poly W) × alloc.vec.Vec (Poly W) × alloc.vec.Vec (Eight W) ×
      alloc.vec.Vec (Eight W) × alloc.vec.Vec (Eight W) × alloc.vec.Vec (Eight W) × alloc.vec.Vec (Long W)) => Roomy r.1 ∧
    r.2.1.val.length = 8 * m ∧ r.2.2.1.val.length = 8 * m ∧ r.2.2.2.1.val.length = 8 * m ∧ r.2.2.2.2.1.val.length = 8 * m ∧
    r.2.2.2.2.2.1.val.length = 8 ∧ r.2.2.2.2.2.2.1.val.length = 8 * m ∧ r.2.2.2.2.2.2.2.val.length = 65 ∧
    Crossed (fun k o => ∑ l ∈ range 8, rd (ev (cell φ l) x) r.2.2.2.2.2.2.2.val (k * 8 + o))
      (upToPlace x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (upto c.entries.val.length 8) (8 * K))) _ _ _ _ (by simp)
    ⟨hr, lu, lv, lp, lq, lw, lf, ls, by simp [upToPlace, h0], by simp [upToPlace, h0]⟩ ?_ ?_
  · rintro run it it' ⟨room, u, v, p, q, ws, fs, sums⟩ hk nx ⟨r0, lu, lv, lp, lq, lw, lf, ls, g⟩
    dsimp only at r0 lu lv lp lq lw lf ls g
    have hrun : 8 * run.val < upto c.entries.val.length 8 := by
      have := mul_upto_lt (upto c.entries.val.length 8) (b := 8) (by norm_num); omega
    simp only [check.ring.Side.cross_loop0.body, nx, bind_tc_ok]
    refine spec_bind (lend_vec u) ?_
    rintro ⟨s1, bu⟩ ⟨e1, hbu⟩
    refine spec_bind (lend_vec v) ?_
    rintro ⟨s2, bv⟩ ⟨e2, hbv⟩
    refine spec_bind (lend_vec p) ?_
    rintro ⟨s3, bp⟩ ⟨e3, hbp⟩
    refine spec_bind (lend_vec q) ?_
    rintro ⟨s4, bq⟩ ⟨e4, hbq⟩
    refine spec_bind (columns_spec w64' L (by omega) hm.2 c.entries.deref s cnt (by simpa using hl) (by simpa using he) c.e.m run em
      (by simpa using hrun) s1 s2 (e1 ▸ lu) (e2 ▸ lv) s3 s4 (e3 ▸ lp) (e4 ▸ lq)) ?_
    rintro ⟨s5, s6, s7, s8⟩ ⟨l5, l6, l7, l8, cols⟩
    refine spec_bind (lend_vec ws) ?_
    rintro ⟨s11, bw⟩ ⟨e11, hbw⟩
    refine spec_bind (weigh_run_spec (x := x) w64' L c.entries.deref c.weights.deref (by simpa using hl)
      (by simpa using fun e h => (he e h).2.2.2.2) run (by simpa using hrun) s11 (e11 ▸ lw)) ?_
    rintro ⟨sq, s12⟩ ⟨l12, g12⟩
    simp only [deref_val] at cols g12
    refine spec_bind (vec_lend sums 64#usize (by simp; omega)) ?_
    rintro ⟨a, bs⟩ ⟨-, hbs⟩
    refine spec_bind (lend_vec fs) ?_
    rintro ⟨s15, bf⟩ ⟨e15, hbf⟩
    refine spec_bind (weigh_powers_spec w64' L root (by omega) hm.2 room r0 (bw s12).deref ps.deref (by simpa [hbw] using l12) (by simpa using lps)
      a s15 (e15 ▸ lf)) ?_
    rintro ⟨room1, a1, s16⟩ ⟨r1, l16, g16⟩
    simp only [deref_val, hbw] at g16
    refine spec_bind (lend_vec (bs a1)) ?_
    rintro ⟨s20, bs'⟩ ⟨e20, hbs'⟩
    have l20 : s20.val.length = 65 := by rw [e20, hbs, List.length_set, ls]
    refine spec_bind (add_blocks_spec (x := x) (ω := fun l k => rd (ev (cell φ l) x) s12.val k) w64' L hp.root hp.small
      (u := (bp s7).deref) (v := (bq s8).deref) (fs := (bf s16).deref) (by simpa [hbp] using l7) (by simpa [hbq] using l8) (by simpa [hbf] using l16)
      (fun l hl k hk j hj => ?_) sq room1 r1 s20 (by omega)) ?_
    · rw [deref_val, hbf, g16 l hl _ (cell_le hk hj), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
        Nat.add_zero, hps l hl j hj]
    rintro ⟨room2, s21⟩ ⟨r2, l21, g21⟩
    simp only [deref_val, hbp, hbq] at g21
    refine (spec_ok _).2 ⟨_, rfl, r2, by rw [hbu]; exact l5, by rw [hbv]; exact l6, by rw [hbp]; exact l7, by rw [hbq]; exact l8,
      by rw [hbw]; exact l12, by rw [hbf]; exact l16, by rw [hbs']; exact l21.trans l20, ?_⟩
    refine Crossed.run (n := 8 * run.val) g (fun l hl => lane_paired (cols l hl) (g12 l hl).1 (g12 l hl).2) fun k hk o ho => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [hbs', g21 l (mem_range.1 hl) k hk o ho, e20, hbs, rd_set, if_neg (by simp; omega)]
  · rintro it it' ⟨room, u, v, p, q, ws, fs, sums⟩ nx ⟨-, -, -, -, -, -, -, g⟩
    simp only [check.ring.Side.cross_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem cross_spec {z : R} {m : ℕ} (c : check.ring.Side W) (hp : Powers φ x z m c.e c.powers.val) (s : store.Store) (cnt : ℕ → ℕ)
    (h0 : c.entries.val ≠ []) (hl : c.entries.val.length < 2 ^ 40) (he : ∀ e ∈ c.entries.val, Named s m cnt c.weights.val.length e) :
    check.ring.Side.cross I c s ⦃ r =>
      let g := crs (leftAt x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val) (rightAt (pts z m cnt s) c.entries.val)
        (256 * upto c.entries.val.length 8)
      r.val.length = 64 ∧ (∀ k < 8, rd (ev φ x) r.val (k * 8 + k) = g k k) ∧
        ∀ o < 8, ∀ k < o, rd (ev φ x) r.val (k * 8 + o) + rd (ev φ x) r.val (o * 8 + k) = g k o + g o k ⦄ := by
  have hm : 2 ≤ m ∧ m ≤ 8 := by rcases hp.small.1 with h | h | h <;> omega
  have em := hp.small.2.1
  have eight : (8#usize * c.e.m : Result Usize) ⦃ r => r.val = 8 * m ⦄ :=
    spec_mono (mul_ok w64' 8#usize _ (by simp; omega)) fun r h => by simpa [em] using h
  unfold check.ring.Side.cross
  refine spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => spec_bind (room_new L) fun room hr => ?_
  have e1 : size.val = upto c.entries.val.length 8 := by simpa [upto] using e1
  refine spec_bind (zero_spec L) fun a0 z0 => spec_bind eight fun i1 f1 => zeros_ok L i1 (fun u lu _ => ?_) a0 z0
  refine spec_bind (zero_spec L) fun a1 z1 => spec_bind eight fun i2 f2 => zeros_ok L i2 (fun v lv _ => ?_) a1 z1
  refine spec_bind (zero8 L) fun a2 _ => spec_bind eight fun i3 f3 => spec_bind (copies_ok _ a2 (eights_clone L a2) i3) fun p ep => ?_
  refine spec_bind (zero8 L) fun a3 _ => spec_bind eight fun i4 f4 => spec_bind (copies_ok _ a3 (eights_clone L a3) i4) fun q eq => ?_
  refine spec_bind (zero8 L) fun a4 _ => spec_bind (copies_ok _ a4 (eights_clone L a4) 8#usize) fun ws ew => ?_
  refine spec_bind (zero8 L) fun a5 _ => spec_bind eight fun i5 f5 => spec_bind (copies_ok _ a5 (eights_clone L a5) i5) fun fs ef => ?_
  refine spec_bind (spread_all_spec w64' L root c.powers.deref (by simp [hp.length]; omega)) fun ps ⟨lps, gps⟩ => ?_
  simp only [deref_val, hp.length] at lps gps
  refine spec_bind (lanes_default L) fun d hd => spec_bind (copies_ok _ _ (eights_clone L _) 65#usize) fun sums es => ?_
  refine spec_bind (ceil_ok size 8#usize (by simp)) fun stop e2 => ?_
  have e2 : stop.val = upto (upto c.entries.val.length 8) 8 := by rw [← e1]; simpa [upto] using e2
  refine spec_bind (runs_spec w64' L root c hp s cnt hl he stop e2 room hr u v p q ws fs ps sums (lu.trans f1) (lv.trans f2) (by simp [ep, f3])
    (by simp [eq, f4]) (by simp [ew]) (by simp [ef, f5]) lps (fun l hl j hj => by rw [gps l hl, hp.each j hj]) (by rw [es, List.length_replicate]; rfl)
    fun l j => by rw [es]; exact rd_replicate _ (ev_repeat (hd l)) j) ?_
  rintro ⟨u1, v1, p1, q1, s1⟩ ⟨l1, g⟩
  refine spec_bind (totals_spec' w64' L root s1 (by omega) _ rfl) fun r ⟨lr, gr⟩ => ?_
  refine spec_bind (wipe_polys L u1) fun _ _ => spec_bind (wipe_polys L v1) fun _ _ => spec_bind (wipe_eights L p1) fun _ _ => ?_
  refine spec_bind (wipe_eights L q1) fun _ _ => spec_bind (wipe_eights L s1) fun _ _ => (spec_ok _).2 ?_
  have all (k o : ℕ) : upToPlace x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (upto c.entries.val.length 8) (8 * stop.val) k o =
      crs (leftAt x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val) (rightAt (pts z m cnt s) c.entries.val)
        (256 * upto c.entries.val.length 8) k o := by
    have := le_mul_upto (upto c.entries.val.length 8) (b := 8) (by norm_num)
    rw [crs_places, upToPlace, ← sum_subset (range_subset_range.2 (e2 ▸ this)) fun i _ hi => if_neg (by simpa using hi)]
    exact sum_congr rfl fun i hi => if_pos (mem_range.1 hi)
  refine ⟨lr, fun k hk => ?_, fun o ho k hk => ?_⟩
  · rw [gr _ (by omega), ← all]; exact g.1 k hk
  · rw [gr _ (by omega), gr _ (by omega), ← all, ← all]; exact g.2 o ho k hk

end Refine.SeedEngine.Polys.Ring
