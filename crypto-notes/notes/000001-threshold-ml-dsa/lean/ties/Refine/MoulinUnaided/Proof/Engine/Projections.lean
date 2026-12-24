import Refine.MoulinUnaided.Proof.Engine.Key
import Refine.MoulinUnaided.Proof.Engine.Bridged
/-! # src/engine/lattice.rs: the party's projections -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.lattice engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
set_option maxRecDepth 4000
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
omit X in
theorem sum_stride {d : ℕ} (hd : Stride d) {y : O} (hy : In d y) (φ : ℕ → ℤ) :
    ∑ n ∈ range 16384, φ (n / d) * co y n = ∑ m ∈ range (16384 / d), φ m * co y (d * m) := by
  obtain ⟨p1, p2, p3⟩ := hd.split
  refine (sum_of_injOn (d * ·) (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left p1 e) (fun m hm => ?_) (fun n hn out => ?_)
    fun m _ => by rw [Nat.mul_div_cancel_left _ p1]).symm
  · exact mem_range.2 (p3 ▸ Nat.mul_lt_mul_of_pos_left (mem_range.1 hm) p1)
  · rw [(In_iff hd.dvd).1 hy n, mul_zero]
    rintro ⟨m, rfl⟩
    exact out ⟨m, mem_coe.2 (mem_range.2 (Nat.lt_of_mul_lt_mul_left (a := d) (by rw [p3]; exact mem_range.1 hn))), rfl⟩
omit X in
theorem sum_blocks {d : ℕ} (hd : Stride d) (F : ℕ → ℤ) (v : ℕ → O) (n : ℕ) : ∑ c ∈ range (16384 / d * n), F c * coefs d v c =
    ∑ e ∈ range n, ∑ m ∈ range (16384 / d), F (16384 / d * e + m) * co (v e) (d * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add_one, sum_range_add, ih, sum_range_succ]; congr 1
    refine sum_congr rfl fun m hm => ?_
    rw [coefs, Nat.mul_add_div hd.pos, Nat.div_eq_of_lt (mem_range.1 hm), Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hm), add_zero]
omit X in
theorem coin1_congr {E : Scene G} (h : E.t = D.t) (f) : coin1 E f = coin1 D f := by
  unfold coin1; simp only [Scene.T, h]
/-- The row r of an entry of m elements from column pos on. -/
def rowSum (f : Stream) (d pos m : ℕ) (v : ℕ → O) : ℤ := ∑ c ∈ range (16384 / d * m), entryAt f (pos + c) * coefs d v c
omit X in
/-- The model's projections, in the order of the code, for a party whose entries vanish at the other seats. -/
theorem proj_eq {E : Scene G} {f} (h1 : E.c1 = coin1 E f) (cap : E.L.cts ≤ 176) (few : E.T ≤ 128) {j p} (hp : (signers E)[p]? = some j) (v : Slot G → O)
    (zero : ∀ i ∈ E.t.old, ∀ e, i ≠ j → v (.rk i e) = 0 ∧ v (.e2 i e) = 0)
    (ins : (∀ e, In 16 (v (.rk j e)) ∧ In 16 (v (.e2 j e))) ∧ ∀ g, In 16 (v (.e3 g))) (r : Fin 256) :
    E.proj v 0 r = rowSum (f 1 r) 1 0 E.L.cts (nth fun k => v (.ph k)) ∧
    E.proj v 1 r = rowSum (f 2 r) 1 0 1 (fun _ => v .sk) + rowSum (f 2 r) 1 16384 1 (fun _ => v .uk) +
      rowSum (f 2 r) 1 32768 1 (fun _ => v (.e0 0)) + rowSum (f 2 r) 1 49152 1 (fun _ => v (.e1 0)) ∧
    E.proj v 2 r = rowSum (f 3 r) 16 (12288 * p) 6 (nth fun e => v (.rk j e)) +
      rowSum (f 3 r) 16 (12288 * p + 6144) 6 (nth fun e => v (.e2 j e)) + rowSum (f 3 r) 16 (12288 * E.T) 32 (nth fun g => v (.e3 g)) := by
  have ent (s) : ∑ n ∈ range 16384, E.entry r s n * co (v s) n =
      ∑ n ∈ range 16384, entryAt (f (column E n s).1 r) (column E n s).2 * co (v s) n := sum_congr rfl fun n hn => by
    have := entry_coin1 E f E.V r s (mem_range.1 hn); rw [← h1] at this; rw [← this]
  have s1 : Stride 1 := .inl rfl
  have s16 : Stride 16 := by simp [Stride]
  have one (g : Stream) (a : ℕ) (y : O) : ∑ n ∈ range 16384, entryAt g (a + n) * co y n = ∑ m ∈ range (16384 / 1), entryAt g (a + m) * co y (1 * m) := by
    simpa only [Nat.div_one] using sum_stride s1 (in_any y) fun m => entryAt g (a + m)
  obtain ⟨lt, ej⟩ := List.getElem?_eq_some_iff.1 hp
  have idx : (rankIn E.t.old j).val = p := (rank_idx few (((signers_facts E).2.2 j).1 (ej ▸ List.getElem_mem lt))).trans
    (ej ▸ (signers_facts E).2.1.idxOf_getElem _ lt)
  let F (s : Slot G) := ∑ n ∈ range 16384, E.entry r s n * co (v s) n
  refine ⟨(sum_has0 (E := E) (F := F)).trans ?_, (sum_has1 (E := E) (F := F)).trans ?_, (sum_has2 (E := E) (F := F)).trans ?_⟩ <;> simp only [F, rowSum, ent]
  · rw [sum_blocks s1]
    refine sum_bij (fun k _ => k.val) (fun k hk => mem_range.2 (mem_filter.1 hk).2) (fun _ _ _ _ e => Fin.ext e)
      (fun k hk => ⟨⟨k, (mem_range.1 hk).trans_le cap⟩, mem_filter.2 ⟨mem_univ _, mem_range.1 hk⟩, rfl⟩) fun k _ => ?_
    simp only [column, nth, k.2, dif_pos, zero_add, one, Nat.div_one]
  · simp only [sum_blocks s1, column, sum_range_one, mul_zero, zero_add, ← one]
  · rw [sum_eq_single_of_mem j ((signers_facts E).2.2 j |>.1 (ej ▸ List.getElem_mem lt)) fun i hi ne => by
      simp [(zero i hi _ ne).1, (zero i hi _ ne).2, co_zero]]
    simp only [sum_blocks s16, column, idx, ← Fin.sum_univ_eq_sum_range (n := 6), ← Fin.sum_univ_eq_sum_range (n := 32), nth, Fin.is_lt, dif_pos]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · exact sum_congr rfl fun e _ => (sum_stride s16 (ins.1 e).1 fun m => entryAt _ (12288 * p + 1024 * e + m)).trans (by simp only [add_assoc])
    · exact sum_congr rfl fun e _ => (sum_stride s16 (ins.1 e).2 fun m => entryAt _ (12288 * p + 6144 + 1024 * e + m)).trans (by simp only [add_assoc])
    · exact sum_congr rfl fun g _ => (sum_stride s16 (ins.2 g) fun m => entryAt _ (12288 * E.T + 1024 * g + m)).trans (by simp only [add_assoc])
theorem vec_clone' {T} (I : core.clone.Clone T) (h : ∀ a, I.clone a = ok a) (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone I v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun a _ => h a)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem clone_wide (W) (v : alloc.vec.Vec I128) :
    moulin_core.secret.Secret.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec core.clone.CloneI128) W v = ok v := by
  unfold moulin_core.secret.Secret.Insts.CoreCloneClone.clone
  simp only [vec_clone' core.clone.CloneI128 (fun _ => rfl) v, bind_tc_ok]
theorem add_short {q f i pos y d n v b} {l : alloc.vec.Vec I64} (h : ProjectorAt q f i pos y) (hl : Short l.val d n v b)
    (hn : spanOf i ∣ 16384 / d * n) (most : pos + 16384 / d * n ≤ 2 ^ 22) : engine.project.Projector.add q l.deref ⦃ q =>
      ProjectorAt q f i (pos + 16384 / d * n) fun r => y r + rowSum (f r) d pos n v ⦄ :=
  projector_add h l.deref (by rw [deref_val]; exact hl.ints) hn most
theorem finish_as {q f i pos y x} (h : ProjectorAt q f i pos y) (most : pos ≤ 2 ^ 22) (l : Slice I128) (hl : Ints l.val 256 x)
    (small : ∀ r < 256, |x r| < 2 ^ 70) (z : ℕ → ℤ) (e : ∀ r, y r = z r) :
    engine.project.Projector.finish q l ⦃ l => Ints l.val 256 (x + z) ∧ ∀ r < 256, |z r| ≤ 2 ^ 85 ⦄ :=
  funext e ▸ projector_finish h most l hl small
omit X in
theorem sv (v : alloc.vec.Vec I128) (i l) : (v.setSlice! i l).val = v.val.setSlice! i l := by
  simp [alloc.vec.Vec.setSlice!]; rfl
theorem own_rk {x : engine.relations.Values} {w b} (h : OpenAre D {P.j} x w b) (hP : InPlace P D) {β} {g : _ → Result β} {post}
    (k : ∀ r : alloc.vec.Vec I64, Short r.val 16 6 (nth fun e => w (.rk P.j e)) b → g r ⦃ post ⦄) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x.rk P.s.place >>= g) ⦃ post ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hP.place
  have len := h.rk.length_eq
  have := List.forall₂_iff_get.1 h.rk |>.2 P.s.place.val (by omega) lt
  simp only [List.get_eq_getElem, e, mem_singleton, if_true] at this
  step as ⟨r, hr⟩
  exact k r (hr ▸ this)
include hH hP in
set_option maxHeartbeats 800000 in
theorem projections_spec {e s} (hb : Base P D e s) (hph : PhasesAre e.phases.val D (s.D.phase s.x)) (hym : Ints e.ym.val 768 (rows s.x.ym))
    (ymb : ∀ i r, |s.x.ym i r| < 2 ^ 66) (t) : Lattice.projections e t ⦃ o => let f := (coinOf t).stream H
      ∃ y : Fin 3 → Fin 256 → ℤ, Ints o.val 768 (rows (s.x.ym + y)) ∧ (∀ i r, |y i r| ≤ 2 ^ 85) ∧ ∀ r : Fin 256,
        y 0 r = rowSum (f 1 r) 1 0 D.L.cts (nth (s.D.phase s.x)) ∧
        y 1 r = rowSum (f 2 r) 1 0 1 (fun _ => s.x.w .sk) + rowSum (f 2 r) 1 16384 1 (fun _ => s.x.w .uk) +
          rowSum (f 2 r) 1 32768 1 (fun _ => s.x.e0 0) + rowSum (f 2 r) 1 49152 1 (fun _ => s.x.e1 0) ∧
        y 2 r = rowSum (f 3 r) 16 (12288 * P.s.place) 6 (nth fun k => s.x.w (.rk P.j k)) +
          rowSum (f 3 r) 16 (12288 * P.s.place + 6144) 6 (nth fun k => s.x.e (.ua P.j k)) +
          rowSum (f 3 r) 16 (12288 * D.T) 32 (nth fun g => s.x.e (.ub g)) ⦄ := by
  have caps := hP.laid.caps; have few := hP.parties.2; have big := usize_big
  have np : P.s.parties.val.length = D.T := by simpa [nats, (signers_facts D).1] using congrArg List.length hP.parties.1
  have pl : P.s.place.val < D.T := (signers_facts D).1 ▸ (List.getElem?_eq_some_iff.1 hP.place).1
  have rv : engine.params.ROWS.val = 256 := by simp [engine.params.ROWS]
  have len := hym.1
  have small (i) (hi : i < 768) : |rows s.x.ym i| < 2 ^ 70 := by
    rw [rows, nth, nth, dif_pos (show i / 256 < 3 by omega), dif_pos (show i % 256 < 256 by omega)]
    exact (ymb _ _).trans (by norm_num)
  generalize hf : (coinOf t).stream H = f
  let y0 (r : ℕ) := rowSum (f 1 r) 1 0 D.L.cts (nth (s.D.phase s.x))
  let y1 (r : ℕ) := rowSum (f 2 r) 1 0 1 (fun _ => s.x.w .sk) + rowSum (f 2 r) 1 16384 1 (fun _ => s.x.w .uk) +
    rowSum (f 2 r) 1 32768 1 (fun _ => s.x.e0 0) + rowSum (f 2 r) 1 49152 1 (fun _ => s.x.e1 0)
  let y2 (r : ℕ) := rowSum (f 3 r) 16 (12288 * P.s.place) 6 (nth fun k => s.x.w (.rk P.j k)) +
    rowSum (f 3 r) 16 (12288 * P.s.place + 6144) 6 (nth fun k => s.x.e (.ua P.j k)) + rowSum (f 3 r) 16 (12288 * D.T) 32 (nth fun g => s.x.e (.ub g))
  have new (k : Usize) (hk : k.val < 3) : engine.project.Projector.new t k ⦃ p => ProjectorAt p (f (k + 1)) k 0 0 ⦄ :=
    hf ▸ projector_new hH t k hk
  unfold Lattice.projections
  rw [hb.setting, clone_wide]
  simp only [secret_deref, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair, lengths_eq]
  refine spec_bind (new 0#usize (by decide)) fun q0 h0 => spec_bind (add_short h0 hph (by simp [spanOf]) (by omega)) fun q1 h1 => ?_
  step as ⟨s1, b1, p1, l1, k1⟩
  refine spec_bind (finish_as h1 (by omega) s1 (x := rows s.x.ym) ⟨by scalar_tac, fun i hi => by
    rw [← hym.2 i (by omega), p1]; simp_lists⟩ (fun r hr => small r (by omega)) y0 fun _ => zero_add _) fun o1 ⟨g1, m1⟩ => ?_
  refine spec_bind (new 1#usize (by decide)) fun q hq => spec_bind (add_short hq hb.gap.sk (by simp [spanOf]) (by decide)) fun q hq =>
    spec_bind (add_short hq hb.gap.uk (by simp [spanOf]) (by decide)) fun q hq => spec_bind (add_short hq hb.e0 (by simp [spanOf]) (by decide))
    fun q hq => spec_bind (add_short hq hb.e1 (by simp [spanOf]) (by decide)) fun q h2 => ?_
  have a1 : (b1 o1).val.length = 768 := by rw [k1, List.length_setSlice!, len]
  step as ⟨i, hi⟩
  step as ⟨s2, b2, p2, l2, k2⟩
  refine spec_bind (finish_as h2 (by decide) s2 (x := fun r => rows s.x.ym (256 + r)) ⟨by scalar_tac, fun r hr => by
    have := g1.1
    dsimp only; rw [← hym.2 _ (by omega), p2, k1, rv]; simp_lists⟩ (fun r hr => small _ (by omega)) y1 fun _ => by simp [y1]) fun o2 ⟨g2, m2⟩ => ?_
  refine spec_bind (new 2#usize (by decide)) fun q hq => ?_
  step as ⟨j1, e1⟩; step as ⟨j2, e2⟩; step as ⟨j3, e3⟩
  have e3 : j3.val = 12288 * P.s.place.val := by simp [e3, e2, e1]
  refine spec_bind (projector_skip hq j3 (by rw [e3]; exact Dvd.dvd.mul_right (by decide) _)) fun q hq => own_rk hb.opened hP fun rk hrk =>
    spec_bind (add_short hq hrk (by decide) (by omega)) fun q hq => ?_
  step as ⟨z2, ez2⟩
  refine spec_bind (add_short hq (ez2 ▸ hb.errors.e2) (by decide) (by omega)) fun q hq => ?_
  step as ⟨j4, e4⟩; step as ⟨j5, e5⟩; step as ⟨j7, e7⟩; step as ⟨j8, e8⟩; step as ⟨j9, e9⟩
  have e9 : j9.val = 12288 * (D.T - 1 - P.s.place.val) := by simp [e9, e8, e7, e5, e4, np]
  refine spec_bind (projector_skip hq j9 (by rw [e9]; exact Dvd.dvd.mul_right (by decide) _)) fun q hq => ?_
  step as ⟨z3, ez3⟩
  refine spec_bind (add_short hq (ez3 ▸ hb.errors.e3) (by decide) (by omega)) fun q h3 => ?_
  have a2 : (b2 o2).val.length = 768 := by simp [k2, a1]
  step as ⟨i', hi'⟩
  step as ⟨s3, b3, p3, l3, k3⟩
  refine spec_bind (finish_as h3 (by omega) s3 (x := fun r => rows s.x.ym (512 + r)) ⟨by scalar_tac, fun r hr => by
    have := g1.1; have := g2.1
    dsimp only; rw [← hym.2 _ (by omega), p3, k2]; simp only [sv, k1, hi', rv]; simp_lists⟩ (fun r hr => small _ (by omega)) y2 fun _ => by
      simp only [y2, Pi.zero_apply, zero_add, e3, e9, show 12288 * P.s.place.val + 16384 / 16 * 6 + 16384 / 16 * 6 + 12288 * (D.T - 1 - P.s.place.val) = 12288 * D.T by omega]
      rfl) fun o3 ⟨g3, m3⟩ => (spec_ok _).2 ?_
  refine ⟨![fun r => y0 r, fun r => y1 r, fun r => y2 r], ⟨by simp [k3, a2], fun c hc => ?_⟩, fun i r => ?_, fun r => ⟨rfl, rfl, rfl⟩⟩
  rotate_left
  · fin_cases i
    exacts [m1 r r.2, m2 r r.2, m3 r r.2]
  have := g1.1; have := g2.1; have := g3.1
  have row (i : Fin 3) (r) (hr : r < 256) (y : Fin 3 → Fin 256 → ℤ) : rows y (256 * i + r) = y i ⟨r, hr⟩ := by
    rw [rows, show (256 * i.val + r) / 256 = i by omega, show (256 * i.val + r) % 256 = r by omega, nth, nth, dif_pos i.2, dif_pos hr]
  clear_value y0 y1 y2
  simp only [k3, k2, sv, k1, hi', rv]
  by_cases c1 : c < 256
  · have := row 0 c c1; simp only [Fin.val_zero, mul_zero, zero_add] at this
    simp_lists; rw [← getElem!_pos o1.val c (by omega), g1.2 c c1, this, Pi.add_apply, this]; rfl
  by_cases c2 : c < 512
  · obtain ⟨r, rfl⟩ : ∃ r, c = 256 + r := ⟨c - 256, by omega⟩
    have := row 1 r (by omega); simp only [Fin.val_one, mul_one] at this
    simp_lists; rw [← getElem!_pos o2.val r (by omega), g2.2 r (by omega), this, Pi.add_apply, this]; rfl
  · obtain ⟨r, rfl⟩ : ∃ r, c = 512 + r := ⟨c - 512, by omega⟩
    have := row 2 r (by omega); simp only [Fin.val_two] at this
    simp_lists; rw [← getElem!_pos o3.val r (by omega), g3.2 r (by omega), this, Pi.add_apply, this]; rfl
end Refine.MoulinUnaided.Engine
