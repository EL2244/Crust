import Refine.MoulinMajorityFull.Proof.CheckCalls
import Refine.MoulinMajorityFull.Proof.CheckFirst
import Refine.MoulinMajorityFull.Proof.CheckSecond
open _root_.Rust Moulin MoulinMajority moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Common (Bytes)
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable [X : MoulinMajority.Rust.Ext] {P : Plan} {c : check.Check} {ch : ℕ → Moulin.Fp}

def Deals (P : Plan) (c : check.Check) (ch : ℕ → Moulin.Fp) : Prop :=
  c.products.val = P.products ∧ Tab IsP c.points.plain.val (32 + 16 * P.k1 + 16 * P.k2) ch
def Keeps (P : Plan) (c : check.Check) (v : Vals) : Prop :=
  Tab IsP c.points.kept.val (P.kept + 8) (fun k => (v k).1) ∧ Tab IsQ c.points.kept_q.val (P.keptModQ + 16) fun k => (v k).2
def First (P : Plan) (c : check.Check) (ch : ℕ → Moulin.Fp) (cl : Pairs) (kept plain : Bytes) : Prop :=
  Deals P c ch ∧ (∃ ys, Tab Is4 c.x.val (P.k1 * P.k2) cl.x ∧ Tab IsP c.y.val (P.k1 * P.k2) ys ∧
    ∀ n < P.k1 * P.k2, cl.y n = algebraMap Moulin.Fp E4 (ys n)) ∧ Tab Is4 c.z.val 1 (fun _ => cl.z) ∧
    bytes c.kept_fits.val = kept ∧ bytes c.plain_fit.val = plain
def Second (P : Plan) (c : check.Check) (ch : ℕ → Moulin.Fp) (cl : Pairs) (kept plain : Bytes) : Prop :=
  Deals P c ch ∧ Tab Is4 c.folded_x.val (P.k2 + 1) cl.x ∧ Tab Is4 c.folded_y.val (P.k2 + 1) cl.y ∧
    Tab Is4 c.z.val 1 (fun _ => cl.z) ∧ bytes c.kept_fits.val = kept ∧ bytes c.plain_fit.val = plain
omit X in
theorem Deals.full (h : Deals P c ch) : alloc.vec.Vec.is_empty Global c.points.plain = ok false := by
  have := h.2.1
  simp only [alloc.vec.Vec.is_empty, ok.injEq]; rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
omit X in
theorem Tab.of_slice {α β : Type} {R : α → β → Prop} {l l' : List α} {n a b : ℕ} {f : ℕ → β} (h : Tab R l n f)
    (e : l' = l.slice a b) (m : ℕ) (hb : b ≤ n) (hm : m = b - a) : Tab R l' m fun i => f (a + i) := e ▸ hm ▸ h.slice hb
omit X in
theorem Tab.of_drop {α β : Type} {R : α → β → Prop} {l l' : List α} {n a : ℕ} {f : ℕ → β} (h : Tab R l n f)
    (e : l' = l.drop a) (m : ℕ) (hm : m = n - a) : Tab R l' m fun i => f (a + i) := e ▸ hm ▸ h.drop a
omit X in
theorem empty_tab {α β : Type} {R : α → β → Prop} (f : ℕ → β) : Tab R (Array.to_slice (Std.Array.empty α)).val 0 f := Tab.nil f

omit X in
theorem kept_fits {ρ : E4 × MoulinMajority.Kq} {v : Vals} {a b : alloc.vec.Vec U8} (ha : bytes a.val = MoulinMajority.pack [(false, 8)] (fitSum (0 + P.kept, P.keptModQ) ρ v))
    (hb : bytes b.val = MoulinMajority.pack [(true, 16)] (fitSum (P.kept, 0 + P.keptModQ) ρ v)) : check.joined a.deref b.deref ⦃ w =>
      bytes w.val = MoulinMajority.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) ρ v) ⦄ := by
  have l1 : a.val.length = 44 := length_of_pack ha
  have l2 : b.val.length = 46 := length_of_pack hb
  refine spec_mono (joined_spec _ _ (by simp only [deref_val]; scalar_tac)) fun w hw => ?_
  rw [hw, deref_val, deref_val, bytes_append, ha, hb, pack_pq, Nat.zero_add, Nat.zero_add]
theorem first_other (link1 : link.Link) (prog : program.Program) {r : Kp} {rq : field.Kq} {ρ : E4 × MoulinMajority.Kq} (hr : Is4 r ρ.1)
    (hq : Is8 rq ρ.2) {v : Vals} (hk : Keeps P c v) (h : c.points.plain.val = []) :
    check.Check.first c link1 (r, rq) prog ⦃ w => w.1.val = [] ∧ w.2.points.plain.val = [] ∧
      bytes w.2.kept_fits.val = MoulinMajority.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) ρ v) ⦄ := by
  unfold check.Check.first
  step as ⟨s, hs⟩; step as ⟨s2, hs2⟩; step as ⟨s4, hs4⟩; step as ⟨e, he⟩; step as ⟨k, ek⟩
  subst he ek
  step with fit_sum_p (m' := P.keptModQ) (v := v) hr (empty_tab _) (by simpa [-Rust.deref_val] using hk.1.deref) as ⟨a, ha⟩
  step as ⟨a', ea⟩; step as ⟨e, he⟩; step as ⟨k, ek⟩; subst ea he ek
  step with fit_sum_q (m' := P.kept) (v := v) hq (empty_tab _) (by simpa [-Rust.deref_val] using hk.2.deref) as ⟨b, hb⟩
  step as ⟨b', eb⟩; subst eb
  step with kept_fits ha hb as ⟨j, hj⟩; step as ⟨j', ej⟩; step as ⟨p, ep⟩; subst ej ep
  simp [alloc.vec.Vec.is_empty, h, hj]
theorem first_spec (laws : ring.HeldLaws X) (hP : Sized P) (link1 : link.Link) (prog : program.Program) {r : Kp}
    {rq : field.Kq} {ρ : E4 × MoulinMajority.Kq} (hr : Is4 r ρ.1) (hq : Is8 rq ρ.2) {v pv : Vals} (hk : Keeps P c v) {n : ℕ}
    (hd : Deals P c ch) (hch : ∀ k, ch k = (pv (n + k)).1) {cl : Pairs} {ys : ℕ → Moulin.Fp}
    (hplain : program.Program.plain prog ⦃ s => Tab IsP s.val n fun k => (pv k).1 ⦄)
    (hweigh : ∀ len : Usize, len.val = P.k1 * P.k2 → program.Program.weigh prog r len ⦃ w =>
      Tab Is4 w.1.val (P.k1 * P.k2) cl.x ∧ Tab IsP w.2.1.val (P.k1 * P.k2) ys ∧ Tab Is4 w.2.2.val 1 fun _ => cl.z ⦄)
    (hy : ∀ n < P.k1 * P.k2, cl.y n = algebraMap Moulin.Fp E4 (ys n)) {post : alloc.vec.Vec U8 → Prop}
    (pad : ∀ w, Tab IsP w.val (16 * P.k1 - 16) (flatten (P.second.masked cl fun m => quadAt ch (24 + 8 * m))) →
      engine.padded link1 w ⦃ post ⦄) :
    check.Check.first c link1 (r, rq) prog ⦃ w => post w.1 ∧ First P w.2 ch cl
      (MoulinMajority.pack [(false, 8), (true, 16)] (fitSum (P.kept, P.keptModQ) ρ v))
      (MoulinMajority.pack [(false, 8)] (fitSum (n + (24 + 16 * P.k1 + 16 * P.k2), 0) ρ pv)) ⦄ := by
  have := hP.bounds
  unfold check.Check.first
  step as ⟨s, hs⟩; step as ⟨s2, hs2⟩; step as ⟨s4, hs4⟩; step as ⟨e, he⟩; step as ⟨k, ek⟩
  subst he ek
  step with fit_sum_p (m' := P.keptModQ) (v := v) hr (empty_tab _) (by simpa [-Rust.deref_val] using hk.1.deref) as ⟨a, ha⟩
  step as ⟨a', ea⟩; step as ⟨e, he⟩; step as ⟨k, ek⟩; subst ea he ek
  step with fit_sum_q (m' := P.kept) (v := v) hq (empty_tab _) (by simpa [-Rust.deref_val] using hk.2.deref) as ⟨b, hb⟩
  step as ⟨b', eb⟩; subst eb
  step with kept_fits ha hb as ⟨j, hj⟩; step as ⟨j', ej⟩; step as ⟨p, ep⟩; subst ej ep
  simp only [hd.full, bind_tc_ok, Bool.false_eq_true, if_false]
  step with hplain as ⟨pl, hpl⟩; step as ⟨p, ep⟩; subst ep
  have h2 : Tab IsP c.points.plain.deref.val (24 + 16 * P.k1 + 16 * P.k2 + 8) fun k => (pv (n + k)).1 := by
    rw [show 24 + 16 * P.k1 + 16 * P.k2 + 8 = 32 + 16 * P.k1 + 16 * P.k2 by omega]; exact hd.2.deref.congr fun k _ => hch k
  step with fit_sum_p (m' := 0) hr hpl h2 as ⟨f, hf⟩
  step with pieces_spec _ hd.1 hP as ⟨k1, k2, pc, e, h1, h2⟩
  step as ⟨i, hi⟩; simp only [e] at hi; obtain rfl : i = k1 := hi
  step as ⟨i1, hi⟩; simp only [e] at hi; obtain rfl : i1 = k2 := hi
  step as ⟨len, hl⟩
  step with hweigh len (by rw [hl, h1, h2]) as ⟨x, y, z, hx, hy', hz⟩
  step as ⟨i3, hi⟩; simp only [e] at hi; obtain rfl : i3 = i := hi
  step as ⟨x', ex⟩; step as ⟨y', ey⟩; subst ex ey
  step with first_products_spec laws hP _ h1 hx.deref hy'.deref hy as ⟨pr, hpr⟩
  step as ⟨pr', ep⟩; subst ep
  step with starts_spec (P := P) as ⟨s0, s1, s2, st, es, e0, _, _⟩
  step as ⟨i4, hi⟩; simp only [es] at hi; obtain rfl : i4 = s0 := hi
  refine spec_bind (masked_spec (post := post) _ hd.2 link1 hpr.deref i4 (by omega) fun w hw => pad w ?_) fun w hw => ?_
  · rw [show 16 * P.k1 - 16 = 8 * (2 * P.k1 - 2) by omega]
    exact hw.congr fun m _ => by simp only [e0, Nat.mul_add]; rfl
  · exact ⟨hw, hd, ⟨ys, hx, hy', hy⟩, hz, hj, hf⟩
theorem second_other (link1 : link.Link) (sums : Slice field.Fp) (r : Kp) (h : c.points.plain.val = []) :
    check.Check.second c link1 sums r ⦃ w => w.1.val = [] ∧ w.2 = c ⦄ := by
  unfold check.Check.second
  step as ⟨p, ep⟩; subst ep
  simp [alloc.vec.Vec.is_empty, h]
theorem second_spec (hP : Sized P) (link1 : link.Link) {cl : Pairs} {kept plain : Bytes} (h : First P c ch cl kept plain)
    {sums : Slice field.Fp} {s : ℕ → Moulin.Fp} (hs : Tab IsP sums.val (16 * P.k1 - 16) s) {τ : Sums}
    (hτ : ∀ m < 2 * P.k1 - 2, nth τ m = quadAt s (8 * m)) {r : Kp} {ρ : E4} (hr : Is4 r ρ) {post : alloc.vec.Vec U8 → Prop}
    {c₃ : Pairs} (e₃ : c₃ = (P.second.folded cl (fun m => quadAt ch (24 + 8 * m)) τ ρ).cons (quadAt ch (16 * P.k1 + 8))
      (quadAt ch (16 * P.k1 + 16)))
    (pad : ∀ w, Tab IsP w.val (16 * P.k2) (flatten (P.fourth.masked c₃ fun m => quadAt ch (16 * P.k1 + 24 + 8 * m))) →
      engine.padded link1 w ⦃ post ⦄) :
    check.Check.second c link1 sums r ⦃ w => post w.1 ∧ Second P w.2 ch c₃ kept plain ⦄ := by
  have := hP.bounds
  obtain ⟨hd, ⟨ys, hx, hy, hc⟩, hz, hk, hp⟩ := h
  rw [show 16 * P.k1 - 16 = 8 * (2 * P.k1 - 2) by omega] at hs
  unfold check.Check.second
  step as ⟨p, ep⟩; subst ep
  simp only [hd.full, bind_tc_ok, Bool.false_eq_true, if_false]
  step with pieces_spec _ hd.1 hP as ⟨k1, k2, pc, e, h1, h2⟩
  step as ⟨i, hi⟩; simp only [e] at hi; obtain rfl : i = k1 := hi
  step with starts_spec c hd.1 hP as ⟨s0, s1, s2, st, es, e0, e1, e2⟩
  step with roots_as_points_spec (P := P) _ h1 as ⟨pa, hp1, hp2⟩
  obtain ⟨pts, all⟩ := pa
  step as ⟨j, hj⟩; simp only [es] at hj; obtain rfl : j = s0 := hj
  step with unmasked_spec c hd.2 hs as ⟨h, hh⟩
  replace hh : Tab Is4 h.val (2 * P.k1 - 2) fun m => nth τ m + quadAt ch (24 + 8 * m) :=
    hh.congr fun m hm => by rw [hτ m hm, e0, Nat.mul_add]
  step with weights_at_spec hr (points := all.deref) hp2.deref as ⟨w, hw⟩
  step with vec_get w _ hw as ⟨w0, hw0⟩; step as ⟨z, ez⟩; subst ez
  step with vec_get _ _ hz as ⟨z0, hz0⟩; step as ⟨h', eh⟩; subst eh
  have := hh.1; have := hw.1; have := hz.1
  step as ⟨i1, hi1⟩; step as ⟨l, el, _⟩
  have hl := hh.of_slice el (P.k1 - 1) (by omega) (by omega)
  step with less_spec hz0 hl as ⟨f2, hf2⟩; step as ⟨f3, hf3⟩
  step as ⟨w1, ew, _⟩
  have hw1 := hw.of_drop ew (2 * P.k1 - 2) (by scalar_tac)
  step as ⟨h', eh⟩; subst eh
  step with inner_spec hw1 hh.deref as ⟨f4, hf4⟩; step as ⟨f5, hf5⟩
  step as ⟨z', back, ez, eb⟩; subst ez eb
  step with vec_mut as ⟨_, bk, hbk⟩
  step as ⟨n1, _⟩; step as ⟨n2, _⟩; step as ⟨p, ep⟩; subst ep
  step as ⟨j1, hj⟩; simp only [es] at hj; obtain rfl : j1 = s1 := hj
  step with kp_at hd.2.deref as ⟨x0, hx0⟩; step as ⟨p, ep⟩; subst ep
  step as ⟨j2, hj⟩; simp only [es] at hj; obtain rfl : j2 = j1 := hj
  step as ⟨j3, hj3⟩
  step with kp_at hd.2.deref as ⟨y0, hy0⟩
  step with weights_at_spec hr (points := pts.deref) hp1.deref as ⟨v, hv⟩
  step as ⟨x', ex⟩; step as ⟨y', ey⟩; subst ex ey
  rw [show 8 * j2.val = 16 * P.k1 + 8 by omega] at hx0
  rw [show 8 * j3.val = 16 * P.k1 + 16 by omega] at hy0
  step with fold_spec (by omega) (by omega) (by omega) hv.deref hx.deref hy.deref (pair := Array.make 2#usize [x0, y0])
    (((Tab.nil _).push hx0).push hy0) as ⟨fx, fy, hfx, hfy⟩
  simp only [core.mem.drop, bind_tc_ok]
  step as ⟨a, ea⟩; step as ⟨b, eb⟩; subst ea eb
  replace hfx : Tab Is4 a.val (P.k2 + 1) c₃.x := hfx.congr fun n hn => by
    subst e₃; cases n with
    | zero => rfl
    | succ n => exact (if_pos (Nat.lt_of_succ_lt_succ hn)).symm
  replace hfy : Tab Is4 b.val (P.k2 + 1) c₃.y := hfy.congr fun n hn => by
    subst e₃; cases n with
    | zero => rfl
    | succ n => exact ((if_pos (Nat.lt_of_succ_lt_succ hn)).trans (second_y P hc ρ (Nat.lt_of_succ_lt_succ hn))).symm
  step with second_products_spec hP hfx.deref hfy.deref as ⟨pr, hpr⟩
  step as ⟨pr', ep⟩; subst ep
  step as ⟨j4, hj⟩; simp only [es] at hj; obtain rfl : j4 = s2 := hj
  refine spec_bind (masked_spec (post := post) _ hd.2 link1 hpr.deref j4 (by omega) fun w hw => pad w ?_) fun w hw => ?_
  · rw [show 16 * P.k2 = 8 * (2 * P.k2) by omega]
    exact hw.congr fun m _ => by
      simp only [e2, show ∀ m, 8 * (2 * P.k1 + 3 + m) = 16 * P.k1 + 24 + 8 * m by intro m; omega]; rfl
  · refine ⟨hw, hd, hfx, hfy, ?_, hk, hp⟩
    show Tab Is4 (bk f5).val _ _
    rw [hbk]
    refine hz.set (g := fun _ => c₃.z) ?_ fun j hj h0 => absurd (by omega) h0
    rw [e₃]; show Is4 f5 (P.second.folded cl _ τ ρ).z
    rw [second_z]
    simpa [Nat.add_comm 1] using hf5
omit X in
theorem last_other (sums : Slice field.Fp) (r : Kp) (h : c.points.plain.val = []) :
    check.Check.last c sums r ⦃ w => w.val = c.kept_fits.val ⦄ := by
  unfold check.Check.last
  step as ⟨p, ep⟩; subst ep
  simp only [alloc.vec.Vec.is_empty, h, List.isEmpty_nil, bind_tc_ok, if_true]
  step as ⟨p, ep⟩; rw [ep]
  obtain ⟨⟨s'⟩, e, h⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 c.kept_fits.deref fun _ _ => rfl)
  rw [e, spec_ok, ← deref_val c.kept_fits, h]; rfl
omit X in
theorem last_spec (hP : Sized P) {cl : Pairs} {kept plain : Bytes} (h : Second P c ch cl kept plain) (hk' : kept.length = 90)
    (hp' : plain.length = 44) {sums : Slice field.Fp} {s : ℕ → Moulin.Fp} (hs : Tab IsP sums.val (16 * P.k2) s) {τ : Sums}
    (hτ : ∀ m < 2 * P.k2, nth τ m = quadAt s (8 * m)) {r : Kp} {ρ : E4} (hr : Is4 r ρ) {c₅ : Pairs}
    (e₅ : c₅ = P.fourth.folded cl (fun m => quadAt ch (16 * P.k1 + 24 + 8 * m)) τ ρ) : check.Check.last c sums r ⦃ w =>
      bytes w.val = kept ++ (MoulinMajority.pack [(false, 24)] (ofP (flatten (nth ![c₅.x 0, c₅.y 0, c₅.z]))) ++ plain) ⦄ := by
  have := hP.bounds
  obtain ⟨hd, hx, hy, hz, hk, hp⟩ := h
  rw [show 16 * P.k2 = 8 * (2 * P.k2) by omega] at hs
  unfold check.Check.last
  step as ⟨p, ep⟩; subst ep
  simp only [hd.full, bind_tc_ok, Bool.false_eq_true, if_false]
  step with pieces_spec _ hd.1 hP as ⟨k1, k2, pc, e, h1, h2⟩
  step as ⟨i, hi⟩; simp only [e] at hi; obtain rfl : i = k2 := hi
  step with starts_spec c hd.1 hP as ⟨s0, s1, s2, st, es, e0, e1, e2⟩
  step as ⟨j, hj⟩; simp only [es] at hj; obtain rfl : j = s2 := hj
  step with unmasked_spec c hd.2 hs as ⟨h, hh⟩
  replace hh : Tab Is4 h.val (2 * P.k2) fun m => nth τ m + quadAt ch (16 * P.k1 + 24 + 8 * m) :=
    hh.congr fun m hm => by rw [hτ m hm, e2, show 8 * (2 * P.k1 + 3 + m) = 16 * P.k1 + 24 + 8 * m by omega]
  step as ⟨i1, hi1⟩; step with integers_as_points_spec as ⟨p1, hp1⟩
  rw [hi1, h2] at hp1
  step with weights_at_spec hr (points := p1.deref) hp1.deref as ⟨all, ha⟩
  step with integers_as_points_spec as ⟨p2, hp2⟩
  rw [h2] at hp2
  step with weights_at_spec hr (points := p2.deref) hp2.deref as ⟨w, hw⟩
  step as ⟨l0, el0⟩; step as ⟨x', ex⟩; subst ex
  have t0 : Tab IsP l0.val 0 (flatten (nth ![c₅.x 0, c₅.y 0, c₅.z])) := by rw [el0]; exact Tab.nil _
  have put {a b : alloc.vec.Vec field.Fp} {f : Kp} {s : Slice field.Fp} (e : ℕ) (ha : Tab IsP a.val (8 * e)
      (flatten (nth ![c₅.x 0, c₅.y 0, c₅.z]))) (hf : Is4 f (nth ![c₅.x 0, c₅.y 0, c₅.z] e)) (es : s = f.to_slice)
      (eb : b.val = a.val ++ s.val) : Tab IsP b.val (8 * (e + 1)) (flatten (nth ![c₅.x 0, c₅.y 0, c₅.z])) := by
    rw [eb, es, Nat.mul_succ, Array.val_to_slice]
    exact ha.append ((is4_iff.1 hf).congr fun k hk => (part_quads _ _ _ hk).symm)
  have := t0.1
  step with inner_spec hw.deref hx.deref as ⟨f, hf⟩; step as ⟨s4, es4⟩; step as ⟨l1, el1⟩
  have t1 := put 0 t0 (by rw [e₅]; show Is4 f (P.fourth.ext cl.x ρ 0); rwa [fourth_ext]) es4 el1
  have := t1.1
  step as ⟨y', ey⟩; subst ey
  step with inner_spec hw.deref hy.deref as ⟨g, hg⟩; step as ⟨s7, es7⟩; step as ⟨l2, el2⟩
  have t2 := put 1 t1 (by rw [e₅]; show Is4 g (P.fourth.ext cl.y ρ 0); rwa [fourth_ext]) es7 el2
  have := t2.1; have := hh.1; have := ha.1
  step with vec_get all _ ha as ⟨a0, ha0⟩; step as ⟨h', eh⟩; subst eh
  step with vec_get _ _ hh as ⟨h0, hh0⟩; step as ⟨f4, hf4⟩
  step with vec_get all _ ha as ⟨a1, ha1⟩; step as ⟨z', ez⟩; subst ez
  step with vec_get _ _ hz as ⟨z0, hz0⟩; step as ⟨h'', eh⟩; subst eh
  step as ⟨s8, es8, _⟩
  have h8 := hh.of_slice es8 (P.k2 - 1) (by omega) (by scalar_tac)
  step with less_spec hz0 h8 as ⟨f7, hf7⟩; step as ⟨f8, hf8⟩; step as ⟨f9, hf9⟩
  step as ⟨s9, es9, _⟩
  have h9 := ha.of_drop es9 (2 * P.k2 - 1) (by scalar_tac)
  step as ⟨h', eh⟩; subst eh
  step as ⟨s10, es10, _⟩
  have h10 := hh.of_drop es10 (2 * P.k2 - 1) (by scalar_tac)
  step with inner_spec h9 h10 as ⟨f10, hf10⟩; step as ⟨f11, hf11⟩; step as ⟨s11, es11⟩
  refine spec_bind (secret_extend l2 s11 (by rw [es11, Array.val_to_slice, t2.1, (is4_iff.1 hf11).1]; scalar_tac)) fun l3 el3 => ?_
  have t3 := put 2 t2 (by
    rw [e₅]; show Is4 f11 (P.fourth.folded cl _ τ ρ).z
    rw [fourth_z P _ _ _ _ (by omega)]
    simpa [Nat.add_comm 1, Nat.add_comm 2] using hf11) es11 el3
  step as ⟨l', el⟩; subst el
  step with write_p t3.deref as ⟨b, hb⟩; step as ⟨b1, eb⟩; step as ⟨b2, eb2⟩; step as ⟨q, eq⟩; subst eb eb2 eq
  have lb : b2.val.length = 132 := length_of_pack hb
  have lp : c.plain_fit.val.length = 44 := by rw [← bytes_length, hp, hp']
  have lk : c.kept_fits.val.length = 90 := by rw [← bytes_length, hk, hk']
  refine spec_bind (joined_spec _ _ (by simp only [deref_val]; scalar_tac)) fun d hd' => ?_
  step as ⟨d1, ed⟩; step as ⟨k', ek⟩; step as ⟨d2, ed2⟩; subst ed ek ed2
  simp only [deref_val] at hd'
  refine spec_mono (joined_spec _ _ (by simp only [deref_val, hd', List.length_append]; scalar_tac)) fun o ho => ?_
  rw [ho, deref_val, deref_val, hd', bytes_append, bytes_append, hk, hb, hp]
end Refine.MoulinMajorityFull.Check
