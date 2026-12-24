import Refine.FrazilLarge.Statement.Batch
import Refine.FrazilLarge.Proof.Facts
import Refine.FrazilLarge.Proof.Keys.Seen
import Refine.LargeEngine.Proof.Calls
import Refine.LargeEngine.Proof.Pointed
import Refine.SeedEngine.Proof.Gr
import Refine.Mldsa.Proof.Scalar
/-! # The wires of u, and the selectors -/
noncomputable section
namespace Refine.FrazilLarge.Script
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made Items)
open frazil_large.batch (Builder Batch)
open large_engine.base (Ring Planes Data)
open large_engine.program (Program Plan Wire Shape To Lifted)
open large_engine.run (Run)
open seed_engine (Abort)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof Finset

theorem see_small (l : List U32) (i : ℕ) : see .Small l i = ((l[i]!).val : ZMod (size .Small)) := by
  rw [see, lane_of_ne (ρ := .Small) nofun, nats_getD!]
theorem turn_spec (x y : Slice U32) (s : Usize) (lx : x.val.length = 64) (ly : y.val.length = 64) (hs : s.val ≤ 64) :
    batch.unfold_loop0_loop0_loop0 ⟨0#usize, 64#usize⟩ x s y ⦃ r => r.val.length = 64 ∧ ∀ i < 64, see .Small r.val i =
      see .Small y.val i + (if i < s.val then -1 else 1) * see .Small x.val ((i + 64 - s.val) % 64) ⦄ := by
  have big := usize_big
  have two (n : ℕ) : ((n % 4294967296 : ℕ) : ZMod (size .Small)) = n := ZMod.natCast_mod n (2 ^ 32)
  unfold batch.unfold_loop0_loop0_loop0
  refine spec_mono (Gr.each_loop _ (fun i (z : U32) => (z.val : ZMod (size .Small)) =
    see .Small y.val i + (if i < s.val then -1 else 1) * see .Small x.val ((i + 64 - s.val) % 64)) _ _ ly.ge ?_ ?_)
    fun r ⟨l, e, _⟩ => ⟨l.trans ly, fun i hi => (see_small ..).trans (e i hi)⟩
  · intro i it it' z hi nx lz ez
    have hi : i.val < 64 := hi
    simp only [batch.unfold_loop0_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨u, hu⟩
    have eu : (u.val : ZMod (size .Small)) = see .Small x.val ((i.val + 64 - s.val) % 64) := by
      rw [see_small, hu, ← ha, ← hb, ← hc, getElem!_pos]
    split <;> rename_i lt <;> simp only [bind_assoc, bind_tc_ok] <;> step as ⟨v, hv⟩ <;> step as ⟨r, hr⟩ <;> refine ⟨_, ?_, by rw [hr]⟩ <;>
      rw [see_small, ← ez, getElem!_pos z.val i.val (by omega), ← hv, ← eu]
    · have := u.hBounds
      rw [if_pos (by scalar_tac), core.num.U32.wrapping_sub_val_eq, Refine.Mldsa.size32, two, Nat.cast_add, Nat.cast_sub (by scalar_tac),
        show ((4294967296 : ℕ) : ZMod (size .Small)) = 0 from ZMod.natCast_self _]
      ring
    · rw [if_neg (by scalar_tac), core.num.U32.wrapping_add_val_eq, Refine.Mldsa.size32, two, Nat.cast_add, one_mul]
  · intro it it' z nx
    simp [batch.unfold_loop0_loop0_loop0.body, nx]
/-- The term of part k, and the sum of the parts before number n. -/
def piece (g : Grid) (fold c i k : ℕ) : ℤ :=
  (if i % 64 < k * 64 / fold then -1 else 1) * g.val c (64 * (i / 64 * fold + k) + (i % 64 + 64 - k * 64 / fold) % 64)
def before (g : Grid) (fold c n i : ℕ) : ℤ := ∑ k ∈ range fold, if i / 64 * fold + k < n then piece g fold c i k else 0
theorem before_succ (g : Grid) {fold : ℕ} (h : 0 < fold) (c n i : ℕ) : before g fold c (n + 1) i =
    before g fold c n i + if i / 64 = n / fold then piece g fold c i (n % fold) else 0 := by
  have : (if i / 64 = n / fold then piece g fold c i (n % fold) else 0) = ∑ k ∈ range fold, if i / 64 * fold + k = n then piece g fold c i k else 0 := by
    split <;> rename_i e
    · have d := Nat.div_add_mod' n fold
      rw [sum_eq_single (n % fold) (fun k _ ne => if_neg (by rw [e]; omega)) fun c => absurd (mem_range.2 (Nat.mod_lt _ h)) c, if_pos (by rw [e, d])]
    · exact (sum_eq_zero fun k hk => if_neg fun c => e (by rw [← c, block_div _ (mem_range.1 hk)])).symm
  rw [this, before, before, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | simp

variable [W : Fact Words64]
theorem plane_spec (x y : Planes large_engine.base.Small U32) (g G : Grid) (count : ℕ) (fold n c : Usize) (hx : Holds .Small x g) (hy : Holds .Small y G)
    (hc : c.val < g.planes ∧ c.val < G.planes) (hG : G.count = 64 * count) (hn : n.val = count * fold.val) (room : 64 * n.val ≤ g.count)
    (hf : 1 ≤ fold.val ∧ fold.val ≤ 16) (zero : ∀ i, G.val c.val i = 0) :
    batch.unfold_loop0_loop0 ⟨0#usize, n⟩ x fold y c ⦃ r => Holds .Small r (G.setPlane c.val (before g fold.val c.val n.val)) ⦄ := by
  have big := LargeEngine.Calls.wide
  have cap := hx.caps.2
  unfold batch.unfold_loop0_loop0
  refine index_loop _ (fun v r => Holds .Small r (G.setPlane c.val (before g fold.val c.val v))) _ _ _ _ (by simp)
    (hy.congr_int rfl rfl fun a _ i _ => ?_) ?_ ?_
  · rw [setPlane_val]; split
    · simp [before, *]
    · rfl
  · intro v it it' r hv nx hr
    have top : v.val / fold.val < count := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hn]; exact hv)
    have low := Nat.mod_lt v.val hf.1
    simp only [batch.unfold_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Planes.plane_spec _ x g hx c hc.1) fun s hs => ?_
    have ls : s.val.length = g.count := by rw [hs.length, wordsFor_of_ne (ρ := .Small) nofun]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨f, ef, lf⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨sh, hsh⟩
    have shift : sh.val ≤ 64 := hsh ▸ Nat.div_le_of_le_mul (by omega)
    refine spec_bind (LargeEngine.Calls.Planes.plane_mut_spec _ r _ hr c hc.2) fun ⟨s1, back⟩ ⟨p1, p2⟩ => ?_
    have l1 : s1.val.length = 64 * count := by rw [p1.length, wordsFor_of_ne (ρ := .Small) nofun]; exact hG
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨s2, back2, a1, a2, a3⟩
    have l2 : s2.val.length = 64 * count - i6.val := by rw [a1, List.length_drop, l1]
    have : (64#usize).val ≤ s2.val.length := by simp; omega
    step as ⟨t, back3, b1, b2, b3⟩
    refine spec_bind (turn_spec f t sh (by have : f.val.length = i2.val - i.val := lf; omega) b2 shift) fun t' ⟨lt, et⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine (p2 _ (before g fold.val c.val (v.val + 1)) (plane_of_see ?_ (reduced_of_ne (ρ := .Small) rfl nofun _) fun j hj => ?_)).congr_int rfl rfl fun a _ j _ => ?_
    · rw [a3, List.length_setSlice!, p1.length]
    · replace hj : j < 64 * count := by rwa [wordsFor_of_ne (ρ := .Small) nofun, per_of_ne (ρ := .Small) nofun, Nat.one_mul, setPlane_count, hG] at hj
      have old := p1.inside j (by rw [setPlane_count, hG]; exact hj)
      rw [setPlane_self] at old
      rw [if_pos (by rw [setPlane_count, hG]; exact hj), before_succ g hf.1, Int.cast_add, ← old, see_small, see_small, a3, b3]
      split <;> rename_i e
      · have e1 : t.val[j % 64]! = s1.val[j]! := by rw [b1, a1]; simp_lists; congr 1; omega
        have e2 : see .Small f.val ((j % 64 + 64 - sh.val) % 64) = g.val c.val (64 * v.val + (j % 64 + 64 - sh.val) % 64) := by
          rw [← hs.inside _ (by omega), see_small, see_small, ef, ← hi]; congr 2; simp_lists
        rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), List.getElem!_setSlice!_middle _ _ _ _ (by omega),
          show j - i6.val - 0 = j % 64 by omega, ← see_small, et _ (by omega), see_small, e1, e2, piece, e, Nat.div_add_mod', ← h3, ← h4, ← hsh]
        push_cast; rfl
      · rw [Int.cast_zero, add_zero]
        by_cases b : j < i6.val
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ b]
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega), a1]
          simp_lists; congr 3; omega
    · simp only [setPlane_val]; split <;> rfl
  · intro it it' r nx hr
    simp only [batch.unfold_loop0_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr⟩
theorem unfold_spec (x : Planes large_engine.base.Small U32) (g : Grid) (count fold : Usize) (hx : Holds .Small x g) (hg : g.planes = 8)
    (hc : count.val ≤ 576) (hf : 1 ≤ fold.val ∧ fold.val ≤ 16) (room : 64 * (count.val * fold.val) ≤ g.count) :
    batch.unfold x count fold ⦃ r => Holds .Small r (unfolded g count.val fold.val) ⦄ := by
  have big := LargeEngine.Calls.wide
  have : count.val * fold.val ≤ 576 * 16 := Nat.mul_le_mul hc hf.2
  let G (c : ℕ) : Grid := ⟨8, 64 * count.val, fun a i => if a < c then (unfolded g count.val fold.val).val a i else 0⟩
  unfold batch.unfold batch.unfold_loop0
  step as ⟨n, hn⟩
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ (ρ := .Small) 8#usize n (by simp) (by omega)) fun y hy => ?_
  refine index_loop _ (fun c r => Holds .Small r (G c)) _ _ _ _ (by simp) (hy.congr_int rfl hn.symm fun _ _ _ _ => rfl) ?_ ?_
  · intro c it it' r hc nx hr
    simp only [batch.unfold_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨m, hm⟩
    refine spec_bind (plane_spec x r g _ count.val fold m c hx hr ⟨hg ▸ hc, hc⟩ rfl hm (hm ▸ room) hf fun _ => if_neg (lt_irrefl _)) fun r' h =>
      (spec_ok _).2 ⟨_, rfl, h.congr_int rfl rfl fun a _ i hi => ?_⟩
    rw [setPlane_val]
    split <;> rename_i e
    · have hi : i / 64 < count.val := by have : i < 64 * count.val := hi; omega
      simp only [G, e, Nat.lt_succ_self, if_true, before, unfolded]
      exact sum_congr rfl fun k hk => if_pos (hm ▸ index_lt hi (mem_range.1 hk))
    · exact if_congr (by omega) rfl rfl
  · intro it it' r nx hr
    simp only [batch.unfold_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hr.congr_int rfl rfl fun a ha _ _ => if_pos ha⟩

theorem selectors_spec (p : Profile) (j : Usize) (hp : Seated p) (hj : j.val < p.terms.n.val) :
    batch.selectors p j ⦃ r => Holds .Q r (selectors p j.val) ⦄ := by
  have big := LargeEngine.Calls.wide
  have sz := hp.sizes
  have tl := hp.turns_le
  obtain ⟨T, eT, hT⟩ := spec_imp_exists (Calls.Profile.turns_spec p hp)
  unfold batch.selectors batch.selectors_loop0 batch.selectors_loop1
  simp only [eT, bind_tc_ok, Std.lift]
  refine spec_bind (LargeEngine.Calls.Planes.new_spec _ (ρ := .Q) 1#usize T (by simp) (by omega)) fun y hy => ?_
  refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec Element) => AreElems .Q v.val ((List.range n).map (slotAt .Q)))
    (fun v : alloc.vec.Vec Element => AreElems .Q v.val ((List.range p.terms.slots.val).map (slotAt .Q))) _ _ _ (by simp) .nil ?_ ?_) fun v hv => ?_
  · intro s it it' v hs nx hv
    have : v.val.length = s.val := by simpa using elems_length hv
    simp only [batch.selectors_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (LargeEngine.Calls.Terms.slot_spec _ (ρ := .Q) p.terms s (by omega)) fun a ha => ?_
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by rw [hv', List.range_succ, List.map_append]; exact List.rel_append hv (.cons ha .nil)⟩
  · intro it it' v nx hv
    simp only [batch.selectors_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hv⟩
  refine spec_bind (LargeEngine.Calls.Terms.point_spec _ (ρ := .Q) p.terms j (hp.point_lt hj)) fun a ha => ?_
  refine spec_bind (LargeEngine.Calls.points.lagrange_spec _ (ρ := .Q) nofun _ _ _ [pointAt p.terms .Q j.val] (by rw [deref_val]; exact hv)
    (by simpa [Array.make] using .cons ha .nil) (by simp; omega) (by simp)) fun w hw => ?_
  have lw := elems_length hw
  rw [weightTable_length, List.length_singleton, Nat.one_mul, List.length_map, List.length_range] at lw
  have ly : y.data.val.length = turnsOf p := by rw [hy.length, ← hT]; simp [wordsFor_of_ne]
  let I (n : ℕ) (r : Planes large_engine.base.Q U32) : Prop := r.planes = y.planes ∧ r.count = y.count ∧ r.data.val.length = turnsOf p ∧
    ∀ s < n, (r.data.val[s]!).val < q ∧ ((r.data.val[s]!).val : ZMod q) = (selectors p j.val).val 0 s
  refine spec_mono (index_loop _ I (I (turnsOf p)) _ _ _ (by simp) ⟨rfl, rfl, ly, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_)
    fun r ⟨h1, h2, h3, h4⟩ => ?_
  · rintro s it it' r hs nx ⟨h1, h2, h3, h4⟩
    simp only [batch.selectors_loop1.body, nx, bind_tc_ok, uncurry_apply_pair, Std.lift]
    step as ⟨b, hb⟩
    rw [Gr.aget _ 0#usize (by simp), bind_tc_ok]
    step as ⟨_, back, _, hk⟩
    have eb := elem_at (elems_at hw (i := s.val) (by rw [← elems_length hw]; omega)) (c := 0) (by omega)
    have := weightTable_at ((List.range p.terms.slots.val).map (slotAt .Q)) [pointAt p.terms .Q j.val] (r := 0) (k := s.val) (by simp) (by simp; omega)
    rw [Nat.zero_mul, Nat.zero_add] at this
    rw [this, getElem!_pos w.val s.val (by omega), ← hb] at eb
    have lt : (b.val[0]!).val < q := eb.1
    have ec : (UScalar.cast .U32 b.val[0]!).val = (b.val[0]!).val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt.trans (by decide))
    refine ⟨_, rfl, h1, h2, by simp [hk, h3], fun k hk' => ?_⟩
    simp only [hk, alloc.vec.Vec.set_val_eq]
    by_cases e : k = s.val
    · rw [e, getElem!_pos _ s.val (by rw [List.length_set]; omega), List.getElem_set_self]
      exact ⟨ec.trans_lt lt, (congrArg Nat.cast ec).trans ((Int.cast_natCast _).symm.trans eb.2)⟩
    · rw [getElem!_pos _ k (by rw [List.length_set]; omega), List.getElem_set_ne (Ne.symm e), ← getElem!_pos r.data.val k]; exact h4 k (by omega)
  · rintro it it' r nx hr
    simp only [batch.selectors_loop1.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hT ▸ hr⟩
  refine holds_of_see (h1 ▸ hy.planes) ((h2 ▸ hy.count).trans hT) ⟨by simp [selectors], by simp [selectors]; omega⟩
    (by simp [selectors, wordsFor_of_ne, h3]) (reduced_q.2 fun z hz => ?_) fun c hc i hi => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [← getElem!_pos r.data.val i hi]; exact (h4 i (h3 ▸ hi)).1
  · obtain rfl : c = 0 := by simpa [selectors] using hc
    replace hi : i < turnsOf p := by simpa [selectors, wordsFor_of_ne, per] using hi
    rw [Nat.zero_mul, Nat.zero_add, if_pos (show i < (selectors p j.val).count from hi), see, lane_of_ne (ρ := .Q) nofun, nats_getD!]
    exact (h4 i hi).2

end Refine.FrazilLarge.Script
