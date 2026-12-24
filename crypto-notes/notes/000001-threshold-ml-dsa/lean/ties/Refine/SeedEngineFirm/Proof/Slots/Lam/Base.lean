import Refine.SeedEngineFirm.Proof.Slots.Lam.Roots
import Refine.SeedEngine.Proof.Ring.Grid
import Refine.SeedEngine.Proof.Ring.Loans
import Refine.SeedEngine.Proof.Images
import Rust.SeedEngineSlots.Funs
/-! # Powers of z, and lists of elements in words of 32 and of 64 bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {n : ℕ}

/-- Words of 32 bits, their reading in the ring over 2^n, and that of 256 of them. -/
abbrev I32 := U32.Insts.Seed_engineLamWord
abbrev P32 := Array U32 256#usize
abbrev w32 (n : ℕ) : U32 → Lam n := num (Lam n) (·.val)
abbrev el32 (n : ℕ) : P32 → Lam n := ev (w32 n) (genL n)
theorem down_el {h : ℕ} (le : n ≤ h) (a : lam.Lam) : down le (elL h a) = elL n a := by rw [elL, along_map, down_gen, elL]
theorem down_el32 {h : ℕ} (le : n ≤ h) (a : P32) : down le (el32 h a) = el32 n a := by rw [ev_map, num_map, down_gen]
theorem rd_down {T : Type} {h : ℕ} (le : n ≤ h) {f : T → Lam h} {g : T → Lam n} (e : ∀ a, down le (f a) = g a) (l : List T) (i : ℕ) :
    down le (rd f l i) = rd g l i := by rw [rd_map]; exact congrArg (rd · l i) (funext e)
theorem laws32 (h : n ≤ 32) : Polys.Laws I32 (w32 n) := plain32.onL h
theorem of_spec (h : n ≤ 32) (a : P32) : lam.Lam.of I32 a 32#usize ⦃ r => elL n r = el32 n a ⦄ :=
  spec_mono (lam_of_spec plain32 a 32#usize (by simp)) fun r hr => by
    rw [← down_el h, ← down_el32 h]; exact congrArg (down h) hr.2
theorem read_el {β : Type} (h : n ≤ 32) (a : lam.Lam) {k : P32 → Result β} {post : β → Prop} (hk : ∀ r, el32 n r = elL n a → k r ⦃ post ⦄) :
    (do let s ← lift (Array.to_slice a); let r ← lam.read I32 s; k r) ⦃ post ⦄ :=
  read_lam (x := genL n) (laws32 h) a fun r e => hk r (e.trans (elL_ev n a).symm)

/-- The table of roots holds the images of the powers of z modulo 2^32. -/
theorem basis_spec {e m} (he : IsSmall e m) : lam.Lam.basis e ⦃ z => ArePowersL m 32 z.val ⦄ := by
  obtain ⟨hm, rfl, -⟩ := he
  obtain ⟨m2, m8⟩ := degree_le hm
  have L := laws32 (n := 32) le_rfl
  unfold lam.Lam.basis lam.Lam.basis_loop
  refine spec_bind (zeros_spec e.m hm) fun i ei => ?_
  have i3 : 1 ≤ i.val ∧ i.val ≤ 3 ∧ e.m.val = 2 ^ i.val := by rcases hm with h | h | h <;> simp [ei, h]
  simp only [lift, bind_tc_ok]
  have ec : (UScalar.cast .Usize i).val = i.val := by simp
  refine spec_bind (sub_ok _ 1#usize (by simp [ec, i3.1])) fun j ej => ?_
  have ej : i.val = j.val + 1 := by rw [ej, ec]; simp; omega
  refine spec_bind (array_at _ j (by simp; omega)) fun z ez => ?_
  have hz : el32 32 z = zetaL e.m.val 32 := by
    have := Table.root_eq (i := j.val) (by omega)
    rwa [List.getElem!_eq_getElem?_getD, show _[j.val]? = _ from ez, ← ej, ← i3.2.2] at this
  refine spec_bind (copies_ok _ _ rfl e.m) fun out eo => spec_bind (lam_of_spec plain32 z 32#usize (by simp)) fun l hl => ?_
  have lo : out.val.length = e.m.val := by simp [eo]
  refine spec_bind (vec_lend out 0#usize (by simp; omega)) ?_
  rintro ⟨l1, back⟩ ⟨e1, eb⟩
  have e1 : l1 = lam.Lam.ZERO := List.eq_of_mem_replicate (eo ▸ e1.mem)
  refine spec_bind (array_put l1 0#usize 1#u64 (by simp)) fun a ea => spec_bind (vec_lend _ 1#usize (by simp [eb]; omega)) ?_
  rintro ⟨_, back1⟩ ⟨-, eb1⟩
  have one : IsL 32 a 1 := by
    have z := lam_zero 32
    refine ⟨fun y hy => (List.mem_or_eq_of_mem_set (ea ▸ hy)).elim (e1 ▸ z.1 y) fun e => by simp [e], ?_⟩
    have := z.2
    rw [elL_ev, ev] at this ⊢
    have z0 : rd (w64 (Lam 32)) lam.Lam.ZERO.val 0 = 0 := by unfold lam.Lam.ZERO; exact Polys.rd_repeat _ Nat.cast_zero _
    rw [ea, e1, Polys.sm_set _ _ (by simp) (by simp), this, show (0#usize).val = 0 from rfl, z0]; simp [num]
  refine index_loop _ (fun k (r : alloc.vec.Vec lam.Lam) => 2 ≤ k ∧ r.val.length = e.m.val ∧
    ∀ c < k, ∀ a, At r.val c a → IsL 32 a (zetaL e.m.val 32 ^ c)) _ _ _ _ (by simpa using m2) ⟨le_rfl, by simp [eb1, eb, lo], fun c hc y hy => ?_⟩ ?_ ?_
  · rw [eb1, eb] at hy
    obtain rfl | rfl : c = 0 ∨ c = 1 := by simp at hc; omega
    · rw [At.eq hy ((at_set a (by simp; omega)).set_ne l (by simp)), pow_zero]; exact one
    · rw [At.eq hy (at_set l (by simp; omega)), pow_one, ← hz]; exact hl
  · rintro c it it' r hc e' ⟨c2, lr, hr⟩
    simp only [lam.Lam.basis_loop.body, e', bind_tc_ok]
    refine spec_bind (sub_ok c 1#usize (by simp; omega)) fun d ed => spec_bind (vec_at r d (by simp at ed; omega)) fun y hy => ?_
    have ed : c.val = d.val + 1 := by simp at ed; omega
    refine read_el (n := 32) le_rfl y fun u eu => spec_bind (times_spec L (root_L 32) u z) fun p ep => ?_
    refine spec_bind (lam_of_spec plain32 p 32#usize (by simp)) fun q hq => spec_bind (vec_lend r c (by omega)) ?_
    rintro ⟨_, back2⟩ ⟨-, eb2⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb2, lr], fun k hk w hw => ?_⟩
    rw [eb2] at hw
    by_cases c' : k = c.val
    · subst c'
      rw [At.eq hw (at_set q (by omega)), ed, pow_succ, ← (hr _ (by omega) y hy).2, ← eu, ← hz, ← ep]; exact hq
    · exact hr k (by omega) w ((List.getElem?_set_ne (Ne.symm c')).symm.trans hw)
  · rintro it it' r e' ⟨-, lr, hr⟩
    simp only [lam.Lam.basis_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lr, fun c h => hr c (lr ▸ h) _ (at_get h)⟩
theorem powers_down {m : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (h : n ≤ 32) {z : List lam.Lam} (hz : ArePowersL m 32 z) {c : ℕ} (hc : c < m) :
    rd (elL n) z c = zetaL m n ^ c := by
  rw [← rd_get (hz.1 ▸ hc), ← down_el h, (hz.2 c _).2, map_pow, down_zeta hm h1]

/-- The lists hold the same elements. -/
def Same (n : ℕ) (u : List (P32)) (v : List lam.Lam) : Prop := u.length = v.length ∧ ∀ i, rd (el32 n) u i = rd (elL n) v i
theorem same_of {u : List (P32)} {v : List lam.Lam} (h : Pushed (el32 n) (rd (elL n) v) v.length u) : Same n u v :=
  ⟨h.1, fun i => if c : i < v.length then h.2 i c else by rw [rd_past (by have := h.1; omega), rd_past (by omega)]⟩
theorem narrow_spec (h : n ≤ 32) (v : Slice lam.Lam) : check.lam.narrow v ⦃ r => Same n r.val v.val ⦄ := by
  unfold check.lam.narrow check.lam.narrow_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (P32)) => Pushed (el32 n) (rd (elL n) v.val) k r.val) _ _ _ _ (by simp) (pushed_nil ..) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < v.val.length := by simpa using hi
    have := v.property
    simp only [check.lam.narrow_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at v i hi) fun a ha => read_el h a fun u eu => spec_bind (alloc.vec.Vec.push_spec r u (by have := hr.1; omega)) fun r' er => ?_
    exact (spec_ok _).2 ⟨_, rfl, er ▸ hr.push (by rw [eu, ha.rd])⟩
  · intro it it' r e hr
    simp only [check.lam.narrow_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, same_of (by simpa using hr)⟩
theorem widen_spec (W : Words64) (h : n ≤ 32) (v : alloc.vec.Vec (P32)) (t : alloc.vec.Vec lam.Lam) (hl : t.val.length + v.val.length < 2 ^ 63) :
    check.lam.widen v t ⦃ _ r => ∃ u, r.val = t.val ++ u ∧ Same n v.val u ⦄ := by
  unfold check.lam.widen check.lam.widen_loop
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec lam.Lam) => ∃ u, r.val = t.val ++ u ∧ Pushed (elL n) (rd (el32 n) v.val) k u)
    (fun r : alloc.vec.Vec lam.Lam => ∃ u, r.val = t.val ++ u ∧ Same n v.val u) _ _ _ (by simp) ⟨[], by simp, pushed_nil ..⟩ ?_ ?_) fun r hr =>
      spec_bind (wipe_polys (laws32 h) v) fun _ _ => (spec_ok _).2 hr
  · rintro i it it' r hi e ⟨u, eu, hr⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [check.lam.widen_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at v i hi) fun a ha => spec_bind (of_spec h a) fun y ey => ?_
    refine spec_bind (push_ok W r y (by rw [eu, List.length_append, hr.1]; omega)) fun r' er => ?_
    exact (spec_ok _).2 ⟨_, rfl, u ++ [y], by rw [er, eu, List.append_assoc], hr.push (by rw [ey, ha.rd])⟩
  · rintro it it' r e ⟨u, eu, hr⟩
    simp only [check.lam.widen_loop.body, e, bind_tc_ok]
    have hr : Pushed (elL n) (rd (el32 n) v.val) v.val.length u := by simpa using hr
    exact (spec_ok _).2 ⟨_, rfl, u, eu, hr.1.symm, fun i => if c : i < v.val.length then (hr.2 i c).symm else by
      rw [rd_past (by omega), rd_past (by have := hr.1; omega)]⟩
theorem Same.map {u : List (P32)} {v : List lam.Lam} (h : Same n u v) {k : ℕ} {g : ℕ → Lam n} (hk : u.length = k)
    (hg : ∀ i < k, rd (el32 n) u i = g i) : v.map (elL n) = (List.range k).map g :=
  List.ext_getElem (by simp [← h.1, hk]) fun i h1 h2 => by
    have h2 : i < k := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [rd_get (φ := elL n), ← h.2, hg i h2]
theorem powers_spec (W : Words64) (h1 : 1 ≤ n) (h : n ≤ 32) {e m} (he : IsSmall e m) :
    check.ring.firm.powers e ⦃ r => Powers (w32 n) (genL n) (zetaL m n) m e r.val ⦄ := by
  obtain ⟨m2, m8⟩ := degree_le he.1
  unfold check.ring.firm.powers check.ring.firm.powers_loop
  refine spec_bind (basis_spec he) fun all ha => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec (P32)) => Pushed (el32 n) (zetaL m n ^ ·) k r.val) _ _ _ _ (by simp) (pushed_nil ..) ?_ ?_
  · intro i it it' r hi e' hr
    have hi : i.val < m := he.2.1 ▸ hi
    simp only [check.ring.firm.powers_loop.body, e', bind_tc_ok]
    refine spec_bind (vec_at all i (ha.1 ▸ hi)) fun a ea => read_el h a fun u eu => spec_bind (push_ok W r u (by have := hr.1; omega)) fun r' er => ?_
    exact (spec_ok _).2 ⟨_, rfl, er ▸ hr.push (by rw [eu, ← ea.rd (elL n), powers_down he.1 h1 h ha hi])⟩
  · intro it it' r e' hr
    simp only [check.ring.firm.powers_loop.body, e', bind_tc_ok]
    rw [he.2.1] at hr
    exact (spec_ok _).2 ⟨_, rfl, he, (zetaL_spec he.1 h1).1, hr.1, hr.2⟩
theorem side_spec (W : Words64) (h1 : 1 ≤ n) (h : n ≤ 32) {e m} (he : IsSmall e m) (w : alloc.vec.Vec (P32)) (es : Slice check.Entry) (room : Usize) :
    check.ring.firm.side e w es room ⦃ c => Powers (w32 n) (genL n) (zetaL m n) m c.e c.powers.val ∧ c.weights = w ∧ c.entries.val = es.val ∧
      c.x.val = [] ∧ c.y.val = [] ⦄ := by
  unfold check.ring.firm.side
  refine spec_bind (zero_spec (laws32 h)) fun z _ => spec_bind (powers_spec W h1 h he) fun p hp => ?_
  exact spec_bind (Batch.Proof.toVec_spec _ (fun _ => rfl) es) fun v ev => (spec_ok _).2 ⟨hp, rfl, ev, rfl, rfl⟩

end Refine.SeedEngineFirm.Slots
