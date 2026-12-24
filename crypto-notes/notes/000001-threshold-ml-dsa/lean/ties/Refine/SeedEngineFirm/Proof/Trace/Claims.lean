import Refine.SeedEngineFirm.Statement.Replay
import Refine.SeedEngine.Proof.Link.Expand
import Refine.SeedEngine.Proof.Tree.Follow
/-! # The claims of the tree as sums on the list -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Trace
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Finset Classical
open Rust hiding parts
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Link
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Proof.Follow Refine.SeedEngineFirm.Trace
open seed_engine.program hiding Ring Unit
open _root_.SeedEngine (Stage parts)
open Common (Bytes)

/-- The sum of factors times entries. -/
def lin (F v : List K) : K := ∑ j ∈ range F.length, F.getD j 0 * v.getD j 0
theorem lin_set {F : List K} {a : ℕ} (x : K) (v : List K) (h : a < F.length) (z : F.getD a 0 = 0) :
    lin (F.set a x) v = lin F v + x * v.getD a 0 := by
  rw [lin, lin, List.length_set, ← add_sum_erase _ _ (mem_range.2 h), ← add_sum_erase _ _ (mem_range.2 h), z, zero_mul, zero_add, add_comm]
  congr 1
  · exact sum_congr rfl fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (ne_of_mem_erase hj).symm]
  · simp [List.getD_eq_getElem?_getD, h]
theorem lin_zero (n : ℕ) (v : List K) : lin (List.replicate n 0) v = 0 :=
  sum_eq_zero fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
theorem lin_comm {F v : List K} (h : F.length = v.length) : lin F v = lin v F := by
  rw [lin, lin, h]; exact sum_congr rfl fun _ _ => mul_comm ..
theorem affine_eq {n : ℕ} {φ : List K → K} {F : List K} {c : K} (h : F.length = n) (e : ∀ v, φ v = c + lin F v) : affine n φ = (F, c) := by
  have z : φ (List.replicate n 0) = c := by rw [e, lin_comm (by simp [h]), lin_zero, add_zero]
  refine Prod.ext (List.ext_getElem (by simp [affine, h]) fun i h1 h2 => ?_) z
  have hi : i < n := h ▸ h2
  simp only [affine, List.getElem_map, List.getElem_range]
  rw [z, e, lin_comm (by simp [h]), lin_set _ _ (by simpa using hi) (by simp [List.getD_eq_getElem?_getD, hi]), lin_zero]
  simp [List.getD_eq_getElem?_getD, h2]
theorem elsK_set (l : List k.K) (a : ℕ) (x : k.K) : elsK (l.set a x) = (elsK l).set a (elK x) := by simp [elsK, List.map_set]
theorem elsK_zeros (n : ℕ) : elsK (List.replicate n k.K.ZERO) = List.replicate n 0 := by simp [elsK]

/-- After i parts the state has the points u and s and the claim c + F v on each list v, and F is zero from part i on. -/
def Stands (t : List K → ℕ → Stage K) (i : ℕ) (u s F : List K) (c : K) : Prop :=
  (∀ v, t v i = ⟨u, s, c + lin F v⟩) ∧ ∀ j, 2 * i ≤ j → F.getD j 0 = 0
variable {listed : Slice k.K} {g : Bytes} {p : ℕ} {root : K}
/-- The state of the model on the points v. -/
abbrev on (root : K) (listed : Slice k.K) (g : Bytes) (p : ℕ) (v : List K) : ℕ → Stage K :=
  Stage.afterAt first root (pair v) (linkCoin g p (pair (elsK listed.val)))
theorem on_succ (v : List K) (i : ℕ) : on root listed g p v (i + 1) =
    (on root listed g p v i).stepAt first (pair v i) (linkCoin g p (pair (elsK listed.val)) i) := rfl
theorem getD_two {F : List K} {a j : ℕ} {x y : K} (h : ∀ j, a ≤ j → F.getD j 0 = 0) (hj : a + 2 ≤ j) : ((F.set a x).set (a + 1) y).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, h j (by omega)]
theorem lin_two {F : List K} {a : ℕ} (x y : K) (v : List K) (h : ∀ j, a ≤ j → F.getD j 0 = 0) (l : a + 2 ≤ F.length) :
    lin ((F.set a x).set (a + 1) y) v = lin F v + x * v.getD a 0 + y * v.getD (a + 1) 0 := by
  rw [lin_set _ _ (by simp; omega) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, h (a + 1) (by omega)]),
    lin_set _ _ (by omega) (h a le_rfl)]

theorem layer_spec {n : ℕ} (coins : link.tree.Coins) (u : Slice k.K) (at' : Usize) (F : Slice k.K) {c : K}
    (hl : 2 * parts (n + 1) ≤ listed.val.length) (hF : F.val.length = listed.val.length)
    (hc : Chained coins g p (pair (elsK listed.val)) (parts n)) (ha : at'.val = 2 * parts n) (hu : u.val.length = n)
    (e : Stands (on root listed g p) (parts n) (elsK u.val) [] (elsK F.val) c) :
    link.trace.layer listed coins u at' F ⦃ s coins' F' => Chained coins' g p (pair (elsK listed.val)) (parts n + n) ∧
      s.val.length = n + 1 ∧ F'.val.length = listed.val.length ∧
      Stands (on root listed g p) (parts n + n) (elsK u.val) (elsK s.val.tail) (elsK F'.val) c ⦄ := by
  unfold link.trace.layer link.trace.layer_loop
  have ps := parts_succ' n
  have big : listed.val.length ≤ Usize.max := listed.property
  simp only [lift, bind_tc_ok]
  refine index_loop _ (fun i (x : link.tree.Coins × Slice k.K × alloc.vec.Vec k.K) =>
    Chained x.1 g p (pair (elsK listed.val)) (parts n + i) ∧ x.2.2.val.length = i + 1 ∧ x.2.1.val.length = listed.val.length ∧
      Stands (on root listed g p) (parts n + i) (elsK u.val) (elsK x.2.2.val.tail) (elsK x.2.1.val) c) _ _ _ _ (by simp)
    ⟨hc, by simp [alloc.slice.Slice.into_vec, Array.make], hF, by simpa [alloc.slice.Slice.into_vec, Array.make, elsK] using e⟩ ?_ ?_
  · rintro i it it' ⟨co, f, s⟩ hi en ⟨h1, h2, h3, h4, h5⟩
    have hi : i.val < n := by simpa [hu] using hi
    dsimp only at h1 h2 h3 h4 h5
    simp only [link.trace.layer_loop.body, en, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨s1, es1, ls1⟩
    have a2 : i2.val = 2 * (parts n + i.val) := by omega
    have a5 : i5.val = 2 * (parts n + i.val) + 2 := by omega
    step with next_spec h1 (by omega) s1 (by scalar_tac) (by rw [pair_slice _ _ (by omega), es1, a2, a5]) as ⟨z, co', hz, hco⟩
    step with Residue.slice_at_spec u i (by omega) as ⟨k1, ek1⟩
    step as ⟨k2, ek2⟩
    step with Residue.slice_at_spec u i (by omega) as ⟨k3, ek3⟩
    step as ⟨k4, ek4⟩
    step as ⟨k5, ek5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨f1, ef1⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    have l1 : f1.val.length = listed.val.length := by simp [ef1, h3]
    step as ⟨f2, ef2⟩
    step as ⟨s3, es3⟩
    have a7 : i7.val = 2 * (parts n + i.val) := by omega
    have a10 : i10.val = 2 * (parts n + i.val) + 1 := by omega
    have ef : elsK f2.val = ((elsK f.val).set (2 * (parts n + i.val)) (elK k2)).set (2 * (parts n + i.val) + 1) (elK k5) := by
      rw [ef2, ef1, Slice.set_val_eq, Slice.set_val_eq, elsK_set, elsK_set, a7, a10]
    have ls : (elsK s.val.tail).length = i.val := by simp [h2]
    refine ⟨_, rfl, hco, by simp [es3, h2], by simp [ef2, l1], fun v => ?_, fun j hj => ef ▸ getD_two h5 (by omega)⟩
    dsimp only
    rw [← Nat.add_assoc, on_succ, h4, step_first, if_neg (by simp only [ls, elsK_length]; omega), ← hz, ef,
      lin_two _ _ _ h5 (by simp only [elsK_length]; omega), ls, elsK_get (by omega), es3,
      List.tail_append_of_ne_nil (by intro h; simp [h] at h2), ek2, ek5, ek4, ek1, ek3]
    simp only [pair, elsK, List.map_append, List.map_cons, List.map_nil, add_assoc]
  · rintro it it' ⟨co, f, s⟩ en h
    simp only [link.trace.layer_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hu] using h⟩

/-- A pair of the code as factors and a constant. -/
def sumOf (a : alloc.vec.Vec k.K × k.K) : List K × K := (elsK a.1.val, elK a.2)

theorem layers_spec (d : Usize) (coins : link.tree.Coins) (F : alloc.vec.Vec k.K) (c : k.K) (hl : listed.val.length = 2 * parts d.val)
    (hc : Chained coins g p (pair (elsK listed.val)) 0) (hF : F.val = List.replicate listed.val.length k.K.ZERO) (hr : elK c = root) :
    link.trace.Trace.claims_loop ⟨0#usize, d⟩ listed coins F c (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃ F' c' out u =>
      out.val.map sumOf = (List.range d.val).map (fun k => affine listed.val.length fun v => (on root listed g p v (ending k)).c) ∧
      sumOf (F', c') = affine listed.val.length (fun v => (on root listed g p v (parts d.val)).c) ∧
      elsK u.val = (on root listed g p [] (parts d.val)).u ∧ u.val.length = d.val ⦄ := by
  have big : listed.val.length ≤ Usize.max := listed.property
  unfold link.trace.Trace.claims_loop
  refine index_loop _ (fun n (x : link.tree.Coins × alloc.vec.Vec k.K × k.K × alloc.vec.Vec (alloc.vec.Vec k.K × k.K) × alloc.vec.Vec k.K × Usize) =>
    Chained x.1 g p (pair (elsK listed.val)) (parts n) ∧ x.2.1.val.length = listed.val.length ∧
      x.2.2.2.1.val.map sumOf = (List.range n).map (fun k => affine listed.val.length fun v => (on root listed g p v (ending k)).c) ∧
      x.2.2.2.2.1.val.length = n ∧ x.2.2.2.2.2.val = 2 * parts n ∧
      Stands (on root listed g p) (parts n) (elsK x.2.2.2.2.1.val) [] (elsK x.2.1.val) (elK x.2.2.1)) _ _ _ _ (by simp)
    ⟨hc, by simp [hF], rfl, rfl, rfl, fun v => by rw [hF, elsK_zeros, lin_zero, add_zero, hr]; rfl,
      fun j _ => by rw [hF, elsK_zeros]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp⟩ ?_ ?_
  · rintro n it it' ⟨co, f, c, out, u, a⟩ hn en ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have ps := parts_succ' n.val
    have pl : parts (n.val + 1) ≤ parts d.val := parts_le hn
    have lo : out.val.length = n.val := by simpa using congrArg List.length h3
    simp only [link.trace.Trace.claims_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with layer_spec (root := root) (n := n.val) co u.deref a f.slice (by omega) h2 h1 h5 (by rw [deref_val, h4]) (by rw [deref_val]; exact h6) as ⟨s2, co1, f1, g1, g2, g3, g4⟩
    step as ⟨i1, e1⟩
    have e1 : i1.val = 2 * n.val := by simpa [h4] using e1
    step as ⟨a1, ea1⟩
    step as ⟨i2, e2⟩
    step as ⟨s4, es4, ls4⟩
    have a1v : a1.val = 2 * (parts n.val + n.val) := by omega
    step with next_spec g1 (by omega) s4 (by scalar_tac) (by rw [pair_slice _ _ (by omega), es4, e2, a1v]) as ⟨z, co2, hz, hco⟩
    step as ⟨y0, back, ey0, eb⟩
    step as ⟨out1, eo⟩
    step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO rfl as ⟨v2, ev2⟩
    have lv : v2.val.length = listed.val.length := by simp [ev2]
    have es5 : (back z).val = z :: s2.val.tail := by
      rw [eb]
      cases hs : s2.val with
      | nil => simp [hs] at g2
      | cons y r => simp [hs]
    step with alloc.vec.Vec.index_usize_spec (back z) 0#usize (by simp [es5]) as ⟨k3, ek3⟩
    step as ⟨k4, ek4⟩
    step with alloc.vec.Vec.index_usize_spec (back z) 0#usize (by simp [es5]) as ⟨k5, ek5⟩
    step as ⟨_, b1, _, eb1⟩
    step as ⟨i4, e4⟩
    have l3 : (b1 k4).val.length = listed.val.length := by simp [eb1, lv]
    step as ⟨_, b2, _, eb2⟩
    step as ⟨a2, ea2⟩
    have e3 : k3 = z := by simpa [es5] using ek3
    have e5 : k5 = z := by simpa [es5] using ek5
    have ef : elsK (b2 k5).val = ((List.replicate listed.val.length 0).set (2 * (parts n.val + n.val)) (elK z + 1)).set
        (2 * (parts n.val + n.val) + 1) (elK z) := by
      rw [eb2, eb1, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, elsK_set, elsK_set, ev2, elsK_zeros, e4, a1v, ek4, e3, e5, elK_one]
      simp
    have z0 : ∀ a j, a ≤ j → (List.replicate listed.val.length (0 : K)).getD j 0 = 0 := fun _ j _ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp
    refine ⟨_, rfl, ps ▸ hco, by simp [eb2, l3], ?_, by simp [es5, g2], by dsimp only; omega, fun v => ?_, fun j hj => ef ▸ getD_two (z0 _) (by omega)⟩
    · dsimp only
      rw [eo, List.map_append, h3, List.range_succ, List.map_append, List.map_singleton, List.map_singleton,
        affine_eq (F := elsK f1.val) (c := elK c) (by simp [g3]) fun v => by rw [ending, g4.1]]
      rfl
    · dsimp only
      rw [ps, on_succ, g4.1, step_first, if_pos (by simp [g2, h4]), ← hz, ef, lin_two _ _ _ (z0 _) (by simp; omega), lin_zero, es5]
      simp only [pair, elsK, List.map_cons, elK_zero]
      congr 1
      ring
  · rintro it it' ⟨co, f, c, out, u, a⟩ en ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [link.trace.Trace.claims_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h3, (affine_eq (by simpa using h2) fun v => by rw [h6.1]).symm, by rw [h6.1], h4⟩

variable {P : Plan} {s : store.Store} {x : Mem} {y : Linked} {χ : ℕ → Expo} {d : Dealer}
theorem claims_spec (h : Showing P s x) (hd : DealerOk P d) (c : link.trace.Trace) (hw : Expanded P y g χ c.powers)
    (t1 : (replyAt P x d.list.val).There) (t2 : ∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There) :
    link.trace.Trace.claims c P d s ⦃ out u => out.val.map sumOf =
      (List.range d.depth.val).map (fun k => claimAt P g χ x d (ending k)) ++ [claimAt P g χ x d (parts d.depth.val)] ∧
      elsK u.val = (stageOn P g χ x d [] (parts d.depth.val)).u ∧ u.val.length = d.depth.val ⦄ := by
  unfold link.trace.Trace.claims
  step with reply_is h _ hd.list t1 as ⟨r, hr⟩
  obtain ⟨e1, e2⟩ := hr.ksOf
  have e2 := e2 t1
  step as ⟨l, hl⟩
  rw [← hl] at e1 e2
  step with coins_spec c.state c.powers.g d.owner (pair (elsK l.val)) as ⟨co, hc⟩
  step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO rfl as ⟨v, hv⟩
  step with root_spec h hd hw t2 as ⟨rt, hrt⟩
  rw [hw.digest] at hc
  step with layers_spec (root := claimOf χ d (noteAt P x)) d.depth co v rt (by rw [two_parts, e2]) hc (by simpa using hv) hrt
    as ⟨F, c', out, u, g1, g2, g3, g4⟩
  have lo : out.val.length = d.depth.val := by simpa using congrArg List.length g1
  have := hd.depth.2
  have := @usize_big
  step as ⟨out1, ho⟩
  unfold on at g1 g2 g3
  rw [e1, e2] at g1 g2
  rw [e1] at g3
  exact ⟨by rw [ho, List.map_append, g1, List.map_singleton, g2]; rfl, g3, g4⟩

end Refine.SeedEngineFirm.Proof.Trace
