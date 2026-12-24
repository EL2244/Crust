import Refine.SeedEngine.Proof.CheckBits.Fold
import Refine.SeedEngine.Proof.CheckBits.Whole
import Refine.SeedEngine.Proof.CheckBits.Join
import Refine.SeedEngine.Proof.Check.Pairs
/-! # The products of a second level that keeps groups whole -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof _root_.SeedEngine
open Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan} {s : store.Store} {x : Mem}

theorem placed {u : List k.K} {v : List k.K} {n j l : ℕ} (hv : v.length = 256) (hu : 256 * (n + 1) ≤ u.length) (hl : l < 256) :
    (u.setSlice! (256 * n) v)[256 * j + l]! = if j = n then v[l]! else u[256 * j + l]! := by
  split
  · subst j; simp_lists
  · by_cases c : j < n
    · simp_lists
    · have : 256 * (n + 1) ≤ 256 * j := by omega
      simp_lists

theorem blocks_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) {a : List K} (f : check.bits.Factors) (hf : Factored M.val f a 1) (size i here : Usize) (h8 : here.val ≤ 8)
    (h1 : size.val < 2 ^ 32) (h2 : i.val < 2 ^ 32) (r : check.bits.Room) (ht : Tabled r.tables) (u v : alloc.vec.Vec k.K)
    (hu : u.val.length = 2048) (hv : v.val.length = 2048) :
    check.bits.second_loop0_loop0 M ⟨0#usize, here⟩ s g.entries g.weights g.size r f size u v i ⦃ y => Tabled y.1.tables ∧
      y.2.1.val.length = 2048 ∧ y.2.2.val.length = 2048 ∧ ∀ n < here.val, ∀ l < 256,
        elK y.2.1.val[256 * n + l]! = gen ^ l * onceL g x a (n * size.val + i.val) l ∧
        elK y.2.2.val[256 * n + l]! = onceR g x a (n * size.val + i.val) l ⦄ := by
  unfold check.bits.second_loop0_loop0
  have := umax W
  refine index_loop _ (fun m (y : check.bits.Room × alloc.vec.Vec k.K × alloc.vec.Vec k.K) => Tabled y.1.tables ∧
    y.2.1.val.length = 2048 ∧ y.2.2.val.length = 2048 ∧ ∀ n < m, ∀ l < 256,
      elK y.2.1.val[256 * n + l]! = gen ^ l * onceL g x a (n * size.val + i.val) l ∧
      elK y.2.2.val[256 * n + l]! = onceR g x a (n * size.val + i.val) l) _ _ _ _ (by simp) ⟨ht, hu, hv, by simp⟩ ?_ ?_
  · rintro n it it' ⟨y, p, q⟩ hn e ⟨I0, I1, I2, I3⟩
    dsimp only at I0 I1 I2 I3
    have : n.val * size.val ≤ 8 * size.val := Nat.mul_le_mul_right _ (by omega)
    simp only [check.bits.second_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (roomAdd_spec W hP hs M hM g hg y I0 i3 f hf true) fun y1 hy => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨p1, bp, _, lp, hp⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨q1, bq, _, lq, hq⟩
    refine spec_bind (roomTake_spec y1 p1 q1 (by scalar_tac) (by scalar_tac)) ?_
    rintro ⟨y2, p2, q2⟩ ⟨t0, t1, t2, t3⟩
    refine (spec_ok _).2 ⟨_, rfl, t0 ▸ hy.1, by simp [hp, I1], by simp [hq, I2], fun j hj l hl => ?_⟩
    dsimp only
    have ev (z : alloc.vec.Vec k.K) (n l) : (z.setSlice! n l).val = z.val.setSlice! n l := by simp [alloc.vec.Vec.setSlice!]; rfl
    rw [hp, hq, e4, e7, ev, ev, placed t1 (by omega) hl, placed t2 (by omega) hl]
    split
    · subst j
      rw [(t3 l hl).1, (t3 l hl).2, (hy.2 l hl).1, (hy.2 l hl).2, e3, e2]
      simp
    · exact I3 j (by omega) l hl
  · rintro it it' ⟨y, p, q⟩ e I
    simp only [check.bits.second_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

/-- What add_pairs adds, from the products of blocks. -/
def pairs (c : ℕ → ℕ → K) (m n : ℕ) : K := if m = n then c m m else if m < n then c m m + c m n + c n m + c n n else 0
theorem pairs_sum (c : ℕ → ℕ → ℕ → K) (t m n : ℕ) :
    ∑ i ∈ range t, pairs (c i) m n = pairs (fun m n => ∑ i ∈ range t, c i m n) m n := by
  unfold pairs
  split_ifs <;> simp [sum_add_distrib]
theorem first_part {u : List k.K} {here : ℕ} (hu : u.length = 2048) (h8 : here ≤ 8) {f : ℕ → ℕ → K}
    (h : ∀ n < here, ∀ l < 256, elK u[256 * n + l]! = f n l) (h0 : ∀ n, here ≤ n → ∀ l, f n l = 0) (n : ℕ) {l : ℕ} (hl : l < 256) :
    ((u.slice 0 (256 * here)).map elK).getD (n * 256 + l) 0 = f n l := by
  rw [List.slice, List.drop_zero, Nat.sub_zero, List.map_take, getD_take, Nat.mul_comm n]
  split
  · rw [← h n (by omega) l hl]; exact elsK_getD _ (by omega)
  · rw [h0 n (by omega)]

theorem second_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (g : check.Groups k.K)
    (hg : Fine P x g) (a sums : Slice k.K) (ha : a.val.length = 8) (h64 : sums.val.length = 64) :
    check.bits.second M P s g a sums ⦃ r => Paired (fun _ => True) elK sums.val r.val
      (blend (a.val.map elK) (256 * g.size.val) (leftLanes checkK elK g x.points))
      (blend (a.val.map elK) (256 * g.size.val) (rightLanes checkK g x.points)) 8 (256 * upto g.size.val 8) ⦄ := by
  obtain ⟨g1, g2, g3⟩ := hg.size
  have := umax W
  unfold check.bits.second
  refine spec_bind new_spec fun room hroom => ?_
  refine spec_bind (factors_spec W hP M hM a ha _) fun f hf => ?_
  rw [elK_one] at hf
  step as ⟨size, hsz⟩
  step as ⟨n1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl n1) fun u hu => ?_
  step as ⟨n2, e2⟩
  refine spec_bind (fromElem_spec _ _ rfl n2) fun v hv => ?_
  let c (i m n : ℕ) : K := ∑ l ∈ range 256, gen ^ l * onceL g x (elsK a.val) (m * size.val + i) l * onceR g x (elsK a.val) (n * size.val + i) l
  refine spec_bind (Pₘ := fun r : Slice k.K × alloc.vec.Vec k.K × alloc.vec.Vec k.K => r.1.val.length = 64 ∧ ∀ m < 8, ∀ n < 8,
    (r.1.val.map elK).getD (m * 8 + n) 0 = (sums.val.map elK).getD (m * 8 + n) 0 + ∑ i ∈ range size.val, pairs (c i) m n) ?_ ?_
  · unfold check.bits.second_loop0
    refine index_loop _ (fun t (r : Slice k.K × check.bits.Room × alloc.vec.Vec k.K × alloc.vec.Vec k.K) => Tabled r.2.1.tables ∧
      r.2.2.1.val.length = 2048 ∧ r.2.2.2.val.length = 2048 ∧ r.1.val.length = 64 ∧ ∀ m < 8, ∀ n < 8,
        (r.1.val.map elK).getD (m * 8 + n) 0 = (sums.val.map elK).getD (m * 8 + n) 0 + ∑ i ∈ range t, pairs (c i) m n)
      _ _ _ _ (by simp) ⟨hroom, by rw [hu, List.length_replicate, e1], by rw [hv, List.length_replicate, e2], h64, by simp⟩ ?_ ?_
    · rintro i it it' ⟨y, r, p, q⟩ hi e ⟨I0, I1, I2, I3, I4⟩
      dsimp only at I0 I1 I2 I3 I4
      simp only [check.bits.second_loop0.body, e, bind_tc_ok]
      step as ⟨i2, h2⟩
      step as ⟨here, hh⟩
      have hin : ∀ n, n < here.val ↔ n * size.val + i.val < g.size.val := fun n => by
        rw [hh, h2]; exact in_blocks (by omega) (by omega)
      have h8 : here.val ≤ 8 := by
        by_contra k
        have := (hin 8).1 (by omega)
        omega
      refine spec_bind (blocks_spec W hP hs M hM g hg f hf size i here h8 (by omega) (by omega) r I0 p q I1 I2) ?_
      rintro ⟨r1, p1, q1⟩ ⟨t0, t1, t2, t3⟩
      dsimp only at t0 t1 t2 t3 ⊢
      step as ⟨i3, h3⟩
      step as ⟨p2, hp, lp⟩
      step as ⟨i4, h4⟩
      step as ⟨q2, hq, lq⟩
      refine spec_bind (add_pairs_spec W (wholeK W) p2 q2 y 8#usize 256#usize (fun _ _ => trivial) (fun _ _ => trivial) (by scalar_tac)
        (by simp) (by simp) (by simpa using I3) fun _ _ => trivial) fun y1 ⟨s1, _, s2⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, t0, t1, t2, s1.trans I3, fun m hm n hn => ?_⟩
      have out : ∀ n, here.val ≤ n → g.size.val ≤ n * size.val + i.val := fun n hn => by have := (hin n).not.1 (by omega); omega
      have ec : Check.Proof.cross (p2.val.map elK) (q2.val.map elK) 256 = c i.val := by
        funext m n
        refine sum_congr rfl fun l hl => ?_
        rw [hp, hq, h3, h4, first_part t1 h8 (fun n hn l hl => (t3 n hn l hl).1) (fun n hn l => by rw [onceL_out _ _ _ (out n hn), mul_zero])
          m (by simpa using hl), first_part t2 h8 (fun n hn l hl => (t3 n hn l hl).2) (fun n hn l => onceR_out _ _ _ (out n hn) l) n
          (by simpa using hl)]
      rw [sum_range_succ, ← add_assoc, ← I4 m hm n hn, ← ec]
      exact s2 m hm n hn
    · rintro it it' ⟨y, r, p, q⟩ e ⟨-, -, -, I⟩
      simp only [check.bits.second_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  · rintro ⟨y, p, q⟩ ⟨h1, h2⟩
    refine spec_bind (wipe_vecK p) fun _ _ => spec_bind (wipe_vecK q) fun _ _ => (spec_ok _).2 ⟨h1.trans h64.symm, fun _ _ => trivial, ?_⟩
    intro m hm n hn
    rw [h2 m hm n hn, pairs_sum, show upto g.size.val 8 = size.val from hsz.symm]
    refine congrArg (fun c => _ + pairs c m n) (funext fun m => funext fun n => ?_)
    rw [Check.Proof.cross, sum_groups]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l hl => ?_
    have e (m) : m * (256 * size.val) + (256 * i + l) = 256 * (m * size.val + i) + l := by ring
    rw [e, e, left_once hg (by simpa using ha) _ (by simpa using hl), right_once (by simpa using ha) _ (by simpa using hl)]
    rfl

end Refine.SeedEngine.Batch.Proof.Bits
