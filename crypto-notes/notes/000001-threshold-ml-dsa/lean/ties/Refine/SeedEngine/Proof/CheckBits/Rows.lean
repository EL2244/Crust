import Refine.SeedEngine.Proof.CheckBits.Lanes
import Refine.SeedEngine.Proof.CheckBits.Wipe
/-! # The weighted sum of the rows of a line of bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Gaps (get_array read_array read_slice)
variable {P : Plan} {s : store.Store} {x : Mem}

/-- Lane j of a wire. -/
def ln (x : Mem) (w j : ℕ) : K := (x.points w).ks.getD j 0
/-- Lane j of the products of a list. -/
def prods (x : Mem) (l : List (Wire × Wire)) (j : ℕ) : K := (l.map fun p => ln x p.1.val j * ln x p.2.val j).sum
/-- Row j of a line, with or without its products. -/
def rowAt (x : Mem) (L : Line) (products : Bool) (j : ℕ) : K :=
  L.form.linear.elim 0 (fun a => ln x a.val j) + L.wire.elim 0 (fun a => ln x a.val j) +
    L.public.elim 0 (fun u => (x.publics u.val).ks.getD j 0) + if products then prods x L.form.products.val j else 0
/-- A line of bits whose vectors are there. -/
structure Lined (P : Plan) (x : Mem) (L : Line) : Prop where
  count : L.count.val < 2 ^ 32
  form : ∀ w ∈ formWires L.form, IsWire P w .Bit L.count.val ∧ (x.points w).There
  wire : ∀ a ∈ L.wire, IsWire P a.val .Bit L.count.val ∧ (x.points a.val).There
  shown : ∀ u ∈ L.public, IsShown P u.val .Bit L.count.val ∧ (x.publics u.val).There
theorem has_of {w count g : ℕ} (h : IsWire P w .Bit count ∧ (x.points w).There) (hg : 256 * g < count) : Has P x w g :=
  ⟨h.1.1, h.1.2.1, h.1.2.2 ▸ hg, h.2⟩
/-- The point in lane l at place j of the planes. -/
def down {M : Usize} (run : Array (Array k.K 32#usize) M) (j l : ℕ) : K :=
  ∑ c ∈ range M.val, B (run.val[c]!).val[j]! l * zeta M.val ^ c

theorem addRow_spec {M : Usize} (row p : Array k.K M) : check.bits.rows_loop0_loop0_loop2 ⟨0#usize, M⟩ row p
    ⦃ r => ∀ l, pt M.val r.val 0 l = pt M.val row.val 0 l + pt M.val p.val 0 l ⦄ := by
  unfold check.bits.rows_loop0_loop0_loop2
  refine spec_mono (fill_loop _ (fun c v => ∀ l, B v l = B row.val[c]! l + B p.val[c]! l) _ _ row (by simp) le_rfl ?_ ?_) ?_
  · intro c it it' y _ hc e _ rest
    simp only [check.bits.rows_loop0_loop0_loop2.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨b, hb⟩
    step with plus_B as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨v, fun l => by rw [hv, ha, hb, rest _ (.inr le_rfl)], by rw [hz]⟩
  · intro it it' y e
    simp [check.bits.rows_loop0_loop0_loop2.body, e]
  · rintro r ⟨h, -⟩ l
    simp only [pt, zero_add, ← sum_add_distrib]
    exact sum_congr rfl fun c hc => by rw [h c (by simp) (by simpa using hc), add_mul]

theorem products_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) {M : Usize} (hM : M.val = deg P)
    (v : alloc.vec.Vec (Wire × Wire)) (a i n : Usize) (hn : n.val ≤ v.val.length) (hi : a.val + i.val < 2 ^ 32)
    (h : ∀ p ∈ v.val, Has P x p.1.val (a.val + i.val) ∧ Has P x p.2.val (a.val + i.val)) (row : Array k.K M) :
    check.bits.rows_loop0_loop0_loop0 ⟨0#usize, n⟩ s v a i row ⦃ r => ∀ l < 256,
      pt M.val r.val 0 l = pt M.val row.val 0 l + prods x (v.val.take n.val) (256 * (a.val + i.val) + l) ⦄ := by
  unfold check.bits.rows_loop0_loop0_loop0
  have := umax W
  refine index_loop _ (fun t r => ∀ l < 256,
    pt M.val r.val 0 l = pt M.val row.val 0 l + prods x (v.val.take t) (256 * (a.val + i.val) + l)) _ _ _ _ (by simp)
    (by simp [prods]) ?_ ?_
  · intro t it it' y ht e I
    simp only [check.bits.rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨left, right, hp⟩
    have hl : t.val < v.val.length := by omega
    have hm := h (left, right) (hp ▸ List.getElem_mem _)
    step as ⟨j, hj⟩
    refine spec_bind (planes_spec W hP hs M hM left j (hj ▸ hm.1)) fun u hu => ?_
    step as ⟨j', hj'⟩
    refine spec_bind (planes_spec W hP hs M hM right j' (hj' ▸ hm.2)) fun u' hu' => ?_
    refine spec_bind (product_spec (hM ▸ hP.degree) u u') fun p hp' => ?_
    refine spec_bind (addRow_spec y p) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun l hl' => ?_⟩
    rw [hr, I l hl', hp', hu l hl', hu' l hl', hj, hj', List.take_succ_eq_append_getElem hl, ← hp]
    simp [prods, ln, add_assoc]
  · intro it it' y e I
    simp only [check.bits.rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem keep_spec {M : Usize} (run : Array (Array k.K 32#usize) M) (i : Usize) (hi : i.val < 32) (row : Array k.K M) :
    check.bits.rows_loop0_loop0_loop1 ⟨0#usize, M⟩ run i row ⦃ r => ∀ j l,
      down r j l = if j = i.val then pt M.val row.val 0 l else down run j l ⦄ := by
  unfold check.bits.rows_loop0_loop0_loop1
  refine spec_mono (fill_loop _ (fun c v => v = (run.val[c]!).set i row.val[c]!) _ _ run (by simp) le_rfl ?_ ?_) ?_
  · intro c it it' y _ hc e _ rest
    simp only [check.bits.rows_loop0_loop0_loop1.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step as ⟨b, back, hb, hback⟩
    step as ⟨z, hz⟩
    rw [hback, hz, ha, hb, ← rest _ (.inr le_rfl), getElem!_pos y.val]
  · intro it it' y e
    simp [check.bits.rows_loop0_loop0_loop1.body, e]
  · rintro r ⟨h, -⟩ j l
    simp only [down, pt, zero_add]
    split <;> refine sum_congr rfl fun c hc => ?_ <;> rw [h c (by simp) (by simpa using hc), get_array _ _ (by simpa using hi)]
    · rw [if_pos ‹_›]
    · rw [if_neg ‹_›]

/-- The public part of a row. -/
theorem public_part (W : Words64) (hs : Stands P s x) {M : Usize} (h0 : 0 < M.val) {count : ℕ} (hc : count < 2 ^ 32) (o : Option Public)
    (h : ∀ u ∈ o, IsShown P u.val .Bit count ∧ (x.publics u.val).There) (a i : Usize) (hi : 256 * (a.val + i.val) < count)
    (row : Array k.K M) : (match (generalizing := false) o with
      | none => ok row
      | some u => do
        let d ← store.Store.public s u
        let v ← store.Data.words d
        let k1 ← Array.index_usize row 0#usize
        let i2 ← a + i
        let k2 ← check.bits.words v 0#usize v.len i2
        let k3 ← k.K.plus k1 k2
        Array.update row 0#usize k3 : Result (Array k.K M)) ⦃ r => ∀ l < 256, pt M.val r.val 0 l =
      pt M.val row.val 0 l + o.elim 0 fun u => (x.publics u.val).ks.getD (256 * (a.val + i.val) + l) 0 ⦄ := by
  have := umax W
  rcases o with _ | u
  · simp
  · obtain ⟨⟨h1, h2, h3, h5⟩, h4⟩ := h u rfl
    refine spec_bind (public_is hs u h1 h5) fun d hd => ?_
    rw [h2, h3] at hd
    refine spec_bind (Proof.words_spec d) fun v hv => ?_
    step with read_array as ⟨k1, e1⟩
    step as ⟨j, hj⟩
    refine spec_bind (shown_spec W (hv ▸ hd.wordsOf h4) hc j (by omega)) fun k2 e2 => ?_
    step with plus_B as ⟨k3, e3⟩
    step as ⟨r, hr, l, hl⟩
    obtain ⟨n, hn⟩ : ∃ n, M.val = n + 1 := ⟨M.val - 1, by omega⟩
    have e : ∀ c, r.val[c]! = if c = 0 then k3 else row.val[c]! := fun c => by rw [hr, get_array _ _ (by simpa using h0)]; rfl
    simp only [pt, zero_add, e, Option.elim_some]
    generalize zeta M.val = z
    rw [hn, sum_range_succ', sum_range_succ', if_pos rfl, e3, e2 l hl, e1, hj]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, pow_zero, mul_one]
    exact (add_assoc _ _ _).symm

theorem run_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) {M : Usize} (hM : M.val = deg P) (L : Line) (hL : Lined P x L)
    (products : Bool) (run : Array (Array k.K 32#usize) M) (a here : Usize) (h32 : here.val ≤ 32)
    (hg : a.val + here.val ≤ (L.count.val + 255) / 256) :
    check.bits.rows_loop0_loop0 ⟨0#usize, here⟩ s L.form L.wire L.public products run a ⦃ r => r.1 = L.form ∧ r.2.1 = L.wire ∧
      ∀ j < here.val, ∀ l < 256, down r.2.2 j l = rowAt x L products (256 * (a.val + j) + l) ⦄ := by
  unfold check.bits.rows_loop0_loop0
  have := umax W
  have hc := hL.count
  have h0 : 0 < M.val := by have := hP.deg_bounds; omega
  refine index_loop _ (fun t (r : Form × Option Wire × Array (Array k.K 32#usize) M) => r.1 = L.form ∧ r.2.1 = L.wire ∧
    ∀ j < t, ∀ l < 256, down r.2.2 j l = rowAt x L products (256 * (a.val + j) + l)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨f, o, y⟩ hi e ⟨rfl, rfl, I⟩
    dsimp only at I
    have hlt : 256 * (a.val + i.val) < L.count.val := by omega
    simp only [check.bits.rows_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => r.1 = L.form.linear ∧ ∀ l < 256, pt M.val r.2.val 0 l =
      L.form.linear.elim 0 fun w => ln x w.val (256 * (a.val + i.val) + l)) ?_ ?_
    · rcases hl : L.form.linear with _ | w
      · refine (spec_ok _).2 ⟨rfl, fun l _ => sum_eq_zero fun c hc => ?_⟩
        have hc : c < M.val := by simpa using hc
        simp [hc]
      · dsimp only
        step as ⟨j, hj⟩
        refine spec_bind (planes_spec W hP hs M hM w j (has_of (hL.form _ (by simp [formWires, hl])) (by omega))) fun u hu => ?_
        exact (spec_ok _).2 ⟨rfl, fun l hl => by rw [hu l hl, hj]; rfl⟩
    rintro ⟨o3, row1⟩ ⟨rfl, h1⟩
    dsimp only at h1 ⊢
    have hp : ∀ p ∈ L.form.products.val, Has P x p.1.val (a.val + i.val) ∧ Has P x p.2.val (a.val + i.val) := fun p hp =>
      ⟨has_of (hL.form _ (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨p, hp, by simp⟩)) hlt,
        has_of (hL.form _ (by simp only [formWires, List.mem_append, List.mem_flatMap]; exact .inl ⟨p, hp, by simp⟩)) hlt⟩
    have tail : ∀ (row : Array k.K M) (o : Option Wire), o = L.wire → (∀ l < 256, pt M.val row.val 0 l =
        L.form.linear.elim 0 (fun w => ln x w.val (256 * (a.val + i.val) + l)) + L.wire.elim 0 (fun w => ln x w.val (256 * (a.val + i.val) + l)) +
          L.public.elim 0 fun u => (x.publics u.val).ks.getD (256 * (a.val + i.val) + l) 0) →
        (do
          let n ← if products then ok (alloc.vec.Vec.len L.form.products) else ok 0#usize
          let row3 ← check.bits.rows_loop0_loop0_loop0 ⟨0#usize, n⟩ s L.form.products a i row
          let run2 ← check.bits.rows_loop0_loop0_loop1 ⟨0#usize, M⟩ y i row3
          ok (ControlFlow.cont (it', L.form, o, run2)) : Result (ControlFlow (Span × Form × Option Wire × Array (Array k.K 32#usize) M)
            (Form × Option Wire × Array (Array k.K 32#usize) M))) ⦃ r => ∃ s', r = .cont (it', s') ∧ s'.1 = L.form ∧ s'.2.1 = L.wire ∧
          ∀ j < i.val + 1, ∀ l < 256, down s'.2.2 j l = rowAt x L products (256 * (a.val + j) + l) ⦄ := by
      intro row o ho h2
      refine spec_bind (Pₘ := fun n => n.val = if products then L.form.products.val.length else 0) (by split <;> simp) fun n hn => ?_
      refine spec_bind (products_spec W hP hs hM _ a i n (by rw [hn]; split <;> simp) (by omega) hp row) fun row3 h3 => ?_
      refine spec_bind (keep_spec y i (by omega) row3) fun run2 h4 => ?_
      refine (spec_ok _).2 ⟨_, rfl, rfl, ho, fun j hj l hl => ?_⟩
      dsimp only
      rw [h4]
      split
      · subst j
        rw [h3 l hl, h2 l hl, hn, rowAt]
        cases products <;> simp [prods]
      · exact I j (by omega) l hl
    rcases hw : L.wire with _ | w
    · dsimp only
      refine spec_bind (public_part W hs h0 hc L.public hL.shown a i hlt row1) fun row2 h2 => ?_
      rw [← hw]
      exact tail row2 _ rfl fun l hl => by rw [h2 l hl, h1 l hl, hw]; simp
    · dsimp only
      step as ⟨j, hj⟩
      refine spec_bind (planes_spec W hP hs M hM w j (has_of (hL.wire _ hw) (by omega))) fun u hu => ?_
      refine spec_bind (addRow_spec row1 u) fun row2 h2 => ?_
      refine spec_bind (public_part W hs h0 hc L.public hL.shown a i hlt row2) fun row3 h3 => ?_
      rw [← hw]
      exact tail row3 _ rfl fun l hl => by rw [h3 l hl, h2, h1 l hl, hu l hl, hw, hj]; rfl
  · rintro it it' ⟨f, o, y⟩ e I
    simp only [check.bits.rows_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem weigh_spec {M : Usize} (w : Slice k.K) (sums : Array k.Wide M) (run : Array (Array k.K 32#usize) M) (a here : Usize)
    (h32 : here.val ≤ 32) (hw : a.val + here.val ≤ w.val.length) :
    check.bits.rows_loop0_loop1 ⟨0#usize, M⟩ w sums run a here ⦃ r => ∀ c < M.val,
      sumK r.val[c]! = sumK sums.val[c]! + ∑ j ∈ range here.val, elK w.val[a.val + j]! * elK (run.val[c]!).val[j]! ⦄ := by
  unfold check.bits.rows_loop0_loop1
  have := w.property
  refine spec_mono (fill_loop _ (fun c v => sumK v = sumK sums.val[c]! +
    ∑ j ∈ range here.val, elK w.val[a.val + j]! * elK (run.val[c]!).val[j]!) _ _ sums (by simp) le_rfl ?_ ?_)
    fun r h c hc => h.1 c (by simp) hc
  · intro c it it' y _ hc e _ rest
    simp only [check.bits.rows_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨b, back, hb, hback⟩
    step as ⟨i, hi⟩
    step as ⟨u, hu, lu⟩
    step with read_array as ⟨z, hz⟩
    step as ⟨v, hv, lv⟩
    have lu : u.val.length = here.val := by simp only [Slice.length] at lu; omega
    have lv : v.val.length = here.val := lv
    step as ⟨t, ht⟩
    refine ⟨t, ?_, by rw [hback]⟩
    rw [ht, Gaps.dot_sum (lu.trans lv.symm), lu, hb, ← rest _ (.inr le_rfl), getElem!_pos y.val c.val (by simpa using hc)]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have hj : j < here.val := by simpa using hj
    rw [hu, hv, ← hz]
    have e1 : (List.slice a.val i.val w.val)[j]! = w.val[a.val + j]! := by simp_lists
    have e2 : (List.slice 0 here.val z.val)[j]! = z.val[j]! := by simp_lists
    rw [Array.val_to_slice, e1, e2]
  · intro it it' y e
    simp [check.bits.rows_loop0_loop1.body, e]

theorem down_sum {M : Usize} (run : Array (Array k.K 32#usize) M) (j : ℕ) :
    ∑ c ∈ range M.val, zeta M.val ^ c * elK (run.val[c]!).val[j]! = ∑ l ∈ range 256, gen ^ l * down run j l := by
  simp only [elK_B, down, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => by ring

theorem runs_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) {M : Usize} (hM : M.val = deg P) (L : Line) (hL : Lined P x L)
    (w : Slice k.K) (products : Bool) (groups : Usize) (hg : groups.val = (L.count.val + 255) / 256) (hw : groups.val ≤ w.val.length)
    (sums : Array k.Wide M) (h0 : ∀ c < M.val, sumK sums.val[c]! = 0) (run : Array (Array k.K 32#usize) M) :
    check.bits.rows_loop0 s L.form L.wire L.public w products groups sums run 0#usize ⦃ r =>
      ∑ c ∈ range M.val, zeta M.val ^ c * sumK r.1.val[c]! =
        ∑ g ∈ range groups.val, elK w.val[g]! * ∑ l ∈ range 256, gen ^ l * rowAt x L products (256 * g + l) ⦄ := by
  unfold check.bits.rows_loop0
  have := w.property
  refine loop.spec_decr_nat (fun r => groups.val - r.2.2.2.2.val)
    (fun (r : Form × Option Wire × Array k.Wide M × Array (Array k.K 32#usize) M × Usize) => r.1 = L.form ∧ r.2.1 = L.wire ∧
      r.2.2.2.2.val ≤ groups.val ∧ ∑ c ∈ range M.val, zeta M.val ^ c * sumK r.2.2.1.val[c]! =
        ∑ g ∈ range r.2.2.2.2.val, elK w.val[g]! * ∑ l ∈ range 256, gen ^ l * rowAt x L products (256 * g + l)) _ _ _ ?_
    ⟨rfl, rfl, by simp, sum_eq_zero fun c hc => by rw [h0 c (by simpa using hc), mul_zero]⟩
  rintro ⟨f, o, y, z, a⟩ ⟨rfl, rfl, h1, I⟩
  dsimp only at h1 I
  simp only [check.bits.rows_loop0.body]
  split
  · rename_i hlt
    have hlt : a.val < groups.val := hlt
    step as ⟨i, hi⟩
    refine spec_bind (Pₘ := fun n => 0 < n.val ∧ n.val ≤ 32 ∧ a.val + n.val ≤ groups.val) ?_ fun here ⟨p1, p2, p3⟩ => ?_
    · have e : check.bits.RUN.val = 32 := by simp [check.bits.RUN]
      split
      · rename_i c
        have c : i.val < check.bits.RUN.val := c
        step as ⟨n, hn⟩
        omega
      · rename_i c
        have c : ¬ i.val < check.bits.RUN.val := c
        exact (spec_ok _).2 (by omega)
    refine spec_bind (run_spec W hP hs hM L hL products z a here p2 (by omega)) ?_
    rintro ⟨f, o, z'⟩ ⟨rfl, rfl, hz⟩
    dsimp only at hz ⊢
    refine spec_bind (weigh_spec w y z' a here p2 (by omega)) fun y' hy => ?_
    step as ⟨b, hb⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hb, sum_range_add, ← I, sum_congr rfl fun c hc => by rw [hy c (by simpa using hc), mul_add, mul_sum], sum_add_distrib, sum_comm]
    refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
    have e : ∑ l ∈ range 256, gen ^ l * rowAt x L products (256 * (a.val + j) + l) = ∑ l ∈ range 256, gen ^ l * down z' j l :=
      sum_congr rfl fun l hl => by rw [hz j (by simpa using hj) l (by simpa using hl)]
    rw [e, ← down_sum, mul_sum]
    exact sum_congr rfl fun c _ => by ring
  · rename_i hlt
    have hlt : ¬ a.val < groups.val := hlt
    rw [show a.val = groups.val by omega] at I
    exact (spec_ok _).2 I

theorem reduced_spec {M : Usize} (sums : Array k.Wide M) (out : Array k.K M) :
    check.bits.rows_loop1 ⟨0#usize, M⟩ sums out ⦃ r => ∀ c < M.val, elK r.val[c]! = sumK sums.val[c]! ⦄ := by
  unfold check.bits.rows_loop1
  refine spec_mono (fill_loop _ (fun c v => elK v = sumK sums.val[c]!) _ _ out (by simp) le_rfl ?_ ?_) fun r h c hc => h.1 c (by simp) hc
  · intro c it it' y _ hc e _ _
    simp only [check.bits.rows_loop1.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    exact ⟨v, by rw [hv, ha], by rw [hz]⟩
  · intro it it' y e
    simp [check.bits.rows_loop1.body, e]

theorem rows_spec (W : Words64) (hP : Check.All.Base P) (hs : Stands P s x) (M : Usize) (hM : M.val = deg P) (L : Line) (hL : Lined P x L)
    (w : Slice k.K) (products : Bool) (hw : (L.count.val + 255) / 256 ≤ w.val.length) :
    check.bits.rows M P s L w products ⦃ r => elK r =
      ∑ g ∈ range ((L.count.val + 255) / 256), elK w.val[g]! * ∑ l ∈ range 256, gen ^ l * rowAt x L products (256 * g + l) ⦄ := by
  unfold check.bits.rows
  step as ⟨groups, hg⟩
  have hg : groups.val = (L.count.val + 255) / 256 := hg
  step as ⟨zero, hz⟩
  refine spec_bind (runs_spec W hP hs hM L hL w products groups hg (by omega) _ (fun c hc => by simp [hc, hz]) _) ?_
  rintro ⟨sums, run⟩ h
  dsimp only at h ⊢
  refine spec_bind (reduced_spec sums _) fun red hr => ?_
  refine spec_bind (powers_spec W hP M hM) fun z hz => ?_
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨out, ho⟩
  refine spec_bind (wipe_wides _) fun _ _ => spec_bind (wipe_rows _) fun _ _ => spec_bind (wipe_Ks _) fun _ _ => (spec_ok _).2 ?_
  rw [ho, ← hg, ← h, Gaps.dot_sum (by simp [hu, hv]), hu, hv]
  simp only [Array.val_to_slice]
  rw [z.property]
  exact sum_congr rfl fun c hc => by rw [hz c (by simpa using hc), hr c (by simpa using hc)]

end Refine.SeedEngine.Batch.Proof.Bits
