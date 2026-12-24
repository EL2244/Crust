import Refine.GlazeLasting.Proof.Setup.Rows.First
/-! # The claims, toss B and its sums -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Glaze (Runs Words64 cshake stream draws F)
open Glaze.Argument (sample)
open Mldsa (Gives)
open Refine.MoulinUnaided (secret_push Elt Word)
open Trees (slot_lt sec_deref sec_mut sec_new sl_at vec_at arr_at arr_mut get_set)
attribute [local irreducible] Glaze.Runs

theorem omega_at {f x} (h : FirstIs f x) {i : Usize} (hi : i.val < 12 * 8192) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) f.omega i ⦃ o =>
    o.val = x.omega[i.val]! ∧ o.val ≤ 2 ^ 24 ⦄ := by
  obtain ⟨-, -, e, l, b⟩ := h
  have lo : f.omega.val.length = 12 * 8192 := by rw [← l, ← e, nats_length]
  step as ⟨o, ho⟩
  have : o.val = x.omega[i.val]! := by rw [ho, ← e, getElem!_pos (nats _) _ (by rw [nats_length]; omega)]; simp [nats]
  exact ⟨this, this ▸ b _ (by rw [getElem!_pos x.omega _ (by omega)]; exact List.getElem_mem _)⟩
theorem weigh (x : First) (g : ℕ → ℕ) (u : ℕ → ZQ) (n : ℕ) :
    ∑ i ∈ range n, (x.omega[g i]! : ℕ) * u i - ∑ i ∈ range n, ((2 ^ 23 : ℕ) : ZQ) * u i = ∑ i ∈ range n, (((x.omega[g i]! : ℤ) - 2 ^ 23 : ℤ) : ZQ) * u i := by
  rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring

variable [Arith.Laws] [X : glaze_lasting.Ext]
theorem claims_law [Streams.Wide] {a f x p π u v} (dg) (tied y : Slice zq.Zq) (hf : FirstIs f x) (hp : Seats p π a) (ht : AreZ tied.val u) (lu : u.length = 8192)
    (hy : AreZ y.val v) (lv : v.length = 12) : Runs (f.claims p dg tied y) (x.claims π (bytes dg.val) u v) fun r z => AreZ r.val z ∧ z.length = 12 := by
  unfold setup.rows.First.claims First.claims
  obtain ⟨half, eh, hh⟩ := half_eq
  have := big32; have lt := ht.length; have ly := hy.length
  have ln : (Slice.len tied).val = 8192 := by simp; omega
  have e1 : nats p.set.val = π.set := by rw [hp.1.1]
  have e2 : p.place.val = π.place := by rw [hp.1.1]
  simp only [Std.lift, bind_tc_ok, sec_new, sec_mut, zeroize.Zeroizing.new, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (Arith.Laws.lagrange p.set.deref p.place 0#i64 (by have := hp.1.2.2.2.2.1; rw [← e1, nats_length] at this; simp; omega)
    (fun j hj => (hp.1.2.2.1 j.val (e1 ▸ List.mem_map_of_mem (by simpa using hj))).trans (by norm_num)) (by simp)) fun lam hl => ?_)
  rw [deref_val, e1, e2] at hl
  refine Runs.step (spec_mono (P₀ := fun (r : zeroize.Zeroizing zq.Sum) => IsSum 8192 r.val (∑ i ∈ range 8192, ((2 ^ 23 : ℕ) : ZQ) * u[i]!)) ?_ fun all ha => ?_)
  · unfold setup.rows.First.claims_loop0
    refine index_loop _ (fun k (r : zeroize.Zeroizing zq.Sum) => IsSum k r.val (∑ i ∈ range k, ((2 ^ 23 : ℕ) : ZQ) * u[i]!)) _ _ _ _ (by simp) Arith.Laws.sum_zero ?_ ?_
    · intro i it it' r hi e hr
      simp only [setup.rows.First.claims_loop0.body, e, bind_tc_ok, uncurry_apply_pair, eh, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        sl_at tied i (by omega)]
      exact spec_bind (Arith.Laws.add_small half hr (ht.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ, ← hh]; rwa [← hh] at h'⟩
    · intro it it' r e hr
      simp only [setup.rows.First.claims_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ln ▸ hr⟩
  refine Runs.step (spec_mono (P₀ := fun (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((List.range 12).map fun l =>
    lagrange π.set π.place 0 * ∑ i ∈ range 8192, (x.w l i : ZQ) * u[i]! + v[l]!)) ?_ fun out ho => ?_)
  · unfold setup.rows.First.claims_loop1
    refine index_loop _ (fun k (r : setup.rows.First × alloc.vec.Vec zq.Zq) => r.1 = f ∧ AreZ r.2.val ((List.range k).map fun l =>
      lagrange π.set π.place 0 * ∑ i ∈ range 8192, (x.w l i : ZQ) * u[i]! + v[l]!)) _ _ _ _ (by simp) ⟨rfl, AreZ.empty⟩ ?_ ?_
    · rintro l it it' ⟨f', r⟩ hl' e ⟨ef, hr⟩
      dsimp only at ef hr; subst f'
      rw [lanes12] at hl'
      have lr : r.val.length = l.val := by simpa using hr.length
      simp only [setup.rows.First.claims_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        sl_at y l (by omega)]
      refine spec_bind (Pₘ := fun (r : setup.rows.First × zeroize.Zeroizing zq.Sum) => r.1 = f ∧
        IsSum 8192 r.2.val (∑ i ∈ range 8192, (x.omega[l.val * 8192 + i]! : ℕ) * u[i]!)) ?_ ?_
      · unfold setup.rows.First.claims_loop1_loop0
        refine index_loop _ (fun k (r : zeroize.Zeroizing zq.Sum) => IsSum k r.val (∑ i ∈ range k, (x.omega[l.val * 8192 + i]! : ℕ) * u[i]!)) _ _ _ _ (by simp)
          Arith.Laws.sum_zero ?_ ?_
        · intro i it it' r hi e hr
          simp only [setup.rows.First.claims_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
            sl_at tied i (by omega)]
          generalize Slice.len tied = n at ln hi
          refine spec_bind (Usize.mul_spec (by rw [ln]; omega)) fun i1 h1 => spec_bind (Usize.add_spec (by rw [h1, ln]; omega)) fun i2 h2 => ?_
          rw [h1, ln] at h2
          refine spec_bind (omega_at hf (by omega)) fun o ⟨o1, o2⟩ => ?_
          have c : (UScalar.cast .U64 o).val = o.val := by simp
          refine spec_bind (Arith.Laws.add_small _ hr (ht.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
          rwa [sum_range_succ, ← h2, ← o1, ← c]
        · intro it it' r e hr
          simp only [setup.rows.First.claims_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, rfl, ln ▸ hr⟩
      rintro ⟨f', t⟩ ⟨ef, hs⟩
      dsimp only at ef hs; subst f'
      simp only [uncurry_apply_pair]
      refine spec_bind (Arith.Laws.reduce hs (by omega)) fun z hz => spec_bind (Arith.Laws.reduce ha (by omega)) fun z1 h1 => spec_bind (Arith.Laws.sub hz h1) fun z2 h2 =>
        spec_bind (Arith.Laws.mul hl h2) fun z3 h3 => spec_bind (Arith.Laws.add h3 (hy.get! (by omega))) fun z5 h5 => spec_bind (secret_push _ r z5 (by omega)) fun r' h' =>
        (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rw [h', List.range_succ, List.map_append]
      exact hr.push (h5.congr (by rw [weigh x (l.val * 8192 + ·) (u[·]!)]; rfl))
    · rintro it it' ⟨f', r⟩ e ⟨-, hr⟩
      simp only [setup.rows.First.claims_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, lanes12 ▸ hr⟩
  rw [← Option.map_id_apply (x := Pairs.padQ ..)]
  exact Runs.map (pad_on dg out.slice hp.1 (spells "glaze-lasting/claim-pad" (by simp)) ho (by simp)) fun r y _ q => (spec_ok _).2 ⟨q.1, by simpa using q.2⟩

omit [Arith.Laws] in
theorem mac_loop [Streams.Laws] {s f i} (h : Gives s f i) : Runs (setup.rows.Second.new_loop0 ⟨0#usize, params.TIE_LANES⟩ s (alloc.vec.Vec.new _))
    (draws (draws (sample f) 3) 12 i) fun r y => List.Forall₂ Elt r.val (y.1.map Glaze.three) := by
  unfold setup.rows.Second.new_loop0
  rw [← lanes12]
  refine Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec moulin_core.field.F3) => Gives x.1 f j ∧ List.Forall₂ Elt x.2.val (xs.map Glaze.three))
    _ _ _ _ ⟨h, .nil⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ xs j hk e lx ⟨h1, h2⟩
    have three : draws (sample f) 3 j = sample f j >>= fun a => sample f a.2 >>= fun b => sample f b.2 >>= fun c => some ([a.1, b.1, c.1], c.2) := by
      simp [draws, Option.bind_assoc]
    have := big32; have := lanes12
    have lv : v.val.length = k.val := by rw [h2.length_eq, List.length_map, lx]
    simp only [setup.rows.Second.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, three]
    refine Runs.bind (Streams.Laws.draw_p s h1) fun ⟨a, s1⟩ A _ ⟨a1, a2⟩ => Runs.bind (Streams.Laws.draw_p s1 a2) fun ⟨b, s2⟩ B _ ⟨b1, b2⟩ =>
      Runs.bind (Streams.Laws.draw_p s2 b2) fun ⟨c, s3⟩ C _ ⟨c1, c2⟩ => Runs.some ?_
    simp only [uncurry_apply_pair]
    step as ⟨v', hv⟩
    refine ⟨_, rfl, c2, ?_⟩
    rw [hv, List.map_append]
    exact List.rel_append h2 (.cons (Elt.make (by simpa [Glaze.three] using a1) (by simpa [Glaze.three] using b1) (by simpa [Glaze.three] using c1)) .nil)
  · rintro it it' ⟨s, v⟩ xs j e lx ⟨h1, h2⟩
    simp only [setup.rows.Second.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

omit X in
theorem joined_loop {f x} (hf : FirstIs f x) (n : Usize) (hn : n.val = 8192) (chi : alloc.vec.Vec zq.Zq) {C} (hc : AreZ chi.val C) (lc : C.length = 12) {all}
    (ha : IsSum 12 all (∑ l ∈ range 12, ((2 ^ 23 : ℕ) : ZQ) * C[l]!)) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    setup.rows.Second.new_loop2 ⟨0#usize, n⟩ f n chi all v ⦃ r => AreZ r.val ((List.range 8192).map fun i => ∑ l ∈ range 12, C[l]! * x.w l i) ⦄ := by
  unfold setup.rows.Second.new_loop2
  have := big32; have lc' := hc.length
  refine index_loop _ (fun k (r : setup.rows.First × alloc.vec.Vec zq.Zq) => r.1 = f ∧ AreZ r.2.val ((List.range k).map fun i => ∑ l ∈ range 12, C[l]! * x.w l i))
    _ _ _ _ (by simp) ⟨rfl, hv ▸ AreZ.empty⟩ ?_ ?_
  · rintro i it it' ⟨f', r⟩ hi e ⟨ef, hr⟩
    dsimp only at ef hr; subst f'
    have lr : r.val.length = i.val := by simpa using hr.length
    simp only [setup.rows.Second.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun (r : setup.rows.First × zq.Sum) => r.1 = f ∧ IsSum 12 r.2 (∑ l ∈ range 12, (x.omega[l * 8192 + i.val]! : ℕ) * C[l]!)) ?_ ?_
    · unfold setup.rows.Second.new_loop2_loop0
      refine index_loop _ (fun k (r : zq.Sum) => IsSum k r (∑ l ∈ range k, (x.omega[l * 8192 + i.val]! : ℕ) * C[l]!)) _ _ _ _ (by simp) Arith.Laws.sum_zero ?_ ?_
      · intro l it it' r hl e hr
        rw [lanes12] at hl
        simp only [setup.rows.Second.new_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, vec_at chi l (by omega)]
        refine spec_bind (Usize.mul_spec (by rw [hn]; omega)) fun i1 h1 => spec_bind (Usize.add_spec (by rw [h1, hn]; omega)) fun i2 h2 => ?_
        rw [h1, hn] at h2
        refine spec_bind (omega_at hf (by omega)) fun o ⟨o1, o2⟩ => ?_
        have c : (UScalar.cast .U64 o).val = o.val := by simp
        refine spec_bind (Arith.Laws.add_small _ hr (hc.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [sum_range_succ, ← h2, ← o1, ← c]
      · intro it it' r e hr
        simp only [setup.rows.Second.new_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, rfl, lanes12 ▸ hr⟩
    rintro ⟨f', t⟩ ⟨ef, hs⟩
    dsimp only at ef hs; subst f'
    simp only [uncurry_apply_pair]
    refine spec_bind (Arith.Laws.reduce hs (by omega)) fun z hz => spec_bind (Arith.Laws.reduce ha (by omega)) fun z1 h1 => spec_bind (Arith.Laws.sub hz h1) fun z2 h2 =>
      spec_bind (alloc.vec.Vec.push_spec r z2 (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [h', List.range_succ, List.map_append]
    exact hr.push (h2.congr (by rw [weigh x (· * 8192 + i.val) (C[·]!)]; exact sum_congr rfl fun _ _ => mul_comm ..))
  · rintro it it' ⟨f', r⟩ e ⟨-, hr⟩
    simp only [setup.rows.Second.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hr⟩

omit X in
theorem horner_loop (g : alloc.vec.Vec zq.Zq) {Γ} (hg : AreZ g.val Γ) {p t} (hp : IsZ p t) :
    setup.rows.Second.new_loop3_loop0 ⟨0#usize, g.len⟩ g p zq.Zq.ZERO ⦃ r => IsZ r (∑ e ∈ range Γ.length, Γ[e]! * t ^ e) ⦄ := by
  unfold setup.rows.Second.new_loop3_loop0
  have lg := hg.length
  refine index_loop _ (fun k r => IsZ r (∑ e ∈ range k, Γ[Γ.length - k + e]! * t ^ e)) _ _ _ _ (by simp) isZ_zero ?_ ?_
  · intro e it it' r he nx hr
    have he : e.val < g.val.length := by simpa using he
    simp only [setup.rows.Second.new_loop3_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    step with Arith.Laws.mul hr hp as ⟨z, hz⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have h2 : i2.val = Γ.length - (e.val + 1) := by simp at h1; omega
    rw [Trees.vec_atu _ _ (by omega), bind_tc_ok]
    refine spec_bind (Arith.Laws.add hz (hg.get! (by omega))) fun y hy => (spec_ok _).2 ⟨_, rfl, hy.congr ?_⟩
    rw [sum_range_succ', sum_mul, h2, pow_zero, mul_one, Nat.add_zero]
    congr 1
    exact sum_congr rfl fun j _ => by rw [show Γ.length - (e.val + 1) + (j + 1) = Γ.length - e.val + j by omega, pow_succ, mul_assoc]
  · intro it it' r nx hr
    simp only [setup.rows.Second.new_loop3_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lg] using hr⟩

variable {s : setup.shape.Shape} {a : Ask}
theorem second_law [Streams.Laws] [Code.Laws] {f x} (set : Slice Usize) (dg total) (hs : ShapeIs s a) (hf : FirstIs f x) (hset : nats set.val = List.range a.N) :
    Runs (setup.rows.Second.new s f set dg total) (Second.new a (bytes dg.val) x (bytes total.val)) (SecondIs a) := by
  unfold setup.rows.Second.new Second.new
  obtain ⟨half, eh, hh⟩ := half_eq
  obtain ⟨form, eT, eN, t2, tn, n4, n32⟩ := hs
  have := big32
  have ls : set.val.length = a.N := by rw [← nats_length, hset, List.length_range]
  simp only [Std.lift, bind_tc_ok, form]
  refine Runs.step (spec_mono (tossed_spec _ "glaze-lasting/toss-b" (by decide) (by decide) (by decide) dg total) fun st h0 => ?_)
  refine Runs.step (spec_mono keyed_spec fun n hn => ?_)
  have r1 := residues_runs h0 params.TIE_LANES
  rw [lanes12] at r1
  refine Runs.bind r1 fun ⟨chi, s2⟩ ⟨C, j1⟩ _ ⟨c1, c2, c3⟩ => ?_
  have r2 := residues_runs c3 n
  rw [hn] at r2
  refine Runs.bind r2 fun ⟨zero, s3⟩ ⟨Z, j2⟩ _ ⟨z1, z2, z3⟩ => Runs.step ?_
  step as ⟨i, hi⟩
  have r3 := residues_runs z3 i
  rw [show i.val = a.N - a.T by omega] at r3
  refine Runs.bind r3 fun ⟨gamma, s4⟩ ⟨Γ, j3⟩ _ ⟨g1, g2, g3⟩ => Runs.bind (mac_loop g3) fun mac ⟨M, _⟩ hM m1 => Runs.some ?_
  dsimp only at c1 c2 z1 z2 g1 g2 m1
  have lc := c1.length
  refine spec_bind (Pₘ := fun r => IsSum 12 r (∑ l ∈ range 12, ((2 ^ 23 : ℕ) : ZQ) * C[l]!)) ?_ fun all ha => ?_
  · unfold setup.rows.Second.new_loop1
    refine index_loop _ (fun k r => IsSum k r (∑ l ∈ range k, ((2 ^ 23 : ℕ) : ZQ) * C[l]!)) _ _ _ _ (by simp) Arith.Laws.sum_zero ?_ ?_
    · intro l it it' r hl e hr
      rw [lanes12] at hl
      simp only [setup.rows.Second.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, eh, vec_at chi l (by omega)]
      exact spec_bind (Arith.Laws.add_small half hr (c1.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ, ← hh]; rwa [← hh] at h'⟩
    · intro it it' r e hr
      simp only [setup.rows.Second.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, lanes12 ▸ hr⟩
  refine spec_bind (joined_loop hf n hn chi c1 c2 ha _ (with_capacity_val _)) fun jn hj => ?_
  refine spec_bind (Pₘ := fun (r : alloc.vec.Vec (Std.Array zq.Zq 2#usize)) => List.Forall₂ (fun (u : Std.Array zq.Zq 2#usize) (v : ZQ × ZQ) => AreZ u.val [v.1, v.2]) r.val
    ((List.range a.N).map fun j => (lagrange (List.range a.N) j 0, lagrange (List.range a.N) j 0 * (j + 1 : ℕ) * ∑ e ∈ range Γ.length, Γ[e]! * (j + 1 : ℕ) ^ e))) ?_ fun fs hfs => ?_
  · unfold setup.rows.Second.new_loop3
    refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array zq.Zq 2#usize)) => List.Forall₂ (fun (u : Std.Array zq.Zq 2#usize) (v : ZQ × ZQ) => AreZ u.val [v.1, v.2]) r.val
      ((List.range k).map fun j => (lagrange (List.range a.N) j 0, lagrange (List.range a.N) j 0 * (j + 1 : ℕ) * ∑ e ∈ range Γ.length, Γ[e]! * (j + 1 : ℕ) ^ e)))
      _ _ _ _ (by simp) .nil ?_ ?_
    · intro j it it' r hj e hr
      have hj : j.val < set.val.length := by simpa using hj
      have lr : r.val.length = j.val := by simpa using hr.length_eq
      simp only [setup.rows.Second.new_loop3.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift]
      refine spec_bind (Arith.Laws.lagrange set j 0#i64 hj (fun y hy => ?_) (by simp)) fun lam hl => ?_
      · have : y.val ∈ List.range a.N := hset ▸ List.mem_map_of_mem hy
        have := List.mem_range.1 this; omega
      rw [hset] at hl
      have := usize_cast_u64 j
      step as ⟨i1, h1⟩
      step as ⟨pt, hpt⟩
      rw [h1, usize_cast_u64] at hpt
      refine spec_bind (horner_loop gamma g1 hpt) fun y hy => spec_bind (Arith.Laws.mul hl hpt) fun z hz => spec_bind (Arith.Laws.mul hz hy) fun z' hz' =>
        spec_bind (alloc.vec.Vec.push_spec r _ (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h', List.range_succ, List.map_append]
      exact List.rel_append hr (.cons (.cons hl (.cons hz' .nil)) .nil)
    · intro it it' r e hr
      simp only [setup.rows.Second.new_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using hr⟩
  refine spec_bind (Code.Laws.encode _ _ (by rw [deref_val]; exact hj) (by simp)) fun t1 h1 => spec_bind (Code.Laws.encode _ _ (by rw [deref_val]; exact z1) (by omega)) fun t2 h2 =>
    spec_bind (Code.Laws.encode _ _ (by rw [deref_val]; exact c1) (by omega)) fun t3 h3 => (spec_ok _).2 ?_
  exact ⟨c1, c2, ⟨h1, by rw [Code.encode_length, List.length_map, List.length_range]⟩, ⟨h2, by rw [Code.encode_length, z2]⟩, ⟨h3, by rw [Code.encode_length, c2]⟩, hfs,
    by rw [List.length_map, List.length_range], m1, (List.length_map _).trans (Glaze.draws_length hM)⟩
end Refine.GlazeLasting.Setup.Rows
