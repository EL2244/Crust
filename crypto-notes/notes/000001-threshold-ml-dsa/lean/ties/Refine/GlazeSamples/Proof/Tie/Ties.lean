import Refine.GlazeSamples.Statement.Tie
import Refine.GlazeLasting.Proof.Setup.Rows
/-! # The claims, toss B, its sums and the element of the MAC check -/
noncomputable section
namespace Refine.GlazeSamples.Tie
namespace Tying
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open GlazeLasting GlazeLasting.Setup
open GlazeLasting.Setup.Rows (big32 pad_on scaled)
open Glaze (Runs Words64 cshake stream draws firstKept label F)
open Glaze.Argument (labelled_after after_string after_finish sample)
open Mldsa (Gives)
open _root_.Refine.MoulinUnaided (secret_push Elt Word Opens RowsOf Stores f3_add f3_sub f3_scale f3_zero fp_from_i64)
open Trees (slot_lt sec_deref sec_mut sec_new sl_at vec_at vec_mut arr_at arr_mut get_set)
attribute [local irreducible] Glaze.Runs

theorem lanes12 : params.TIE_LANES.val = 12 := by simp [params.TIE_LANES]
theorem keyed_spec : params.Form.keyed params.Form.SAMPLES ⦃ r => r.val = 8192 ⦄ := by
  have : params.DEGREE.val = 256 := by simp [params.DEGREE]
  unfold params.Form.keyed params.Form.SAMPLES; step*
theorem half_eq : ∃ h, setup.tie.HALF = ok h ∧ h.val = 2 ^ 23 := by
  refine spec_imp_exists (show setup.tie.HALF ⦃ h => h.val = 2 ^ 23 ⦄ from ?_)
  unfold setup.tie.HALF
  have : params.TIE_BITS.val = 24 := by simp [params.TIE_BITS]
  step as ⟨i, hi⟩
  step as ⟨r, hr, _⟩
  rw [hr, show i.val = 23 by omega]; simp [U64.size, U64.numBits]
theorem tossed_spec (t : Slice U8) (l : String) (h : bytes t.val = label l) (h0 : label l ≠ []) (hl : t.length < 2 ^ 30) (dg total : Std.Array U8 64#usize) :
    setup.tie.tossed t dg total ⦃ s => Gives s (stream cshake l [bytes dg.val, bytes total.val]) 0 ⦄ := by
  unfold setup.tie.tossed
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (labelled_after t l h h0 hl) fun x hx => spec_bind (after_string x _ hx (by simp)) fun y hy => spec_bind (after_string y _ hy (by simp)) fun z hz =>
    spec_mono (after_finish z hz) fun s hs => ?_
  simpa [stream, Glaze.strings] using hs
variable [Arith.Laws]
theorem residues_runs {s f i} (h : Gives s f i) (n : Usize) :
    Runs (setup.tie.residues s n) (draws (drawQ f) n.val i) fun r y => AreZ r.1.val y.1 ∧ y.1.length = n.val ∧ Gives r.2 f y.2 := by
  unfold setup.tie.residues
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec glaze_lasting.zq.Zq.Insts.CoreCloneClone glaze_lasting.zq.Zq.ZERO n rfl) fun z ⟨_, z2⟩ => ?_)
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have := Arith.Laws.fill s z.slice h
  rw [show z.slice.length = n.val from z2] at this
  rw [← Option.map_id_apply (x := draws _ _ _)]
  exact Runs.map this fun ⟨s', v⟩ y hy q => (spec_ok _).2 ⟨q.1, Glaze.draws_length hy, q.2⟩

theorem omega_at {f x} (h : Tie.FirstIs f x) {i : Usize} (hi : i.val < 12 * 8192) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) f.omega i ⦃ o =>
    o.val = x.omega[i.val]! ∧ o.val ≤ 2 ^ 24 ⦄ := by
  obtain ⟨e, l, b⟩ := h.omega
  have lo : f.omega.val.length = 12 * 8192 := by rw [← l, ← e, nats_length]
  step as ⟨o, ho⟩
  have : o.val = x.omega[i.val]! := by rw [ho, ← e, getElem!_pos (nats _) _ (by rw [nats_length]; omega)]; simp [nats]
  exact ⟨this, this ▸ b _ (by rw [getElem!_pos x.omega _ (by omega)]; exact List.getElem_mem _)⟩
theorem weigh (x : Tie.First) (g : ℕ → ℕ) (u : ℕ → ZQ) (n : ℕ) :
    ∑ i ∈ range n, (x.omega[g i]! : ℕ) * u i - ∑ i ∈ range n, ((2 ^ 23 : ℕ) : ZQ) * u i = ∑ i ∈ range n, (((x.omega[g i]! : ℤ) - 2 ^ 23 : ℤ) : ZQ) * u i := by
  rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring

variable [X : glaze_lasting_samples.Ext]
theorem claims_law [Streams.Wide] {a f x p π u v} (dg) (tied y : Slice glaze_lasting.zq.Zq) (hf : Tie.FirstIs f x) (hp : Seats p π a) (ht : AreZ tied.val u) (lu : u.length = 8192)
    (hy : AreZ y.val v) (lv : v.length = 12) : Runs (f.claims p dg tied y) (x.claims π (bytes dg.val) u v) fun r z => AreZ r.val z ∧ z.length = 12 := by
  unfold setup.tie.First.claims Tie.First.claims
  obtain ⟨half, eh, hh⟩ := half_eq
  have := big32; have lt := ht.length; have ly := hy.length
  have ln : (Slice.len tied).val = 8192 := by simp; omega
  have e1 : nats p.set.val = π.set := by rw [hp.1.1]
  have e2 : p.place.val = π.place := by rw [hp.1.1]
  simp only [Std.lift, bind_tc_ok, sec_new, sec_mut, zeroize.Zeroizing.new, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (Arith.Laws.lagrange p.set.deref p.place 0#i64 (by have := hp.1.2.2.2.2.1; rw [← e1, nats_length] at this; simp; omega)
    (fun j hj => (hp.1.2.2.1 j.val (e1 ▸ List.mem_map_of_mem (by simpa using hj))).trans (by norm_num)) (by simp)) fun lam hl => ?_)
  rw [deref_val, e1, e2] at hl
  refine Runs.step (spec_mono (P₀ := fun (r : zeroize.Zeroizing glaze_lasting.zq.Sum) => IsSum 8192 r.val (∑ i ∈ range 8192, ((2 ^ 23 : ℕ) : ZQ) * u[i]!)) ?_ fun all ha => ?_)
  · unfold setup.tie.First.claims_loop0
    refine index_loop _ (fun k (r : zeroize.Zeroizing glaze_lasting.zq.Sum) => IsSum k r.val (∑ i ∈ range k, ((2 ^ 23 : ℕ) : ZQ) * u[i]!)) _ _ _ _ (by simp) Arith.Laws.sum_zero ?_ ?_
    · intro i it it' r hi e hr
      simp only [setup.tie.First.claims_loop0.body, e, bind_tc_ok, uncurry_apply_pair, eh, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        sl_at tied i (by omega)]
      exact spec_bind (Arith.Laws.add_small half hr (ht.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ, ← hh]; rwa [← hh] at h'⟩
    · intro it it' r e hr
      simp only [setup.tie.First.claims_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ln ▸ hr⟩
  refine Runs.step (spec_mono (P₀ := fun (r : alloc.vec.Vec glaze_lasting.zq.Zq) => AreZ r.val ((List.range 12).map fun l =>
    lagrange π.set π.place 0 * ∑ i ∈ range 8192, (x.w l i : ZQ) * u[i]! + v[l]!)) ?_ fun out ho => ?_)
  · unfold setup.tie.First.claims_loop1
    refine index_loop _ (fun k (r : setup.tie.First × alloc.vec.Vec glaze_lasting.zq.Zq) => r.1 = f ∧ AreZ r.2.val ((List.range k).map fun l =>
      lagrange π.set π.place 0 * ∑ i ∈ range 8192, (x.w l i : ZQ) * u[i]! + v[l]!)) _ _ _ _ (by simp) ⟨rfl, AreZ.empty⟩ ?_ ?_
    · rintro l it it' ⟨f', r⟩ hl' e ⟨ef, hr⟩
      dsimp only at ef hr; subst f'
      rw [lanes12] at hl'
      have lr : r.val.length = l.val := by simpa using hr.length
      simp only [setup.tie.First.claims_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        sl_at y l (by omega)]
      refine spec_bind (Pₘ := fun (r : setup.tie.First × zeroize.Zeroizing glaze_lasting.zq.Sum) => r.1 = f ∧
        IsSum 8192 r.2.val (∑ i ∈ range 8192, (x.omega[l.val * 8192 + i]! : ℕ) * u[i]!)) ?_ ?_
      · unfold setup.tie.First.claims_loop1_loop0
        refine index_loop _ (fun k (r : zeroize.Zeroizing glaze_lasting.zq.Sum) => IsSum k r.val (∑ i ∈ range k, (x.omega[l.val * 8192 + i]! : ℕ) * u[i]!)) _ _ _ _ (by simp)
          Arith.Laws.sum_zero ?_ ?_
        · intro i it it' r hi e hr
          simp only [setup.tie.First.claims_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
            sl_at tied i (by omega)]
          generalize Slice.len tied = n at ln hi
          refine spec_bind (Usize.mul_spec (by rw [ln]; omega)) fun i1 h1 => spec_bind (Usize.add_spec (by rw [h1, ln]; omega)) fun i2 h2 => ?_
          rw [h1, ln] at h2
          refine spec_bind (omega_at hf (by omega)) fun o ⟨o1, o2⟩ => ?_
          have c : (UScalar.cast .U64 o).val = o.val := by simp
          refine spec_bind (Arith.Laws.add_small _ hr (ht.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
          rwa [sum_range_succ, ← h2, ← o1, ← c]
        · intro it it' r e hr
          simp only [setup.tie.First.claims_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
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
      simp only [setup.tie.First.claims_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, lanes12 ▸ hr⟩
  rw [← Option.map_id_apply (x := Pairs.padQ ..)]
  exact Runs.map (pad_on dg out.slice hp.1 (spells "glaze-lasting/claim-pad" (by simp)) ho (by simp)) fun r y _ q => (spec_ok _).2 ⟨q.1, by simpa using q.2⟩

omit [Arith.Laws] in
theorem mac_loop [Streams.Laws] {s f i} (h : Gives s f i) : Runs (setup.tie.Second.new_loop0 ⟨0#usize, params.TIE_LANES⟩ s (alloc.vec.Vec.new _))
    (draws (draws (sample f) 3) 12 i) fun r y => List.Forall₂ Elt r.val (y.1.map Glaze.three) := by
  unfold setup.tie.Second.new_loop0
  rw [← lanes12]
  refine Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec moulin_core.field.F3) => Gives x.1 f j ∧ List.Forall₂ Elt x.2.val (xs.map Glaze.three))
    _ _ _ _ ⟨h, .nil⟩ ?_ ?_
  · rintro k it it' ⟨s, v⟩ xs j hk e lx ⟨h1, h2⟩
    have three : draws (sample f) 3 j = sample f j >>= fun a => sample f a.2 >>= fun b => sample f b.2 >>= fun c => some ([a.1, b.1, c.1], c.2) := by
      simp [draws, Option.bind_assoc]
    have := big32; have := lanes12
    have lv : v.val.length = k.val := by rw [h2.length_eq, List.length_map, lx]
    simp only [setup.tie.Second.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, three]
    refine Runs.bind (Streams.Laws.draw_p s h1) fun ⟨a, s1⟩ A _ ⟨a1, a2⟩ => Runs.bind (Streams.Laws.draw_p s1 a2) fun ⟨b, s2⟩ B _ ⟨b1, b2⟩ =>
      Runs.bind (Streams.Laws.draw_p s2 b2) fun ⟨c, s3⟩ C _ ⟨c1, c2⟩ => Runs.some ?_
    simp only [uncurry_apply_pair]
    step as ⟨v', hv⟩
    refine ⟨_, rfl, c2, ?_⟩
    rw [hv, List.map_append]
    exact List.rel_append h2 (.cons (Elt.make (by simpa [Glaze.three] using a1) (by simpa [Glaze.three] using b1) (by simpa [Glaze.three] using c1)) .nil)
  · rintro it it' ⟨s, v⟩ xs j e lx ⟨h1, h2⟩
    simp only [setup.tie.Second.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

omit X in
theorem joined_loop {f x} (hf : Tie.FirstIs f x) (n : Usize) (hn : n.val = 8192) (chi : alloc.vec.Vec glaze_lasting.zq.Zq) {C} (hc : AreZ chi.val C) (lc : C.length = 12) {all}
    (ha : IsSum 12 all (∑ l ∈ range 12, ((2 ^ 23 : ℕ) : ZQ) * C[l]!)) (v : alloc.vec.Vec glaze_lasting.zq.Zq) (hv : v.val = []) :
    setup.tie.Second.new_loop2 ⟨0#usize, n⟩ f n chi all v ⦃ r => AreZ r.val ((List.range 8192).map fun i => ∑ l ∈ range 12, C[l]! * x.w l i) ⦄ := by
  unfold setup.tie.Second.new_loop2
  have := big32; have lc' := hc.length
  refine index_loop _ (fun k (r : setup.tie.First × alloc.vec.Vec glaze_lasting.zq.Zq) => r.1 = f ∧ AreZ r.2.val ((List.range k).map fun i => ∑ l ∈ range 12, C[l]! * x.w l i))
    _ _ _ _ (by simp) ⟨rfl, hv ▸ AreZ.empty⟩ ?_ ?_
  · rintro i it it' ⟨f', r⟩ hi e ⟨ef, hr⟩
    dsimp only at ef hr; subst f'
    have lr : r.val.length = i.val := by simpa using hr.length
    simp only [setup.tie.Second.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun (r : setup.tie.First × glaze_lasting.zq.Sum) => r.1 = f ∧ IsSum 12 r.2 (∑ l ∈ range 12, (x.omega[l * 8192 + i.val]! : ℕ) * C[l]!)) ?_ ?_
    · unfold setup.tie.Second.new_loop2_loop0
      refine index_loop _ (fun k (r : glaze_lasting.zq.Sum) => IsSum k r (∑ l ∈ range k, (x.omega[l * 8192 + i.val]! : ℕ) * C[l]!)) _ _ _ _ (by simp) Arith.Laws.sum_zero ?_ ?_
      · intro l it it' r hl e hr
        rw [lanes12] at hl
        simp only [setup.tie.Second.new_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, vec_at chi l (by omega)]
        refine spec_bind (Usize.mul_spec (by rw [hn]; omega)) fun i1 h1 => spec_bind (Usize.add_spec (by rw [h1, hn]; omega)) fun i2 h2 => ?_
        rw [h1, hn] at h2
        refine spec_bind (omega_at hf (by omega)) fun o ⟨o1, o2⟩ => ?_
        have c : (UScalar.cast .U64 o).val = o.val := by simp
        refine spec_bind (Arith.Laws.add_small _ hr (hc.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [sum_range_succ, ← h2, ← o1, ← c]
      · intro it it' r e hr
        simp only [setup.tie.Second.new_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, rfl, lanes12 ▸ hr⟩
    rintro ⟨f', t⟩ ⟨ef, hs⟩
    dsimp only at ef hs; subst f'
    simp only [uncurry_apply_pair]
    refine spec_bind (Arith.Laws.reduce hs (by omega)) fun z hz => spec_bind (Arith.Laws.reduce ha (by omega)) fun z1 h1 => spec_bind (Arith.Laws.sub hz h1) fun z2 h2 =>
      spec_bind (alloc.vec.Vec.push_spec r z2 (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [h', List.range_succ, List.map_append]
    exact hr.push (h2.congr (by rw [weigh x (· * 8192 + i.val) (C[·]!)]; exact sum_congr rfl fun _ _ => mul_comm ..))
  · rintro it it' ⟨f', r⟩ e ⟨-, hr⟩
    simp only [setup.tie.Second.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hr⟩

omit X in
theorem horner_loop (g : alloc.vec.Vec glaze_lasting.zq.Zq) {Γ} (hg : AreZ g.val Γ) {p t} (hp : IsZ p t) :
    setup.tie.Second.new_loop3_loop0 ⟨0#usize, g.len⟩ g p glaze_lasting.zq.Zq.ZERO ⦃ r => IsZ r (∑ e ∈ range Γ.length, Γ[e]! * t ^ e) ⦄ := by
  unfold setup.tie.Second.new_loop3_loop0
  have lg := hg.length
  refine index_loop _ (fun k r => IsZ r (∑ e ∈ range k, Γ[Γ.length - k + e]! * t ^ e)) _ _ _ _ (by simp) isZ_zero ?_ ?_
  · intro e it it' r he nx hr
    have he : e.val < g.val.length := by simpa using he
    simp only [setup.tie.Second.new_loop3_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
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
    simp only [setup.tie.Second.new_loop3_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lg] using hr⟩

variable {s : setup.shape.Shape} {a : Ask}
theorem second_law [Streams.Laws] {f x} (set : Slice Usize) (dg total) (hs : Sized s a) (hf : Tie.FirstIs f x) (hset : nats set.val = List.range a.N) :
    Runs (setup.tie.Second.new s f set dg total) (Tie.Second.new a x (bytes dg.val) (bytes total.val)) (Tie.SecondIs a) := by
  unfold setup.tie.Second.new Tie.Second.new
  obtain ⟨half, eh, hh⟩ := half_eq
  obtain ⟨form, eT, eN, t2, tn, n4, n32⟩ := hs
  have := big32
  have ls : set.val.length = a.N := by rw [← nats_length, hset, List.length_range]
  simp only [Std.lift, bind_tc_ok, form]
  refine Runs.step (spec_mono (tossed_spec _ "glaze-samples/toss-b" (by decide) (by decide) (by decide) dg total) fun st h0 => ?_)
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
  · unfold setup.tie.Second.new_loop1
    refine index_loop _ (fun k r => IsSum k r (∑ l ∈ range k, ((2 ^ 23 : ℕ) : ZQ) * C[l]!)) _ _ _ _ (by simp) Arith.Laws.sum_zero ?_ ?_
    · intro l it it' r hl e hr
      rw [lanes12] at hl
      simp only [setup.tie.Second.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, eh, vec_at chi l (by omega)]
      exact spec_bind (Arith.Laws.add_small half hr (c1.get! (by omega)) (by omega) (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, by rw [sum_range_succ, ← hh]; rwa [← hh] at h'⟩
    · intro it it' r e hr
      simp only [setup.tie.Second.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, lanes12 ▸ hr⟩
  refine spec_bind (joined_loop hf n hn chi c1 c2 ha _ (with_capacity_val _)) fun jn hj => ?_
  refine spec_bind (Pₘ := fun (r : alloc.vec.Vec (Std.Array glaze_lasting.zq.Zq 2#usize)) => List.Forall₂ (fun (u : Std.Array glaze_lasting.zq.Zq 2#usize) (v : ZQ × ZQ) => AreZ u.val [v.1, v.2]) r.val
    ((List.range a.N).map fun j => (lagrange (List.range a.N) j 0, lagrange (List.range a.N) j 0 * (j + 1 : ℕ) * ∑ e ∈ range Γ.length, Γ[e]! * (j + 1 : ℕ) ^ e))) ?_ fun fs hfs => ?_
  · unfold setup.tie.Second.new_loop3
    refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array glaze_lasting.zq.Zq 2#usize)) => List.Forall₂ (fun (u : Std.Array glaze_lasting.zq.Zq 2#usize) (v : ZQ × ZQ) => AreZ u.val [v.1, v.2]) r.val
      ((List.range k).map fun j => (lagrange (List.range a.N) j 0, lagrange (List.range a.N) j 0 * (j + 1 : ℕ) * ∑ e ∈ range Γ.length, Γ[e]! * (j + 1 : ℕ) ^ e)))
      _ _ _ _ (by simp) .nil ?_ ?_
    · intro j it it' r hj e hr
      have hj : j.val < set.val.length := by simpa using hj
      have lr : r.val.length = j.val := by simpa using hr.length_eq
      simp only [setup.tie.Second.new_loop3.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift]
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
      simp only [setup.tie.Second.new_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [ls] using hr⟩
  rw [spec_ok]; unfold Tie.SecondIs; dsimp only
  refine ⟨⟨c1, c2⟩, ⟨hj, ?_⟩, ⟨z1, z2⟩, ⟨hfs, by rw [List.length_map, List.length_range]⟩, m1, (List.length_map _).trans (Glaze.draws_length hM)⟩
  simp only [List.length_map, List.length_range]
omit X in
theorem sum_law {a s x v} (j : Usize) (y : Slice glaze_lasting.zq.Zq) (h : Tie.SecondIs a s x) (hj : j.val < a.N) (hy : AreZ y.val v) (lv : 8205 ≤ v.length) :
    s.sum j y ⦃ r => IsZ r (x.sum j.val v) ⦄ := by
  obtain ⟨⟨c1, c2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨f1, f2⟩, -⟩ := h
  have lf := f1.length_eq; have ly := hy.length; have lc := c1.length; have la := a1.length; have lb := b1.length; have := big32; have := lanes12
  have ln : (alloc.vec.Vec.len s.zero).val = 8192 := by simp; omega
  have fa : AreZ s.factors.val[j.val]!.val [x.factors[j.val]!.1, x.factors[j.val]!.2] := by
    rw [getElem!_pos s.factors.val _ (by omega), getElem!_pos x.factors _ (by omega)]; exact List.Forall₂.get f1 (by omega) (by omega)
  have part (t : Slice glaze_lasting.zq.Zq) (i k : ℕ) (e : t.val = y.val.slice i k) : AreZ t.val ((v.drop i).take (k - i)) := by
    rw [e, List.slice]; exact List.forall₂_take _ (List.forall₂_drop _ hy)
  have get (i k c : ℕ) (h1 : c < k) (h2 : i + c < v.length) : ((v.drop i).take k)[c]! = v[i + c]! := by
    rw [getElem!_pos _ c (by simp; omega), getElem!_pos v _ h2]; simp
  unfold setup.tie.Second.sum
  simp only [vec_at s.factors j (by omega), bind_tc_ok, arr_at _ 0#usize (show (0#usize).val < (2#usize).val by decide), arr_at _ 1#usize (show (1#usize).val < (2#usize).val by decide)]
  step as ⟨t1, e1, l1⟩
  have l1 : t1.val.length = 8192 := l1.trans (by omega)
  refine spec_bind (Arith.Laws.dot _ t1 (show AreZ _ x.joined by rw [deref_val]; exact a1) (part t1 0 _ e1) (by simp; omega) (by simp; omega)) fun z1 h1 =>
    spec_bind (Arith.Laws.mul (fa.get! (i := 0) (by simp)) h1) fun z2 h2 => ?_
  step as ⟨t3, e3, l3⟩
  have l3 : t3.val.length = 8192 := l3.trans (by omega)
  refine spec_bind (Arith.Laws.dot _ t3 (show AreZ _ x.zero by rw [deref_val]; exact b1) (part t3 0 _ e3) (by simp; omega) (by simp; omega)) fun z4 h4 =>
    spec_bind (Arith.Laws.mul (fa.get! (i := 1) (by simp)) h4) fun z5 h5 => spec_bind (Arith.Laws.add h2 h5) fun z h6 => ?_
  step as ⟨i, hi⟩
  step as ⟨t5, e5, l5⟩
  have l5 : t5.val.length = 12 := l5.trans (by omega)
  refine spec_bind (Arith.Laws.dot _ t5 (show AreZ _ x.chi by rw [deref_val]; exact c1) (part t5 _ _ e5) (by simp; omega) (by simp; omega)) fun z6 h7 =>
    spec_bind (Arith.Laws.add h6 h7) fun z7 h8 => ?_
  step as ⟨i1, hi1⟩
  step as ⟨z8, e8⟩
  refine spec_mono (Arith.Laws.add h8 (e8 ▸ hy.get (i := i1.val) (by omega))) fun r hr => hr.congr ?_
  have l1' : s.joined.deref.length = 8192 := by simp; omega
  have l2' : s.zero.deref.length = 8192 := by simp; omega
  have l3' : s.chi.deref.length = 12 := by simp; omega
  have s1 (u : List ZQ) : ∑ c ∈ range 8192, u[c]! * ((v.drop 0).take ((alloc.vec.Vec.len s.zero).val - 0))[c]! = ∑ c ∈ range 8192, u[c]! * v[c]! :=
    sum_congr rfl fun c hc => by rw [get 0 _ c (by have := mem_range.1 hc; omega) (by have := mem_range.1 hc; omega), Nat.zero_add]
  have s2 : ∑ c ∈ range 12, x.chi[c]! * ((v.drop (alloc.vec.Vec.len s.zero).val).take (i.val - (alloc.vec.Vec.len s.zero).val))[c]! = ∑ c ∈ range 12, x.chi[c]! * v[8192 + c]! :=
    sum_congr rfl fun c hc => by rw [get _ _ c (by have := mem_range.1 hc; omega) (by have := mem_range.1 hc; omega), ln]
  have s3 : v[i1.val]! = v[8204]! := by rw [show i1.val = 8204 by omega]
  rw [l1', l2', l3', s1, s1, s2]
  unfold Tie.Second.sum
  rw [← s3]
  rfl
theorem element_law {a s x f y R first} {S : RowsOf 1 8204} (w : Slice I64) (h : Tie.SecondIs a s x) (hf : Tie.FirstIs f y) (hS : Stores R first S) (lw : w.length = 12) :
    s.element f R w ⦃ o => Opens o first S (fun _ => x.factor y) fun _ => x.constant (Rust.ints w.val) ⦄ := by
  obtain ⟨-, -, -, -, m1, m2⟩ := h
  obtain ⟨half, eh, hh⟩ := half_eq
  have lm := m1.length_eq; have := big32; have := lanes12
  have lw : w.val.length = 12 := lw
  have mac (l : ℕ) (hl : l < 12) : Elt s.mac.val[l]! (x.mac.getD l 0) := by
    rw [getElem!_pos s.mac.val _ (by omega), List.getD_eq_getElem _ _ (by omega)]; exact List.Forall₂.get m1 (by omega) (by omega)
  have lo : (alloc.vec.Vec.len f.omega).val = 12 * 8192 := by rw [← hf.omega.2.1, ← hf.omega.1, nats_length]; simp
  unfold setup.tie.Second.element
  step as ⟨n, hn⟩
  have hn : n.val = 8192 := by rw [hn, lo, lanes12]
  refine spec_bind (alloc.vec.from_elem_spec _ moulin_core.field.F3.ZERO n rfl) fun z ⟨z1, z2⟩ => ?_
  refine spec_bind (Pₘ := fun (r : setup.tie.Second × moulin_core.field.F3 × alloc.vec.Vec moulin_core.field.F3) => r.1 = s ∧ Elt r.2.1 (x.constant (Rust.ints w.val)) ∧
    r.2.2.val.length = 8192 ∧ ∀ i < 8192, Elt r.2.2.val[i]! (∑ l ∈ range 12, ((y.w l i : ℤ) : F) • x.mac.getD l 0)) ?_ ?_
  · unfold setup.tie.Second.element_loop0
    refine index_loop _ (fun k (r : setup.tie.Second × moulin_core.field.F3 × alloc.vec.Vec moulin_core.field.F3) => r.1 = s ∧
      Elt r.2.1 (-∑ l ∈ range k, (((Rust.ints w.val)[l]! : ℤ) : F) • x.mac.getD l 0) ∧
      r.2.2.val.length = 8192 ∧ ∀ i < 8192, Elt r.2.2.val[i]! (∑ l ∈ range k, ((y.w l i : ℤ) : F) • x.mac.getD l 0)) _ _ _ _ (by simp)
      ⟨rfl, by simpa using f3_zero, hn ▸ z2, fun i hi => by rw [z1, getElem!_pos (List.replicate _ _) i (by rw [List.length_replicate]; omega), List.getElem_replicate]; exact f3_zero⟩ ?_ ?_
    · rintro l it it' ⟨s', c, v⟩ hl e ⟨es, h1, h2, h3⟩
      dsimp only at es h1 h2 h3; subst s'
      rw [lanes12] at hl
      simp only [setup.tie.Second.element_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (Pₘ := fun (r : setup.tie.Second × alloc.vec.Vec moulin_core.field.F3) => r.1 = s ∧ r.2.val.length = 8192 ∧
        ∀ i < 8192, Elt r.2.val[i]! (∑ l ∈ range (l.val + 1), ((y.w l i : ℤ) : F) • x.mac.getD l 0)) ?_ ?_
      · unfold setup.tie.Second.element_loop0_loop0
        refine index_loop _ (fun k (r : alloc.vec.Vec moulin_core.field.F3) => r.val.length = 8192 ∧
          ∀ i < 8192, Elt r.val[i]! (∑ l ∈ range (if i < k then l.val + 1 else l.val), ((y.w l i : ℤ) : F) • x.mac.getD l 0)) _ _ _ _ (by simp) ⟨h2, by simpa using h3⟩ ?_ ?_
        · rintro i it it' r hi e ⟨r1, r2⟩
          simp only [setup.tie.Second.element_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, eh, vec_at r i (by omega), vec_mut r i (by omega),
            vec_at s.mac l (by omega)]
          refine spec_bind (Usize.mul_spec (by rw [hn]; omega)) fun i1 e1 => spec_bind (Usize.add_spec (by rw [e1, hn]; omega)) fun i2 e2 => ?_
          rw [e1, hn] at e2
          refine spec_bind (omega_at hf (by omega)) fun o ⟨o1, o2⟩ => ?_
          have c1 : (UScalar.hcast .I64 o).val = o.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
          have c2 : (UScalar.hcast .I64 half).val = 2 ^ 23 := by rw [UScalar.hcast_val_eq, hh]; rfl
          step as ⟨d, hd⟩
          have old := r2 _ (hn ▸ hi)
          rw [if_neg (by simp)] at old
          refine spec_bind (fp_from_i64 d) fun u hu => spec_bind (f3_scale (mac _ hl) hu) fun p hp => spec_bind (f3_add old hp) fun q hq =>
            (spec_ok _).2 ⟨_, rfl, by simpa using r1, fun k hk => ?_⟩
          rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
          split
          · subst k
            rw [if_pos (by omega), sum_range_succ, Tie.First.w, ← e2, ← o1, ← c1, ← c2, ← hd, ← scaled]; exact hq
          · exact (r2 k hk).congr (by rw [if_congr (show k < i.val ↔ k < i.val + 1 by omega) rfl rfl])
        · rintro it it' r e ⟨r1, r2⟩
          simp only [setup.tie.Second.element_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          exact (spec_ok _).2 ⟨_, rfl, rfl, r1, fun i hi => (r2 i hi).congr (by rw [if_pos (by omega)])⟩
      rintro ⟨s', v'⟩ ⟨es, g1, g2⟩
      dsimp only at es g1 g2; subst s'
      simp only [uncurry_apply_pair, vec_at s.mac l (by omega), sl_at w l (by omega), bind_tc_ok]
      refine spec_bind (fp_from_i64 _) fun u hu => spec_bind (f3_scale (mac _ hl) hu) fun p hp => spec_bind (f3_sub h1 hp) fun q hq =>
        (spec_ok _).2 ⟨_, rfl, rfl, hq.congr ?_, g1, g2⟩
      rw [sum_range_succ, scaled, neg_add', show (Rust.ints w.val)[l.val]! = w.val[l.val]!.val by simp [Rust.ints, lw, hl]]
    · rintro it it' ⟨s', c, v⟩ e q
      simp only [setup.tie.Second.element_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [lanes12] at q⟩
  rintro ⟨s', c, v⟩ ⟨es, h1, h2, h3⟩
  dsimp only at es h1 h2 h3; subst s'
  simp only [uncurry_apply_pair, Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec' _ (fun _ => rfl) v _ (by rw [deref_val]; omega)) fun u hu => MoulinUnaided.combine_spec hS (show List.Forall₂ _ _ _ by simpa using h1) (MoulinUnaided.Upto.elts ⟨?_, fun k _ => ?_⟩)
  · rw [hu, deref_val, List.length_append]; omega
  · have := k.2
    have e : (k.modNat : Fin 8204).val = k.val := Nat.mod_eq_of_lt (by omega)
    rw [hu, deref_val, MoulinUnaided.flat, Tie.Second.factor, e]
    split
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h3 _ ‹_›
    · rw [List.getElem!_append_right _ _ _ (by omega), h2]; exact mac _ (by omega)

end Tying
theorem Ties.claim : Ties.Claim := fun _ _ _ _ => ⟨Tying.claims_law, Tying.second_law, Tying.sum_law, Tying.element_law⟩
end Refine.GlazeSamples.Tie
