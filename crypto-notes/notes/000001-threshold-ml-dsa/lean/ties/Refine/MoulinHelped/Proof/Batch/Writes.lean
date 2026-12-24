import Refine.MoulinHelped.Core.Proof.Field.RootsCode
import Refine.MoulinHelped.Core.Proof.Hadamard.Base
import Refine.MoulinHelped.Proof.Batch.CoinsLand
import Refine.MoulinHelped.Proof.Batch.PlainModel
import Refine.MoulinHelped.Proof.Deal.Spec
import Refine.MoulinHelped.Proof.Engine.At
import Refine.MoulinHelped.Proof.Fold.Base
import Refine.MoulinHelped.Proof.Key.Writer
import Rust.MoulinMajority.Funs.Plain
open Refine.Moulin Moulin Moulin.Proof.Nonce
/-! # The claims that a dealer of a plain batch writes -/
noncomputable section
namespace Refine.Helped.Plain
open Rust hiding le span_loop slice_eq array_eq Span nextOf
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts
variable {G : MoulinHelped.Setup} {role : Role} {t : MoulinHelped.Task G} {i : MoulinHelped.Party G} {o : MoulinHelped.PartyState G} {seen : List MoulinHelped.OpenedRelation} {a : Bool → ℕ} {μ : ℕ → MoulinHelped.Affine} {K : ℕ}

theorem coords : dist.COORDINATES.val = 2816 := Key.coords
@[step] theorem block_spec : dist.BLOCK ⦃ r => r.val = 11264 ⦄ := by unfold dist.BLOCK; exact order_spec
@[step] theorem attempts_spec : dist.ATTEMPTS ⦃ r => r.val = 4 ⦄ := by
  have := coords; unfold dist.ATTEMPTS; step as ⟨x, e⟩; step as ⟨y, e'⟩; rw [e', e, this]
@[step] theorem runs_spec : plain.RUNS ⦃ r => r.val = 22 ⦄ := by unfold plain.RUNS dist.SIGNS dist.BITS; step*
@[step] theorem tied_count : coins.TIED ⦃ r => r.val = 121 ⦄ := by unfold coins.TIED dist.CELLS; step*
theorem half_spec : engine.HALF ⦃ x => Fp1 x (2 : Fp)⁻¹ ⦄ := by
  unfold engine.HALF
  step as ⟨p, hp⟩; step as ⟨p1, hp1⟩
  have e1 : p1.val = (P : ℤ) := by
    rw [← hp, hp1]
    simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 p (by rw [hp]; simp [P]; scalar_tac)
  have : P = 16476570255361 + 0 := by simp [P]
  step as ⟨p2, hp2⟩; step as ⟨p3, hp3⟩
  refine spec_mono (from_p p3 (k := 8238285127681) (by rw [hp3, hp2, e1]; simp [P])) fun x hx => fp1_congr hx ?_
  exact eq_inv_of_mul_eq_one_left (by decide +kernel)
theorem coins_default : ∃ c, coins.Coins.Insts.CoreDefaultDefault.default = ok c := by
  obtain ⟨c, ec, -⟩ := spec_imp_exists (compares_default (a := fun x : Fp => x))
  simp [coins.Coins.Insts.CoreDefaultDefault.default, secret.Secret.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, ec, core.default.DefaultArray.default]
/-- A loop that adds g k to value k of a row. -/
theorem add_loop {n : ℕ} {f g : ℕ → Fp} (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64)))
    (b : Usize) (hb : b.val = n) (v : alloc.vec.Vec U64) (hv : Fps v.val n f)
    (hs : ∀ (k : Usize) it it' (u : alloc.vec.Vec U64), k.val < n → nextOf it = ok (some k, it') → u.val.length = n → Fp1 u.val[k.val]! (f k.val) →
      body (it, u) ⦃ r => ∃ x, ∃ u' : alloc.vec.Vec U64, r = .cont (it', u') ∧ u'.val = u.val.set k.val x ∧ Fp1 x (f k.val + g k.val) ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (.done u)) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => Fps r.val n fun k => f k + g k ⦄ := by
  refine span_loop _ (fun j (u : alloc.vec.Vec U64) => Fps u.val n fun k => if k < j then f k + g k else f k) _ _ _ _ (by simp)
    (hv.congr fun _ _ => by simp) (fun k it it' u _ hk e I => ?_) fun it it' u e I => ?_
  · refine spec_mono (hs k it it' u (hb ▸ hk) e I.1 (by simpa using I.2 k.val (hb ▸ hk))) fun r ⟨x, u', e1, e2, hx⟩ => ⟨u', e1, ?_⟩
    rw [e2]; exact I.put (by simpa using hx) fun j _ c => by simp only [show j < k.val + 1 ↔ j < k.val by omega]
  · rw [hd it it' u e]; exact (spec_ok _).2 ⟨_, rfl, I.congr fun j hj => if_pos (hb ▸ hj)⟩
theorem vec_bang (u : alloc.vec.Vec U64) (k : Usize) (h : k.val < u.val.length) {y : Fp} (hy : Fp1 u.val[k.val]! y) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) u k ⦃ x => Fp1 x y ⦄ := spec_mono (vec_get u k h) fun _ e => e ▸ hy
theorem half_sum_spec (signs : Slice U64) {n : ℕ} {f : ℕ → Fp} (h : Fps signs.val n f) (hn : 11264 * 14 ≤ n) (weights : Array I64 14#usize)
    {w : Fin 14 → ℤ} (hw : ∀ j : Fin 14, weights.val[j.val]!.val = w j) :
    plain.half_sum signs weights ⦃ r => Fps (show alloc.vec.Vec U64 from r).val 11264 (halfSum f w) ⦄ := by
  let part (k g : ℕ) : Fp := ∑ j ∈ range k, (2 : Fp)⁻¹ * (weights.val[j]!.val : Fp) * f (11264 * j + g)
  have sg : dist.SIGNS.val = 14 := by unfold dist.SIGNS; rfl
  unfold plain.half_sum plain.half_sum_loop0
  step as ⟨b, hb⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ b rfl) fun v hv => ?_
  simp only [Moulin.secret_new, bind_tc_ok]
  refine span_loop _ (fun k (u : alloc.vec.Vec U64) => Fps u.val 11264 (part k)) _ _ _ _ (by simp)
    (by rw [hv.1, hb]; exact (Fps.zeros _).congr fun _ _ => (sum_range_zero _).symm) (fun k it it' u _ hk e I => ?_) fun it it' u e I => ?_
  · unfold plain.half_sum_loop0.body plain.half_sum_loop0_loop0
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have hx' : x.val = weights.val[k.val]!.val := by rw [hx, getElem!_pos]
    refine spec_bind (from_p x hx') fun y hy => spec_bind half_spec fun z hz => spec_bind (Circ.mul_spec _ _ _ _ hz hy) fun wt hwt => ?_
    step as ⟨b', hb'⟩
    refine spec_bind (add_loop (g := fun g => (2 : Fp)⁻¹ * (weights.val[k.val]!.val : Fp) * f (11264 * k.val + g)) _ b' hb' u I
      (fun g it it' u' hg e l q => ?_) fun it it' u' e => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.congr fun g _ => (sum_range_succ _ _).symm⟩
    · unfold plain.half_sum_loop0_loop0.body
      simp only [e, bind_tc_ok, Moulin.secret_deref, Moulin.secret_deref_mut]
      refine spec_bind (vec_bang u' g (by omega) q) fun f0 h0 => ?_
      step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
      rw [h1] at h2
      refine spec_bind (fps_slice h i3 (by omega)) fun f1 g1 => spec_bind (Circ.mul_spec _ _ _ _ hwt g1) fun f2 g2 => spec_bind (Circ.add_spec _ _ _ _ h0 g2)
        fun f3 g3 => ?_
      step as ⟨_, back, _, hback⟩
      exact ⟨f3, _, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], by rwa [h3, h2] at g3⟩
    · unfold plain.half_sum_loop0_loop0.body; simp only [e, bind_tc_ok]; rfl
  · unfold plain.half_sum_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I.congr fun g _ => ?_⟩
    simp only [part]
    rw [sg, ← Fin.sum_univ_eq_sum_range (fun j => (2 : Fp)⁻¹ * (weights.val[j]!.val : Fp) * f (11264 * j + g)), halfSum, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by rw [hw, mul_assoc, smul_eq_mul]
theorem weights_m (j : Fin 14) : dist.M.val[j.val]!.val = Nonce.M j := by unfold dist.M; fin_cases j <;> rfl
theorem weights_v (j : Fin 14) : dist.V.val[j.val]!.val = Nonce.V j := by unfold dist.V; fin_cases j <;> rfl
theorem halfSum_at {a : MoulinHelped.Affine → Fp} (E : Evals a) (e : ℕ → MoulinHelped.Affine) (w) (g : ℕ) : a (halfSum e w g) = halfSum (fun n => a (e n)) w g := by
  simp only [halfSum, E.smul, E.sum, smul_eq_mul]
/-- The signs of block b. -/
theorem block_signs {v : alloc.vec.Vec U64} {f : ℕ → Fp} (hv : Fps v.val (62716 * K) f) (hK : K ≤ 32) (b : Usize) (hb : b.val < K / 4) {β : Type}
    (k : Slice U64 → Result β) {post : β → Prop} (h : ∀ s, Fps s.val 247808 (fun n => f (247808 * b.val + n)) → k s ⦃ post ⦄) :
    (do let i ← plain.RUNS; let i1 ← dist.BLOCK; let i2 ← i * i1; let i3 ← i2 * b; let i4 ← plain.RUNS; let i5 ← dist.BLOCK; let i6 ← i4 * i5
        let i7 ← b + 1#usize; let i8 ← i6 * i7
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨i3, i8⟩; k s) ⦃ post ⦄ := by
  step as ⟨i, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  rw [h0, h1] at h2
  step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨i6, h6⟩
  rw [h4, h5] at h6
  step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
  rw [h2] at h3; rw [h6, h7] at h8
  exact spec_bind (fps_vec_range hv i3 i8 247808 (by omega) (by omega)) fun s hs => h s (by rw [h3] at hs; exact hs)

variable (hd : Deals role t i) (hK : K ≤ 32) (sg : ℕ → MoulinHelped.Affine)
include hd hK
/-- The products that scale the signs of each entry. -/
theorem fourth_writes {e : engine.Engine} (h : EngineAt role e t i o seen a [] μ [] false) (hμ : ∀ n, μ n = 0)
    (room : a false + 11264 * (K / 4) ≤ (t.plan.count t false).1) (v : alloc.vec.Vec U64) (hv : Fps v.val (62716 * K) fun n => sg n (ptsOf t i o))
    (n : Usize) (hn : n.val = K / 4) : plain.Plain.fourth_loop0 ⟨0#usize, n⟩ e v ⦃ e' => EngineAt role e' t i o seen a (madeClaims sg K) μ [] false ⦄ := by
  have E := evals_at (ptsOf t i o)
  let part (b : ℕ) := (List.range b).flatMap fun b => claimList (some false) 11264 [(halfSum (signsOf sg b) Nonce.V, counted7 (signsOf sg b))] 0
  unfold plain.Plain.fourth_loop0
  refine span_loop _ (fun b e' => EngineAt role e' t i o seen a (part b) μ [] false) _ _ _ _ (by simp) h
    (fun b it it' e1 _ hb en I => ?_) fun it it' e1 en I => ?_
  · have lp : (part b.val).length = 11264 * b.val := length_flatMap_same fun _ _ => by simp
    have mp := masksIn_le false (part b.val)
    unfold plain.Plain.fourth_loop0.body
    simp only [en, bind_tc_ok, Moulin.secret_deref]
    refine block_signs hv hK b (by omega) _ fun s hs => spec_bind (half_sum_spec s hs (by omega) _ weights_v) fun left hl => ?_
    have s14 : dist.SIGNS.val = 14 := by unfold dist.SIGNS; rfl
    have b7 : dist.BITS.val = 7 := by unfold dist.BITS; rfl
    step as ⟨i9, h9⟩; step as ⟨i10, h10⟩; step as ⟨i11, h11⟩; step as ⟨i12, h12⟩; step as ⟨i13, h13⟩
    rw [h9, s14] at h10; rw [h12, h11, s14, b7] at h13
    refine spec_bind (fps_slice_range hs i10 i13 (11264 * 7) (by omega) (by omega)) fun s2 hs2 =>
      spec_bind (Key.bits_spec s2 hs2 (by omega)) fun counted hc => ?_
    step as ⟨i14, h14⟩
    have T := engine_timing (o := o) (seen := seen) (a := a) (μ := μ) hd e1 (part b.val) (cap := 11264) (by omega) (by omega) fun n _ => hμ n
    unfold plain.Plain.fourth_loop0_loop0
    refine spec_bind (span_loop _ (fun g e2 => ∃ w, e2 = { e1 with work := w } ∧ EngineAt role { e1 with work := w } t i o seen a
        (part b.val ++ claimList (some false) g [(halfSum (signsOf sg b.val) Nonce.V, counted7 (signsOf sg b.val))] 0) μ [] false)
      (fun e2 => EngineAt role e2 t i o seen a (part (b.val + 1)) μ [] false) _ _ _ (by simp) ⟨e1.work, rfl, by simpa [claimList] using I⟩
      (fun g it it' e2 _ hg en ⟨w, ew, J⟩ => ?_) fun it it' e2 en ⟨w, ew, J⟩ => ?_) fun e2 h2 => (spec_ok _).2 ⟨_, rfl, h2⟩
    · subst ew
      unfold plain.Plain.fourth_loop0_loop0.body plain.Plain.fourth_loop0_loop0_loop0
      simp only [en, bind_tc_ok, Moulin.secret_deref]
      refine spec_bind (span_loop _ (fun k x => Fp1 x (∑ j ∈ range k, (2 : Fp)⁻¹ * (1 + sg (247808 * b.val + (11264 * (14 + j) + g.val)) (ptsOf t i o))))
        (fun x => Fp1 x (counted7 (signsOf sg b.val) g.val (ptsOf t i o))) _ _ _ (by simp) zero_fp
        (fun k it it' x _ hk en L => ?_) fun it it' x en L => ?_) fun count hcount => ?_
      · unfold plain.Plain.fourth_loop0_loop0_loop0.body
        simp only [en, bind_tc_ok, Moulin.secret_deref]
        step as ⟨j1, g1⟩; step as ⟨j2, g2⟩; step as ⟨j3, g3⟩
        rw [g1] at g2
        refine spec_bind (fps_vec hc j3 (by omega)) fun f hf => spec_bind (Circ.add_spec _ _ _ _ L hf) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [sum_range_succ, show 11264 * (14 + k.val) + g.val = i10.val + j3.val by omega]; exact hy
      · unfold plain.Plain.fourth_loop0_loop0_loop0.body
        simp only [en, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, fp1_congr L ?_⟩
        rw [b7, counted7, E.sum, sum_Ico_eq_sum_range]
        exact sum_congr rfl fun j _ => (E.bit _).symm
      refine spec_bind (fps_vec hl g (by omega)) fun f hf => spec_bind (T.times w _ f count (halfSum (signsOf sg b.val) Nonce.V g.val) _ J
        (by simp; omega) (by rw [halfSum_at E]; exact hf) hcount) fun w' hw => (spec_ok _).2 ⟨_, rfl, w', rfl, ?_⟩
      rw [claimList_succ]; exact hw
    · unfold plain.Plain.fourth_loop0_loop0.body
      simp only [en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h14, ← ew] at J
      simp only [part]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]; exact J
  · unfold plain.Plain.fourth_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at I; exact I⟩
/-- What the code adds to the masks of the nonces' claims: the candidates. -/
def nonceMask (K : ℕ) (live : ℕ → ℕ) (n : ℕ) : MoulinHelped.Affine := if n < 11264 * (K / 4) then blockCx (MoulinHelped.cell true) live (n / 11264) (n % 11264) else 0
omit hK in
theorem nonce_block {e : engine.Engine} {base : List (MoulinHelped.Relation MoulinHelped.Affine)} (h : EngineAt role e t i o seen a base μ [] false) (e0 : prepare.Early)
    (b n : Usize) (hn : n.val = 11264) (hb : b.val < 8) (lb : base.length = 11264 * b.val) (signs : Slice U64) (mixed : alloc.vec.Vec U64)
    {f : ℕ → Fp} (x y v : ℕ → MoulinHelped.Affine) (hs : Fps signs.val 247808 f) (hx : ∀ g, f (11264 * 21 + g) = x g (ptsOf t i o))
    (hy : Fps mixed.val 11264 fun g => y g (ptsOf t i o)) (hμ : ∀ g < 11264, μ (11264 * b.val + g) = v g)
    (hl : ∀ g < 11264, ∃ h : 4 * b.val + g / 2816 < e0.audit.live.val.length, let c := e0.audit.live.val[4 * b.val + g / 2816].val
      2816 * c + 2816 ≤ (t.plan.count t true).1 ∧ v g = MoulinHelped.cell true (2816 * c + g % 2816)) :
    plain.Plain.impl.nonces_loop0_loop1 ⟨0#usize, n⟩ e e0 b signs mixed ⦃ z => z.2 = e0 ∧
      EngineAt role z.1 t i o seen a (base ++ claimList none 11264 [(x, y)] (-v)) μ [] false ⦄ := by
  have cd := coords; have sm := h.some
  unfold plain.Plain.impl.nonces_loop0_loop1
  refine span_loop _ (fun g e2 => EngineAt role e2 t i o seen a (base ++ claimList none g [(x, y)] (-v)) μ [] false) _ _ _ _ (by simp)
    (by rw [show claimList none (0#usize).val [(x, y)] (-v) = [] from rfl, List.append_nil]; exact h)
    (fun g it it' e2 _ hg en J => ?_) fun it it' e2 en J => ?_
  · have kp := J.keptP hd.1
    have ll : (base ++ claimList none g.val [(x, y)] (-v)).length = 11264 * b.val + g.val := by simp [lb]
    obtain ⟨lt, l2, ev⟩ := hl g.val (by omega)
    unfold plain.Plain.impl.nonces_loop0_loop1.body
    simp only [en, bind_tc_ok, Moulin.secret_deref]
    refine spec_bind attempts_spec fun j g0 => ?_
    step as ⟨j1, g1⟩; step as ⟨j2, g2⟩; step as ⟨j3, g3⟩
    rw [g0] at g1; rw [cd] at g2
    have e3 : j3.val = 4 * b.val + g.val / 2816 := by omega
    step as ⟨j4, g4⟩
    simp only [e3] at g4
    rw [← g4] at l2 ev
    step as ⟨j5, g5⟩; step as ⟨j6, g6⟩; step as ⟨j7, g7⟩
    rw [cd] at g5 g6
    refine spec_bind (fps_vec kp j7 (by omega)) fun mask hmask => ?_
    have hmask' : Fp1 mask (v g.val (ptsOf t i o)) := by rw [g7, g5, g6] at hmask; rw [ev]; exact hmask
    step as ⟨j8, g8⟩; step as ⟨j9, g9⟩; step as ⟨j10, g10⟩; step as ⟨j11, g11⟩; step as ⟨j12, g12⟩
    rw [g10, g9, g8] at g11
    refine spec_bind (fps_slice hs j12 (by omega)) fun f hf => spec_bind (fps_vec hy g (by omega)) fun f1 hf1 => ?_
    refine spec_bind (J.product hd (by omega) (X := x g.val) (Y := y g.val) (by simp) (by rw [g12, g11, hx] at hf; exact hf) hf1)
      fun r hr => spec_bind (hr.close hd (by omega) (V := -v g.val) (by rw [ll, hμ _ (by omega), neg_add_cancel]; exact zero_fp)
        (by rw [ll, hμ _ (by omega)]; exact hmask')) fun r1 hr1 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [claimList_succ, ← List.append_assoc]; exact hr1
  · unfold plain.Plain.impl.nonces_loop0_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hn ▸ J⟩
omit hd hK in
theorem mixed_at {ev : MoulinHelped.Affine → Fp} (E : Evals ev) (e made : ℕ → MoulinHelped.Affine) {l : List U64}
    (h : Fps l 11264 (Mapping.mixer.apply 11264 fun k => halfSum (fun n => ev (e n)) Nonce.M k + ev (made k))) :
    Fps l 11264 fun g => ev (mixedOf e made g) := h.congr fun g hg => by
  have e1 (F : ℕ → Fp) : Mapping.mixer.whole F g = ∑ h : Fin 11264, (Hd (.ofNat _ (g % 11264)) h : Fp) * F (11264 * (g / 11264) + h) := by
    rw [Mapping.whole]; rfl
  rw [Mapping.apply, if_pos (show g < 11264 - 11264 % Mapping.mixer.size from hg), e1, Nat.mod_eq_of_lt hg, Nat.div_eq_of_lt hg, mixedOf, E.sum]
  exact sum_congr rfl fun h _ => by rw [E.smul, E.add, halfSum_at E, Nat.mul_zero, Nat.zero_add]
/-- The nonces less their candidates. -/
theorem nonces_writes {p : plain.Plain} {live : ℕ → ℕ} (h : EngineAt role p.engine t i o seen a [] (nonceMask K live) [] false)
    (hs : Fps (show alloc.vec.Vec U64 from p.signs).val (62716 * K) fun n => sg n (ptsOf t i o)) (e : prepare.Early)
    (hl : ∀ k < K, ∃ h : k < e.audit.live.val.length, e.audit.live.val[k].val = live k ∧ live k < 2 * K)
    (hc : 5632 * K ≤ (t.plan.count t true).1) (products : Slice U64) (made : ℕ → ℕ → MoulinHelped.Affine)
    (hp : Fps products.val (11264 * (K / 4)) fun n => made (n / 11264) (n % 11264) (ptsOf t i o)) :
    plain.Plain.impl.nonces p e products ⦃ p' => ∃ e' s, p' = { p with engine := e', signs := s } ∧
      EngineAt role e' t i o seen a (nonceClaims (MoulinHelped.cell true) sg K live made) (nonceMask K live) [] false ⦄ := by
  have E := evals_at (ptsOf t i o)
  have cd := coords; have lp := hp.1
  let part (b : ℕ) := (List.range b).flatMap fun b =>
    claimList none 11264 [(MoulinHelped.after (11264 * 21) (signsOf sg b), mixedOf (signsOf sg b) (made b))] (-blockCx (MoulinHelped.cell true) live b)
  unfold plain.Plain.impl.nonces plain.Plain.impl.nonces_loop0
  step as ⟨i1, h1⟩; step as ⟨n, hn⟩
  have hn' : n.val = K / 4 := by rw [hn, h1]; simp [lp]
  refine spec_bind (span_loop _ (fun b (z : plain.Plain × prepare.Early) => z.2 = e ∧ ∃ e', z.1 = { p with engine := e' } ∧
      EngineAt role e' t i o seen a (part b) (nonceMask K live) [] false)
    (fun p' => ∃ e', p' = { p with engine := e' } ∧ EngineAt role e' t i o seen a (part (K / 4)) (nonceMask K live) [] false) _ _ _ (by simp)
    ⟨rfl, p.engine, rfl, h⟩ (fun b it it' ⟨p1, e0⟩ _ hb en ⟨q0, e1, q1, I⟩ => ?_) fun it it' ⟨p1, e0⟩ en ⟨q0, e1, q1, I⟩ => ?_) fun p' ⟨e', q, I⟩ => ?_
  · dsimp only at q0 q1
    subst q0 q1
    have lb : (part b.val).length = 11264 * b.val := length_flatMap_same fun _ _ => claimList_length ..
    unfold plain.Plain.impl.nonces_loop0.body plain.Plain.impl.nonces_loop0_loop0
    simp only [en, bind_tc_ok, Moulin.secret_deref, Moulin.secret_deref_mut, Std.lift]
    refine block_signs hs hK b (by omega) _ fun s hs' => spec_bind (half_sum_spec s hs' (by omega) _ weights_m) fun mixed hm => ?_
    step as ⟨i9, h9⟩
    refine spec_bind (add_loop (g := fun g => made b.val g (ptsOf t i o)) _ i9 h9 mixed hm (fun g it it' u hg en l q => ?_) fun it it' u en => ?_)
      fun m1 hm1 => ?_
    · unfold plain.Plain.impl.nonces_loop0_loop0.body
      simp only [en, bind_tc_ok, Moulin.secret_deref, Moulin.secret_deref_mut]
      refine spec_bind (vec_bang u g (by omega) q) fun f0 h0 => ?_
      step as ⟨j, g0⟩; step as ⟨j1, g1⟩; step as ⟨j2, g2⟩
      rw [g0] at g1
      refine spec_bind (fps_slice hp j2 (by omega)) fun f1 k1 => spec_bind (Circ.add_spec _ _ _ _ h0 k1) fun f3 g3 => ?_
      step as ⟨_, back, _, hback⟩
      refine ⟨f3, _, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], ?_⟩
      rwa [show j2.val / 11264 = b.val by omega, show j2.val % 11264 = g.val by omega] at g3
    · unfold plain.Plain.impl.nonces_loop0_loop0.body; simp only [en, bind_tc_ok]; rfl
    simp only [alloc.vec.Vec.deref_mut]
    refine spec_bind (on_blocks_spec _ _ _ hm1) fun s1 hs1 => ?_
    step as ⟨i10, h10⟩
    refine spec_bind (nonce_block hd I e0 b i10 h10 (by omega) lb s ⟨s1⟩ (MoulinHelped.after (11264 * 21) (signsOf sg b.val)) _ (blockCx (MoulinHelped.cell true) live b.val) hs'
      (fun _ => rfl) (mixed_at E (signsOf sg b.val) (made b.val) hs1) (fun g hg => ?_) fun g hg => ?_) fun ⟨e2, e3⟩ ⟨q, J⟩ =>
      (spec_ok _).2 ⟨_, rfl, q, e2, rfl, ?_⟩
    · rw [nonceMask, if_pos (by omega), show (11264 * b.val + g) / 11264 = b.val by omega, show (11264 * b.val + g) % 11264 = g by omega]
    · obtain ⟨lt, el, l2⟩ := hl (4 * b.val + g / 2816) (by omega)
      exact ⟨lt, by rw [el]; omega, by rw [el]; rfl⟩
    · simp only [part]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]; exact J
  · unfold plain.Plain.impl.nonces_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e1, q1, hn' ▸ I⟩
  · simp only [Moulin.secret_new, bind_tc_ok]
    exact (spec_ok _).2 ⟨e', _, by rw [q], I⟩
omit hd hK in
theorem candidate_spec {v : Slice U64} {n : ℕ} {f : ℕ → Fp} (h : Fps v.val n f) (c : Usize) (hc : 2816 * c.val + 2816 ≤ n) :
    plain.Plain.candidate v c ⦃ s => Fps s.val 2816 fun k => f (2816 * c.val + k) ⦄ := by
  have cd := coords; have := h.1
  unfold plain.Plain.candidate
  step as ⟨b, hb⟩
  rw [if_neg (by simp [hb]; intro e; simp [e] at this; omega)]
  step as ⟨i, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  rw [cd] at h0 h2
  exact spec_mono (fps_slice_range h i i2 2816 (by omega) (by omega)) fun s hs => h0 ▸ hs
omit hd hK in
theorem slots_at {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l (256 * n) (Mapping.slots.apply (256 * n) f)) :
    Fps l (256 * n) fun g => MoulinHelped.slot f (g / 256) (g % 256) := h.congr fun g hg => by
  rw [Mapping.apply, if_pos (show g < 256 * n - 256 * n % Mapping.slots.size by show g < 256 * n - 256 * n % 256; omega)]
  simp only [Mapping.whole, Mapping.size, MoulinHelped.slot, Nat.mul_zero, Nat.zero_add]
/-- The correlations of the nonces with the mask of the key. -/
theorem correlate_writes {p : plain.Plain} (h : EngineAt role p.engine t i o seen a [] μ [] false) (hμ : ∀ n, μ n = 0) (e : prepare.Early)
    (ha : e.task.attempts.val = K) {k} (hp : ClassReads e.params k) (hc : 5632 * K + 2816 ≤ (t.plan.count t true).1)
    (room : a true + 256 * K ≤ (t.plan.count t true).1) (nonces : Slice U64) {live y}
    (hn : Fps nonces.val (2816 * K) fun n => nonceOf (MoulinHelped.cell true) live y (n / 2816) (n % 2816) (ptsOf t i o)) :
    plain.Plain.correlate p e nonces ⦃ p' => ∃ e', p' = { p with engine := e' } ∧
      EngineAt role e' t i o seen a (corrClaims k.row (MoulinHelped.cell true) K live y) μ [] false ⦄ := by
  have E := evals_at (ptsOf t i o)
  have cd := coords; have nv := Key.n_val'; have ln := hn.1; have kp := h.keptP hd.1
  let one (j n : ℕ) := claimList (some true) n (corrPairs k.row (MoulinHelped.cell true) K live y j) (0 : ℕ → MoulinHelped.Affine)
  let part (n : ℕ) := ((List.range (n / 256)).flatMap fun j => one j 256) ++ one (n / 256) (n % 256)
  have step' : ∀ n, part (n + 1) = part n ++ [⟨(corrPairs k.row (MoulinHelped.cell true) K live y (n / 256)).map fun x => (x.1 (n % 256), x.2 (n % 256)), 0, some true⟩] :=
    fun n => by
      by_cases c : n % 256 = 255
      · simp only [part]
        rw [show (n + 1) / 256 = n / 256 + 1 by omega, show (n + 1) % 256 = 0 by omega, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc, List.append_assoc, c]
        exact congrArg _ ((List.append_nil _).trans (claimList_succ _ 255 _ _))
      · simp only [part]
        rw [show (n + 1) / 256 = n / 256 by omega, show (n + 1) % 256 = n % 256 + 1 by omega, List.append_assoc]
        exact congrArg _ (claimList_succ ..)
  have len : ∀ n, (part n).length = n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [step', List.length_append, ih]; rfl
  unfold plain.Plain.correlate plain.Plain.correlate_loop
  rcases ek : p.engine.kept with ⟨k1, k2⟩
  rw [ek] at kp
  simp only [Moulin.secret_deref, Moulin.secret_new, Moulin.secret_deref_mut, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  step as ⟨i1, h1⟩
  refine spec_bind (candidate_spec (by rw [deref_val]; exact kp) i1 (by omega)) fun s2 hs2 => spec_bind (fp_to_vec s2) fun v1 hv1 =>
    spec_bind (fp_to_vec nonces) fun v2 hv2 => ?_
  refine spec_bind (forward_each_spec _ (256 * 11) _ (show Fps v1.val _ _ from hv1 ▸ hs2)) fun s4 hs4 =>
    spec_bind (forward_each_spec _ (256 * (11 * K)) _ (show Fps v2.val _ _ from hv2 ▸ hn.cast (by ring))) fun s6 hs6 => ?_
  have m4 := slots_at hs4; have m6 := slots_at hs6
  step as ⟨i2, h2⟩; step as ⟨i3, h3⟩
  have e3 : i3.val = 256 * K := by rw [h3, h2, nv, cd]; simp [ln]
  refine spec_bind (span_loop _ (fun n e' => EngineAt role e' t i o seen a (part n) μ [] false)
    (fun e' => EngineAt role e' t i o seen a (part (256 * K)) μ [] false) _ _ _ (by simp) h (fun n it it' e1 _ hn' en I => ?_)
    fun it it' e1 en I => ?_) fun e' I => (spec_ok _).2 ⟨e', rfl, ?_⟩
  · unfold plain.Plain.correlate_loop.body plain.correlation plain.correlation_loop
    simp only [en, bind_tc_ok, Moulin.secret_deref, bind_assoc_eq]
    step as ⟨j, hj⟩
    rw [nv] at hj
    refine spec_bind (candidate_spec (by rw [deref_val]; exact m6) j (by omega)) fun s1 hs1 => ?_
    step as ⟨q, hq⟩
    rw [nv] at hq
    let pr (b : ℕ) : MoulinHelped.Affine × MoulinHelped.Affine := (MoulinHelped.scaleOf k.row b • MoulinHelped.slot (nonceOf (MoulinHelped.cell true) live y j.val) b q.val, MoulinHelped.slot (MoulinHelped.after (5632 * K) (MoulinHelped.cell true)) b (255 - q.val))
    refine spec_bind (span_loop _ (fun b r => EngineAt role { e1 with work := { e1.work with relations := r } } t i o seen a (part n.val) μ
        ((List.range b).map pr) false) (fun r => EngineAt role { e1 with work := { e1.work with relations := r } } t i o seen a (part n.val) μ
        ((List.range 11).map pr) false) _ _ _ (by simp) I (fun b it it' r _ hb en J => ?_) fun it it' r en J => ?_) fun r J => ?_
    · have hb : b.val < 11 := Key.polys_val ▸ hb
      unfold plain.correlation_loop.body
      simp only [en, bind_tc_ok]
      refine spec_bind (scale_reads hp b) fun sc hsc => spec_bind (from_p sc hsc) fun f hf => ?_
      step as ⟨u1, g1⟩; step as ⟨u2, g2⟩
      rw [nv] at g1
      refine spec_bind (fps_slice hs1 u2 (by omega)) fun f1 hf1 => spec_bind (Circ.mul_spec _ _ _ _ hf hf1) fun f2 hf2 => ?_
      step as ⟨u3, g3⟩; step as ⟨u4, g4⟩; step as ⟨u5, g5⟩; step as ⟨u6, g6⟩
      rw [nv] at g3 g4
      refine spec_bind (fps_slice (s := alloc.vec.Vec.deref ⟨s4⟩) (by rw [deref_val]; exact m4) u6 (by omega)) fun f3 hf3 => ?_
      refine spec_bind (J.product hd (by rw [len]; omega) (X := (pr b.val).1) (Y := (pr b.val).2) (by simp; omega) (fp1_congr hf2 ?_) (fp1_congr hf3 ?_))
        fun r' hr' => (spec_ok _).2 ⟨_, rfl, by rw [List.range_succ, List.map_append]; exact hr'⟩
      · simp only [pr]
        refine Eq.trans ?_ ((E.smul _ _).trans (congrArg _ (E.slot _ _ _))).symm
        rw [show (2816 * j.val + u2.val) / 256 = 11 * j.val + b.val by omega, show (2816 * j.val + u2.val) % 256 = q.val by omega]
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [MoulinHelped.scaleOf]; split_ifs <;> simp
        · simp only [MoulinHelped.slot]
          refine congrArg (ntt · _) (funext fun c => ?_)
          have := c.isLt
          rw [show (256 * (11 * j.val + b.val) + c.val) / 2816 = j.val by omega, show (256 * (11 * j.val + b.val) + c.val) % 2816 = 256 * b.val + c.val by omega]
      · simp only [pr]
        refine Eq.trans ?_ (E.slot _ _ _).symm
        rw [show u6.val / 256 = b.val by omega, show u6.val % 256 = 255 - q.val by omega, show 2816 * i1.val = 5632 * K by omega]; rfl
    · unfold plain.correlation_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, Key.polys_val ▸ J⟩
    have mk := masksIn_le true (part n.val)
    refine spec_bind (J.tie hd (by rw [len]; omega) (V := 0) (hμ _) (by rw [len] at mk; omega) zero_fp) fun e2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [step', ← hj, ← hq, corrPairs, List.map_map]; exact h2
  · unfold plain.Plain.correlate_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e3 ▸ I⟩
  · simp only [part] at I
    rwa [show 256 * K / 256 = K by omega, show 256 * K % 256 = 0 by omega, show one K 0 = [] from rfl, List.append_nil] at I
/-- The bits that say whether each candidate lies below P, and the values that it ties to kept masks. -/
theorem tie_writes {p : plain.Plain} (h : EngineAt role p.engine t i o seen a [] μ [] false) (hμ : ∀ n, μ n = 0) {b L M}
    (hc : CoinsIs (fun x : MoulinHelped.Affine => x (ptsOf t i o)) p.coins K b L M (2 * K)) (hL : ∀ l ∈ L, 0 < l.length) (hl : L.length = 15 * K)
    (room : a true + 242 * K ≤ (t.plan.count t true).1) (k : Usize) (hk : k.val = K) :
    plain.Plain.tie p k ⦃ p' => ∃ e' c, p' = { p with engine := e', coins := c } ∧ EngineAt role e' t i o seen a
      (endClaims b K (fun i => (L.map lessOf).getD i 0) fun k => if k < 2 * K then oneHot (M k) else 0) μ [] false ⦄ := by
  have E := evals_at (ptsOf t i o)
  generalize elt : (fun i => (L.map lessOf).getD i 0) = lt
  generalize eh : (fun k => if k < 2 * K then oneHot (M k) else 0) = hot
  let first (n : ℕ) := claimList none n ([] : MoulinHelped.Pairs MoulinHelped.Affine) fun k => lt (15 * (k / 2) + 13 + k % 2)
  let part (n : ℕ) := (List.range n).flatMap fun k => claimList (some true) 121 [] (tiedOf b lt hot k)
  unfold plain.Plain.tie plain.Plain.tie_loop0 plain.Plain.tie_loop1
  step as ⟨n, hn⟩
  refine spec_bind (span_loop _ (fun c (p' : plain.Plain) => ∃ e', p' = { p with engine := e' } ∧ EngineAt role e' t i o seen a (first c) μ [] false)
    (fun p' => ∃ e', p' = { p with engine := e' } ∧ EngineAt role e' t i o seen a (first (2 * K)) μ [] false) _ _ _ (by simp) ⟨_, rfl, h⟩
    (fun c it it' p1 _ hc' en ⟨e1, q, I⟩ => ?_) fun it it' p1 en ⟨e1, q, I⟩ => ?_) fun p1 ⟨e1, q, I⟩ => ?_
  · subst q
    unfold plain.Plain.tie_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (in_range_spec hc hL hl c (by omega)) fun f hf => spec_bind (I.close hd (by simp [first]; omega)
      (V := lt (15 * (c.val / 2) + 13 + c.val % 2)) (by rw [hμ, add_zero, ← elt]; exact hf) (by rw [hμ]; exact zero_fp)) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, _, rfl, ?_⟩
    simp only [first]; rw [claimList_succ]; exact hr
  · unfold plain.Plain.tie_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e1, q, by rw [hn, hk] at I; exact I⟩
  subst q
  step as ⟨n1, hn1⟩
  refine spec_bind (span_loop _ (fun c (p' : plain.Plain) => ∃ e', p' = { p with engine := e' } ∧ EngineAt role e' t i o seen a (first (2 * K) ++ part c) μ [] false)
    (fun p' => ∃ e', p' = { p with engine := e' } ∧ EngineAt role e' t i o seen a (first (2 * K) ++ part (2 * K)) μ [] false) _ _ _ (by simp)
    ⟨_, rfl, by rw [show part (0#usize).val = [] from rfl, List.append_nil]; exact I⟩
    (fun c it it' p1 _ hc' en ⟨e2, q, J⟩ => ?_) fun it it' p1 en ⟨e2, q, J⟩ => ?_) fun p2 ⟨e2, q, J⟩ => ?_
  · subst q
    have lp : (part c.val).length = 121 * c.val := length_flatMap_same fun _ _ => claimList_length ..
    have mp := masksIn_le true (part c.val)
    unfold plain.Plain.tie_loop1.body plain.Plain.tie_loop1_loop0
    simp only [en, bind_tc_ok]
    refine spec_bind (tied_spec E hc hL hl c (by omega)) fun tied ht => ?_
    rw [elt, eh] at ht
    step as ⟨w, hw⟩
    refine spec_bind (span_loop _ (fun j e' => EngineAt role e' t i o seen a (first (2 * K) ++ part c.val ++ claimList (some true) j [] (tiedOf b lt hot c.val)) μ [] false)
      (fun e' => EngineAt role e' t i o seen a (first (2 * K) ++ part c.val ++ claimList (some true) 121 [] (tiedOf b lt hot c.val)) μ [] false) _ _ _
      (by simp) (by rw [show claimList (some true) (0#usize).val [] _ = [] from rfl, List.append_nil]; exact J)
      (fun j it it' e3 _ hj en Q => ?_) fun it it' e3 en Q => ?_) fun e3 Q => (spec_ok _).2 ⟨_, rfl, _, rfl, ?_⟩
    · unfold plain.Plain.tie_loop1_loop0.body
      simp only [en, bind_tc_ok, Moulin.secret_deref]
      refine spec_bind (fps_vec ht j (by omega)) fun f hf => spec_bind (Q.tie hd (by simp [first, lp]; omega) (hμ _) (by
        simp only [masksIn_append, first, masksIn_claimList]; simp; omega) hf) fun e4 h4 => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [claimList_succ, ← List.append_assoc]; exact h4
    · unfold plain.Plain.tie_loop1_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hw ▸ Q⟩
    · simp only [part]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]; exact Q
  · unfold plain.Plain.tie_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e2, q, by rw [hn1, hk] at J; exact J⟩
  subst q
  obtain ⟨c, ec⟩ : ∃ c, coins.Coins.Insts.CoreDefaultDefault.default = ok c := coins_default
  rw [ec, bind_tc_ok]; exact (spec_ok _).2 ⟨e2, c, rfl, J⟩
end Refine.Helped.Plain
