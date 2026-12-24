import Sylvanite.Proof.Impl.ProtoSel
import Sylvanite.Spec.Lemmas.Eqns.Spec.Concrete
/-! client.rs: Gaussian blocks and the coset samples. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem gi_eq_getD (l : List I64) (i : ℕ) : gi l i = (l.map (·.val)).getD i 0 := by
  unfold gi
  by_cases h : i < l.length
  · simp [h]
  · rw [getElem!_neg l i h, List.getD_eq_default _ _ (by simpa using h)]; rfl

theorem gaussian_blocks_spec (h : Ctx.WF cx C) (lad : params.Ladder) (kind : U8) (σ) (n : Usize)
    {k : ℕ} (hn : n.val = k * P.N) (hl : lad.len.val ≤ 20)
    (hok : Sample.gaussOk (Sample.steps lad) n.val = true) :
    client.gaussian_blocks cx lad kind σ n ⦃ r =>
      ICoefs2 P.N r.val (fun γ : Fin P.G =>
        C.gaussV (Sample.steps lad) k (C.strm hashFn kind.val (digestV σ) γ)) ∧
      ∀ x ∈ r.val, |x.val| ≤ (Sample.steps lad).bound ⦄ := by
  unfold client.gaussian_blocks client.gaussian_blocks_loop
  have hG := h.num.cts
  obtain ⟨-, -, -, b1, -⟩ := h.num.small
  have b2 : n.val ≤ 2 ^ 17 := by
    simp only [Sample.gaussOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans hok.2
  apply WP.spec_mono (append_loop _ P.G n.val (fun j e => e.length = n.val ∧ e.map (·.val) =
      C.gaussL (Sample.steps lad) n.val (C.strm hashFn kind.val (digestV σ) j) ∧
      ∀ x ∈ e, |x.val| ≤ (Sample.steps lad).bound) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    replace h1 : r.val = _ := h1.trans (List.nil_append _)
    rw [h1]
    refine ⟨ICoefs2.of_rows l fun i => ⟨hn ▸ (h2 i).1, fun u => ?_⟩, fun x hx => ?_⟩
    · unfold Consts.gaussV Consts.elt
      congr 1; funext c
      rw [← hn]
      exact (gi_eq_getD _ _).trans (by rw [(h2 i).2.1]; rfl)
    · simp only [List.mem_flatten, List.mem_ofFn] at hx
      obtain ⟨_, ⟨i, rfl⟩, hx⟩ := hx
      exact (h2 i).2.2 x hx
  · intro out j h1 h2
    unfold client.gaussian_blocks_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    simp at h2
    have : j.val * n.val ≤ 16 * 2 ^ 17 := Nat.mul_le_mul (by omega) b2
    dsimp only
    rw [if_pos (by scalar_tac)]
    simp only [lift, bind_tc_ok]
    step with gaussians_spec h as ⟨v, v1, v2, v3⟩
    step with extend_any_spec core.clone.CloneI64 (fun _ => rfl) as ⟨o, ho⟩
    · simp only [deref_val]; simp at v1; omega
    step as ⟨j1, hj1⟩
    have hc : (UScalar.cast .U64 j).val = j.val := by simp [UScalar.cast_val_eq]; omega
    rw [hc] at v2
    rw [deref_val] at ho
    exact ⟨_, _, _, rfl, hj1, ho, v1.le, v1, v2, v3⟩
  · intro out j hj
    unfold client.gaussian_blocks_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem scaled_spec (h : Ctx.WF cx C) {a} {y : P.F} (ha : Fp.Rep P.p a y) (x : Slice _) {n : ℕ}
    {f : Fin n → P.F} (hx : Fps P.p x.val f) :
    client.scaled cx a x ⦃ r => Fps P.p r.val fun j => y * f j ⦄ := by
  unfold client.scaled client.scaled_loop
  have hl := hx.len
  apply WP.spec_mono (ppush_loop _ n (fun j e => ∀ c : j < n, Fp.Rep P.p e (y * f ⟨j, c⟩)) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    replace h1 : r.val = _ := h1.trans (List.nil_append _)
    rw [h1]; exact Fps.ofFn fun i => h2 i i.2
  · intro out j h1 h2
    unfold client.scaled_loop.body
    simp at h2
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨b, hb⟩
    have hr := hx.getAt (i := j.val) (by omega)
    rw [← hb] at hr
    step with fp_mul_spec h.fc ha hr as ⟨m, hm⟩
    step as ⟨o, ho⟩
    step as ⟨j1, hj1⟩
    exact ⟨_, _, _, rfl, hj1, ho, fun _ => hm⟩
  · intro out j hj
    unfold client.scaled_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem fractions_spec (h : Ctx.WF cx C) (x : Slice _) {n : ℕ} {f : Fin n → P.F}
    (hx : Fps P.p x.val f) (hn : n ≤ 1024) :
    client.fractions cx x ⦃ r => ∃ l : Fin n → List U128, r.val = (List.ofFn l).flatten ∧
      ∀ i, IsCentre P (l i) (f i) ⦄ := by
  unfold client.fractions client.fractions_loop
  have hl := hx.len
  have hd := h.sl.d_le
  apply WP.spec_mono (append_loop _ n P.d (fun j e => ∀ c : j < n, IsCentre P e (f ⟨j, c⟩)) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    exact ⟨l, by simpa using h1, fun i => h2 i i.2⟩
  · intro out j h1 h2
    unfold client.fractions_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    simp at h2
    have : j.val * P.d ≤ 1024 * 512 := Nat.mul_le_mul (by omega) hd
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨b, hb⟩
    have hr := hx.getAt (i := j.val) (by omega)
    rw [← hb] at hr
    step with slot_centre_spec h.fc h.sl hr as ⟨v, hv⟩
    have := hv.1
    step with extend_any_spec core.clone.CloneU128 (fun _ => rfl) as ⟨o, ho⟩
    · simp only [deref_val]; omega
    step as ⟨j1, hj1⟩
    rw [deref_val] at ho
    exact ⟨_, _, _, rfl, hj1, ho, by omega, fun _ => hv⟩
  · intro out j hj
    unfold client.fractions_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem slice_get! {α : Type} [Inhabited α] (l : List α) {a b u : ℕ} (hb : b ≤ l.length)
    (hu : a + u < b) : (l.slice a b)[u]! = l[a + u]! := by
  simp_lists

theorem coset_points_spec (h : Ctx.WF cx C) (c : Slice U128) (k : Slice I64) (n : Usize) {m : ℕ}
    {f : Fin m → P.F} (hn : n.val = m) (hm : m ≤ 1024) (l : Fin m → List U128)
    (hc : c.val = (List.ofFn l).flatten) (hf : ∀ i, IsCentre P (l i) (f i))
    (hk : k.val.length = m * P.d) (hb : ∀ x ∈ k.val, |x.val| ≤ 2 ^ 16) :
    client.coset_points cx c k n ⦃ r => r.val.length = m * P.d ∧ ∀ i : Fin m,
      (Neg.ofCoeff fun u : Fin P.d => gi r.val (i * P.d + u)) =
        P.t * Neg.ofCoeff (fun u : Fin P.d => gi k.val (i * P.d + u)) + P.short (f i) ⦄ := by
  unfold client.coset_points client.coset_points_loop
  have hd := h.sl.d_le
  have ed := h.num.d
  have lc : c.val.length = m * P.d := by rw [hc]; exact length_flatten_ofFn l fun i => (hf i).1
  apply WP.spec_mono (append_loop _ m P.d (fun j e => e.length = P.d ∧ ∀ c : j < m, zpoly P.d e =
    P.t * Neg.ofCoeff (fun u : Fin P.d => gi k.val (j * P.d + u)) + P.short (f ⟨j, c⟩)) _ ?_ ?_)
  · rintro r ⟨o, h1, h2⟩
    replace h1 : r.val = _ := h1.trans (List.nil_append _)
    rw [h1]
    refine ⟨length_flatten_ofFn o fun i => (h2 i).1, fun i => ?_⟩
    rw [← (h2 i).2 i.2]
    unfold zpoly Neg.ofSeq gi
    congr 1; funext u
    rw [getElem!_flatten_ofFn o (fun i => (h2 i).1) i u.2]
  · intro out j h1 h2
    unfold client.coset_points_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    simp at h2
    have a1 : (j.val + 1) * P.d ≤ m * P.d := Nat.mul_le_mul_right _ h1
    have a2 : m * P.d ≤ 1024 * 512 := Nat.mul_le_mul hm hd
    have a3 : (j.val + 1) * P.d = j.val * P.d + P.d := by ring
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [ed] at hi hi2; rw [hi1] at hi2
    step as ⟨s1, hs1, ls1⟩
    step as ⟨i3, hi3⟩
    rw [ed, hi1] at hi3
    step as ⟨s2, hs2, ls2⟩
    have g2 : ∀ u < P.d, gi s2.val u = gi k.val (j.val * P.d + u) := fun u hu => by
      unfold gi; rw [hs2, slice_get! _ (by omega) (by omega), hi]
    have c1 : IsCentre P s1.val (f ⟨j.val, h1⟩) := by
      refine ⟨by simp at ls1; omega, fun u => ?_⟩
      rw [hs1, slice_get! _ (by omega) (by omega), hi, hc, ← (hf _).2 u]
      rw [getElem!_flatten_ofFn l (fun i => (hf i).1) ⟨j.val, h1⟩ u.2]
    step with lift_spec h.sl s1 s2 (2 ^ 16) c1 as ⟨v, v1, v2, v3, v4⟩
    · intro u hu
      rw [g2 u hu, ← gi_get _ (by omega)]
      exact hb _ (List.getElem_mem _)
    step with extend_any_spec core.clone.CloneI64 (fun _ => rfl) as ⟨o, ho⟩
    · simp only [deref_val]; omega
    rw [deref_val] at ho
    refine ⟨_, _, _, rfl, hi1, ho, by omega, v1, fun _ => ?_⟩
    rw [v2, show zpoly P.d s2.val = _ from congrArg Neg.ofCoeff (funext fun u => g2 u u.2)]
  · intro out j hj
    unfold client.coset_points_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

theorem flatten_ofFn_mul {α : Type} {a b : ℕ} (F : Fin (a * b) → List α) :
    (List.ofFn F).flatten = (List.finRange a).flatMap fun c => (List.finRange b).flatMap fun i =>
      F (finProdFinEquiv (c, i)) := by
  rw [List.ofFn_mul, List.flatten_flatten, List.map_ofFn]
  simp only [List.flatMap, ← List.ofFn_eq_map]
  congr 2; funext c
  simp only [Function.comp]
  congr 2; funext i
  congr 1; ext; simp [finProdFinEquiv]; ring

theorem IsCentre.map {l : List U128} {μ : P.F} (h : IsCentre P l μ) :
    l.map (·.val) = List.ofFn (Consts.frac P μ) := by
  apply List.ext_getElem (by simp [h.1])
  intro u h1 h2
  have hu : u < P.d := by simpa using h2
  have := h.2 ⟨u, hu⟩
  rw [getElem!_pos l _ (by simpa using h1)] at this
  simp only [List.getElem_map, List.getElem_ofFn, Consts.frac]
  have h0 := (P.resid_bounds μ ⟨u, hu⟩).1
  apply Int.natCast_inj.1
  rw [this, Int.natCast_div, Int.natCast_mul]
  unfold Params.centre
  unfold Params.resid at h0 ⊢
  rw [Int.toNat_of_nonneg h0]; norm_num

theorem beta_block_spec (h : Ctx.WF cx C) (σ) (sid : U64) (mu : Slice _) {g : Fin (P.m * P.s) → P.F}
    (μ : P.Slot → P.F) (γ : Fin P.G) (hm : Fps P.p mu.val g)
    (hg : ∀ c i, g (finProdFinEquiv (c, i)) = μ (Consts.slotAt P γ c i)) :
    client.beta_block cx σ sid mu ⦃ r =>
      ICoefs P.N r.val (C.betaV μ γ (C.strm hashFn 0x1a (digestV σ) sid.val)) ⦄ := by
  have A := h.num
  have hk : tags.X_BETA.val = 0x1a := by unfold tags.X_BETA; rfl
  obtain ⟨-, -, -, -, -, -, -, b1, -⟩ := A.small
  have b2 : P.m * P.s ≤ 1024 := by
    have := P.hslots
    exact (Nat.le_mul_of_pos_left _ A.pos.2.2.1).trans (by omega)
  have eN : P.m * P.s * P.d = P.m * P.N := by rw [P.hN, mul_assoc]
  have ok := A.samplers
  simp only [Sample.samplersOk, Sample.cosetOk, Sample.gaussOk, Bool.and_eq_true,
    decide_eq_true_eq, A.m, A.deg] at ok
  have o1 : (Sample.steps cx.s.lad_beta).ok = true := by simp only [ok]
  have o2 : P.m * P.N * ((Sample.steps cx.s.lad_beta).length + 1) ≤ 2 ^ 17 := by simp only [ok]
  have o3 : 1 ≤ cx.s.kappa_beta.val := by simp only [ok]
  have o4 : cx.s.kappa_beta.val ≤ 60 := by simp only [ok]
  clear ok
  obtain ⟨l1, l2⟩ := A.ladβ
  unfold client.beta_block
  step with fractions_spec h mu hm b2 as ⟨l, c, hc, hl⟩
  have lc : c.val.length = P.m * P.N := by
    rw [hc, ← eN]; exact length_flatten_ofFn l fun i => (hl i).1
  have ecs : c.val.map (·.val) = (List.finRange P.m).flatMap fun c =>
      (List.finRange P.s).flatMap fun i => List.ofFn (Consts.frac P (μ (Consts.slotAt P γ c i))) := by
    rw [hc, List.map_flatten, List.map_ofFn, flatten_ofFn_mul]
    simp only [Function.comp, (hl _).map, hg]
  step as ⟨st, hst, lst⟩
  have est : Sample.ladderOf st = C.ladβ := by
    rw [← l2]; unfold Sample.steps Sample.ladderOf; rw [hst]; simp [List.slice]
  have lst' : st.length = C.ladβ.length := by rw [← est]; simp
  rw [l2] at o1 o2
  have l20 : st.length ≤ 20 := by simp at lst; simp; omega
  have b3 : P.m * P.N ≤ 2 ^ 17 := (Nat.le_mul_of_pos_right _ (by omega)).trans o2
  step with Sample.coset_words_spec as ⟨i1, hi1⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lc, est] at hi1
  step with coins_spec h as ⟨w, hw⟩
  · rw [hi1]; unfold cosetWords gaussWords; omega
  have lw : w.val.length = i1.val := by rw [← wordsV_length, hw, take_length]
  step as ⟨k, hk0⟩
  have lk : k.val.length = P.m * P.N := by simp [hk0, lc]
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with Sample.coset_spec as ⟨s3, s1, s2, s4⟩
  · simp [deref_val, vec_slice_val, lc, lk]
  · simp only [Slice.length, vec_slice_val, lk]; simp only [Slice.length] at lst'; rw [lst']; exact o2
  · simp only [Slice.length, vec_slice_val, lk, deref_val, lw, est, hi1, le_refl]
  have l3 : s3.val.length = P.m * P.s * P.d := by
    simp only [Slice.length, vec_slice_val] at s1; omega
  step with coset_points_spec h c.deref (alloc.vec.Vec.deref ⟨s3⟩) mu.len (f := g)
    (by simpa using hm.len) b2 l (by rw [deref_val, hc]) hl (by rw [deref_val]; exact l3) as ⟨v, v1, v2⟩
  · intro x hx
    rw [deref_val] at hx
    have := s4 x hx
    rw [est, A.kappa] at this
    exact this.trans A.kMax
  apply WP.spec_mono (from_slots_spec P _ _ _ _ (k := P.m) A.deg A.s' A.d
    (by simp only [Slice.length, deref_val]; omega))
  intro r hr
  convert hr using 1
  funext cc
  unfold Consts.betaV
  dsimp only
  congr 1; funext i
  have e := v2 (finProdFinEquiv (cc, i))
  rw [show ((finProdFinEquiv (cc, i) : Fin (P.m * P.s)) : ℕ) = cc * P.s + i by
    simp [finProdFinEquiv]; ring, hg] at e
  simp only [deref_val] at e s2 ⊢
  rw [e, ← ecs, List.length_map, lc]
  congr 3; funext u
  rw [est, A.kappa, show (w.val.map (·.bv)) = _ from hw, hk, hi1] at s2
  exact ((gi_eq_getD s3.val _).trans (congrArg (List.getD · _ 0) s2)).symm

theorem slotAt_val (γ : Fin P.G) (c : Fin P.m) (i : Fin P.s) :
    (Consts.slotAt P γ c i).val = γ * (P.m * P.s) + (finProdFinEquiv (c, i)).val := by
  simp [Consts.slotAt, Params.slotPos, finProdFinEquiv]; ring

theorem ICoefs.append {N a b : ℕ} {x y : List I64} {u : Fin a → Neg ℤ N} {v : Fin b → Neg ℤ N}
    (hx : ICoefs N x u) (hy : ICoefs N y v) {k : ℕ} (w : Fin k → Neg ℤ N) (hk : k = a + b)
    (h1 : ∀ i : Fin a, w ⟨i, by omega⟩ = u i) (h2 : ∀ i : Fin b, w ⟨a + i, by omega⟩ = v i) :
    ICoefs N (x ++ y) w := by
  subst hk
  refine ⟨by rw [List.length_append, hx.len, hy.len, add_mul], fun i => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    refine Eq.trans ?_ (h1 i).symm
    rw [← hx.eq]; congr 1; funext c
    have := idx_lt i c
    have := hx.len
    simp only [Fin.val_castAdd]; congr 1; simp_lists
  | right i =>
    refine Eq.trans ?_ (h2 i).symm
    rw [← hy.eq]; congr 1; funext c
    simp only [Fin.val_natAdd]
    rw [add_mul, ← hx.len, add_assoc]; congr 1; simp_lists

theorem betas_spec (h : Ctx.WF cx C) (σ) (a) (mu : Slice _) {x : P.F} {hv : Fin P.e → P.F}
    {μ : P.Slot → P.F} (ha : Fp.Rep P.p a x) (hx : ∀ b, x = hv b) (hm : Fps P.p mu.val μ) :
    client.betas cx σ a mu ⦃ r => ICoefs2 P.N r.val (cols (C.beta (fun b j => P.mult hv b * μ j)
      fun γb => C.blindTape hashFn (digestV σ) (.inr (.inr (.inl γb))))) ⦄ := by
  have A := h.num
  have hG := A.cts; have ht := A.tau
  obtain ⟨c1, -, c2, c3, c4, -, -, b1, -⟩ := A.small
  have hsl := P.hslots
  have lm := hm.len
  have b3 : P.m * P.N ≤ 16 * 1024 := Nat.mul_le_mul c2 c1
  unfold client.betas
  step with slots_per_ct_spec h as ⟨per, hper⟩
  unfold client.betas_loop
  apply WP.spec_mono (append_loop _ P.G (2 * (P.m * P.N)) (fun j e => ∀ c : j < P.G, ICoefs P.N e
    (cols (C.beta (fun b j => P.mult hv b * μ j)
      fun γb => C.blindTape hashFn (digestV σ) (.inr (.inr (.inl γb)))) ⟨j, c⟩)) _ ?_ ?_)
  · rintro r ⟨l, h1, h2⟩
    replace h1 : r.val = _ := h1.trans (List.nil_append _)
    rw [h1]
    exact ICoefs2.of_rows l fun i => h2 i i.2
  · intro out j h1 h2
    unfold client.betas_loop.body
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    simp at h2
    have a0 : j.val * (2 * (P.m * P.N)) ≤ 16 * (2 * (16 * 1024)) := Nat.mul_le_mul (by omega) (by omega)
    have a1 : (j.val + 1) * (P.m * P.s) ≤ P.G * (P.m * P.s) := Nat.mul_le_mul_right _ h1
    have a3 : (j.val + 1) * (P.m * P.s) = j.val * (P.m * P.s) + P.m * P.s := by ring
    have a4 : j.val * (P.e + 1) ≤ 16 * 2 := Nat.mul_le_mul (by omega) (by omega)
    dsimp only
    rw [if_pos (by scalar_tac)]
    step as ⟨i, hi⟩
    · rw [hper]; scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    · rw [hper, hi1]; scalar_tac
    rw [hper] at hi hi2; rw [hi1] at hi2
    step as ⟨y, hy, ly⟩
    have fy : Fps P.p y.val fun u : Fin (P.m * P.s) => μ ⟨j.val * (P.m * P.s) + u, by omega⟩ := by
      refine ⟨by simp at ly; omega, fun u hu => ?_⟩
      have := hm.getAt (i := j.val * (P.m * P.s) + u) (by omega)
      convert this using 1
      simp [hy, List.slice, hi]
    step as ⟨i3, hi3⟩
    rw [ht] at hi3
    simp only [lift, bind_tc_ok]
    have hc : (UScalar.cast .U64 i3).val = i3.val := by simp [UScalar.cast_val_eq]; omega
    step with beta_block_spec h σ _ y (fun j => P.mult hv 0 * μ j) ⟨j.val, h1⟩ fy as ⟨v, v0⟩
    · intro c i
      simp only [Params.mult, Fin.cons_zero, one_mul]
      congr 1; ext; simp only [slotAt_val]
    have lv := v0.len
    step with extend_any_spec core.clone.CloneI64 (fun _ => rfl) as ⟨o, ho⟩
    · simp only [deref_val]; omega
    simp only [deref_val] at ho
    have w0 : ∀ i : Fin P.m, cols (C.beta (fun b j => P.mult hv b * μ j)
        fun γb => C.blindTape hashFn (digestV σ) (.inr (.inr (.inl γb)))) ⟨j, h1⟩
          ⟨i, i.2.trans_le (Nat.le_mul_of_pos_left _ P.e.succ_pos)⟩ = C.betaV (fun j => P.mult hv 0 * μ j) ⟨j.val, h1⟩
          (C.strm hashFn 0x1a (digestV σ) (UScalar.cast .U64 i3).val) i := by
      intro i
      have : (⟨i, i.2.trans_le (Nat.le_mul_of_pos_left _ P.e.succ_pos)⟩ : Fin ((P.e + 1) * P.m)) = finProdFinEquiv (0, i) := by
        ext; simp [finProdFinEquiv]
      simp only [cols, this, Equiv.symm_apply_apply, Consts.beta, Consts.blindTape, hc, hi3]
      rfl
    split
    · have e1 : P.e = 1 := by scalar_tac
      step as ⟨i4, hi4⟩
      step with scaled_spec h ha y fy as ⟨v1, f1⟩
      step with beta_block_spec h σ i4 v1.deref
        (fun j => P.mult hv (Fin.succ ⟨0, by omega⟩) * μ j) ⟨j.val, h1⟩ (by rw [deref_val]; exact f1)
        as ⟨v2, w2⟩
      · intro c i
        simp only [Params.mult, Fin.cons_succ, ← hx]
        congr 2; ext; simp only [slotAt_val]
      have lv2 := w2.len
      step with extend_any_spec core.clone.CloneI64 (fun _ => rfl) as ⟨o2, ho2⟩
      · simp only [deref_val, ho, List.length_append]; omega
      simp only [deref_val] at ho2
      refine ⟨_, _, v.val ++ v2.val, rfl, hi1, by rw [ho2, ho, List.append_assoc],
        by simp; omega, fun _ => ICoefs.append v0 w2 _ (by rw [e1]; ring) w0 fun i => ?_⟩
      have : (⟨P.m + i, by have := i.2; rw [e1]; omega⟩ : Fin ((P.e + 1) * P.m)) =
          finProdFinEquiv (Fin.succ ⟨0, by omega⟩, i) := by
        ext; simp [finProdFinEquiv]; ring
      simp only [cols, this, Equiv.symm_apply_apply, Consts.beta, Consts.blindTape, hi4, hc, hi3]
      rfl
    · have e0 : P.e = 0 := by scalar_tac
      simp only [bind_tc_ok, WP.spec_ok]
      refine ⟨_, _, v.val, rfl, hi1, ho, by omega, fun _ => ?_⟩
      have := ICoefs.append (b := 0) (y := []) (v := Fin.elim0) v0 ⟨by simp, fun i => i.elim0⟩ _
        (by rw [e0]; ring) w0 fun i => i.elim0
      simpa using this
  · intro out j hj
    unfold client.betas_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]

end Sylvanite.Impl
