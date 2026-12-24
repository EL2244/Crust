import Refine.FrazilRobust.Proof.Audit.Blends
/-! # The sums on μ and on keys, and all sums -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)
open Finset (range)
variable {p : Profile}

theorem fOf_short {l : List ℕ} (h : l.length ≤ 11) : fOf l = ∑ i ∈ range 11, (l.getD i 0 : F) * genF ^ i := by
  rw [Rings.fOf_eq]
  refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
  rw [List.getD_eq_default _ _ (by simpa using hi), Nat.cast_zero, zero_mul]

theorem on_mu_spec {w : audit.Weights} {y : Blend} (hw : IsBlend p w y) (μ : Slice U32) (hμ : Sized 1280 q μ.val) :
    audit.Weights.on_mu w μ ⦃ r => IsF r (y.onMu (nats μ.val)) ⦄ := by
  obtain ⟨rfl, red, -, -, lm, -⟩ := hw
  replace lm : w.mu.val.length = 117 := by simpa [blendIn, elsF] using lm
  have lμ := hμ.1
  have d11 : seed_engine.fq.DEGREE.val = 11 := by simp [seed_engine.fq.DEGREE]
  unfold audit.Weights.on_mu
  refine spec_bind (Draw.fromElem_spec _ _ rfl _) fun v hv => ?_
  refine spec_bind (Pₘ := fun a : alloc.vec.Vec seed_engine.fq.F => a.val.length = 117 ∧
    ∀ n < 117, ∀ c < 11, ((a.val[n]!).val[c]!).val = (nats μ.val).getD (11 * n + c) 0) ?_ fun a ⟨la, ha⟩ => ?_
  · unfold audit.Weights.on_mu_loop0
    refine index_loop _ (fun k (a : alloc.vec.Vec seed_engine.fq.F) => a.val.length = 117 ∧
      ∀ n < 117, ∀ c < 11, ((a.val[n]!).val[c]!).val = if 11 * n + c < k then (μ.val[11 * n + c]!).val else 0) _ _ _ _ (by simp)
      ⟨by rw [hv, List.length_replicate, vec_len_val, lm], fun n hn c hc => ?_⟩ ?_ ?_
    · rw [hv, getElem!_pos _ n (by rw [List.length_replicate, vec_len_val]; omega), List.getElem_replicate, seed_engine.fq.F.ZERO, Gr.repeat_at _ _ hc]; rfl
    · rintro i it it' a hi nx ⟨h1, h2⟩
      have hi : i.val < 1280 := by simpa [lμ] using hi
      simp only [audit.Weights.on_mu_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget μ i (by omega)]
      refine spec_bind (Usize.div_spec i (by omega)) fun n hn => ?_
      rw [d11] at hn
      rw [vmut a n (by omega)]
      simp only [bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (Usize.rem_spec i (by omega)) fun c hc => ?_
      rw [d11] at hc
      refine spec_bind (Array.update_spec _ c _ (by simp; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by simpa using h1, fun n' hn' c' hc' => ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      by_cases e : n.val = n'
      · subst e
        rw [set_same (by omega), hu, Array.set_val_eq]
        by_cases e' : c.val = c'
        · subst e'
          rw [set_same (by simp; omega), if_pos (by omega), show 11 * n.val + c.val = i.val by omega]
        · rw [set_other _ e', h2 _ hn' _ hc']; exact if_congr (by omega) rfl rfl
      · rw [set_other _ e, h2 _ hn' _ hc']; exact if_congr (by omega) rfl rfl
    · rintro it it' a nx ⟨h1, h2⟩
      simp only [audit.Weights.on_mu_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, h1, fun n hn c hc => (h2 n hn c hc).trans ?_⟩
      rw [List.getD_eq_getElem?_getD, show (nats μ.val)[11 * n + c]?.getD 0 = (nats μ.val)[11 * n + c]! from List.getElem!_eq_getElem?_getD.symm, nats_at]
      split
      · rfl
      · rename_i u
        rw [getElem!_neg μ.val _ fun g => u (by simpa using g)]; rfl
  have low (i : ℕ) : (nats μ.val).getD i 0 < q := by
    rw [List.getD_eq_getElem?_getD, show (nats μ.val)[i]?.getD 0 = (nats μ.val)[i]! from List.getElem!_eq_getElem?_getD.symm, nats_at]
    exact Sized.low hμ i
  have ra : RedF a.val := fun f hf x hx => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
    have := ha n (by omega) c (by simpa using hc)
    rw [getElem!_pos a.val n hn, getElem!_pos _ c hc] at this
    exact this ▸ low _
  have ea : elsF a.val = (List.range 117).map fun n => fOf (((nats μ.val).drop (11 * n)).take 11) := by
    refine List.ext_getElem (by rw [elsF, List.length_map, List.length_map, List.length_range, la]) fun n h1 h2 => ?_
    have hn : n < a.val.length := by simpa [elsF] using h1
    simp only [elsF, List.getElem_map, List.getElem_range, elF]
    rw [fOf_short (by simp), fOf_short (List.length_take_le ..)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    have := ha n (by omega) c hc
    rw [getElem!_pos a.val n hn, ← nats_at, List.getElem!_eq_getElem?_getD] at this
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hc, if_true, List.getElem?_drop] at this ⊢
    exact congrArg (fun z : ℕ => (z : F) * genF ^ c) this
  refine spec_bind (dotF_spec _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by rw [deref_val, deref_val, la, lm])) fun r hr => ?_
  rw [deref_val, deref_val, ea] at hr
  refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).2 hr
  unfold audit.Weights.on_mu_loop1
  refine index_loop _ (fun _ (z : alloc.vec.Vec seed_engine.fq.F) => z.val.length = 117) _ _ _ _ (by simp) la ?_ ?_
  · rintro i it it' z hi nx h
    rw [vec_len_val] at hi
    obtain ⟨b, hb⟩ := Refine.Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) z.val[i.val]!
    simp only [audit.Weights.on_mu_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vmut z i (by omega), hb]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro it it' z nx -
    simp [audit.Weights.on_mu_loop1.body, nx]

theorem on_keys_spec {w : audit.Weights} {y : Blend} (hw : IsBlend p w y) (keys : Slice seed_engine.k.K) (h : keys.val.length = y.keys.length) :
    audit.Weights.on_keys w keys ⦃ r => elK r = y.onKeys (elsK keys.val) ⦄ := by
  obtain ⟨rfl, -⟩ := hw
  exact spec_mono (dotK_spec _ keys (by simpa [blendIn, elsK] using h.symm)) fun r hr => by rwa [deref_val] at hr

theorem blends : Blends := by
  refine fun W p hp => ⟨weights_new W hp, fun w y hw keys hk => ⟨on_keys_spec hw keys hk, fun x μ m m8 hx hμ => ?_⟩⟩
  have part (a : ℕ) : Bounded (64 * m) (2 ^ 17) ((List.range m).flatMap fun c => y.on 17 a ((nats x.val).drop (2816 * c + 1280 * a))) :=
    ⟨by rw [(chunk _ 64 _ fun _ _ => (on_bounded ..).1).1, List.length_range], fun z hz =>
      let ⟨_, _, h⟩ := List.mem_flatMap.1 hz; (on_bounded ..).2 z h⟩
  unfold audit.Weights.sums
  refine spec_bind (on_mu_spec hw μ hμ) fun f hf => spec_bind (on_keys_spec hw keys hk) fun k hk => ?_
  refine spec_bind (all_planes hw 0#usize (by simp) x m8 hx) fun u hu => spec_bind (all_planes hw 1#usize (by simp) x m8 hx) fun v hv => ?_
  refine (spec_ok _).2 ⟨⟨?_, hf.1⟩, part 0, part 1⟩
  rw [Blend.sums, ← hf.2, ← hk]
  exact congrArg₂ (Totals.mk · · _ _) hu hv

end Refine.FrazilRobust.Proof.Values
