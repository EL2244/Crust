import Refine.Frazil.Proof.Garble.Facts
import Refine.Frazil.Proof.Profile.Served
import Refine.Frazil.Proof.Small
import Rust.Std.Spec
/-! # Loops on vectors -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
set_option linter.unusedSectionVars false
variable [X : Ext] {r : Modulus} {m : ℕ}

/-- A loop that writes each place of a slice once, from the value that stands there. -/
theorem slice_loop {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (Q : ℕ → T → Prop)
    (s : Slice T) (b : Usize) (hb : b.val = s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < s.val.length → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ y => ∃ x' v, y = .cont (it', x') ∧ Q i.val v ∧ x'.val = x.val.set i.val v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ y => y = .done x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ y => y.val.length = s.val.length ∧ ∀ j < s.val.length, Q j y.val[j]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = s.val.length ∧ (∀ j < k, Q j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ b s
    (by simp) ⟨rfl, fun j h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x (hb ▸ hi) e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨x', v, rfl, hv, ex⟩
    have hl : i.val < x.val.length := by omega
    refine ⟨_, rfl, by simp [ex, h0], fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · subst c; simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl] using hv
      · have := h1 j (by omega)
        simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · have c : i.val ≠ j := by omega
      have := h2 j (by omega)
      simpa [ex, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c] using this
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, h0, hb ▸ h1⟩

theorem xor_of {x y z : List U8} (h : x.length ≤ y.length) (hl : z.length = x.length)
    (e : ∀ j < x.length, (z[j]!).val = (x[j]!).val ^^^ (y[j]!).val) : bytes z = xorBytes (bytes x) (bytes y) := by
  refine List.ext_getElem (by simp [xorBytes, hl, h]) fun k a c => Fin.ext ?_
  have hk : k < x.length := by simpa [hl] using a
  have := e k hk
  rw [getElem!_pos z _ (by omega), getElem!_pos x _ hk, getElem!_pos y _ (by omega)] at this
  simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, byte_val, Fin.val_ofNat, ← this]
  exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
theorem residues_of {n : ℕ} {f : ℕ → ZMod m} {z : List U64} (hl : z.length = n) (e : ∀ j < n, IsM z[j]! (f j)) :
    nats z = vecMod m n f := by
  refine List.ext_getElem (by simp [hl]) fun k a c => ?_
  have hk : k < n := by simpa using c
  have := e k hk
  rw [getElem!_pos z _ (by omega)] at this
  simpa [nats, vecMod, IsM] using this
theorem nth_nats {ty} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : nth m (nats l) i = (l[i].val : ZMod m) := by
  simp [nth, nats, h]
theorem lt_of_nats {ty} {l : List (UScalar ty)} {b i : ℕ} (h : ∀ a ∈ nats l, a < b) (hi : i < l.length) : l[i].val < b :=
  h _ (List.mem_map_of_mem (List.getElem_mem hi))

@[step] theorem xorG_spec (x y : Slice U8) (h : x.val.length ≤ y.val.length) :
    garble.xor x y ⦃ z => bytes z.val = xorBytes (bytes x.val) (bytes y.val) ∧ z.val.length = x.val.length ⦄ := by
  unfold garble.xor garble.xor_loop
  refine spec_mono (slice_loop _ (fun j v => v.val = (x.val[j]!).val ^^^ (y.val[j]!).val) x _ (by simp) ?_ ?_) fun z hz =>
    ⟨xor_of h hz.1 hz.2, hz.1⟩
  · intro i it it' o hi e h1 h2
    simp only [garble.xor_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    refine ⟨_, c, rfl, ?_, by simp [ho']⟩
    rw [← h2, getElem!_pos o.val _ (by omega), getElem!_pos y.val _ (by omega), ← ha, ← hb, hc, UScalar.val_xor]
  · intro it it' o e
    simp [garble.xor_loop.body, e]
theorem addV_spec (h : IsSmallModulus r m) (x y : Slice U64) (hl : x.val.length ≤ y.val.length) (hx : ∀ a ∈ nats x.val, a < m)
    (hy : ∀ a ∈ nats y.val, a < m) : garble.add r x y ⦃ z =>
      nats z.val = vecMod m x.val.length fun i => nth m (nats x.val) i + nth m (nats y.val) i ⦄ := by
  have hm := h.2.1
  unfold garble.add garble.add_loop
  refine spec_mono (slice_loop _ (fun j v => IsM v (nth m (nats x.val) j + nth m (nats y.val) j)) x _ (by simp) ?_ ?_) fun z hz =>
    residues_of hz.1 hz.2
  · intro i it it' o hi e h1 h2
    simp only [garble.add_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [getElem!_pos o.val _ (by omega), getElem!_pos x.val _ hi, ← ha] at h2
    have := lt_of_nats hx hi
    have := lt_of_nats hy (show i.val < y.val.length by omega)
    step with addM_spec h a b (by rw [h2, hb]; omega) as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    refine ⟨_, c, rfl, ?_, by simp [ho']⟩
    rwa [nth_nats _ hi, nth_nats _ (show i.val < y.val.length by omega), ← h2, ← hb]
  · intro it it' o e
    simp [garble.add_loop.body, e]
theorem subV_spec (h : IsSmallModulus r m) (x y : Slice U64) (hl : x.val.length ≤ y.val.length) (hx : ∀ a ∈ nats x.val, a < m)
    (hy : ∀ a ∈ nats y.val, a < m) : garble.sub r x y ⦃ z =>
      nats z.val = vecMod m x.val.length fun i => nth m (nats x.val) i - nth m (nats y.val) i ⦄ := by
  have hm := h.2.1
  unfold garble.sub garble.sub_loop
  refine spec_mono (slice_loop _ (fun j v => IsM v (nth m (nats x.val) j - nth m (nats y.val) j)) x _ (by simp) ?_ ?_) fun z hz =>
    residues_of hz.1 hz.2
  · intro i it it' o hi e h1 h2
    simp only [garble.sub_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [getElem!_pos o.val _ (by omega), getElem!_pos x.val _ hi, ← ha] at h2
    have := lt_of_nats hx hi
    have := lt_of_nats hy (show i.val < y.val.length by omega)
    step with subM_spec h a b (by rw [h2]; omega) (by rw [hb]; omega) as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    refine ⟨_, c, rfl, ?_, by simp [ho']⟩
    rwa [nth_nats _ hi, nth_nats _ (show i.val < y.val.length by omega), ← h2, ← hb]
  · intro it it' o e
    simp [garble.sub_loop.body, e]
theorem add_cover_spec (x y : Slice U8) (rank : Usize) (without : U64) (h : x.val.length ≤ y.val.length) :
    garble.add_cover x y rank without ⦃ z => bytes z.val = xorBytes (bytes x.val) (bytes y.val) ∧ z.val.length = x.val.length ⦄ := by
  unfold garble.add_cover garble.add_cover_loop
  step
  simp only [holds_eq, bind_tc_ok, if_true]
  refine spec_mono (slice_loop _ (fun j v => v.val = (x.val[j]!).val ^^^ (y.val[j]!).val) x _ (by simp) ?_ ?_) fun z hz =>
    ⟨xor_of h hz.1 hz.2, hz.1⟩
  · intro i it it' o hi e h1 h2
    have main : (do
        let a ← Slice.index_usize y i
        let b ← Slice.index_usize o i
        let c ← lift (b ^^^ a)
        let s ← Slice.update o i c
        ok (ControlFlow.cont (it', s) : ControlFlow (Span × Slice U8) (Slice U8))) ⦃ z => ∃ x' v, z = .cont (it', x') ∧
          v.val = (x.val[i.val]!).val ^^^ (y.val[i.val]!).val ∧ x'.val = o.val.set i.val v ⦄ := by
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨o', ho'⟩
      refine ⟨_, c, rfl, ?_, by simp [ho']⟩
      rw [← h2, getElem!_pos o.val _ (by omega), getElem!_pos y.val _ (by omega), ← ha, ← hb, hc, UScalar.val_xor]
    simp only [garble.add_cover_loop.body, e, bind_tc_ok, uncurry_apply_pair, holds_eq, if_true]
    step
    split
    · exact main
    · exact spec_bind rule_OTHER_COVERS fun _ _ => main
  · intro it it' o e
    simp [garble.add_cover_loop.body, e]

end Refine.Frazil.Proof
