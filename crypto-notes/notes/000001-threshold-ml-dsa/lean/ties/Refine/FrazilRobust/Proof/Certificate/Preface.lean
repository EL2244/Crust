import Refine.FrazilRobust.Statement.Certificate
import Refine.FrazilRobust.Proof.Story
import Refine.Frazil.Proof.View.Digests
import Refine.SeedEngineFirm.Proof.Crew
import Refine.SeedEngine.Proof.Plan.Vecs
/-! The sketch of a pair and the preface. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq slice_index_eq)
open Refine.SeedEngine.Large (P)
open Refine.SeedEngineFirm (IsOpened)
open frazil_robust.story (Story)
open frazil.key (Group)
open frazil.profile (Profile)
open frazil.view (Name Picked)
open Common (Bytes)

theorem sheavesOf_sum (p : Profile) (hp : Robust p) (h m a : ℕ) (s : Stride) :
    ((sheavesOf p h m a s).map (·.count + 1)).sum ≤ 28 + 18 * s.released + 2 * s.masked := by
  have := hp.numbers
  have : (min (a + s.released) h - a) * (p.t.val + 1) ≤ s.released * 18 := Nat.mul_le_mul (by omega) (by omega)
  simp only [sheavesOf, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_const', List.length_range', List.sum_replicate,
    smul_eq_mul]
  split_ifs <;> simp <;> omega
theorem sheaves_sum (y : Tale) (p : Profile) (hp : Robust p) (h : ℕ) :
    ((y.sheaves p h).map (·.count + 1)).sum ≤ 3 + 28 * (y.masked + y.released + y.steps.length) := by
  have key : ∀ k ≤ y.steps.length, (((y.steps.zipIdx.take k).flatMap fun s => sheavesOf p h (y.maskedIn s.2) (y.releasedIn s.2) s.1).map (·.count + 1)).sum ≤
      28 * k + 18 * y.releasedIn k + 2 * y.maskedIn k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := sheavesOf_sum p hp h (y.maskedIn k) (y.releasedIn k) y.steps[k]
      rw [List.take_succ_eq_append_getElem (by simpa using hk), List.flatMap_append, List.map_append, List.sum_append, Tale.maskedIn_succ y hk,
        Tale.releasedIn_succ y hk, List.flatMap_singleton, List.getElem_zipIdx, Nat.zero_add]
      dsimp only
      omega
  have := key _ le_rfl
  rw [List.take_of_length_le (by simp)] at this
  rw [sheaves_eq, List.map_cons, List.sum_cons, Tale.masked, Tale.released]
  dsimp only
  omega
theorem weights_length {x : Feud} {n w} (e : x.weights n = some w) : w.k.length = n.1 ∧ w.p.length = n.2 := by
  obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e1
  simp [elementsIn_read]

theorem sketch_spec (W : Words64) (s : Story) (x : story.Quarrel) (h : 32 * ((tale s).masked + (tale s).released + (tale s).steps.length) < 2 ^ 32)
    (g : Group) (t) (j l ring : Usize) (o z v) (hp : Robust g.profile) (hj : j.val < 32) (hl : l.val < 32) (_ : ring.val < 2)
    (ho : IsOpened t (sketchRing ring.val) o z) (hz : z.2.2.There) (e : sketchOf g (tale s) (feud x) j.val l.val ring.val z.2.1 z.2.2 = some v) :
    certificate.sketch_of g (s, x) ((j, l), ring) o ⦃ r => bytes r.val = v ⦄ := by
  have := size_max W
  obtain ⟨pads, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨w, e3, e4⟩ := Option.bind_eq_some_iff.1 e2
  have sum := sheaves_sum (tale s) g.profile hp x.height.val
  simp only [certificate.sketch_of, uncurry_apply_pair, lift]
  refine spec_bind (story_bunches W s (by omega) x.height g hp) fun b hb => spec_bind (one_shift j hj) fun a ha => spec_bind (one_shift l hl) fun c hc => ?_
  rw [bind_tc_ok]
  refine spec_bind ((SeedEngineFirm.Proof.keyCalls_holds W).2.1 ..) fun k hk => ?_
  rw [UScalar.val_or, ha, hc, ho.2.1] at hk
  have eb : b.deref.val.map sheaf = (tale s).sheaves g.profile (feud x).height := by rw [deref_val, hb]; rfl
  have lb : ((b.deref.val.map sheaf).map (·.count + 1)).sum < 2 ^ 32 := by rw [deref_val, hb]; omega
  rw [← hk, ← eb] at e1
  rw [← eb] at e3
  have le := countsOf_le (b.deref.val.map sheaf)
  refine spec_bind (open_pads W _ lb k g.kid j l pads e1) fun q hq => spec_bind (counts_spec W _ lb) fun n hn =>
    spec_bind (weights_spec W x n _ _ w hn (by omega) e3) fun u hu => ?_
  have l1 := padsOn_length e1
  have l2 := weights_length e3
  rw [← l1] at l2
  refine spec_bind (open_under hq hu l2.1.symm l2.2.ge) ?_
  rintro ⟨kk, pp⟩ ⟨h1, h2⟩
  have hv := ho.2.2
  simp only [uncurry_apply_pair]
  split <;> rename_i c0
  · have c0 : ring.val = 0 := by scalar_tac
    simp only [c0, sketchRing, if_true] at hv e4
    obtain ⟨m, em, ev, lm⟩ := hv.k hz
    cases e4
    simp only [em, seed_engine.store.Data.k, bind_tc_ok, slice_index_eq m.deref 0#usize (by simp [lm])]
    refine spec_bind (SeedEngine.Proof.plusK_spec _ _) fun y hy => spec_mono (SeedEngine.Proof.encodeK_spec _ _ (by simp; omega)) fun r hr => ?_
    simp [hr, hy, h1, ev, Batch.Vec.ks, elsK, lm]
  · have c0 : ring.val ≠ 0 := by scalar_tac
    simp only [c0, sketchRing, if_false] at hv e4
    obtain ⟨m, em, ev, lm, rm⟩ := hv.large6 hz
    cases e4
    simp only [em, seed_engine.store.Data.large, bind_tc_ok, slice_index_eq m.deref 0#usize (by simp [lm])]
    refine spec_bind (Large.minusSix_spec _ _ h2.1 (rm _ (by simp))) fun y hy => spec_mono (Large.encodeSix_spec W _ _ (by simp) hy.1) fun r hr => ?_
    simp [hr, hy.2, h2.2, ev, Batch.Vec.large6s, Large.elsSix, lm]

/-- The bytes of step k in a preface. -/
def stepBytes (y : Tale) (c : List Chosen) (s : Stride × ℕ) : Bytes :=
  le 1 s.1.masked ++ ((c.drop (y.maskedIn s.2)).take s.1.masked).flatMap (challengeBytes ·.pick) ++
    (if s.2 = 0 then y.shown else []) ++ pack 49 ((y.numbers.drop (y.releasedIn s.2)).take s.1.released)
variable [Ext]
theorem put_step (W : Words64) (s : Story) (picks : Slice Picked) (c : List Chosen) (hc : List.Forall₂ IsChosen picks.val c) (k m a : Usize) (out : alloc.vec.Vec U8)
    (hk : k.val < s.steps.val.length) (hm : m.val = (tale s).maskedIn k.val) (ha : a.val = (tale s).releasedIn k.val)
    (h1 : m.val + s.steps.val[k.val].masked.val ≤ c.length) (h2 : a.val + s.steps.val[k.val].released.val ≤ s.numbers.val.length)
    (h3 : s.steps.val[k.val].masked.val + s.steps.val[k.val].released.val < 2 ^ 32) (h4 : ∀ x ∈ (tale s).numbers, x < P) (h5 : s.shown.val.length ≤ 64)
    (ho : out.val.length < 2 ^ 50) : certificate.put_step (s, picks) k (m, a) out ⦃ r =>
      bytes r.val = bytes out.val ++ stepBytes (tale s) c (strideOf s.steps.val[k.val], k.val) ∧
      r.val.length ≤ out.val.length + 66 + 52 * s.steps.val[k.val].masked.val + 7 * s.steps.val[k.val].released.val ⦄ := by
  have := size_max W
  have lc := hc.length_eq
  have := picks.property
  have := s.numbers.property
  simp only [certificate.put_step, certificate.put_step_loop, uncurry_apply_pair, index_eq _ _ hk, bind_tc_ok, lift, stepBytes, strideOf, ← hm, ← ha]
  generalize s.steps.val[k.val] = st at *
  step as ⟨o1, e1⟩
  step as ⟨j, hj⟩
  refine spec_bind (index_loop _ (fun i (o : alloc.vec.Vec U8) => m.val ≤ i ∧ bytes o.val = bytes o1.val ++ ((c.drop m.val).take (i - m.val)).flatMap
    (challengeBytes ·.pick) ∧ o.val.length = o1.val.length + 52 * (i - m.val)) (fun o => bytes o.val = bytes o1.val ++ ((c.drop m.val).take st.masked.val).flatMap
    (challengeBytes ·.pick) ∧ o.val.length = o1.val.length + 52 * st.masked.val) _ _ _ (by omega) (by simp) ?_ ?_) fun o2 ⟨e2, l2⟩ => ?_
  · intro i it it' o hi e ⟨k1, k2, k3⟩
    have li : i.val < picks.val.length := by omega
    simp only [certificate.put_step_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ li]
    refine spec_bind (Proof.challenge_spec _ _ o W (List.forall₂_iff_get.1 hc |>.2 _ li (by omega)).2 (by simp [e1] at k3; omega)) fun v hv =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_, by omega⟩
    rw [hv.1, k2, show i.val + 1 - m.val = i.val - m.val + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega)]
    simp [k1]
  · intro it it' o e ⟨_, k2, k3⟩
    simp only [certificate.put_step_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [hj, Nat.add_sub_cancel_left] at k2, by omega⟩
  have l1 : o1.val.length = out.val.length + 1 := by simp [e1]
  refine spec_bind (Pₘ := fun o => bytes o.val = bytes o2.val ++ (if k.val = 0 then (tale s).shown else []) ∧ o.val.length ≤ o2.val.length + 64) ?_
    fun o3 ⟨e3, l3⟩ => ?_
  · split <;> rename_i c0
    · exact spec_mono (extend_spec _ _ (by simp; omega)) fun r hr => ⟨by simp [hr, c0, tale], by simp [hr, h5]⟩
    · simp [show k.val ≠ 0 by scalar_tac]
  step as ⟨b, hb⟩
  step as ⟨u, hu, lu⟩
  have eu : nats u.val = ((tale s).numbers.drop a.val).take st.released.val := by simp [hu, List.slice, hb, tale, nats, List.map_take, List.map_drop]
  have lu : u.val.length = st.released.val := by simp only [Slice.length] at lu; omega
  refine spec_mono (Large.putP_spec W o3 u (by omega) (by omega) fun v hv => h4 _ (List.mem_of_mem_drop (List.mem_of_mem_take
    (by rw [← eu]; exact List.mem_map.2 ⟨v, hv, rfl⟩)))) fun r hr => ⟨by rw [hr, e3, e2, e1, eu, low8]; simp, ?_⟩
  have := congrArg List.length hr
  simp only [List.length_append, bytes_length, Large.pack_length', nats_length] at this
  omega

theorem preface_spec (W : Words64) (s : Story) (x : story.Quarrel) (h : 32 * ((tale s).masked + (tale s).released + (tale s).steps.length) < 2 ^ 32)
    (picks : Slice Picked) (c) (μ : Digest) (coin) (l : Slice (Digest × Name)) (ring : Usize) (hc : List.Forall₂ IsChosen picks.val c)
    (h1 : (tale s).masked ≤ c.length) (h2 : Bounded (tale s).released P (tale s).numbers) (h3 : (tale s).shown.length ≤ 64) (h4 : l.val.length < 2 ^ 32) :
    certificate.preface (s, picks) (μ, coin, l) x ring ⦃ r =>
      bytes r.val = prefaceOf (tale s) c (bytes μ.val) (ident coin) (l.val.map fun a => (bytes a.1.val, ident a.2)) (feud x) ring.val ⦄ := by
  have := size_max W
  simp only [certificate.preface, certificate.preface_loop0, certificate.preface_loop1, uncurry_apply_pair, lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o0 e0 => spec_bind (extend_spec _ _ (by simp [e0]; omega)) fun o1 e1 =>
    spec_bind (extend_spec _ _ (by simp [e1, e0]; omega)) fun o2 e2 => spec_bind (extend_spec _ _ (by simp [e2, e1, e0]; omega)) fun o3 e3 => ?_
  have l3 : o3.val.length = 134 := by simp [e3, e2, e1, e0]
  refine spec_bind (Proof.name_put_spec coin 64#usize o3 W (by simp) (by omega)) fun o4 ⟨e4, l4⟩ => ?_
  simp only [UScalar.ofNatCore_val_eq] at e4 l4
  step as ⟨o5, e5⟩
  have l5 : o5.val.length = 201 := by simp [e5, l4, l3]
  have lf (a : Digest × Name) : (bytes a.1.val ++ nameBytes 64 (ident a.2)).length = 130 := by simp [nameBytes, ident]
  refine spec_bind (put_loop l.val (fun a => bytes a.1.val ++ nameBytes 64 (ident a.2)) _ (by simp) _ _ (fun i it it' o hi e k => ?_)
    fun it it' o e => by simp [certificate.preface_loop0.body, e]) fun o6 e6 => ?_
  · rw [flatMap_length _ 130 lf, lf] at k
    simp only [certificate.preface_loop0.body, e, bind_tc_ok, uncurry_apply_pair, slice_index_eq _ _ hi, lift]
    rcases l.val[i.val] with ⟨d, n⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun u hu => spec_bind (Proof.name_put_spec n 64#usize u W (by simp) (by simp [hu]; omega))
      fun v hv => (spec_ok _).2 ⟨_, rfl, by simp [hv.1, hu]⟩
  have l6 := congrArg List.length e6
  rw [List.length_append, flatMap_length _ 130 lf, bytes_length, bytes_length] at l6
  have ls : (tale s).steps.length = s.steps.val.length := by simp [steps_eq]
  refine append_loop' (fun x : alloc.vec.Vec U8 × Usize × Usize => bytes x.1.val) (fun k x => x.2.1.val = (tale s).maskedIn k ∧ x.2.2.val = (tale s).releasedIn k ∧
    x.1.val.length ≤ o6.val.length + 66 * k + 52 * x.2.1.val + 7 * x.2.2.val) (tale s).steps.zipIdx (stepBytes (tale s) c) _ (by simp [ls]) _
    ⟨rfl, rfl, by simp⟩ _ _ ?_ ?_
  · rintro k it it' ⟨o, m, a⟩ hk e ⟨k1, k2, k3⟩ -
    have hk : k.val < s.steps.val.length := by simpa [ls] using hk
    have r := Tale.releasedIn_succ (tale s) (ls ▸ hk)
    have r' := Tale.maskedIn_succ (tale s) (ls ▸ hk)
    have le := Tale.releasedIn_le (tale s) (k.val + 1)
    have le' := Tale.maskedIn_le (tale s) (k.val + 1)
    have gk : (tale s).steps[k.val]'(ls ▸ hk) = strideOf s.steps.val[k.val] := by simp [steps_eq]
    have ln : s.numbers.val.length = (tale s).released := by simpa [tale] using h2.1
    rw [gk] at r r'
    dsimp only [strideOf] at k1 k2 k3 r r'
    simp only [certificate.preface_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hk]
    refine spec_bind (put_step W s picks c hc k m a o hk k1 k2 (by omega) (by omega) (by omega) h2.2 (by simpa [tale] using h3) (by omega)) fun w hw => ?_
    step as ⟨m', hm⟩
    step as ⟨a', ha⟩
    exact ⟨_, rfl, by simp [hw.1, gk], by dsimp only; omega⟩
  · rintro it it' ⟨o, m, a⟩ e h -
    simp only [certificate.preface_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h, e6, e5, bytes_append, e4, e3, e2, e1, e0, prefaceOf, List.flatMap_map, low8, show (feud x).height = x.height.val from rfl, low8, List.length_map,
      show l.val.length = l.len.val by simp, low8]
    simp only [bytes_append, to_slice_val, u32_to_le, List.append_assoc, Array.make, Array.from_val]
    exact congrArg (fun f => _ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ List.flatMap f _)))))))) (funext fun _ => by simp [stepBytes])

theorem prefaces : Prefaces := fun W s x h => ⟨sketch_spec W s x h, preface_spec W s x h⟩

end Refine.FrazilRobust.Proof
