import Refine.GlazeLasting.Proof.Setup.Share.Folds
import Refine.GlazeSamples.Proof.Share.Shape
/-! # Streams, covers, sums and weights -/
noncomputable section
namespace Refine.GlazeSamples.Share.Own
open GlazeLasting GlazeLasting.Setup GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 Vec draws text)
open MoulinUnaided (Word fp_add fp_sub fp_zero fp_centred)
open MoulinUnaided.Wire (Holding packMod write_values_p)
open MoulinUnaided.Ring (big)

theorem runs_map {α β γ : Type} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun r y => R r (g y)) : Runs x (s.map g) R := by
  cases s <;> exact h
theorem runs_pure {α β γ : Type} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun r y => R r (g y)) :
    Runs x (s >>= fun y => pure (g y)) R := by
  cases s <;> exact h
attribute [local irreducible] Glaze.Runs
theorem flag (p : Prop) [Decidable p] : (UScalar.cast_fromBool .Usize (decide p)).val = if p then 1 else 0 := by
  rw [UScalar.cast_fromBool_val_eq]; by_cases c : p <;> simp [c]
theorem size_val : glaze_lasting_samples.setup.shape.WIDE * glaze_lasting_samples.params.BASE ⦃ n => n.val = 1080 ⦄ :=
  spec_mono (Usize.mul_spec (by have := big32; rw [wide_val, base_val]; omega)) fun n hn => by rw [hn, wide_val, base_val]
theorem zeros_p (n : Usize) : alloc.vec.from_elem moulin_core.field.Fp.Insts.CoreCloneClone moulin_core.field.Fp.ZERO n ⦃ v => Holding v.val (.replicate n.val (0 : F)) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨e, _⟩ => by
    rw [e]; exact holding_of_get (by simp) fun i hi => by rw [getElem!_pos _ _ (by simpa using hi)]; simpa using fp_zero
theorem word_at {l : List U64} {v : List F} (h : Holding l v) {i} (hi : i < l.length) : Word l[i]! v[i]! := getElem!_pos l i hi ▸ word_of h hi
theorem holding_at {l : List U64} {v : List F} (e : l.length = v.length) (h : ∀ i < l.length, Word l[i]! v[i]!) : Holding l v :=
  holding_of_get e fun i hi => getElem!_pos l i hi ▸ h i hi
theorem set_get {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) : (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases c : j = i
  · simp [c, h]
  · simp [c, List.getElem?_set_ne (Ne.symm c)]

section
variable [glaze_lasting_samples.Ext] [L : Streams.Laws] {p : pairs.Pairs} {π : Pairs} {a : Ask}
theorem between_spec (hp : PairsIs p π) (hs : π.set = List.range a.N) {s l} (hl : Spells s l) (i j : Usize) (h : i.val < a.N ∧ j.val < a.N) (dg : Std.Array U8 64#usize) :
    glaze_lasting_samples.setup.share.between p s (Array.make 2#usize [i, j]) dg ⦃ r => Gives r (between π (bytes dg.val) l i.val j.val) 0 ⦄ := by
  have pl : π.place = p.place.val := by rw [hp.1]
  unfold glaze_lasting_samples.setup.share.between between
  step as ⟨x, hx⟩
  obtain rfl : x = i := by simpa using hx
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun o : Usize => o.val = if x.val = π.place then j.val else x.val) ?_ fun o ho => ?_
  · have := flag (x = p.place)
    generalize UScalar.cast_fromBool .Usize _ = u at this
    step as ⟨o, ho⟩
    · split at this <;> simp [this]
    · by_cases c : x = p.place
      · rw [if_pos (by rw [pl, c])]; rw [if_pos c] at this; simp [ho, this]
      · rw [if_neg (by rw [pl]; scalar_tac)]; rw [if_neg c] at this; simp [ho, this]
  refine spec_mono (L.stream o _ _ hp hl ⟨by simp, by simp⟩ (by rw [hs, List.length_range, ho]; split <;> omega)) fun r hr => ?_
  rw [← ho]; simpa [parts] using hr
theorem key_spec {d key} (hd : DrawsIs d key) (h : Usize) : Runs (glaze_lasting_samples.setup.share.key d h) (keyFor key h.val) fun r y => Holding r.val y ∧ y.length = 1080 := by
  unfold glaze_lasting_samples.setup.share.key keyFor
  refine Glaze.Runs.step (spec_mono size_val fun n e => ?_)
  have := L.uniform_p h n hd (spells "K" (by simp))
  rwa [e] at this
theorem cover_spec {f x} (v : Slice U64) (hv : Holding v.val x) (s) (hs : Gives s f 0) :
    Runs (glaze_lasting_samples.setup.share.cover v s) (drawsP f x.length) fun r y => Holding r.val (List.zipWith (· + ·) x y) ∧ y.length = x.length := by
  have lv := hv.size_eq
  unfold glaze_lasting_samples.setup.share.cover glaze_lasting_samples.setup.share.cover_loop drawsP
  rw [show x.length = v.len.val by simp [lv]]
  refine runs_map ?_
  refine Glaze.Runs.draws_loop _ _ (fun xs j (t : Slice U64 × _) => Gives t.2 f j ∧ t.1.val.length = x.length ∧
    ∀ i < x.length, Word t.1.val[i]! (if i < xs.length then x[i]! + xs[i]! else x[i]!)) _ _ _ _ ⟨hs, lv, fun i hi => by simpa using word_at hv (lv ▸ hi)⟩ ?_ ?_
  · rintro k it it' ⟨u, s⟩ xs j hk e lx ⟨h1, h2, h3⟩
    have hk : k.val < x.length := by simpa [lv] using hk
    dsimp only at h1 h2 h3
    simp only [glaze_lasting_samples.setup.share.cover_loop.body, e, bind_tc_ok]
    apply Glaze.Runs.step
    step as ⟨w, hw⟩
    have h4 := h3 _ hk
    rw [if_neg (by omega), getElem!_pos _ _ (by omega), ← hw] at h4
    rw [← Option.map_id' (x := Glaze.Argument.sample f j)]
    refine Glaze.Runs.map (L.draw_p s h1) fun ⟨z, s'⟩ q _ ⟨g1, g2⟩ => ?_
    dsimp only at g1 g2 ⊢
    step with fp_add h4 g1 as ⟨t, ht⟩
    step as ⟨u', hu⟩
    refine ⟨_, rfl, g2, by rw [hu]; simpa using h2, fun i hi => ?_⟩
    rw [hu, Slice.set_val_eq, set_get _ _ _ _ (by omega), List.length_append, List.length_singleton]
    split <;> rename_i c
    · rw [c, if_pos (by omega), ← lx]; simpa [lx] using ht
    · have := h3 i hi
      by_cases d : i < xs.length
      · rw [if_pos d] at this; rw [if_pos (by omega), getElem!_pos (xs ++ _) i (by simp; omega), List.getElem_append_left d, ← getElem!_pos xs i d]; exact this
      · rw [if_neg d] at this; rwa [if_neg (by omega)]
  · rintro it it' ⟨u, s⟩ xs j e lx ⟨-, h2, h3⟩
    have lx' : xs.length = x.length := by simpa [lv] using lx
    simp only [glaze_lasting_samples.setup.share.cover_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holding_at (by simp [h2, lx']) fun i hi => ?_, lx⟩
    have hi : i < x.length := h2 ▸ hi
    have := h3 i hi
    rw [if_pos (by omega)] at this
    rw [getElem!_pos (List.zipWith ..) i (by simp; omega), List.getElem_zipWith, ← getElem!_pos x i, ← getElem!_pos xs i]; exact this
theorem uncover_spec {f x} (v : Slice U64) (hv : Holding v.val x) (s) (hs : Gives s f 0) :
    Runs (glaze_lasting_samples.setup.share.uncover v s) (drawsP f x.length) fun r y => Holding r.val (List.zipWith (· - ·) x y) ∧ y.length = x.length := by
  have lv := hv.size_eq
  unfold glaze_lasting_samples.setup.share.uncover glaze_lasting_samples.setup.share.uncover_loop drawsP
  rw [show x.length = v.len.val by simp [lv]]
  refine runs_map ?_
  refine Glaze.Runs.draws_loop _ _ (fun xs j (t : Slice U64 × _) => Gives t.2 f j ∧ t.1.val.length = x.length ∧
    ∀ i < x.length, Word t.1.val[i]! (if i < xs.length then x[i]! - xs[i]! else x[i]!)) _ _ _ _ ⟨hs, lv, fun i hi => by simpa using word_at hv (lv ▸ hi)⟩ ?_ ?_
  · rintro k it it' ⟨u, s⟩ xs j hk e lx ⟨h1, h2, h3⟩
    have hk : k.val < x.length := by simpa [lv] using hk
    dsimp only at h1 h2 h3
    simp only [glaze_lasting_samples.setup.share.uncover_loop.body, e, bind_tc_ok]
    apply Glaze.Runs.step
    step as ⟨w, hw⟩
    have h4 := h3 _ hk
    rw [if_neg (by omega), getElem!_pos _ _ (by omega), ← hw] at h4
    rw [← Option.map_id' (x := Glaze.Argument.sample f j)]
    refine Glaze.Runs.map (L.draw_p s h1) fun ⟨z, s'⟩ q _ ⟨g1, g2⟩ => ?_
    dsimp only at g1 g2 ⊢
    step with fp_sub h4 g1 as ⟨t, ht⟩
    step as ⟨u', hu⟩
    refine ⟨_, rfl, g2, by rw [hu]; simpa using h2, fun i hi => ?_⟩
    rw [hu, Slice.set_val_eq, set_get _ _ _ _ (by omega), List.length_append, List.length_singleton]
    split <;> rename_i c
    · rw [c, if_pos (by omega), ← lx]; simpa [lx] using ht
    · have := h3 i hi
      by_cases d : i < xs.length
      · rw [if_pos d] at this; rw [if_pos (by omega), getElem!_pos (xs ++ _) i (by simp; omega), List.getElem_append_left d, ← getElem!_pos xs i d]; exact this
      · rw [if_neg d] at this; rwa [if_neg (by omega)]
  · rintro it it' ⟨u, s⟩ xs j e lx ⟨-, h2, h3⟩
    have lx' : xs.length = x.length := by simpa [lv] using lx
    simp only [glaze_lasting_samples.setup.share.uncover_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holding_at (by simp [h2, lx']) fun i hi => ?_, lx⟩
    have hi : i < x.length := h2 ▸ hi
    have := h3 i hi
    rw [if_pos (by omega)] at this
    rw [getElem!_pos (List.zipWith ..) i (by simp; omega), List.getElem_zipWith, ← getElem!_pos x i, ← getElem!_pos xs i]; exact this
end

variable [A : Arith.Laws]
theorem zeros_z (n : Usize) : alloc.vec.from_elem zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO n ⦃ v => AreZ v.val (.replicate n.val 0) ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n (by simp [zq.Zq.Insts.CoreCloneClone.clone])) fun v ⟨e, _⟩ => e ▸ AreZ.replicate isZ_zero _
theorem drawn_spec {f} (s) (hs : Gives s f 0) (n : Usize) : Runs (glaze_lasting_samples.setup.share.drawn s n) (drawsQ f n.val) fun r y => AreZ r.val y ∧ y.length = n.val := by
  unfold glaze_lasting_samples.setup.share.drawn drawsQ
  apply Glaze.Runs.step
  step with zeros_z n as ⟨v, hv⟩
  have lv : v.val.length = n.val := by simpa using hv.length
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  have := A.fill s v.slice hs
  rw [show v.slice.length = n.val from lv] at this
  exact Glaze.Runs.map this fun ⟨_, u⟩ y e h => (spec_ok _).2 ⟨h.1, Glaze.draws_length e⟩
theorem take_at_spec {S V pos} (s : Slice zq.Zq) (p : Slice U32) (v : Slice zq.Zq) (hs : AreZ s.val S) (hp : nats p.val = pos) (hv : AreZ v.val V)
    (h : V.length ≤ pos.length ∧ ∀ x ∈ pos, x < S.length) : glaze_lasting_samples.setup.share.take_at s p v ⦃ r => AreZ r.val (addAt S pos (V.map (-·))) ⦄ := by
  have lv := hv.length
  have lp : p.val.length = pos.length := by rw [← hp, nats, List.length_map]
  unfold glaze_lasting_samples.setup.share.take_at glaze_lasting_samples.setup.share.take_at_loop
  refine index_loop _ (fun i (x : Slice zq.Zq) => AreZ x.val (addUpto S pos (V.map (-·)) i)) _ _ _ _ (by simp) (by simpa [addUpto] using hs) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < V.length := by simpa [lv] using hi
    obtain ⟨h1, h2⟩ := h
    have lx := hx.length.trans (addUpto_length ..)
    have at' : p.val[i.val].val = pos[i.val] := by subst hp; simp [nats]
    have := h2 _ (List.getElem_mem (show i.val < _ by omega))
    simp only [glaze_lasting_samples.setup.share.take_at_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨j, hj⟩
    have cj : (UScalar.cast .Usize j).val = pos[i.val] := by rw [← at', ← hj]; scalar_tac
    step as ⟨z, back, hz, hb⟩
    step as ⟨y, hy⟩
    refine spec_bind (Arith.Laws.sub_assign (hz ▸ hx.get (by omega)) (hy ▸ hv.get (by omega))) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [addUpto_succ _ _ _ (by simpa using hi) (by omega), hb, ← cj, getElem!_pos (V.map _) _ (by simpa using hi), List.getElem_map, ← sub_eq_add_neg,
      ← getElem!_pos V _ hi]
    simpa using hx.set hu _
  · intro it it' x e hx
    simp only [glaze_lasting_samples.setup.share.take_at_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨x, rfl, by rwa [addUpto_all _ _ _ (by simp [lv])] at hx⟩
theorem add_all_spec {S V} (s v : Slice zq.Zq) (hs : AreZ s.val S) (hv : AreZ v.val V) (h : V.length ≤ S.length) :
    glaze_lasting_samples.setup.share.add_all s v ⦃ r => AreZ r.val (addAt S (List.range V.length) V) ⦄ := by
  have lv := hv.length
  unfold glaze_lasting_samples.setup.share.add_all glaze_lasting_samples.setup.share.add_all_loop
  refine index_loop _ (fun i (x : Slice zq.Zq) => AreZ x.val (addUpto S (List.range V.length) V i)) _ _ _ _ (by simp) (by simpa [addUpto] using hs) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < V.length := by simpa [lv] using hi
    have lx := hx.length.trans (addUpto_length ..)
    simp only [glaze_lasting_samples.setup.share.add_all_loop.body, e, bind_tc_ok]
    step as ⟨z, back, hz, hb⟩
    step as ⟨y, hy⟩
    refine spec_bind (Arith.Laws.add_assign (hz ▸ hx.get (by omega)) (hy ▸ hv.get (by omega))) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [addUpto_succ _ _ _ hi (by simpa using hi), hb, List.getElem_range]; simpa using hx.set hu _
  · intro it it' x e hx
    simp only [glaze_lasting_samples.setup.share.add_all_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨x, rfl, by rwa [addUpto_all _ _ _ (by simp [lv])] at hx⟩
omit A in
theorem addAt_range (S V : List ZQ) (h : V.length = S.length) : addAt S (List.range V.length) V = List.zipWith (· + ·) S V := by
  have key : ∀ i ≤ V.length, ∀ k, (addUpto S (List.range V.length) V i)[k]! = if k < i then S[k]! + V[k]! else S[k]! := by
    intro i
    induction i with
    | zero => intro _ k; simp [addUpto]
    | succ i ih =>
      intro hi k
      rw [addUpto_succ _ _ _ hi (by simpa using hi), List.getElem_range, set_get _ _ _ _ (by rw [addUpto_length]; omega), ih (by omega), ih (by omega), if_neg (lt_irrefl i)]
      split <;> rename_i c
      · rw [c, if_pos (by omega)]
      · exact if_congr (by omega) rfl rfl
  refine List.ext_getElem (by simp [addAt_length, h]) fun k h1 h2 => ?_
  have hk : k < V.length := by rw [addAt_length] at h1; omega
  rw [← getElem!_pos _ k h1, ← addUpto_all _ _ _ le_rfl, key _ le_rfl, if_pos hk, List.getElem_zipWith, getElem!_pos S k, getElem!_pos V k]
theorem weight_spec {pts : List ℕ} (p : Slice I64) (hp : p.val.map (·.val) = pts.map Nat.cast) (small : ∀ y ∈ pts, y ≤ 64) (k : Usize) (hk : k.val < pts.length)
    (x : I64) {y : ℕ} (hx : x.val = y ∧ y ≤ 64) : glaze_lasting_samples.setup.share.weight p k x ⦃ r => IsZ r (weight pts k.val y) ⦄ := by
  have lp : p.val.length = pts.length := by simpa using congrArg List.length hp
  have at' (i : ℕ) (hi : i < pts.length) : (p.val[i]'(lp ▸ hi)).val = pts[i]! ∧ pts[i]! ≤ 64 :=
    ⟨by
      have := congrArg (·[i]?) hp
      rw [getElem!_pos pts i hi]; simpa [hi, lp] using this, getElem!_pos pts i hi ▸ small _ (List.getElem_mem hi)⟩
  have ex (f : ℕ → ZQ) (n) : ∏ l ∈ (range n).erase k.val, f l = ∏ l ∈ range n, if l ≠ k.val then f l else 1 := by rw [← Finset.filter_ne', Finset.prod_filter]
  unfold glaze_lasting_samples.setup.share.weight weight glaze_lasting_samples.setup.share.weight_loop
  rw [ex, ex]
  refine spec_bind (index_loop _ (fun i (s : zq.Zq × zq.Zq) => IsZ s.1 (∏ l ∈ range i, if l ≠ k.val then (y : ZQ) - pts[l]! else 1) ∧
    IsZ s.2 (∏ l ∈ range i, if l ≠ k.val then (pts[k.val]! : ZQ) - pts[l]! else 1)) (fun s => IsZ s.1 (∏ l ∈ range pts.length, if l ≠ k.val then (y : ZQ) - pts[l]! else 1) ∧
    IsZ s.2 (∏ l ∈ range pts.length, if l ≠ k.val then (pts[k.val]! : ZQ) - pts[l]! else 1)) _ _ _ (by simp) ⟨isZ_one, isZ_one⟩ ?_ ?_) fun ⟨u, v⟩ ⟨h1, h2⟩ => ?_
  · rintro l it it' ⟨u, v⟩ hl e ⟨h1, h2⟩
    have hl : l.val < pts.length := by simpa [lp] using hl
    obtain ⟨a1, a2⟩ := at' _ hl; obtain ⟨b1, b2⟩ := at' _ hk
    simp only [glaze_lasting_samples.setup.share.weight_loop.body, e, bind_tc_ok, Finset.prod_range_succ]
    show WP.spec (if _ then _ else _) _
    by_cases c : l.val = k.val
    · rw [if_neg (by scalar_tac), if_neg (not_not.2 c), if_neg (not_not.2 c), mul_one, mul_one]; exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
    rw [if_pos (by scalar_tac), if_pos c, if_pos c]
    step as ⟨i, hi⟩; step as ⟨i1, e1⟩; step as ⟨z, hz⟩
    step with A.mul h1 hz as ⟨u', hu⟩
    step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨z1, hz1⟩
    step with A.mul h2 hz1 as ⟨v', hv⟩
    exact ⟨_, rfl, hu.congr (by rw [e1, hi, a1, hx.1]; simp), hv.congr (by rw [e4, e2, e3, a1, b1]; simp)⟩
  · rintro it it' ⟨u, v⟩ e h
    simp only [glaze_lasting_samples.setup.share.weight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [Slice.len_val, Slice.length, lp] using h⟩
  · step with A.inverse h2 as ⟨z, hz⟩
    exact spec_mono (A.mul h1 hz) fun r hr => hr.congr (div_eq_mul_inv ..).symm
theorem through_spec (known w : Slice zq.Zq) (x : Usize) (hx : x.val < 64) (κ ω : ℕ → ZQ) (hl : w.val.length ≤ 32 ∧ w.val.length * 64 ≤ known.val.length)
    (hk : ∀ k < w.val.length, IsZ known.val[k * 64 + x.val]! (κ k) ∧ IsZ w.val[k]! (ω k)) :
    glaze_lasting_samples.setup.share.through known x w ⦃ r => IsZ r (∑ k ∈ range w.val.length, κ k * ω k) ⦄ := by
  have := big32; have b : glaze_lasting_samples.setup.share.BATCH.val = 64 := by simp [glaze_lasting_samples.setup.share.BATCH]
  unfold glaze_lasting_samples.setup.share.through glaze_lasting_samples.setup.share.through_loop
  refine spec_bind (index_loop _ (fun i s => IsSum i s (∑ k ∈ range i, κ k * ω k)) (fun s => IsSum w.val.length s (∑ k ∈ range w.val.length, κ k * ω k))
    _ _ _ (by simp) (by simpa using A.sum_zero) ?_ ?_) fun s hs => A.reduce hs (by omega)
  · intro k it it' s hk' e h
    have hk' : k.val < w.val.length := by simpa using hk'
    obtain ⟨h1, h2⟩ := hk _ hk'
    simp only [glaze_lasting_samples.setup.share.through_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩; step as ⟨j, hj⟩
    rw [b] at hi
    step as ⟨z, hz⟩; step as ⟨z1, hz1⟩
    rw [← hi, ← hj, getElem!_pos _ _ (by omega), ← hz] at h1
    rw [getElem!_pos w.val _ hk', ← hz1] at h2
    step with A.add_product h h1 h2 (by omega) as ⟨t, ht⟩
    exact ⟨_, rfl, by rwa [Finset.sum_range_succ]⟩
  · intro it it' s e h
    simp only [glaze_lasting_samples.setup.share.through_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.GlazeSamples.Share.Own
