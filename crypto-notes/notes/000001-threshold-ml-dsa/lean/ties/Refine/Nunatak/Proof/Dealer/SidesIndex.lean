import Refine.Nunatak.Proof.Dealer.Defs
import Refine.Nunatak.Proof.Pieces
import Refine.Nunatak.Proof.AdderSteps
import Refine.Nunatak.Proof.ValuesBase
import Refine.Nunatak.Proof.Wipe
/-! # The indices of the pieces of a batch -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt maskAt prodAt)
open nunatak.adder (Planes Draw Shares)

/-- Blocks of m words, one after another: word c is F (c / m) (c % m). -/
def Blocks (l : List U32) (m i : ℕ) (F : ℕ → ℕ → ℕ) : Prop := l.length = m * i ∧ ∀ c < m * i, (l[c]!).val = F (c / m) (c % m)
theorem Blocks.push {l v : List U32} {m i F} (h : Blocks l m i F) (hv : v.length = m) (e : ∀ c < m, (v[c]!).val = F i c) :
    Blocks (l ++ v) m (i + 1) F := by
  refine ⟨by rw [List.length_append, h.1, hv, mul_add, mul_one], fun c hc => ?_⟩
  rw [mul_add, mul_one] at hc
  by_cases x : c < m * i
  · rw [← h.2 c x, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ x), ← List.getElem!_eq_getElem?_getD]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt x)
    have hd : d < m := by omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [h.1]; omega), ← List.getElem!_eq_getElem?_getD,
      h.1, Nat.add_sub_cancel_left, e d hd, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hd, add_zero]
theorem cast32 (j : Usize) (h : j.val < 2 ^ 32) : Std.lift (UScalar.cast .U32 j) ⦃ i => i.val = j.val ⦄ :=
  (spec_ok _).2 (by simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h)
theorem toCap_val {j : ℕ} (h : j < 64) : (toCap j).val = j := Nat.mod_eq_of_lt h
theorem plus_one_spec (v : Slice U32) (side : nunatak.adder.Side) (h : ∀ c < v.val.length, (v.val[c]!).val < 2 ^ 31) :
    nunatak.engine.plus_one v side ⦃ u => u.val.length = v.val.length ∧
      ∀ c < v.val.length, (u.val[c]!).val = ((v.val[c]!).val + 1) % 2 ^ (shape side).n ⦄ := by
  have b := shape_bounds side
  unfold nunatak.engine.plus_one nunatak.engine.plus_one_loop
  step with width_shape as ⟨w, ew⟩
  have hw : w.val < 32 := by cases side <;> simp [shape] at ew <;> omega
  step as ⟨a, ea⟩
  have ea' : a.val = 2 ^ w.val := by
    rw [ea, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hw)
  step as ⟨m, em⟩
  · rw [ea']; exact Nat.one_le_two_pow
  refine index_loop (fun y : Span × Slice U32 => nunatak.engine.plus_one_loop.body m y.1 y.2)
    (fun i u => u.val.length = v.val.length ∧ ∀ c < v.val.length,
      (u.val[c]!).val = if c < i then ((v.val[c]!).val + 1) % 2 ^ (shape side).n else (v.val[c]!).val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' u hi en ⟨lu, hu⟩
    have hi' : i.val < v.val.length := by simpa using hi
    simp only [nunatak.engine.plus_one_loop.body, en, bind_tc_ok]
    step as ⟨x, ex⟩
    have ex' : x.val = (v.val[i.val]!).val := by
      have := hu i.val hi'; rw [if_neg (lt_irrefl _), getElem!_pos u.val i.val (by omega)] at this; rw [ex, this]
    have := h i.val hi'
    step as ⟨y, ey⟩
    have ey' : y.val = x.val + 1 := by
      rw [ey, core.num.U32.wrapping_add_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; scalar_tac)
    simp only [Std.lift, bind_tc_ok]
    step as ⟨z, ez⟩
    refine ⟨_, rfl, by simp [ez, lu], fun c hc => ?_⟩
    rw [ez, Slice.set_val_eq, set_at _ _ _ _ (by omega)]
    by_cases e : c = i.val
    · subst e
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), UScalar.val_and, em, ea', Nat.and_two_pow_sub_one_eq_mod, ey', ex', ew]
    · rw [if_neg e, hu c hc]; congr 1; exact propext (by omega)
  · rintro it it' u en ⟨lu, hu⟩
    simp only [nunatak.engine.plus_one_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, lu, fun c hc => by rw [hu c hc, if_pos (by simpa using hc)]⟩

variable [nunatak.Ext] {k : Arr 32#usize} {sid : Arr 64#usize} {s : Sid} {seed : Seeds} {r : nunatak.engine.Plan} {p : Plan}
  {A : Mat}
theorem nonce_expand {key} (h : Seeded key seed) (hk : bytes k.val = key) (hs : bytes sid.val = b64Bytes s) (n : U32)
    (j : Fin Engine.cap) (e : n.val = j.val) :
    nunatak.pieces.NoncePiece.expand k sid n ⦃ x => IsNonce x ((seed s).nonce j) ⦄ := by
  unfold nunatak.pieces.NoncePiece.expand
  step with h.nonce k sid n s j hk hs e as ⟨y, d, hy⟩
  exact hy
theorem attempt_expand (K : Keyed k sid s seed) (n : U32) (j : Fin Engine.cap) (e : n.val = j.val) :
    nunatak.pieces.AttemptPiece.expand k sid n ⦃ x => IsAttempt x ((seed s).attempt j) ⦄ := by
  unfold nunatak.pieces.AttemptPiece.expand
  step with K.seed.attempt k sid n s j rfl K.named e as ⟨a, b, c, hy⟩
  exact hy
omit [nunatak.Ext] in
theorem IsPlan.lengths (h : IsPlan r p) : r.old.val.length = p.old.length ∧ r.attempts.val.length = p.attempts.length :=
  ⟨by simpa using congrArg List.length h.old, by simpa [nats] using congrArg List.length h.attempts⟩
omit [nunatak.Ext] in
theorem IsPlan.place (h : IsPlan r p) {t : ℕ} (ht : t < p.attempts.length) : (r.attempts.val[t]!).val = p.placeOf t := by
  have l := h.lengths.2
  rw [Plan.placeOf, ← h.attempts, getElem!_pos _ _ (by omega)]
  simp [nats, l, ht]
omit [nunatak.Ext] in
theorem placeOf_lt (ok : p.Ok) {t : ℕ} (ht : t < p.attempts.length) : p.placeOf t < p.nonces :=
  ok.2.2.2.2.1 _ (by simp [Plan.placeOf, ht])
theorem nonce_piece_spec (K : Keyed k sid s seed) (h : IsPlan r p) (ok : p.Ok) (j : Usize) (hj : j.val < p.nonces) :
    nunatak.engine.nonce_piece k sid r j ⦃ x => IsNonce x (noncePiece seed s p j.val) ⦄ := by
  have f : p.fresh ≤ 64 := ok.1
  have e := h.fresh
  unfold nunatak.engine.nonce_piece noncePiece Plan.oldAt
  split
  · rename_i lt
    have lt' : j.val < p.fresh := by rw [← e]; exact lt
    step with cast32 j (by omega) as ⟨i, ei⟩
    rw [if_pos lt']
    exact nonce_expand K.seed rfl K.named i _ (by rw [ei, toCap_val (by omega)])
  · rename_i lt
    have lt' : ¬ j.val < p.fresh := by rw [← e]; exact lt
    have l := h.lengths.1
    unfold Plan.nonces at hj
    step as ⟨i, ei⟩
    have hi : i.val < r.old.val.length := by omega
    step as ⟨o, eo⟩
    have := congrArg (·[i.val]?) h.old
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (l ▸ hi), Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at this
    rw [if_neg lt', ← e, ← ei, List.getElem?_eq_getElem (l ▸ hi)]
    exact nonce_expand K.seed rfl (by rw [eo]; exact this.1) _ _ (by rw [eo]; exact this.2)
omit [nunatak.Ext] in
theorem index_lt {a b : ℕ} [NeZero (a * q)] (x : ZMod (a * q)) : index a b x < a * 2 ^ b := by
  have := ZMod.val_lt x
  have hq : 0 < q := by norm_num
  rw [index, Nat.div_lt_iff_lt_mul hq]
  have : 0 < 2 ^ b := by positivity
  nlinarith
omit [nunatak.Ext] in
/-- The blocks, with one added or not, as planes. -/
theorem slice_blocks (side : nunatak.adder.Side) (all : alloc.vec.Vec U32) (common : Bool) {m i words : ℕ} {F : ℕ → ℕ → ℕ}
    (h : Blocks all.val m i F) (hw : m * i = 64 * words) (cap : words < 2 ^ 20) (small : ∀ a b, F a b < 2 ^ 31) :
    (do let all1 ← (if common = true then do
          let (s, back) ← Std.lift (alloc.vec.Vec.deref_mut all)
          let s1 ← nunatak.engine.plus_one s side
          ok (back s1) else ok all)
        let i ← nunatak.adder.Side.width side
        let planes ← Planes.slice (alloc.vec.Vec.deref all1) i
        let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
          (nunatak.zeroize.Zeroize.Blanket nunatak.U32.Insts.ZeroizeDefaultIsZeroes) all1
        ok planes) ⦃ P =>
      Sliced P (shape side).n words fun c => F (c / m) (c % m) + common.toNat ⦄ := by
  have b := shape_bounds side
  have wide : (shape side).n ≤ 32 := by cases side <;> simp [shape]
  cases common
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    step with width_shape as ⟨w, ew⟩
    step with planes_slice_spec _ w words (by rw [deref_val]; exact h.1.trans hw) cap (by omega) as ⟨P, hP⟩
    step
    rw [ew, deref_val] at hP
    exact ⟨hP.1, fun j hj c hc => by rw [hP.2 j hj c hc]; exact congrArg (bit · j) (h.2 c (hw ▸ hc))⟩
  · simp only [if_true, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, bind_assoc_eq]
    step with plus_one_spec _ side (fun c hc => by
      have := h.2 c (h.1 ▸ hc); exact this ▸ small _ _) as ⟨u, lu, hu⟩
    step with width_shape as ⟨w, ew⟩
    have lu' : u.val.length = 64 * words := lu.trans (h.1.trans hw)
    step with planes_slice_spec _ w words (by rw [deref_val]; exact lu') cap (by omega) as ⟨P, hP⟩
    step
    rw [ew, deref_val] at hP
    refine sliced_mod ⟨hP.1, fun j hj c hc => ?_⟩
    rw [hP.2 j hj c hc]
    exact congrArg (bit · j) ((hu c (by rw [← lu, lu']; exact hc)).trans (congrArg (fun x => (x + 1) % _) (h.2 c (hw ▸ hc))))
theorem nonce_indices_spec (K : Keyed k sid s seed) (h : IsPlan r p) (ok : p.Ok) (common : Bool) :
    nunatak.engine.nonce_indices k sid r common ⦃ P => Sliced P 19 (20 * p.fresh) fun c =>
      flat .nonce (fun i => nonceIndex ((seed s).nonce i)) c + common.toNat ⦄ := by
  have f : p.fresh ≤ 64 := ok.1
  have e := h.fresh
  let F (a b : ℕ) : ℕ := nonceIndex ((seed s).nonce (toCap a)) ⟨b % 1280, Nat.mod_lt _ (by norm_num)⟩
  have loop (cp) : nunatak.engine.nonce_indices_loop ⟨0#usize, r.fresh⟩ k sid (.with_capacity U32 cp) ⦃ all =>
      Blocks all.val 1280 p.fresh F ⦄ := by
    unfold nunatak.engine.nonce_indices_loop
    refine index_loop (fun y : Span × alloc.vec.Vec U32 => nunatak.engine.nonce_indices_loop.body k sid y.1 y.2)
      (fun i u => Blocks u.val 1280 i F) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' u hi en hu
      simp only [nunatak.engine.nonce_indices_loop.body, en, bind_tc_ok]
      step with cast32 i (by omega) as ⟨n, en'⟩
      step with nonce_expand K.seed rfl K.named n (toCap i.val) (by rw [en', toCap_val (by omega)]) as ⟨x, hx⟩
      step with indices_spec x _ hx as ⟨v, hv⟩
      obtain ⟨lv, hv⟩ := nats_iff.1 hv
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) u v.deref
        (by rw [hu.1, deref_val, lv]; scalar_tac) as ⟨w, ew⟩
      step
      exact ⟨_, rfl, ew ▸ deref_val v ▸ hu.push lv fun c hc => (hv ⟨c, hc⟩).trans (by simp only [F, nonceIndex, Nat.mod_eq_of_lt hc])⟩
    · rintro it it' u en hu
      simp only [nunatak.engine.nonce_indices_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, e ▸ hu⟩
  have ln := nonce_len_val
  unfold nunatak.engine.nonce_indices
  step as ⟨cp, _⟩
  step with loop cp as ⟨all, hall⟩
  refine spec_mono (slice_blocks .Nonce all common (words := 20 * p.fresh) hall (by ring) (by omega)
    fun a b => (index_lt _).trans (by norm_num)) fun P hP => ?_
  simpa only [F, flat, split, shape, Nat.mod_mod] using hP
theorem attempt_indices_spec (K : Keyed k sid s seed) (n : U32) (j : Fin Engine.cap) (e : n.val = j.val) (x : Slice U64) {X'}
    (hx : Below (16 * q) x.val X') (common : Bool) : nunatak.engine.attempt_indices k sid n x common ⦃ v => nats v.val =
      List.ofFn fun t => (index 16 14 (X' t) + 2 ^ 14 * ((if common then 0 else (seed s).eta j : Eta) t).val) % 2 ^ 18 ⦄ := by
  unfold nunatak.engine.attempt_indices nunatak.pieces.eta
  cases common
  · simp only [Bool.false_eq_true, if_false]
    step with K.seed.eta k sid n s j rfl K.named e as ⟨y, hy⟩
    step with commit_indices_spec x _ (some y.deref) _ hx (deref_val y ▸ hy :) as ⟨v, hv⟩
    step
    exact hv
  · exact commit_indices_spec x _ none 0 hx rfl
theorem commit_indices_all (K : Keyed k sid s seed) (h : IsPlan r p) (ok : p.Ok) {m} (hm : IsMat m A) (J : Piece)
    (g : Option (Slice (alloc.vec.Vec U8))) (G : ℕ → Vec 5 (ZMod 8)) (hJ : g.isSome = true ↔ J = 2)
    (hg : ∀ x ∈ g, ∀ j < p.nonces, ∃ y ∈ x.val[j]?, Below 8 y.val (G j)) :
    nunatak.engine.commit_indices k sid m r g ⦃ P => Sliced P 18 (24 * p.attempts.length) fun c => flat .commit (fun a =>
      commitIndex A J (G (p.placeOf a)) (noncePiece seed s p (p.placeOf a)) ((seed s).attempt a) ((seed s).eta a)) c +
        g.isSome.toNat ⦄ := by
  have f : p.attempts.length ≤ 64 := ok.2.2.1
  have e := h.lengths.2
  let F (a b : ℕ) : ℕ := commitIndex A J (G (p.placeOf (toCap a))) (noncePiece seed s p (p.placeOf (toCap a)))
    ((seed s).attempt (toCap a)) ((seed s).eta (toCap a)) ⟨b % 1536, Nat.mod_lt _ (by norm_num)⟩ % 2 ^ 18
  have loop (cp) : nunatak.engine.commit_indices_loop ⟨0#usize, r.attempts.len⟩ k sid m r.roles r.fresh r.old r.attempts g
      (.with_capacity U32 cp) ⦃ all => Blocks all.val 1536 p.attempts.length F ⦄ := by
    unfold nunatak.engine.commit_indices_loop
    refine index_loop (fun y : Span × alloc.vec.Vec U32 =>
        nunatak.engine.commit_indices_loop.body k sid m r.roles r.fresh r.old r.attempts g y.1 y.2)
      (fun i u => Blocks u.val 1536 i F) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' u hi en hu
      have hi' : i.val < p.attempts.length := by simpa [e] using hi
      have c : (toCap i.val).val = i.val := toCap_val (by omega)
      simp only [nunatak.engine.commit_indices_loop.body, en, bind_tc_ok]
      step with at_vecu r.attempts i (by omega) as ⟨j, ej⟩
      have ej' : j.val = p.placeOf i.val := ej ▸ h.place hi'
      have lj := placeOf_lt ok hi'
      step with nonce_piece_spec K h ok j (ej' ▸ lj) as ⟨x, hx⟩
      step with cast32 i (by omega) as ⟨n, en'⟩
      step with attempt_expand K n (toCap i.val) (by rw [en', c]) as ⟨d, hd⟩
      refine spec_bind (show _ ⦃ (o : Option (Slice U8)) => o.isSome = g.isSome ∧
        match o with | some y => J = 2 ∧ Below 8 y.val (G j.val) | none => J ≠ 2 ⦄ from ?_) fun o ⟨eo, ho⟩ => ?_
      · cases g with
        | none => exact (spec_ok _).2 ⟨rfl, fun x => by simpa using hJ.2 x⟩
        | some gs =>
          obtain ⟨y, hy, by8⟩ := hg gs rfl j.val (ej' ▸ lj)
          obtain ⟨ly, ey⟩ := List.getElem?_eq_some_iff.1 hy
          dsimp only
          step with at_vecu r.attempts i (by omega) as ⟨j', ej''⟩
          obtain rfl : j = j' := ej.trans ej''.symm
          step as ⟨y', ey'⟩
          obtain rfl : y' = y := ey'.trans ey
          simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice,
            core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
          exact (spec_ok _).2 ⟨rfl, hJ.1 rfl, by8⟩
      have hJ' : o.isSome = true ↔ J = 2 := eo ▸ hJ
      step with commitment_spec m A x _ d _ J (G j.val) o hm hx hd ho as ⟨w, hw⟩
      step with commit_x_spec w.deref d.dither2.deref o.isSome J _ _ (deref_val w ▸ hw) (deref_val d.dither2 ▸ hd.2.2) hJ'
        as ⟨z, hz⟩
      step with cast32 i (by omega) as ⟨n', en''⟩
      step with attempt_indices_spec K n' (toCap i.val) (by rw [en'', c]) z.deref (deref_val z ▸ hz) o.isSome as ⟨v, hv⟩
      obtain ⟨lv, hv⟩ := nats_iff.1 hv
      step with extend_spec' core.clone.CloneU32 (fun _ => rfl) u v.deref
        (by rw [hu.1, deref_val, lv]; scalar_tac) as ⟨w, ew⟩
      step; step; step
      refine ⟨_, rfl, ew ▸ deref_val v ▸ hu.push lv fun t ht => (hv ⟨t, ht⟩).trans ?_⟩
      simp only [F, commitIndex, commitPoint, Nat.mod_eq_of_lt ht, c, ← ej', hJ']
      split <;> simp
    · rintro it it' u en hu
      simp only [nunatak.engine.commit_indices_loop.body, en, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa [e] using hu⟩
  have ln := commit_len_val
  unfold nunatak.engine.commit_indices
  step as ⟨cp, _⟩
  step with loop cp as ⟨all, hall⟩
  refine spec_mono (slice_blocks .Commit all g.isSome (words := 24 * p.attempts.length) hall (by ring) (by omega)
    fun a b => (Nat.mod_lt _ (by norm_num)).trans (by norm_num)) fun P hP => ⟨hP.1, fun j hj c hc => ?_⟩
  rw [hP.2 j hj c hc, ← bit_mod _ hj, ← bit_mod (_ + _) hj]
  simp only [F, flat, split, shape, Nat.mod_mod, Nat.mod_add_mod]
theorem commit_indices_own (K : Keyed k sid s seed) (h : IsPlan r p) (ok : p.Ok) {m} (hm : IsMat m A) (J : Piece) (hJ : J ≠ 2) :
    nunatak.engine.commit_indices k sid m r none ⦃ P => Sliced P 18 (24 * p.attempts.length) (flat .commit fun a =>
      commitIndex A J 0 (noncePiece seed s p (p.placeOf a)) ((seed s).attempt a) ((seed s).eta a)) ⦄ :=
  commit_indices_all K h ok hm J none (fun _ => 0) (by simpa using hJ) (by simp)
theorem commit_indices_common (K : Keyed k sid s seed) (h : IsPlan r p) (ok : p.Ok) {m} (hm : IsMat m A)
    (g : Slice (alloc.vec.Vec U8)) (G : ℕ → Vec 5 (ZMod 8)) (hg : ∀ j < p.nonces, ∃ y ∈ g.val[j]?, Below 8 y.val (G j)) :
    nunatak.engine.commit_indices k sid m r (some g) ⦃ P => Sliced P 18 (24 * p.attempts.length) fun c => flat .commit (fun a =>
      commitIndex A 2 (G (p.placeOf a)) (noncePiece seed s p (p.placeOf a)) ((seed s).attempt a) ((seed s).eta a)) c + 1 ⦄ :=
  commit_indices_all K h ok hm 2 (some g) G (by simp) (by intro x hx; cases hx; exact hg)

end Refine.Nunatak.Engine
