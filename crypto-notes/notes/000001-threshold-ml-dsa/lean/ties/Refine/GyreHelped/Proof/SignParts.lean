import Refine.GyreHelped.Proof.Links
import Refine.GyreHelped.Proof.Key
/-! # The signer's lists and pads -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

/-- The `n` words of `l` hold `f 0, f 1, …`. -/
def Upto (l : List U32) (n : ℕ) (f : ℕ → Fq) : Prop := l.length = n ∧ ∀ j < n, Is l[j]! (f j)
theorem upto_iff {l n f} : Upto l n f ↔ Holds l ((List.range n).map f) := by
  rw [holds_iff]; simp [Upto]
theorem Holds.upto {l x} (h : Holds l x) : Upto l x.length fun j => x.getD j 0 :=
  ⟨h.length, fun j hj => by simp only [List.getD_eq_getElem _ _ hj]; exact h.get hj⟩
theorem Upto.set {l : List U32} {n i : ℕ} {f g : ℕ → Fq} {a} (h : Upto l n fun j => if j < i then g j else f j) (hi : i < n)
    (ha : Is a (g i)) : Upto (l.set i a) n fun j => if j < i + 1 then g j else f j := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  have := h.2 j hj
  have hl := h.1
  by_cases e : j = i
  · subst e; simpa [hl, hj] using ha
  · have : (l.set i a)[j]! = l[j]! := by simp_lists
    rw [this]
    convert h.2 j hj using 1
    simp only [show j < i + 1 ↔ j < i by omega]

variable {N : ℕ}
theorem signers_get {v : List U32} {S : List (Fin N)} (h : nats v = S.map Fin.val) :
    v.length = S.length ∧ ∀ i (hi : i < S.length), v[i]!.val = S[i].val := by
  have hl : v.length = S.length := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  simpa [nats, hi, hl, List.getElem?_eq_getElem] using this
theorem idxOf_signers {v : List U32} {S : List (Fin N)} (h : nats v = S.map Fin.val) (a : U32) (j : Fin N) (e : a.val = j) :
    v.idxOf a = S.idxOf j := by
  induction v generalizing S with
  | nil => cases S <;> simp_all [nats]
  | cons x v ih =>
    cases S with
    | nil => simp [nats] at h
    | cons y S =>
      simp only [nats, List.map_cons, List.cons.injEq] at h
      have : (x == a) = (y == j) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
        exact ⟨fun t => Fin.ext (by rw [← h.1, t, e]), fun t => by scalar_tac⟩
      simp only [List.idxOf_cons, this, ih h.2]

theorem weight_of_spec {S : List (Fin N)} (hN : N ≤ 1024) (v : Slice U32) (i : Usize) (hv : nats v.val = S.map Fin.val)
    (nd : S.Nodup) (hi : i.val < S.length) : sign.weight_of v i ⦃ r => Is r (Layer.weight S.toFinset S[i.val]) ⦄ := by
  obtain ⟨hl, hg⟩ := signers_get hv
  unfold sign.weight_of sign.weight_of_loop
  have hS : S.length ≤ 1024 := (by simpa using nd.length_le_card : S.length ≤ N).trans hN
  have big := usize_big
  simp only
  have : loop (fun (x : core.ops.range.Range Usize × alloc.vec.Vec U32) => sign.weight_of_loop.body v x.1 x.2)
      (⟨0#usize, v.len⟩, alloc.vec.Vec.with_capacity U32 v.len) ⦃ r => Holds r.val (S.map Layer.point) ⦄ := by
    refine index_loop _ (fun k x => Holds x.val ((S.take k).map Layer.point)) _ _ _ _ (by simp) (by simp [Holds, nats]) ?_ ?_
    · intro k it it' x hk e h
      have hk : k.val < S.length := by simpa [hl] using hk
      simp only [sign.weight_of_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have hb' : b.val = S[k.val].val := by rw [← hg _ hk, hb, ha]; simp_lists; scalar_tac
      step with point_spec b (by have := S[k.val].2; omega) as ⟨c, hc⟩
      have := h.length
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [hy, List.take_add_one, List.getElem?_eq_getElem hk, List.map_append]
      exact h.push (by rw [hb'] at hc; exact hc)
    · intro it it' x e h
      simp only [sign.weight_of_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa [hl] using h⟩
  step with this as ⟨nodes, hn⟩
  step as ⟨s, hs⟩
  have h0 : Holds s.val [0] := by rw [hs]; rfl
  have ne (j : Fin N) : Layer.point j ≠ 0 := by
    have := j.2
    rw [Layer.point, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by unfold q; omega)
  step with weights_spec nodes.deref s (by simpa using hn) h0 (by simpa using fun j _ => ne j) as ⟨w, hw⟩
  obtain ⟨row, e, hrow⟩ : ∃ row, w.val = [row] ∧ Holds row.val _ := by
    obtain ⟨row, u, h1, h2, e⟩ := List.forall₂_cons_right_iff.1 hw
    exact ⟨row, by rw [e, List.forall₂_nil_right_iff.1 h2], h1⟩
  step as ⟨r, hr⟩
  have hr' : r = row := by rw [hr]; simp [e]
  subst hr'
  have hlen : r.val.length = S.length := by simpa using hrow.length
  step as ⟨x, hx⟩
  have := hrow.ofFn_get ⟨i.val, by simpa using hi⟩
  have ex : x = r.val[i.val]! := by rw [hx, getElem!_pos r.val i.val (by omega)]
  rw [ex]
  convert this using 1
  rw [Layer.weight]
  symm
  refine prod_bij (fun j _ => S[j.val]'(by simpa using j.2)) ?_ ?_ ?_ ?_
  · intro j hj
    have : j.val ≠ i.val := fun t => (mem_erase.1 hj).1 (Fin.ext t)
    simp [nd.getElem_inj_iff, this]
  · intro a _ b _ t
    exact Fin.ext (nd.getElem_inj_iff.1 t)
  · intro b hb
    obtain ⟨hne, hm⟩ := mem_erase.1 hb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hm)
    exact ⟨⟨j, by simpa using hj⟩, by simpa [Fin.ext_iff] using fun t : j = i.val => hne (by simp [t]), rfl⟩
  · intro j _
    simp only [Fin.getElem_fin, List.getElem_map, zero_sub]
    rw [← neg_sub (Layer.point S[j.val]), inv_neg, neg_mul_neg]

/-! ## The list of attempts -/

theorem take_loop_spec [Wide] (v : alloc.vec.Vec sign.Attempt) (sh : alloc.vec.Vec hand_off.Share) (n : Usize) (hn : n.val = sh.val.length)
    (h : v.val.length + sh.val.length < 2 ^ 60) : sign.Signer.take_loop ⟨0#usize, n⟩ v sh ⦃ r =>
      ∃ l, r.val = v.val ++ l ∧ l.map (·.share) = sh.val.reverse ∧ ∀ a ∈ l, a.stage = .Held ⦄ := by
  unfold sign.Signer.take_loop
  have wide := Wide.max
  refine index_loop _ (fun k x => x.2.val = sh.val.take (n.val - k) ∧ ∃ l, x.1.val = v.val ++ l ∧
    l.map (·.share) = (sh.val.drop (n.val - k)).reverse ∧ ∀ a ∈ l, a.stage = .Held) _ _ _ _ (by simp) (by simp [hn]) ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk e ⟨h1, l, h2, h3, h4⟩
    simp only [sign.Signer.take_loop.body, e, bind_tc_ok]
    simp only at h1 h2
    step as ⟨o, z, ho, hz⟩
    obtain ⟨m, hm⟩ : ∃ m, n.val - k.val = m + 1 := ⟨n.val - k.val - 1, by omega⟩
    have hm' : m < sh.val.length := by omega
    have hm2 : n.val - (k.val + 1) = m := by omega
    rw [hm, List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some] at h1
    have ho' : o = some sh.val[m] := by rw [ho, h1, List.getLast?_concat]
    subst ho'
    have hl : l.length = sh.val.length - (m + 1) := by simpa [hm] using congrArg List.length h3
    simp only
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by rw [hz, h1, hm2, List.dropLast_concat], l ++ [_], by rw [hw, h2, List.append_assoc], ?_, by simpa [or_imp, forall_and] using h4⟩
    rw [hm2, List.map_append, h3, hm, List.drop_eq_getElem_cons hm', List.reverse_cons]; rfl
  · rintro it it' ⟨x, y⟩ e ⟨_, l, h2, h3, h4⟩
    simp only [sign.Signer.take_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, h2, by simpa using h3, h4⟩

theorem find_spec (x : sign.Signer) (l g s) : x.find l g s ⦃ r =>
    r.val = x.attempts.val.findIdx fun a => a.share.label = l ∧ a.share.group = g ∧ a.share.lane = s ⦄ := by
  unfold sign.Signer.find sign.Signer.find_loop
  set p : sign.Attempt → Bool := fun a => decide (a.share.label = l ∧ a.share.group = g ∧ a.share.lane = s) with hp
  refine index_loop _ (fun k r => r.val = if x.attempts.val.findIdx p < k then x.attempts.val.findIdx p else x.attempts.val.length)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e h
    have hk : k.val < x.attempts.val.length := by simpa using hk
    simp only [sign.Signer.find_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have key : p x.attempts.val[k.val] = true → ¬ x.attempts.val.findIdx p < k.val → x.attempts.val.findIdx p = k.val := fun t u =>
      le_antisymm (by by_contra c; exact absurd t (by simpa using List.not_of_lt_findIdx (p := p) (i := k.val) (by omega))) (by omega)
    have key' : x.attempts.val.findIdx p = k.val → p x.attempts.val[k.val] = true := fun t => by
      simpa [t] using List.findIdx_getElem (p := p) (xs := x.attempts.val) (w := by omega)
    have hpa : p x.attempts.val[k.val] = decide (a.share.label = l ∧ a.share.group = g ∧ a.share.lane = s) := by rw [ha]
    have len : r = x.attempts.len ↔ ¬ x.attempts.val.findIdx p < k.val := by
      have : r = x.attempts.len ↔ r.val = x.attempts.val.length := ⟨fun t => by rw [t, vec_len_val], fun t => UScalar.eq_of_val_eq (by rw [t, vec_len_val])⟩
      rw [this, h]; split <;> omega
    rw [array_eq]
    simp only [bind_tc_ok, decide_eq_true_eq]
    split_ifs with c1 c2 c3 c4 <;> refine ⟨_, rfl, ?_⟩ <;> simp only [hpa, len, decide_eq_true_eq] at * <;> grind
  · intro it it' r e h
    simp only [sign.Signer.find_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have := List.findIdx_le_length (p := p) (xs := x.attempts.val)
    rw [h, vec_len_val]; split <;> omega

/-- One pop from the end of `v.take (m + 1)`, pushed on the reversed rest. -/
theorem move_back (v : List sign.Attempt) (m : ℕ) (hm : m < v.length) :
    (v.take (m + 1)).getLast? = some v[m] ∧ (v.take (m + 1)).dropLast = v.take m ∧ (v.drop m).reverse = (v.drop (m + 1)).reverse ++ [v[m]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.getLast?_concat, List.dropLast_concat,
    List.drop_eq_getElem_cons hm, List.reverse_cons]
  exact ⟨rfl, rfl, rfl⟩

theorem take_attempt_spec (x : sign.Signer) (i : Usize) (hi : i.val < x.attempts.val.length) : x.take_attempt i ⦃ o y =>
    o = some x.attempts.val[i.val] ∧ y.key = x.key ∧ y.nonces = x.nonces ∧ y.issued = x.issued ∧ y.attempts.val = x.attempts.val.eraseIdx i.val ⦄ := by
  unfold sign.Signer.take_attempt
  set v := x.attempts.val with hv
  have top : v.length ≤ Usize.max := x.attempts.property
  step as ⟨j, hj⟩
  have one : sign.Signer.take_attempt_loop0 ⟨j, x.attempts.len⟩ x.attempts (alloc.vec.Vec.with_capacity sign.Attempt x.attempts.len) ⦃ a b =>
      a.val = v.take j.val ∧ b.val = (v.drop j.val).reverse ⦄ := by
    unfold sign.Signer.take_attempt_loop0
    refine index_loop _ (fun k s => j.val ≤ k ∧ s.1.val = v.take (v.length + j.val - k) ∧ s.2.val = (v.drop (v.length + j.val - k)).reverse)
      _ _ _ _ (by rw [vec_len_val]; omega) (by simp [hv]) ?_ ?_
    · rintro k it it' ⟨a, b⟩ hk e ⟨h0, h1, h2⟩
      rw [vec_len_val, ← hv] at hk
      simp only [sign.Signer.take_attempt_loop0.body, e, bind_tc_ok]
      simp only at h1 h2
      obtain ⟨m, hm⟩ : ∃ m, v.length + j.val - k.val = m + 1 := ⟨v.length + j.val - k.val - 1, by omega⟩
      obtain ⟨e1, e2, e3⟩ := move_back v m (by omega)
      step as ⟨o, z, ho, hz⟩
      rw [h1, hm] at ho hz
      rw [e1] at ho
      subst ho
      have : b.val.length < Usize.max := by rw [h2, List.length_reverse, List.length_drop]; omega
      simp only
      step as ⟨w, hw⟩
      have hm2 : v.length + j.val - (k.val + 1) = m := by omega
      exact ⟨_, rfl, by omega, by rw [hm2, hz, e2], by rw [hm2, hw, h2, hm, e3]⟩
    · rintro it it' ⟨a, b⟩ e ⟨h0, h1, h2⟩
      simp only [sign.Signer.take_attempt_loop0.body, e, bind_tc_ok]
      rw [vec_len_val, ← hv, Nat.add_sub_cancel_left] at h1 h2
      exact ⟨_, rfl, h1, h2⟩
  step with one as ⟨a, b, ha, hb⟩
  step as ⟨o, c, ho, hc⟩
  obtain ⟨e1, e2, -⟩ := move_back v i.val hi
  rw [ha, hj] at ho hc
  have two : sign.Signer.take_attempt_loop1 ⟨0#usize, b.len⟩ c b ⦃ r => r.val = c.val ++ b.val.reverse ⦄ := by
    unfold sign.Signer.take_attempt_loop1
    have room : c.val.length + b.val.length < Usize.max := by
      rw [hc, hb, e2, List.length_reverse, List.length_drop, List.length_take]
      have : x.attempts.val.length = v.length := rfl
      omega
    refine index_loop _ (fun k s => s.2.val = b.val.take (b.val.length - k) ∧ s.1.val = c.val ++ (b.val.drop (b.val.length - k)).reverse)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' ⟨a, d⟩ hk e ⟨h1, h2⟩
      rw [vec_len_val] at hk
      simp only [sign.Signer.take_attempt_loop1.body, e, bind_tc_ok]
      simp only at h1 h2
      obtain ⟨m, hm⟩ : ∃ m, b.val.length - k.val = m + 1 := ⟨b.val.length - k.val - 1, by omega⟩
      obtain ⟨e1, e2, e3⟩ := move_back b.val m (by omega)
      step as ⟨o, z, ho, hz⟩
      rw [h1, hm] at ho hz
      rw [e1] at ho
      subst ho
      have : a.val.length < Usize.max := by rw [h2, List.length_append, List.length_reverse, List.length_drop]; omega
      simp only
      step as ⟨w, hw⟩
      have hm2 : b.val.length - (k.val + 1) = m := by omega
      exact ⟨_, rfl, by rw [hm2, hz, e2], by rw [hm2, hw, h2, hm, e3, List.append_assoc]⟩
    · rintro it it' ⟨a, d⟩ e ⟨h1, h2⟩
      simp only [sign.Signer.take_attempt_loop1.body, e, bind_tc_ok]
      rw [vec_len_val] at h2
      exact ⟨_, rfl, by simpa using h2⟩
  step with two as ⟨r, hr⟩
  exact ⟨by rw [ho, e1], by rw [hr, hc, e2, hb, List.reverse_reverse, hj, List.eraseIdx_eq_take_drop_succ]⟩

theorem at_stage_spec (x : sign.Signer) (l g s st) : x.at_stage l g s st ⦃ r =>
    let i := x.attempts.val.findIdx fun a => a.share.label = l ∧ a.share.group = g ∧ a.share.lane = s
    match r with
    | .Ok j => j.val = i ∧ ∃ h : i < x.attempts.val.length, x.attempts.val[i].stage = st
    | .Err e => e = .Step ∧ ∀ h : i < x.attempts.val.length, x.attempts.val[i].stage ≠ st ⦄ := by
  unfold sign.Signer.at_stage
  step with find_spec as ⟨i, hi⟩
  have le := hi ▸ List.findIdx_le_length (xs := x.attempts.val)
  simp only [← hi]
  split_ifs with c
  · exact (spec_ok _).2 ⟨rfl, fun h => absurd h (by rw [c, vec_len_val]; omega)⟩
  · have lt : i.val < x.attempts.val.length := lt_of_le_of_ne le fun t => c (UScalar.eq_of_val_eq (by rw [t, vec_len_val]))
    step as ⟨a, ha⟩
    have : sign.Stage.Insts.CoreCmpPartialEqStage.eq a.stage st = ok (decide (a.stage = st)) := by
      cases a.stage <;> cases st <;> simp [sign.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, sign.Stage.read_discriminant]
    rw [ne_of_eq _ this]
    simp only [bind_tc_ok]
    split_ifs with d
    · exact (spec_ok _).2 ⟨rfl, fun _ => by simpa [ha] using d⟩
    · exact (spec_ok _).2 ⟨rfl, lt, by simpa [ha] using d⟩

/-! ## Sums in place -/

/-- A loop that replaces each word by a function of it. -/
theorem upto_loop (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    {f g : ℕ → Fq} (n : Usize) (v : alloc.vec.Vec U32) (hv : Upto v.val n.val f)
    (step : ∀ (i : Usize) it it' (x : alloc.vec.Vec U32), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = n.val →
      Is x.val[i.val]! (f i.val) → body (it, x) ⦃ r => ∃ a y, Is a (g i.val) ∧ y.val = x.val.set i.val a ∧ r = cont (it', y) ⦄)
    (stop : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => Upto r.val n.val g ⦄ := by
  refine index_loop _ (fun k x => Upto x.val n.val fun j => if j < k then g j else f j) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (step i it it' x hi e h.1 (by simpa using h.2 _ hi)) ?_
    rintro r ⟨a, y, ha, hy, rfl⟩
    exact ⟨_, rfl, hy ▸ h.set hi ha⟩
  · intro it it' x e h
    refine spec_mono (stop it it' x e) ?_
    rintro r rfl
    exact ⟨_, rfl, h.1, fun j hj => by simpa [hj] using h.2 j hj⟩

theorem padded_loop_spec {f g} (n : Usize) (v p : alloc.vec.Vec U32) (hv : Upto v.val n.val f) (hp : Upto p.val n.val g) :
    sign.Signer.padded_loop ⟨0#usize, n⟩ v p ⦃ r => Upto r.val n.val fun j => f j + g j ⦄ := by
  unfold sign.Signer.padded_loop
  refine upto_loop _ n v hv ?_ ?_
  · intro i it it' x hi e hl hx
    have := hp.1
    simp only [sign.Signer.padded_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with add_is (a := a) (b := b) (by rw [ha]; convert hx; simp_lists) (by rw [hb]; convert hp.2 _ hi; simp_lists) as ⟨c, hc⟩
    step as ⟨_, back, _, hback⟩
    exact ⟨c, _, hc, by simp [hback], rfl⟩
  · intro it it' x e
    simp [sign.Signer.padded_loop.body, e]
theorem round3_loop0_spec {f g} (n : Usize) (v p : alloc.vec.Vec U32) (hv : Upto v.val n.val f) (hp : Upto p.val n.val g) :
    sign.Signer.round3_loop0 ⟨0#usize, n⟩ v p ⦃ r => Upto r.val n.val fun j => f j + g j ⦄ := padded_loop_spec n v p hv hp

theorem pad_inner_spec {f g} (n : Usize) (me o : U32) (v p : alloc.vec.Vec U32) (hv : Upto v.val n.val f) (hp : Upto p.val n.val g) :
    sign.Signer.pad_loop0_loop0 ⟨0#usize, n⟩ me v o p ⦃ r => Upto r.val n.val fun j => f j + (if me.val < o.val then 1 else -1) * g j ⦄ := by
  unfold sign.Signer.pad_loop0_loop0
  refine upto_loop _ n v hv ?_ ?_
  · intro i it it' x hi e hl hx
    have := hp.1
    simp only [sign.Signer.pad_loop0_loop0.body, e, bind_tc_ok]
    by_cases c : me < o
    · have c' : me.val < o.val := c
      simp only [c, c', if_true, bind_assoc_eq, one_mul]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with add_is (a := a) (b := b) (by rw [ha]; convert hx; simp_lists) (by rw [hb]; convert hp.2 _ hi; simp_lists) as ⟨c, hc⟩
      step as ⟨_, back, _, hback⟩
      exact ⟨c, _, hc, by simp [hback], rfl⟩
    · have c' : ¬ me.val < o.val := c
      simp only [c, c', if_false, bind_assoc_eq, neg_one_mul, ← sub_eq_add_neg]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with sub_is (a := a) (b := b) (by rw [ha]; convert hx; simp_lists) (by rw [hb]; convert hp.2 _ hi; simp_lists) as ⟨c, hc⟩
      step as ⟨_, back, _, hback⟩
      exact ⟨c, _, hc, by simp [hback], rfl⟩
  · intro it it' x e
    simp [sign.Signer.pad_loop0_loop0.body, e]

theorem wipe_words (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (gyre_helped.zeroize.Zeroize.Blanket gyre_helped.U32.Insts.ZeroizeDefaultIsZeroes) v = ok (alloc.vec.Vec.new U32) := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  rw [each_ok (d := 0#u32), bind_tc_ok]
  exact fun _ => rfl

theorem Strings.get {n : Usize} {m : ℕ} {l : List (Array U8 n)} {f : Fin m → Bytes} (h : Strings l (ofFn f)) :
    l.length = m ∧ ∀ (i : Fin m) (hi : i.val < l.length), bytes l[i.val].val = f i := by
  have hl : l.length = m := by simpa using congrArg List.length h
  exact ⟨hl, fun i hi => by simpa [hi] using congrArg (·[i.val]?) h⟩

variable [Wide] [X : Ext] {O : Oracles} {P : Setting} {y : HolderKey P} {S : List (Fin P.N)}

omit [Wide] in
theorem values_call (hX : Plays X O) (l p) (n : Usize) (L : Bytes) (B : List Bytes) (hl : bytes l.val = L) (hp : parts p.val = B)
    (small : (L ≠ [] ∧ Small L) ∧ ∀ s ∈ B, Small s) (hn : n.val < 2 ^ 32) : hash.values l p n ⦃ r => Upto r.val n.val (O.values L B) ⦄ := by
  subst hl hp
  refine spec_mono (hX.values l p n ⟨⟨fun t => small.1.1 (by rw [t]; rfl), by simpa [Small] using small.1.2⟩, fun s hs => ?_⟩ hn) fun r => upto_iff.2
  simpa [Small] using small.2 _ (List.mem_map_of_mem hs)
omit [Wide] X in
theorem u32_bytes (x : U32) : bytes (core.num.U32.to_le_bytes x).val = le 4 x.val := by
  simpa [core.num.U32.to_le_bytes] using toLE_bytes 4 x.bv

theorem pad_spec (hX : Plays X O) (x : sign.Signer) (v : Slice U32) (d) (n : Usize) (hk : IsHolderKey x.key y)
    (hv : nats v.val = S.map Fin.val) (nd : S.Nodup) (hn : n.val < 2 ^ 32) :
    x.pad v d n ⦃ r => Upto r.val n.val (y.pad O S (bytes d.val)) ⦄ := by
  obtain ⟨hl, hg⟩ := signers_get hv
  obtain ⟨kl, kg⟩ := hk.holder.get
  have hN := P.signers.2.2
  have hme := y.me.2
  unfold sign.Signer.pad sign.Signer.pad_loop0
  step as ⟨me, hme'⟩
  have em : me.val = y.me.val := by rw [hme', ← hk.me]; have := hk.me; scalar_tac
  step as ⟨z, hz⟩
  let term (i : Fin P.N) (c : ℕ) : Fq := (if y.me < i then 1 else -1) *
    O.values (label "pad") [y.holder i, le 4 (min y.me i : Fin P.N), le 4 (max y.me i : Fin P.N), bytes d.val] c
  refine index_loop _ (fun k w => Upto w.val n.val fun c => ∑ i ∈ (S.take k).toFinset.erase y.me, term i c) _ _ _ _ (by simp)
    ⟨by simp [hz], fun j hj => by simp [hz, hj, Is]⟩ ?_ ?_
  · intro k it it' w hk' e h
    have hk' : k.val < S.length := by simpa [hl] using hk'
    simp only [sign.Signer.pad_loop0.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    have eo : o.val = S[k.val].val := by rw [← hg _ hk', ho, getElem!_pos v.val k.val (by omega)]
    have new : S[k.val] ∉ S.take k.val := fun t => by
      obtain ⟨j, hj, t⟩ := List.getElem_of_mem t
      simp only [List.getElem_take, nd.getElem_inj_iff, List.length_take] at t hj; omega
    have grow : (S.take (k.val + 1)).toFinset = insert S[k.val] (S.take k.val).toFinset := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.toFinset_append, union_comm]; rfl
    split_ifs with c1 c2
    rotate_left 2
    · have : S[k.val] = y.me := Fin.ext (by simp only [bne_iff_ne, ne_eq, not_not] at c1; rw [← eo, c1, em])
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [grow, this, erase_insert_eq_erase]
    all_goals
      have ne : S[k.val] ≠ y.me := fun t => by simp only [bne_iff_ne, ne_eq] at c1; exact c1 (UScalar.eq_of_val_eq (by rw [eo, t, em]))
      simp only [bind_tc_ok]
      step as ⟨i, hi⟩
      have ei : i.val = S[k.val].val := by rw [hi, ← eo]; scalar_tac
      have := S[k.val].2
      step as ⟨key, hkey⟩
      have ek : bytes key.val = y.holder S[k.val] := by rw [← kg S[k.val] (by omega), hkey]; simp only [ei]
      have lt : y.me < S[k.val] ↔ me.val < o.val := by rw [em, eo]; rfl
      have kd : (y.holder S[k.val]).length = 32 := by rw [← ek]; simp
      simp only [Std.lift, bind_tc_ok]
      step with values_call hX _ _ n (label "pad")
        [y.holder S[k.val], le 4 (min y.me S[k.val] : Fin P.N), le 4 (max y.me S[k.val] : Fin P.N), bytes d.val] as ⟨u, hu⟩
      · decide
      · have c3 : (min y.me S[k.val]).val = min me.val o.val ∧ (max y.me S[k.val]).val = max me.val o.val := by
          rw [em, eo]; exact ⟨Fin.coe_min _ _, Fin.coe_max _ _⟩
        rw [UScalar.lt_equiv] at c2
        rw [c3.1, c3.2, ← ek]
        first
          | rw [min_eq_left (le_of_lt c2), max_eq_right (le_of_lt c2)]
          | rw [min_eq_right (not_lt.1 c2), max_eq_left (not_lt.1 c2)]
        simp [parts, Array.make, u32_bytes]
      · simp [Small, kd]; decide
      simp only [wipe_words, bind_tc_ok]
      step with pad_inner_spec n me o w u h hu as ⟨r, hr⟩
      refine ⟨_, rfl, ?_⟩
      convert hr using 2 with c
      rw [grow, erase_insert_of_ne ne, sum_insert (by simp [new]), add_comm]
      simp only [term, lt]
  · intro it it' w e h
    simp only [sign.Signer.pad_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show v.len.val = S.length by simpa using hl, List.take_length] at h
    exact h

theorem padded_spec {f} (hX : Plays X O) (x : sign.Signer) (v : Slice U32) (d) (w : alloc.vec.Vec U32) {n} (hk : IsHolderKey x.key y)
    (hv : nats v.val = S.map Fin.val) (nd : S.Nodup) (hw : Upto w.val n f) (hn : n < 2 ^ 32) :
    x.padded v d w ⦃ r => bytes r.val = wire ((List.range n).map fun c => f c + y.pad O S (bytes d.val) c) ⦄ := by
  unfold sign.Signer.padded
  have e : w.len.val = n := by rw [vec_len_val, hw.1]
  step with pad_spec hX x v d w.len hk hv nd (by omega) as ⟨p, hp⟩
  step with padded_loop_spec w.len w p (e ▸ hw) hp as ⟨u, hu⟩
  rw [wipe_words, bind_tc_ok]
  step as ⟨a, ha⟩
  rw [e, upto_iff] at hu
  step with put_values_spec a u.deref (by simp [ha]) (by simpa using hu) (by simpa [Small] using hn) as ⟨b, hb⟩
  rw [wipe_words]
  step as ⟨r, hr⟩
  rw [hr, hb, ha]; rfl
end Refine.GyreHelped
