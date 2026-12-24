import Refine.MoulinCore.Proof.Encode.Std
import Refine.MoulinCore.Proof.Field.Fq
import Refine.MoulinCore.Proof.Fips.BitsMath
import Refine.MoulinCore.Proof.Fips.Math
import Refine.MoulinCore.Proof.Stream.Base
open Common
/-! # Constants of fips.rs, loops on ranges, and reads and writes of values mod q -/
namespace Refine.Moulin.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core

@[simp] theorem n_val : fips.N.val = 256 := by unfold fips.N; rfl
@[simp] theorem k_val : fips.K.val = 6 := by unfold fips.K; rfl
@[simp] theorem l_val : fips.L.val = 5 := by unfold fips.L; rfl
@[simp] theorem tau_val : fips.TAU.val = 49 := by unfold fips.TAU; rfl
@[simp] theorem omega_val : fips.OMEGA.val = 55 := by unfold fips.OMEGA; rfl
@[simp] theorem beta_val : fips.BETA.val = 196 := by unfold fips.BETA; rfl
theorem consts : fips.N.val = 256 ∧ fips.K.val = 6 ∧ fips.L.val = 5 ∧ fips.TAU.val = 49 ∧ fips.OMEGA.val = 55 ∧ fips.BETA.val = 196 :=
  ⟨n_val, k_val, l_val, tau_val, omega_val, beta_val⟩
theorem zero_val : field.Fq.ZERO.val = (0 : Fq).val := by unfold field.Fq.ZERO; rfl
@[step] theorem len_k_spec : fips.LEN_K ⦃ r => r.val = 1536 ⦄ := by
  have cs := consts
  unfold fips.LEN_K; step as ⟨r, e⟩; simpa using e
@[step] theorem len_l_spec : fips.LEN_L ⦃ r => r.val = 1280 ⦄ := by
  have cs := consts
  unfold fips.LEN_L; step as ⟨r, e⟩; simpa using e

theorem gamma1_eq : fips.GAMMA1 = ok 524288#i64 := by unfold fips.GAMMA1; rfl
theorem gamma2_spec : fips.GAMMA2 ⦃ r => r.val = 261888 ⦄ := by
  unfold fips.GAMMA2 field.Q
  simp only [Std.lift, bind_tc_ok]
  have e : (UScalar.hcast .I64 8380417#u32).val = 8380417 := rfl
  step as ⟨i, ei⟩
  step as ⟨r, er⟩
  rw [er, ei, e]
  rfl
theorem rem_euclid_spec (x y : I64) (h : 0 < y.val) : core.num.I64.rem_euclid x y ⦃ r => r.val = x.val % y.val ⦄ := by
  have h1 := Int.emod_nonneg x.val h.ne'
  have h2 := Int.emod_lt_of_pos x.val h
  rw [core.num.I64.rem_euclid, if_neg (by omega)]
  have e := IScalar.tryMkOpt_eq .I64 (x.val % y.val)
  unfold IScalar.tryMk
  cases o : IScalar.tryMkOpt .I64 (x.val % y.val) with
  | some r => rw [o] at e; exact (spec_ok _).2 e.1
  | none => rw [o] at e; exact absurd (by scalar_tac) e

theorem residue {r : U32} {x : Fq} (h : r.val < q ∧ (r.val : Fq) = x) : r.val = x.val := by rw [← h.2, ZMod.val_cast_of_lt h.1]
theorem cast_of {a : U32} {x : Fq} (h : a.val = x.val) : (a.val : Fq) = x := by rw [h, ZMod.natCast_zmod_val]

abbrev next := core.iter.range.IteratorRange.next core.iter.range.StepUsize
theorem range_exit {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → next it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => (∃ s', r = .cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = .done y ∧ post y ⦄)
    (hd : ∀ i it s, n ≤ i → next it = ok (none, it) → I i s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n - x.1.start.val) (fun x => x.1.end.val = n ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨hn, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3⟩
  dsimp only at h1 h3
  by_cases hi : it.start.val < n
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by omega))
    refine spec_mono (hs _ it it' s hi e h3) ?_
    rintro _ (⟨s', rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨by rw [← h1, ← e2], by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
    · exact h
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by omega))
    refine spec_mono (hd _ _ s (by omega) e h3) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h
theorem range_loop {σ β : Type} (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (n : ℕ) (I : ℕ → σ → Prop) (post : β → Prop) (it : core.ops.range.Range Usize) (s : σ)
    (hn : it.end.val = n) (hle : it.start.val ≤ n) (h0 : I it.start.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n → next it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it s, next it = ok (none, it) → I n s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (it, s) ⦃ post ⦄ :=
  range_exit body n (fun i s => i ≤ n ∧ I i s) post it s hn ⟨hle, h0⟩
    (fun i it it' s hi e h => spec_mono (hs i it it' s hi e h.2) fun _ ⟨s', e', h'⟩ => .inl ⟨s', e', hi, h'⟩)
    fun _ it s hi e h => hd it s e (le_antisymm h.1 hi ▸ h.2)

theorem push_loop {α : Type} (body : core.ops.range.Range Usize × alloc.vec.Vec α →
      Result (ControlFlow (core.ops.range.Range Usize × alloc.vec.Vec α) (alloc.vec.Vec α)))
    (P : ℕ → α → Prop) (n c : Usize) (step : Usize → Result α)
    (hs : ∀ (i : Usize) it it' v, next it = ok (some i, it') →
      body (it, v) = (do let x ← step i; let v' ← v.push x; ok (.cont (it', v'))))
    (hd : ∀ it v, next it = ok (none, it) → body (it, v) = ok (.done v)) (hP : ∀ i : Usize, i.val < n.val → step i ⦃ P i.val ⦄) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.with_capacity α c) ⦃ r => r.val.length = n.val ∧ ∀ i (h : i < r.val.length), P i r.val[i] ⦄ := by
  refine range_loop _ n.val (fun k v => v.val.length = k ∧ ∀ i (h : i < v.val.length), P i v.val[i]) _ _ _ rfl (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ fun it v e h => hd it v e ▸ (spec_ok _).2 ⟨v, rfl, h⟩
  rintro i it it' v hi e ⟨h1, h2⟩
  rw [hs i it it' v e]
  refine spec_bind (hP i hi) fun x hx => spec_bind (alloc.vec.Vec.push_spec v x (by scalar_tac)) fun v' e' => ?_
  refine (spec_ok _).2 ⟨v', rfl, by simp [e', h1], fun j hj => ?_⟩
  simp only [e', List.getElem_append]
  split
  · exact h2 _ _
  · have : j = i.val := by simp [e'] at hj; omega
    simpa [this] using hx
theorem nats_eq {ty : UScalarTy} {n : ℕ} {l : List (UScalar ty)} {f : Fin n → ℕ} (h1 : l.length = n)
    (h2 : ∀ i (h : i < l.length), l[i].val = wide f i) : nats l = List.ofFn f :=
  List.ext_getElem (by simp [h1]) fun i a b => by
    simp only [nats, List.getElem_map, List.getElem_ofFn]; rw [h2, wide_lt]
theorem ints_eq {ty : IScalarTy} {n : ℕ} {l : List (IScalar ty)} {f : Fin n → ℤ} (h1 : l.length = n)
    (h2 : ∀ i (h : i < l.length), l[i].val = wide f i) : IntsAre l f :=
  List.ext_getElem (by simp [h1]) fun i a b => by
    simp only [ints, List.getElem_map, List.getElem_ofFn]; rw [h2, wide_lt]
theorem map_get {α β : Type} {g : α → β} {n : ℕ} {l : List α} {f : Fin n → β} (h : l.map g = List.ofFn f) {i : ℕ} (hi : i < n) :
    ∃ h' : i < l.length, g l[i] = f ⟨i, hi⟩ := by
  have hl : l.length = n := by simpa using congrArg List.length h
  have := congrArg (·[i]?) h
  exact ⟨hl ▸ hi, by simpa [hl, hi] using this⟩
theorem map_read {α β : Type} {g : α → β} {n : ℕ} {s : Slice α} {f : Fin n → β} (h : s.val.map g = List.ofFn f) (i : Usize) (hi : i.val < n) :
    s.index_usize i ⦃ x => g x = f ⟨i.val, hi⟩ ⦄ :=
  let ⟨h', e⟩ := map_get h hi
  spec_mono (Slice.index_usize_spec s i h') fun _ e' => e' ▸ e

variable {m : ℕ} {f : ℕ → Fq}
theorem read_spec {w : Slice U32} (h : Holds w.val m f) (i : Usize) (hi : i.val < m) : w.index_usize i ⦃ x => x.val = (f i.val).val ⦄ :=
  spec_mono (Slice.index_usize_spec w i (hi.trans_eq h.1.symm)) fun _ e => e ▸ h.get _
theorem write_spec {w : Slice U32} (h : Holds w.val m f) (i : Usize) (hi : i.val < m) {y : U32} {a : Fq} (hy : y.val = a.val) :
    w.update i y ⦃ r => Holds r.val m (Function.update f i.val a) ⦄ :=
  spec_mono (Slice.update_spec w i y (hi.trans_eq h.1.symm)) fun _ e => by rw [e, Slice.set_val_eq]; exact h.set _ hy
def upTo (k : ℕ) (g f : ℕ → Fq) (x : ℕ) : Fq := if x < k then g x else f x
theorem upTo_zero (g f : ℕ → Fq) : upTo 0 g f = f := funext fun _ => if_neg (Nat.not_lt_zero _)
theorem upTo_at (k : ℕ) (g f : ℕ → Fq) : upTo k g f k = f k := if_neg (lt_irrefl _)
theorem upTo_succ (k : ℕ) (g f : ℕ → Fq) : Function.update (upTo k g f) k (g k) = upTo (k + 1) g f := funext fun x => by
  rw [Function.update_apply, upTo, upTo]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)
theorem Holds.upTo {l : List U32} {g : ℕ → Fq} (h : Holds l m (Fips.upTo m g f)) : Holds l m g := h.congr fun _ hx => if_pos hx
end Refine.Moulin.Fips
