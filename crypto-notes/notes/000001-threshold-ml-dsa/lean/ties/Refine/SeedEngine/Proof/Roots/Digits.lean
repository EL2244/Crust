import Refine.SeedEngine.Proof.Roots.Picks
import Refine.SeedEngine.Proof.Roots.Inverse
import Refine.SeedEngine.Proof.Fq.Residues
/-! # The calls bits and trits -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

/-- A loop that appends the point of the place that serves digit i, at turn i. -/
theorem points_loop (body : Span × zeroize.Zeroizing (alloc.vec.Vec U32) →
      Result (ControlFlow (Span × zeroize.Zeroizing (alloc.vec.Vec U32)) (zeroize.Zeroizing (alloc.vec.Vec U32))))
    (point : ℕ → Fq) (p : List Usize) (n : Usize) (s : zeroize.Zeroizing (alloc.vec.Vec U32)) (hn : p.length = n.val) (h0 : s.val.val = [])
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → x.val.val.length = i.val →
      body (it, x) ⦃ r => ∃ x' v, IsQ v (point (p[i.val]!).val) ∧ x'.val.val = x.val.val ++ [v] ∧ r = cont (it', x') ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => HoldQ r ((nats p).map point) ⦄ := by
  refine index_loop body (fun k x => HoldQ x ((nats (p.take k)).map point)) _ _ _ _ (by simp) (by simp [HoldQ, h0, nats]) ?_ ?_
  · intro i it it' x hi e h
    have len : x.val.val.length = i.val := by
      have := congrArg List.length h
      simp only [nats_length, List.length_map, List.length_take] at this
      omega
    refine spec_mono (hs i it it' x hi e len) ?_
    rintro _ ⟨x', v, hv, ex, rfl⟩
    have hi' : i.val < p.length := by omega
    refine ⟨_, rfl, ?_⟩
    rw [getElem!_pos p _ hi'] at hv
    rw [HoldQ] at h ⊢
    rw [ex, List.take_succ_eq_append_getElem hi', nats_append, nats_append, h, List.map_append, List.map_append]
    simp [nats, isQ_val hv]
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ r => ⟨x, r, by rwa [← hn, List.take_length] at h⟩

theorem widens : Widens (core.convert.IntoFrom core.convert.FromU64U32) (UScalar.cast .U64) :=
  fun x => ⟨rfl, by scalar_tac⟩
theorem wide_q : (UScalar.cast .U64 mldsa.ring.Q).val = q := (widens _).2.trans Q_val
theorem red_of {l : List U32} (h : ¬ ∃ y ∈ nats l, q ≤ y) : Red l := fun _ hx => not_le.1 fun c => h ⟨_, List.mem_map_of_mem hx, c⟩
theorem Picked.get {l : List ℕ} {n : ℕ} {p : List Usize} (h : Picked l n n p false) {i : ℕ} (hi : i < n) : (p[i]!).val < l.length := by
  have hi' : i < p.length := h.1 ▸ hi
  rw [getElem!_pos p i hi']
  exact h.2.2 rfl _ (List.getElem_mem hi')

section
variable {good : Fq → Prop} {point : ℕ → Fq} {l : List ℕ} {n : ℕ}
open Classical in
theorem refused {e : Abort} (h : if ∃ y ∈ l, q ≤ y then e = .Malformed else e = .Test ∧ (List.range n).mapM (pick l n) = none) :
    Matches HoldQ (.Err e) (digitPoints good point l n) := by
  unfold digitPoints
  split at h
  · rw [if_pos ‹_›]; exact h
  · rw [if_neg ‹_›, h.2]
    split
    exacts [h.1, h.1]
theorem failed (h : ¬ ∃ y ∈ l, q ≤ y) (h' : ∃ y ∈ l, ¬ good (y : ℕ)) : Matches HoldQ (.Err .Test) (digitPoints good point l n) := by
  rw [digitPoints, if_neg h, if_pos h']; rfl
theorem passed {p : List Usize} {r} (h : ¬ ∃ y ∈ l, q ≤ y) (h' : ¬ ∃ y ∈ l, ¬ good (y : ℕ)) (hp : Picked l n n p false)
    (hr : HoldQ r ((nats p).map point)) : Matches HoldQ (.Ok r) (digitPoints good point l n) := by
  rw [digitPoints, if_neg h, if_neg h', hp.2.1]; exact hr
end

theorem branch_ok {α : Type} (v : α) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result α Abort) = ok (.Continue v) := rfl
theorem branch_err {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result α Abort) = ok (.Break (.Err e)) := rfl
theorem residual (α : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

theorem bits_spec (a o : Slice U32) (n : Usize) (hl : o.val.length < 2 ^ 30) (hn : n.val ≤ o.val.length)
    (ha : a.val.length = o.val.length) (ra : Red a.val) :
    roots.bits a o n ⦃ r => Matches HoldQ r (bits (nats a.val) (nats o.val) n.val) ⦄ := by
  have := @usize_big
  unfold roots.bits bits
  have m1 : a.len = o.len := (eq_val ..).2 (by simpa using ha)
  have m2 : n ≤ o.len := by scalar_tac
  simp only [massert, m1, m2, if_true, lift, bind_tc_ok]
  refine spec_bind (picks_spec widens _ o n _ hl hn) fun r hr => ?_
  rw [wide_q] at hr
  cases r with
  | Err e => simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact refused hr
  | Ok p =>
    obtain ⟨h, hp⟩ := hr
    have ro := red_of h
    simp only [branch_ok, bind_tc_ok]
    refine spec_bind (inverse_roots_spec o ro) fun r hr => ?_
    cases r with
    | Err e => obtain ⟨rfl, bad⟩ := hr; simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact failed h bad
    | Ok v =>
      obtain ⟨good, hv⟩ := hr
      simp only [branch_ok, zeroize.Zeroizing.new, bind_tc_ok]
      refine spec_bind (points_loop _ (fun p => bitPoint (nats a.val)[p]! (nats o.val)[p]!) p.val n _ hp.1 rfl ?_ ?_)
        fun r hr => (spec_ok ..).2 (passed h good hp hr)
      · intro i it it' x hi e hx
        have l : (p.val[i.val]!).val < o.val.length := by simpa using hp.get hi
        have la : (p.val[i.val]!).val < a.val.length := by omega
        simp only [roots.bits_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vget p i (hp.1 ▸ hi), sget a _ la, vget v _ (hv.1 ▸ l),
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        have one : IsQ 1#u32 1 := ⟨by decide, by simp [res]⟩
        refine spec_bind (mulq (red_get ra la) (hv.2 _ l)) fun s hs => spec_bind (addq hs one) fun t ht => ?_
        refine spec_bind (core.num.U32.div_ceil_spec _ _ (by simp)) fun c hc => ?_
        have hc : c.val = 4190209 := by rw [hc, Q_val]; rfl
        have half : IsQ c (Ring.inverse 2) := ⟨by rw [hc]; norm_num, by rw [res, hc, inverse_two]; rfl⟩
        refine spec_bind (mulq ht half) fun u hu => spec_bind (alloc.vec.Vec.push_spec _ u (by omega)) fun w hw => ?_
        refine (spec_ok ..).2 ⟨⟨w⟩, u, ?_, hw, rfl⟩
        rw [nats_get l, nats_get la]; exact hu
      · intro it it' x e
        simp only [roots.bits_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem trits_spec (a b o : Slice U32) (n : Usize) (hl : o.val.length < 2 ^ 30) (hn : n.val ≤ o.val.length)
    (ha : a.val.length = o.val.length) (ra : Red a.val) (hb : b.val.length = o.val.length) (rb : Red b.val) :
    roots.trits a b o n ⦃ r => Matches HoldQ r (trits (nats a.val) (nats b.val) (nats o.val) n.val) ⦄ := by
  have := @usize_big
  have hq := Q_val
  unfold roots.trits roots.thirds trits
  have m1 : a.len = o.len := (eq_val ..).2 (by simpa using ha)
  have m2 : b.len = o.len := (eq_val ..).2 (by simpa using hb)
  have m3 : n ≤ o.len := by scalar_tac
  simp only [massert, m1, m2, m3, if_true, lift, bind_tc_ok]
  refine spec_bind (picks_spec widens _ o n _ hl hn) fun r hr => ?_
  rw [wide_q] at hr
  cases r with
  | Err e => simp only [branch_err, residual, bind_tc_ok, spec_ok]; exact refused hr
  | Ok p =>
    obtain ⟨h, hp⟩ := hr
    have ro := red_of h
    simp only [branch_ok, zeroize.Zeroizing.new, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨e, he⟩
    obtain rfl : e = 6518101#u32 := (eq_val ..).2 (by show _ = 6518101; omega)
    refine spec_bind (powers_spec o ro _ 23 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)) fun v hv => ?_
    refine spec_bind (cubes_spec o ro v hv) fun bad hbad => ?_
    split
    · exact (spec_ok ..).2 (failed h (hbad.1 ‹_›))
    · rename_i good
      rw [hbad] at good
      refine spec_bind (inverseQ_spec _ (by decide)) fun s hs => ?_
      have hs : IsQ s (Ring.inverse 1898495) := hs
      refine spec_bind (points_loop _ (fun p => tritPoint (nats a.val)[p]! (nats b.val)[p]! (nats o.val)[p]!) p.val n _ hp.1 rfl ?_ ?_)
        fun r hr => (spec_ok ..).2 (passed h good hp hr)
      · intro i it it' x hi e hx
        have l : (p.val[i.val]!).val < o.val.length := by simpa using hp.get hi
        have la : (p.val[i.val]!).val < a.val.length := by omega
        have lb : (p.val[i.val]!).val < b.val.length := by omega
        simp only [roots.thirds_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vget p i (hp.1 ▸ hi), sget a _ la, sget b _ lb,
          vget v _ (hv.1 ▸ l), zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        have t := hv.2 _ l
        refine spec_bind (mulq (red_get rb lb) t) fun c hc => spec_bind (subq (red_get ra la) hc) fun g hg => ?_
        refine spec_bind (mulq t hs) fun d hd => spec_bind (mulq hg hd) fun u hu => ?_
        refine spec_bind (alloc.vec.Vec.push_spec _ u (by omega)) fun w hw => (spec_ok ..).2 ⟨⟨w⟩, u, ?_, hw, rfl⟩
        rw [nats_get l, nats_get la, nats_get lb, trit_eq]; exact hu
      · intro it it' x e
        simp only [roots.thirds_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

end Refine.SeedEngine.Proof.Roots
