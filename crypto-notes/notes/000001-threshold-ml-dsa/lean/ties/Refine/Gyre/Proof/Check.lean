import Refine.Gyre.Proof.CheckFold
/-! # The check of all products of a batch

`Check.new` joins the claims with the weights `γ^s`, and each fold opens 30 masked values of the field of challenges, until one
product is left, which the last fold hides under a fresh pair. The code runs the program `check` of `Gyre.Engine`. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Finset
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable {c : check.Check} {M : ℕ} {w X Y : ℕ → Engine.Ext Fq} {Z : Engine.Ext Fq} {τ : ℕ → Fq} {fresh : Slice U32}

@[step] theorem last_at : check.LAST_AT ⦃ n => n.val = 2880 ⦄ := by
  unfold check.LAST_AT check.FOLD_VALUES
  step*
theorem put_ext {v : alloc.vec.Vec U32} {l : List Fq} {a : Word16} {x : Engine.Ext Fq} (hv : Holds v.val l) (ha : ExtIs a x)
    (hl : l.length < 2 ^ 31) : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v a.to_slice ⦃ r => Holds r.val (l ++ List.ofFn x) ⦄ := by
  have := usize_big
  have := hv.length
  refine spec_mono (extend_spec' core.clone.CloneU32 clone_u32 v _ (by simp; omega)) fun r hr => ?_
  rw [hr, to_slice_val]; exact hv.append ha
theorem line (V : ℕ → Engine.Ext Fq) (r : Engine.Ext Fq) : interpolate 2 V r = V 0 + r.mul (V 1 - V 0) := by
  apply Engine.Ext.ev_injective
  simp [interpolate, ev_lagrange, sum_range_succ, show (range 2).erase 0 = {1} by decide, show (range 2).erase 1 = {0} by decide]
  ring
theorem ends_meet_spec [gyre.Ext] {o : Slice U32} {v : List Fq} (ho : Holds o.val v) (hv : v.length = 48) :
    check.ends_meet o ⦃ b => b = true ↔ Engine.Ext.mul (.read (v.getD · 0) 0) (.read (v.getD · 0) 16) = .read (v.getD · 0) 32 ⦄ := by
  unfold check.ends_meet
  refine spec_bind (read_spec ho.reads (by simp [hv])) fun a ha => spec_bind (read_spec ho.reads (by simp [hv])) fun b hb =>
    spec_bind (times_spec ha hb) fun p hp => spec_bind (read_spec ho.reads (by simp [hv])) fun d hd => ?_
  rw [word16_eq, spec_ok, decide_eq_true_iff, hp.eq_iff hd]
  rfl
theorem ask_last_spec [gyre.Ext] (hx : Row c.x.val 1 X) (hy : Row c.y.val 1 Y) (hf : Reads fresh.val 2944 τ) :
    check.Check.ask_last c fresh ⦃ r => Holds r.val
      (List.ofFn ((Engine.Ext.read τ 2912).mul (.read τ 2928) - .read τ 2880) ++
        List.ofFn (((2 : Fq) • Engine.Ext.read τ 2912 - X 0).mul ((2 : Fq) • Engine.Ext.read τ 2928 - Y 0) - .read τ 2896)) ⦄ := by
  unfold check.Check.ask_last
  have two : Is 2#u32 2 := is_lit _ 2 rfl (by norm_num [q])
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (read_spec hf (by omega)) fun a ha => ?_
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  refine spec_bind (read_spec hf (by omega)) fun b hb => spec_bind (scaled_spec two ha) fun a1 h1 =>
    spec_bind (row_vec hx rfl (by simp)) fun a2 h2 => spec_bind (minus_spec h1 h2) fun a3 h3 =>
    spec_bind (scaled_spec two hb) fun a4 h4 => spec_bind (row_vec hy rfl (by simp)) fun a5 h5 =>
    spec_bind (minus_spec h4 h5) fun a6 h6 => spec_bind (times_spec h3 h6) fun far hfar => ?_
  step as ⟨o, ho⟩
  refine spec_bind (times_spec ha hb) fun a7 h7 => ?_
  step as ⟨i4, hi4⟩
  refine spec_bind (read_spec hf (by omega)) fun a8 h8 => spec_bind (minus_spec h7 h8) fun a9 h9 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_ext (l := []) (ho ▸ holds_nil) h9 (by simp)) fun v hv => ?_
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  refine spec_bind (read_spec hf (by omega)) fun a10 h10 => spec_bind (minus_spec hfar h10) fun a11 h11 =>
    spec_bind (put_ext hv h11 (by simp)) fun r hr => (spec_ok _).2 ?_
  rwa [show i1.val = 2912 by omega, show i3.val = 2928 by omega, hi4, show i6.val = 2896 by omega] at hr
theorem ends_spec [gyre.Ext] (hx : Row c.x.val 1 X) (hy : Row c.y.val 1 Y) (hz : ExtIs c.z Z) (hf : Reads fresh.val 2944 τ)
    {o : Slice U32} {v : List Fq} (ho : Holds o.val v) (hv : v.length = 32) {r : Word16} {ρ : Engine.Ext Fq} (hr : ExtIs r ρ) :
    check.Check.ends c o fresh r ⦃ e => (e = none ↔ ρ = 0) ∧ ∀ s ∈ e, Holds s.val
      (List.ofFn (X 0 + ρ.mul (.read τ 2912 - X 0)) ++ List.ofFn (Y 0 + ρ.mul (.read τ 2928 - Y 0)) ++
        List.ofFn (interpolate 3 (fun u => if u = 0 then Z else opened' v (fun u => .read τ (2880 + 16 * u)) (u - 1)) ρ)) ⦄ := by
  unfold check.Check.ends
  rw [word16_eq]
  simp only [bind_tc_ok, decide_eq_true_iff, hr.eq_iff zero_is]
  split
  · rename_i e
    simp [e]
  rename_i e
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (read_spec hf (by omega)) fun a ha => ?_
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  refine spec_bind (read_spec hf (by omega)) fun b hb => spec_bind (weights_at_spec hr 3#usize (by simp)) fun L hL =>
    spec_bind (read_spec ho.reads (by simp [hv])) fun a1 h1 => ?_
  step as ⟨i4, hi4⟩
  refine spec_bind (read_spec hf (by omega)) fun a2 h2 => spec_bind (plus_spec h1 h2) fun near hn =>
    spec_bind (read_spec ho.reads (by simp [hv])) fun a3 h3 => ?_
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  refine spec_bind (read_spec hf (by omega)) fun a4 h4 => spec_bind (plus_spec h3 h4) fun far hfar =>
    spec_bind (row_vec hL rfl (by simp)) fun a5 h5 => spec_bind (times_spec h5 hz) fun a6 h6 =>
    spec_bind (row_vec hL rfl (by simp)) fun a7 h7 => spec_bind (times_spec h7 hn) fun a8 h8 =>
    spec_bind (plus_spec h6 h8) fun a9 h9 => spec_bind (row_vec hL rfl (by simp)) fun a10 h10 =>
    spec_bind (times_spec h10 hfar) fun a11 h11 => spec_bind (plus_spec h9 h11) fun s hs => ?_
  step as ⟨out, hout⟩
  refine spec_bind (row_vec hx rfl (by simp)) fun a12 h12 => spec_bind (row_vec hx rfl (by simp)) fun a13 h13 =>
    spec_bind (minus_spec ha h13) fun a14 h14 => spec_bind (times_spec hr h14) fun a15 h15 =>
    spec_bind (plus_spec h12 h15) fun a16 h16 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_ext (l := []) (hout ▸ holds_nil) h16 (by simp)) fun v1 hv1 =>
    spec_bind (row_vec hy rfl (by simp)) fun a17 h17 => spec_bind (row_vec hy rfl (by simp)) fun a18 h18 =>
    spec_bind (minus_spec hb h18) fun a19 h19 => spec_bind (times_spec hr h19) fun a20 h20 =>
    spec_bind (plus_spec h17 h20) fun a21 h21 => spec_bind (put_ext hv1 h21 (by simp)) fun v2 hv2 =>
    spec_bind (put_ext hv2 hs (by simp)) fun v3 hv3 => (spec_ok _).2 ⟨by simp [e], fun s' hs' => ?_⟩
  obtain rfl : v3 = s' := Option.some.inj hs'
  rw [show i1.val = 2912 by omega, show i3.val = 2928 by omega, hi4, show i6.val = 2896 by omega] at hv3
  rw [interpolate, sum_range_succ, sum_range_succ, sum_range_one, if_pos rfl, if_neg one_ne_zero, if_neg two_ne_zero, ← opened_eq,
    ← opened_eq]
  exact hv3
theorem last_eq (K : Plan Fq) (i : ℕ) : folds τ K i 1 w X Y Z = .sum
    (List.ofFn ((Engine.Ext.read τ 2912).mul (.read τ 2928) - .read τ 2880) ++
      List.ofFn (((2 : Fq) • Engine.Ext.read τ 2912 - X 0).mul ((2 : Fq) • Engine.Ext.read τ 2928 - Y 0) - .read τ 2896))
    fun v => .coin fun ρ => if ρ = 0 then .stop else .echo (.show
      (List.ofFn (X 0 + ρ.mul (.read τ 2912 - X 0)) ++ List.ofFn (Y 0 + ρ.mul (.read τ 2928 - Y 0)) ++
        List.ofFn (interpolate 3 (fun u => if u = 0 then Z else opened' v (fun u => .read τ (2880 + 16 * u)) (u - 1)) ρ)) []
      fun o => if Engine.Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock K else .stop) := by
  have e1 (A B : Engine.Ext Fq) : A + (Engine.Ext.of ((1 : ℕ) : Fq)).mul (B - A) = B := Engine.Ext.ev_injective (by simp)
  have e2 (A B : Engine.Ext Fq) : A + (Engine.Ext.of ((2 : ℕ) : Fq)).mul (B - A) = (2 : Fq) • B - A :=
    Engine.Ext.ev_injective (by simp [map_ofNat]; ring)
  have e0 (A : Engine.Ext Fq) : (0 : Engine.Ext Fq).act A = 0 := Engine.Ext.ev_injective (by simp)
  rw [folds]
  swap
  · intro i' m' _ h2; omega
  simp only [Engine.fold, line, sum_range_one, show List.range (2 * 2 - 2) = [0, 1] from rfl, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, ↓reduceIte, one_ne_zero, e1, e2,
    Pi.zero_apply, e0, sub_zero]
  rfl
theorem last_at_of [gyre.Ext] (h : Now c 1 w X Y Z) (e : c.claims = none) (hf : Reads fresh.val 2944 τ) (K : Plan Fq) (i : ℕ) :
    LastAt fresh K c (folds τ K i 1 w X Y Z) := by
  have sh := h.shape
  rw [e] at sh
  have hl := sh.1.1
  rw [last_eq]
  refine ⟨?_, _, _, rfl, by simp, ask_last_spec sh.1 sh.2 hf, fun o v r ρ ho hv hr =>
    spec_mono (ends_spec sh.1 sh.2 h.z hf ho hv hr) ?_⟩
  · simp [check.Check.is_short, e, core.option.Option.is_none, UScalar.eq_equiv, hl]
  · rintro (_ | s) ⟨h1, h2⟩
    · exact if_pos (h1.1 rfl)
    · exact ⟨_, _, if_neg fun h => by simpa using h1.2 h, h2 s rfl, by simp, fun o' v' ho' hv' =>
        spec_mono (ends_meet_spec ho' hv') fun b hb => if_congr hb.symm rfl rfl⟩
theorem fold_at_of [gyre.Ext] (hf : Reads fresh.val 2944 τ) (K : Plan Fq) : ∀ (i : ℕ) {c M w X Y Z}, Now c M w X Y Z → i < 6 → 2 ≤ M →
    M ≤ 16 ^ (i + 1) → FoldAt fresh K (i + 1) (5 - i) c (folds τ K (i + 1) M w X Y Z) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro c M w X Y Z h hi h2 hM
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  rw [folds_succ, FoldAt]
  refine ⟨?_, by omega, _, _, rfl, by simp [flat_get], fun a ha => ⟨?_, fun o v r ρ ho hv hr => ?_⟩⟩
  · have sh := h.shape
    unfold check.Check.is_short
    cases e : c.claims with
    | none => rw [e] at sh; simp [core.option.Option.is_none, UScalar.eq_equiv, sh.1.1]
    | some _ => simp [core.option.Option.is_none]
  · have := ask_now h hf a (by omega)
    simp only [ha, show ∀ u, 480 * (5 - i) + 16 * u = 16 * (30 * (5 - i) + u) from fun u => by omega] at this
    exact this
  · refine spec_mono (fold_now h hf a (by omega) ho hv hr) fun c' ⟨e, h'⟩ => ?_
    simp only [ha, show ∀ u, 480 * (5 - i) + 16 * u = 16 * (30 * (5 - i) + u) from fun u => by omega,
      show (m + 2 + 15) / 16 = (m + 17) / 16 from rfl] at h'
    by_cases one : (m + 17) / 16 = 1
    · rw [one] at h'
      refine .inl ?_
      beta_reduce
      rw [one]
      exact last_at_of h' e hf K i
    · obtain _ | i := i
      · omega
      · have := ih i (by omega) h' (by omega) (by omega) (by rw [pow_succ 16 (i + 1)] at hM; omega)
        rw [show 5 - i = 5 - (i + 1) + 1 by omega] at this
        exact .inr this
theorem check_new_spec [gyre.Ext] {claims : check.Claims} {cs : List (Claim Fq)} (hc : ClaimsAre claims cs) (h16 : cs.length ≤ 16 ^ 6)
    {γ : Word16} {ρ : Engine.Ext Fq} (hγ : ExtIs γ ρ) : check.Check.new claims γ ⦃ c => Now c cs.length ρ.pow
      (fun s => (ρ.pow (16 * (s / 16))).act (.of (cs.getD s 0).1)) (fun s => .of (cs.getD s 0).2.1)
      (∑ s ∈ range cs.length, (ρ.pow s).act (.of (cs.getD s 0).2.2)) ⦄ := by
  unfold check.Check.new check.Check.new_loop0 check.Check.new_loop1
  obtain ⟨hx, hy, hz⟩ := claimsAre_iff.1 hc
  have out (i : ℕ) (hi : cs.length ≤ i) : cs.getD i (0, 0, 0) = (0, 0, 0) := List.getD_eq_default _ _ hi
  have big := usize_big
  let h (i : ℕ) : Fq := (cs.getD i (0, 0, 0)).2.2
  refine spec_bind (fill_spec hx (fun i hi => by rw [out i hi]) (by omega)) fun x hx => spec_bind (fill_spec hy
    (fun i hi => by rw [out i hi]) (by omega)) fun y hy => spec_bind (fill_spec hz (fun i hi => by rw [out i hi]) (by omega))
    fun z hz => spec_bind (constant_spec is_one) fun a ha => ?_
  set m := (cs.length + 15) / 16 with hm
  have h0 : Row (Array.repeat 16#usize a).val 16 fun j => if j < 1 then ρ.pow j else .of 1 :=
    (row_replicate ha 16).congr fun j _ => by
      split_ifs with c
      · rw [show j = 0 by omega]; rfl
      · rfl
  refine spec_bind (index_loop _ (fun k (n : Array Word16 16#usize) => 1 ≤ k ∧ Row n.val 16 fun j => if j < k then ρ.pow j else .of 1)
    (fun n => Row n.val 16 ρ.pow) _ _ _ (by simp) ⟨le_rfl, h0⟩ ?_ ?_) fun n hn => ?_
  · rintro j it it' n hj e ⟨h1, h2⟩
    have hj' : j.val < 16 := by simpa using hj
    simp only [check.Check.new_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (row_array h2 rfl (by omega)) fun b hb => spec_bind (times_spec hb hγ) fun p hp => ?_
    step as ⟨n', hn'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hn', Array.set_val_eq]
    refine h2.set (hp.of_eq ?_) fun k _ hk => if_congr (by omega) rfl rfl
    rw [if_pos (by omega), if_pos (by omega), show j.val = i.val + 1 by omega]; rfl
  · rintro it it' n e ⟨-, h2⟩
    simp only [check.Check.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2.congr fun j hj => if_pos (by simpa using hj)⟩
  refine spec_bind (row_array hn rfl (by simp)) fun b hb => spec_bind (times_spec hb hγ) fun st hst => ?_
  have lx := hx.1
  step as ⟨i1, _⟩
  refine spec_bind (constant_spec is_one) fun one hone => ?_
  step as ⟨k, hk⟩
  have ek : k.val = m := by simp [hk, lx]
  refine spec_bind (index_loop _ (fun k (p : field.Shares × alloc.vec.Vec Word16 × Word16 × Word16) => p.1 = z ∧
      Row p.2.1.val k (fun s => ρ.pow (16 * s)) ∧ ExtIs p.2.2.1 (ρ.pow (16 * k)) ∧
      ExtIs p.2.2.2 (∑ s ∈ range (16 * k), (ρ.pow s).act (.of (h s))))
    (fun p => p.1 = z ∧ Row p.2.1.val m (fun s => ρ.pow (16 * s)) ∧ ExtIs p.2.2 (∑ s ∈ range (16 * m), (ρ.pow s).act (.of (h s))))
    _ _ _ (by simp) ⟨rfl, ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, hone, zero_is⟩ ?_ ?_) ?_
  · rintro s it it' ⟨z', o, wt, acc⟩ hs e ⟨rfl, h1, h2, h3⟩
    simp only [check.Check.new_loop1.body, e, bind_tc_ok, lift]
    refine spec_bind (row_push h1 h2 (by omega)) fun o' ho' => ?_
    step as ⟨p, hp⟩
    refine spec_bind (weigh_spec (by simpa using hn) (n := 16 * m) (f := h) (by rw [deref_val]; exact hz.reads) (by omega)) fun d hd =>
      spec_bind (times_spec h2 hd) fun t ht => spec_bind (plus_spec h3 ht) fun acc' hacc => spec_bind (times_spec h2 hst)
      fun wt' hwt => (spec_ok _).2 ⟨_, rfl, rfl, ho', hwt.of_eq (Engine.Ext.ev_injective ?_), hacc.of_eq (Engine.Ext.ev_injective ?_)⟩
    · simp; ring
    · rw [Nat.mul_succ, sum_range_add, hp]
      simp only [Engine.Ext.ev_add, Engine.Ext.ev_mul, Engine.Ext.ev_sum, Engine.Ext.ev_smul, Engine.Ext.ev_pow, Engine.Ext.ev_act,
        Engine.Ext.ev_of, Finset.mul_sum, pow_add]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  · rintro it it' ⟨z', o, wt, acc⟩ e ⟨h0, h1, -, h3⟩
    simp only [check.Check.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, ek ▸ h1, ek ▸ h3⟩
  rintro ⟨z', o, acc⟩ ⟨rfl, h1, h2⟩
  have zero (r : Engine.Ext Fq) : r.act (.of (0 : Fq)) = 0 := Engine.Ext.ev_injective (by simp)
  refine (spec_ok _).2 ⟨hn, h2.of_eq (sum_subset (range_subset_range.2 (by omega)) fun s _ hs => ?_).symm,
    fun i hi => ?_, fun i hi => ?_, by omega, _, _, _, h1, hx, hy, rfl, rfl⟩
  · simp only [h, out s (by simpa using hs), zero]
  · exact (congrArg (fun g : Claim Fq => (ρ.pow (16 * (i / 16))).act (.of g.1)) (out i hi)).trans (zero _)
  · exact (congrArg (fun g : Claim Fq => Engine.Ext.of g.2.1) (out i hi)).trans (Engine.Ext.ev_injective (by simp))
/-- **The check.** From the claims of a batch, the code runs the program `check` up to the lock. -/
theorem check_new [gyre.Ext] (τ : ℕ → Fq) (fresh : Slice U32) (hf : Holds fresh.val ((List.range 2944).map τ)) (claims : check.Claims)
    (cs : List (Claim Fq)) (hc : ClaimsAre claims cs) (h2 : 2 ≤ cs.length) (h16 : cs.length ≤ 16 ^ 6) (K : Plan Fq) :
    ∃ f, check τ cs K = .coin f ∧ ∀ γ ρ, ExtIs γ ρ → check.Check.new claims γ ⦃ c => FoldAt fresh K 6 0 c (f ρ) ⦄ :=
  ⟨_, if_neg (by omega), fun _ _ hγ => spec_mono (check_new_spec hc h16 hγ) fun _ h =>
    fold_at_of (holds_range.1 hf).reads K 5 h (by norm_num) h2 h16⟩
end Refine.Gyre
