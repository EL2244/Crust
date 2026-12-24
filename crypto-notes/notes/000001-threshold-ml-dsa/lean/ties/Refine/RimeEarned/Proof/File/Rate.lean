import Refine.RimeEarned.Proof.File.Image
import Refine.RimeEarned.Proof.File.Read
/-! # Rate -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics Files ControlFlow
namespace Rates
/-- The squares of a trial on the index e and the values β. -/
def square (g : Group) (F : File) (e : ℕ) (β : List ℕ) (n : ℕ) : ℕ := ∑ p ∈ range n, ((F.off g e β).1 p).natAbs ^ 2
def size (u : ℕ → ℤ) : ℕ := (range 256).sup fun p => (u p).natAbs
def large (g : Group) (F : File) (e : ℕ) (β : List ℕ) : ℕ := size (F.off g e β).1
theorem size_congr {u v : ℕ → ℤ} (h : ∀ p < 256, u p = v p) : size u = size v := by
  unfold size; exact sup_congr rfl fun p hp => by rw [h p (mem_range.1 hp)]
theorem nats_at {ty} {n} {l : List (UScalar ty)} {f} (h : NatsAre n l f) : l.length = n ∧ ∀ p < n, (l[p]!).val = f p := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun p hp => ?_⟩
  have := congrArg (·[p]?) h
  simpa [nats, hp, hl, getElem!_pos l p (hl ▸ hp)] using this
theorem nats_get' {ty} (l : List (UScalar ty)) {i : ℕ} (h : i < l.length) : (nats l)[i]! = (l[i]!).val := by
  rw [getElem!_pos (nats l) _ (by simpa using h), getElem!_pos l _ h]; simp [nats]
theorem decide_of {p : Prop} {i : Decidable p} {b : Bool} (h : b = true ↔ p) : @decide p i = b :=
  Bool.eq_iff_iff.2 (decide_eq_true_iff.trans h.symm)
theorem abs32 (a : I32) : core.num.I32.unsigned_abs a ⦃ r => r.val = a.val.natAbs ⦄ := by
  unfold core.num.I32.unsigned_abs
  exact (spec_ok _).2 (u32_mk_val _ (by scalar_tac))
theorem norm_spec (a : SignedPoly) {u : ℕ → ℤ} (h : ∀ p < 256, (a.val[p]!).val = u p ∧ |u p| ≤ 2 ^ 23 + 2 ^ 19) :
    mldsa.ring.signed_norm a ⦃ r => r.val = size u ⦄ := by
  have sv (j : ℕ) (hj : j < 256) : (si a)[j] = u j := (Mldsa.si_getElem _ _ hj).trans (h _ hj).1
  refine spec_mono (Mldsa.signed_norm_spec a ((Mldsa.norm1_lt _ (by norm_num)).2 fun j => ?_)) fun r e => ?_
  · have := abs_le.1 (h j.val j.2).2
    rw [Fin.getElem_fin, sv _ j.2]; omega
  · refine e.trans (eq_of_forall_ge_iff fun B => ?_)
    rw [Mldsa.norm1_le, size, Finset.sup_le_iff]
    exact ⟨fun a j hj => by rw [← sv j (mem_range.1 hj)]; exact a ⟨j, mem_range.1 hj⟩, fun a j => by
      rw [Fin.getElem_fin, sv _ j.2]; exact a j.val (mem_range.2 j.2)⟩
theorem widest_spec : file.WIDEST ⦃ r => r.val = 2 ^ 18 ⦄ := by
  unfold file.WIDEST
  step as ⟨i, ei⟩
  rw [ei]; simp [U32.size, U32.numBits]
theorem hints_spec (h : IsGroup gx g) (base : Slice U16) (hl : 256 ≤ base.val.length) (o : Slice U32) {O} (ho : IsImage g.ρ o.val O) :
    file.hints gx base o ⦃ r => r.val = g.hints (nats base.val) O ∧ r.val ≤ 2 ^ 25 ⦄ := by
  have hq : q = 8380417 := rfl
  have hQ := q_val
  have hc := cell_val
  have zL := h.row.sizes.L0
  have zT := h.row.sizes.T
  have zW := h.row.sizes.W
  have eL := h.row.l0
  have eT := h.row.t
  have eW := h.row.bw
  obtain ⟨lo, vo⟩ := nats_at ho.1
  have zP := h.row.sizes.nP
  unfold file.hints Group.hints
  simp only [bind_tc_ok, lift]
  have ct := usize_cast_u64 gx.row.t
  step as ⟨i1, e1⟩
  have e1 : i1.val = g.ρ.T * 2 ^ 40 := by
    rw [e1, ct, eT, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  step as ⟨i2, e2⟩
  have b2 : i2.val ≤ i1.val := e2 ▸ Nat.div_le_self _ _
  step as ⟨i3, e3⟩
  have e3 : i3.val = 2 ^ 28 := by rw [e3]; simp [U64.size, U64.numBits]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step with width_spec i5 (by omega) as ⟨u, hu⟩
  rw [e5, e4, e3, e2, e1, eW] at hu
  generalize (6 * (g.ρ.T * 2 ^ 40 / g.ρ.bW + 2 ^ 28)).sqrt = w at hu
  unfold file.hints_loop
  refine index_loop _ (fun k (t : U64) => t.val = ∑ p ∈ range k,
    tri w (G / 2 - |place ((g.ρ.wide.dA * ((nats base.val)[p]! % g.ρ.L0 : ℕ) + O p) % (q - 1))|) ∧ t.val ≤ 2 ^ 17 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' t hp n ⟨a1, a2⟩
    have hp : p.val < 256 := hp
    simp only [file.hints_loop.body, n, bind_tc_ok, lift]
    step with slice_index base p (by omega) as ⟨j1, f1⟩
    have v1 : (nats base.val)[p.val]! = j1.val := by rw [nats_get' _ (by omega), f1]
    have c1 : (core.convert.num.FromU32U16.from j1).val = j1.val := by simp
    step as ⟨β, eβ⟩
    have b1 : β.val < g.ρ.L0 := by rw [eβ, eL]; exact Nat.mod_lt _ (by omega)
    step as ⟨i, ei⟩
    have ei : i.val = g.ρ.wide.dA := by rw [ei, hc, eL]; rfl
    have m : i.val * β.val ≤ 523776 := by
      rw [ei, show 523776 = G from rfl, ← zL.2.2, Nat.mul_comm]; exact Nat.mul_le_mul_right _ b1.le
    step as ⟨j3, f3⟩
    step with slice_index o p (by omega) as ⟨j4, f4⟩
    have v4 := vo p.val (by omega)
    have b4 := ho.2 p.val (by omega)
    rw [← f4] at v4
    step as ⟨j5, f5⟩
    step as ⟨j6, f6⟩
    step as ⟨j7, f7⟩
    have b7 : j7.val < j6.val := f7 ▸ Nat.mod_lt _ (by omega)
    step with centred_spec j7 (by omega) as ⟨pl, ep⟩
    step with tri_spec hu pl as ⟨j8, f8⟩
    have b8 : j8.val ≤ 2 ^ 17 := f8 ▸ tri_le _ _
    have c8 : (core.convert.num.FromU64U32.from j8).val = j8.val := by simp
    step as ⟨j10, f10⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [f10, c8, a1, f8, ep, sum_range_succ, v1, ← v4, ← ei, f7, f5, f3, f6, hQ, hq, eβ, c1, eL]
    push_cast; rfl
  · rintro it it' t n a
    simp only [file.hints_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
theorem trial_spec (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.k = g.ρ.k) (e : U16) (beta : Slice U8) (hl : beta.val.length = 256) (s : file.Rate)
    (h1 : s.hints.val ≤ 2 ^ 32) (h2 : s.squares.val ≤ 2 ^ 63) :
    file.File.trial f gx e beta s ⦃ t => t.turns = s.turns ∧ t.hints.val ≤ s.hints.val + 2 ^ 25 ∧ t.squares.val ≤ s.squares.val + 2 ^ 56 ∧
      t.hints.val = s.hints.val + g.hints (nats beta.val) (F.off g e.val (nats beta.val)).2 ∧
      t.squares.val = s.squares.val + square g F e.val (nats beta.val) 256 ∧ t.largest.val = max s.largest.val (large g F e.val (nats beta.val)) ∧
      t.most.val = max s.most.val (g.hints (nats beta.val) (F.off g e.val (nats beta.val)).2) ⦄ := by
  unfold file.File.trial file.File.trial_loop0
  refine spec_bind (fill_loop _ (fun p (v : U16) => v.val = (beta.val[p]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro p it it' z _ hp e _ _
    have hp : p.val < 256 := hp
    simp only [file.File.trial_loop0.body, e, bind_tc_ok, lift]
    step with slice_index beta p (by omega) as ⟨a, ea⟩
    step as ⟨z', ez⟩
    exact ⟨core.convert.num.FromU16U8.from a, by rw [← ea]; simp, by rw [ez]⟩
  · intro it it' z e; simp [file.File.trial_loop0.body, e]
  rintro base ⟨hbase, -⟩
  have lb : base.val.length = 256 := base.property
  have eb : nats base.to_slice.val = nats beta.val := by
    rw [Array.val_to_slice]
    exact ext_get (by simp [hl]) fun j hj => by
      have hj : j < 256 := by simpa using hj
      rw [nats_get' _ (by omega), nats_get' _ (by omega), hbase j (Nat.zero_le _) hj]
  simp only [lift, bind_tc_ok]
  step with off_spec h hf hk e base.to_slice (by simp) as ⟨o, ho⟩
  rw [eb] at ho
  obtain ⟨-, ⟨u₀, eu, hu⟩, ho⟩ := ho
  refine spec_bind (norm_spec o.u0 hu) fun n en => ?_
  have en : n.val = large g F e.val (nats beta.val) :=
    en.trans (size_congr fun p hp => by rw [eu, RimeCappedLevers.File.lift, if_pos hp])
  step as ⟨m, em⟩
  have em : m.val = max s.largest.val n.val := by rw [em]; simp
  refine spec_bind (hints_spec h base.to_slice (by simp) o.o.deref (O := (F.off g e.val (nats beta.val)).2) (by rw [deref_val]; exact ho)) fun y ⟨ey, by'⟩ => ?_
  rw [eb] at ey
  step as ⟨m', em'⟩
  have em' : m'.val = max s.most.val y.val := by rw [em']; simp
  step as ⟨z, ez⟩
  let I (k : ℕ) (t : U64) : Prop := t.val ≤ s.squares.val + 2 ^ 48 * k ∧ t.val = s.squares.val + square g F e.val (nats beta.val) k
  refine spec_bind (Pₘ := I 256) ?_ fun t ⟨a2, a4⟩ => (spec_ok _).2 ⟨rfl, by dsimp only; omega, a2, ey ▸ ez, a4, en ▸ em, ey ▸ em'⟩
  unfold file.File.trial_loop1
  refine index_loop _ I _ _ _ _ (by simp) (by simp [I, square]) ?_ ?_
  · rintro p it it' t hp n ⟨a2, a4⟩
    have hp : p.val < 256 := hp
    simp only [file.File.trial_loop1.body, n, bind_tc_ok, lift]
    step with array_index o.u0 p hp as ⟨i11, e11⟩
    step with abs32 i11 as ⟨i12, e12⟩
    step with array_index o.u0 p hp as ⟨i14, e14⟩
    step with abs32 i14 as ⟨i15, e15⟩
    obtain ⟨u1, u2⟩ := hu p.val hp
    rw [e11, u1] at e12
    rw [e14, u1, ← e12] at e15
    have b12 : i12.val ≤ 2 ^ 24 := by rw [e12]; have := abs_le.1 u2; omega
    have f12 : (core.convert.num.FromU64U32.from i12).val = i12.val := by simp
    have f15 : (core.convert.num.FromU64U32.from i15).val = i12.val := by rw [← e15]; simp
    have m2 : i12.val * i12.val ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul b12 b12
    step as ⟨i17, e17⟩
    rw [f12, f15] at e17
    step as ⟨i18, e18⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [e18, a4, e17, square, square, sum_range_succ, Nat.add_assoc, eu, RimeCappedLevers.File.lift, if_pos hp, e12, pow_two]
  · rintro it it' t n a
    simp only [file.File.trial_loop1.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩
theorem v0_small (F : File) (p) : |F.v0 p| ≤ 2 ^ 23 + 2 ^ 19 := by have := v0_range F p; rw [abs_le]; omega
theorem turns_spec {F : File} (n : U32) (en : n.val = size F.v0) :
    (if n != 0#u32 then do let i ← 1#u32 <<< 17#i32; ok (decide (n ≤ i)) else ok false : Result Bool)
      ⦃ b => b = true ↔ (∃ p < 256, F.v0 p ≠ 0) ∧ ∀ p < 256, |F.v0 p| ≤ 2 ^ 17 ⦄ := by
  have key (B : ℕ) : n.val ≤ B ↔ ∀ p < 256, (F.v0 p).natAbs ≤ B := by
    rw [en, size, Finset.sup_le_iff]; exact forall_congr' fun p => by rw [mem_range]
  have z : (n != 0#u32) = true ↔ ∃ p < 256, F.v0 p ≠ 0 := by
    rw [bne_iff_ne, Ne, UScalar.eq_equiv, show (0#u32 : U32).val = 0 from rfl, ← Nat.le_zero, key, not_forall]
    exact exists_congr fun p => by rw [Classical.not_imp, Nat.le_zero, Int.natAbs_eq_zero]
  split
  · next c =>
    step as ⟨i, ei⟩
    have ei : i.val = 2 ^ 17 := by rw [ei]; simp [U32.size, U32.numBits]
    rw [decide_eq_true_iff, UScalar.le_equiv, ei, key, and_iff_right (z.1 c)]
    exact forall₂_congr fun p _ => by rw [abs_le]; omega
  · next c => exact (spec_ok _).2 ⟨nofun, fun a => absurd (z.2 a.1) c⟩
end Rates
open Rates
theorem rate_spec (C : Laws φ) (h : IsGroup gx g) {f F} (hf : IsFile f F) (hk : F.gid = g.gid → F.k = g.ρ.k) (seed) :
    file.File.rate f gx seed
    ⦃ (Gives (fun r z => z = ⟨r.hints.val, r.squares.val, r.largest.val, r.most.val, r.turns⟩) · (F.rate φ g (bytes seed.val))) ⦄ := by
  have := usize_big
  have zL := h.row.sizes.L0
  have zT := h.row.sizes.T
  have zW := h.row.sizes.W
  have eL := h.row.l0
  have eT := h.row.t
  have eW := h.row.bw
  unfold file.File.rate
  simp only [lift, bind_tc_ok, ct.open_slice]
  rw [array_ne]
  simp only [bind_tc_ok, lift]
  by_cases c : F.gid = g.gid
  swap
  · rw [if_pos (by simpa using fun e => c (by rw [← hf.names.1, ← h.names.2.1, e])), spec_ok, File.rate, need_neg fun k => c k.1]; rfl
  have c' : f.gid = gx.gid := by
    have e : f.gid.val = gx.gid.val := bytes_injective (by rw [hf.names.1, h.names.2.1, c])
    exact Aeneas.Std.Array.ext _ _ e
  rw [if_neg (by simp [c'])]
  refine spec_bind (same_spec _ _) fun z hz => ?_
  have e0 : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by decide
  rw [Array.val_to_slice, Array.val_to_slice] at hz
  split <;> rename_i d
  · rw [spec_ok, File.rate, need_neg fun k => k.2 (by rw [hz.1 d, e0])]; rfl
  have nz : bytes seed.val ≠ List.replicate 32 0 := fun k => d (hz.2 (bytes_injective (k.trans e0.symm)))
  refine spec_bind (norm_spec f.v0 (u := F.v0) fun p hp => ⟨hf.v0 p hp, v0_small F p⟩) fun i6 e6 => ?_
  refine spec_bind (turns_spec i6 e6) fun tn et => ?_
  have e7 : (UScalar.cast .U8 file.TRIALS).val = 64 := by unfold file.TRIALS; rfl
  generalize UScalar.cast .U8 file.TRIALS = i7 at e7
  let S (r : ℕ) := φ.H "rate" [F.fd, bytes seed.val, le 1 r] (2 + room g.ρ.L0 256)
  let D (r : ℕ) := digits ((S r).drop 2) g.ρ.L0 256
  let I (k : ℕ) (s : file.Rate × Bool) : Prop := s.1.turns = tn ∧ s.1.hints.val ≤ 2 ^ 25 * k ∧ s.1.squares.val ≤ 2 ^ 56 * k ∧
    (s.2 = true ↔ ∀ r < k, (D r).isSome) ∧ (s.2 = true → s.1.hints.val = ∑ r ∈ range k,
      g.hints ((D r).getD default) (F.off g (num (S r) 0 2) ((D r).getD default)).2 ∧
      s.1.squares.val = ∑ r ∈ range k, square g F (num (S r) 0 2) ((D r).getD default) 256 ∧
      s.1.largest.val = ((range k).sup fun r => large g F (num (S r) 0 2) ((D r).getD default)) ∧
      s.1.most.val = (range k).sup fun r => g.hints ((D r).getD default) (F.off g (num (S r) 0 2) ((D r).getD default)).2)
  refine spec_bind (?_ : WP.spec _ (I 64)) ?_
  · unfold file.File.rate_loop
    refine span_loop steps8 _ I _ _ _ _ ⟨rfl, le_rfl, le_rfl, by simp, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ ?_ ?_
    · rintro r it it' ⟨s, b⟩ - hr e ⟨a0, a1, a2, a3, a4⟩
      dsimp only at a0 a1 a2 a3 a4
      rw [e7] at hr
      simp only [file.File.rate_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (h_spec _ "rate" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
      refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
      refine spec_bind (part_spec h1 _ (by simp [l1, l0]; omega)) fun f1' ⟨h1', l1'⟩ => ?_
      refine spec_bind (part_spec h1' _ (by simp [l1', l1, l0]; omega)) fun f2 ⟨h2, _⟩ => ?_
      refine spec_bind (room_spec _ _ (by omega) (by simp)) fun n ⟨en, _⟩ => ?_
      step as ⟨n2, en2⟩
      refine spec_bind (stream_spec C h2 n2) fun v ⟨ev, lv⟩ => ?_
      have lv : 2 ≤ v.val.length := by have : v.val.length = n2.val := lv; omega
      have eS : bytes v.val = S r.val := by rw [ev, en2, en, eL]; simp [S, Head.hash, le_one, hf.names.2]
      step as ⟨s3, es3, _⟩
      refine spec_bind (digits_spec _ _ _ (by omega) (by simp)) fun o eo => ?_
      have eD : o.map (nats ·.val) = D r.val := by rw [eo, es3, eL, bytes_drop, eS]; rfl
      cases o with
      | none =>
        refine (spec_ok _).2 (.inl ⟨_, rfl, a0, by dsimp only; omega, by dsimp only; omega, ⟨nofun, fun a => ?_⟩, nofun⟩)
        have := a r.val (Nat.lt_succ_self _)
        rw [← eD] at this
        cases this
      | some beta =>
        obtain ⟨d1, d2⟩ := digits_range (by omega) eD.symm
        refine spec_bind (vec_index v 0#usize (by simp; omega)) fun j0 f0 => spec_bind (vec_index v 1#usize (by simp; omega)) fun j1 f1 => ?_
        have ee : (core.num.U16.from_le_bytes (Array.make 2#usize [j0, j1])).val = num (S r.val) 0 2 := by
          rw [u16_from_le, ← eS, num, ← bytes_part, f0, f1]
          generalize v.val = l at lv
          match l, lv with | _ :: _ :: _, _ => rfl
        refine spec_bind (trial_spec h hf (hk c) _ _ (by simpa using d1) s (by omega) (by omega))
          fun t ⟨t0, t1, t2, t3, t4, t5, t6⟩ => (spec_ok _).2 (.inl ⟨_, rfl, t0.trans a0, by dsimp only; omega, by dsimp only; omega, ?_, fun hb => ?_⟩)
        · rw [a3, Nat.forall_lt_succ_right, ← eD]; simp
        · obtain ⟨b1, b2, b3, b4⟩ := a4 hb
          rw [ee] at t3 t4 t5 t6
          rw [sum_range_succ, sum_range_succ, range_add_one, sup_insert, sup_insert, ← b1, ← b2, ← b3, ← b4, ← eD]
          exact ⟨by simpa using t3, by simpa using t4, by simpa [max_comm] using t5, by simpa [max_comm] using t6⟩
    · rintro it it' ⟨s, b⟩ e a
      simp only [file.File.rate_loop.body, e, bind_tc_ok]
      rw [e7] at a
      exact (spec_ok _).2 ⟨_, rfl, a⟩
  rintro ⟨s, b⟩ ⟨a0, -, -, a3, a4⟩
  dsimp only at a0 a3 a4
  show WP.spec (if b = true then _ else _) _
  split
  · next hb =>
    obtain ⟨b1, b2, b3, b4⟩ := a4 hb
    rw [spec_ok, File.rate, need_pos ⟨c, nz⟩]
    dsimp only
    rw [show every 64 (fun r => digits ((φ.H "rate" [F.fd, bytes seed.val, le 1 r] (2 + room g.ρ.L0 256)).drop 2) g.ρ.L0 256) = _ from if_pos (a3.1 hb)]
    show RimeCappedLevers.Rate.mk _ _ _ _ _ = _
    rw [b1, b2, b3, b4, a0]
    exact congrArg (RimeCappedLevers.Rate.mk _ _ _ _) (decide_of et)
  · next hb =>
    rw [spec_ok, File.rate, need_pos ⟨c, nz⟩]
    dsimp only
    rw [show every 64 (fun r => digits ((φ.H "rate" [F.fd, bytes seed.val, le 1 r] (2 + room g.ρ.L0 256)).drop 2) g.ρ.L0 256) = _ from if_neg (fun a => hb (a3.2 a))]; rfl
theorem serves_spec (h : IsGroup gx g) (base : Slice U16) (hl : 256 ≤ base.val.length) {w u o} (hw : IsOffset g.ρ w u o) :
    file.serves gx base w ⦃ b => b = true ↔ ¬ ((∃ p < 256, 2 ^ 18 ≤ |u p|) ∨ 8 * 2 ^ 17 < g.hints (nats base.val) o) ⦄ := by
  obtain ⟨-, ⟨u₀, rfl, hu⟩, ho⟩ := hw
  unfold file.serves
  refine spec_bind (norm_spec w.u0 hu) fun n en => spec_bind widest_spec fun j ej => ?_
  have key : n.val < j.val ↔ ¬ ∃ p < 256, 2 ^ 18 ≤ |RimeCappedLevers.File.lift u₀ w.b.val p| := by
    rw [en, ej, size, Finset.sup_lt_iff (by simp)]
    simp only [mem_range, not_exists, not_and, not_le]
    exact forall₂_congr fun p hp => by rw [RimeCappedLevers.File.lift, if_pos hp, Int.abs_eq_natAbs]; omega
  split
  · next c =>
    refine spec_bind (hints_spec h base hl w.o.deref (O := o) (by rw [deref_val]; exact ho)) fun y ⟨ey, _⟩ => ?_
    step as ⟨i, ei⟩
    have ei : i.val = 8 * 2 ^ 17 := by rw [ei]; simp [U64.size, U64.numBits]
    rw [decide_eq_true_iff, UScalar.le_equiv, ei, ey, not_or, and_iff_right (key.1 c), not_lt]
  · next c => exact (spec_ok _).2 ⟨nofun, fun a => absurd (key.2 fun z => a (.inl z)) c⟩
theorem rate_passes_spec : file.FILE_BYTES.val = 619072 ∧
    ∀ r, file.Rate.passes r ⦃ b => b = true ↔ RimeCappedLevers.Rate.Passes ⟨r.hints.val, r.squares.val, r.largest.val, r.most.val, r.turns⟩ ⦄ := by
  refine ⟨by unfold file.FILE_BYTES; rfl, fun r => ?_⟩
  have ht : file.TRIALS.val = 64 := by unfold file.TRIALS; rfl
  unfold file.Rate.passes RimeCappedLevers.Rate.Passes
  split
  swap
  · next c => exact (spec_ok _).2 ⟨nofun, fun a => absurd a.1 c⟩
  next c =>
  refine spec_bind widest_spec fun j ej => ?_
  split
  swap
  · next d => exact (spec_ok _).2 ⟨nofun, fun a => absurd (show r.largest.val < j.val from ej ▸ a.2.1) d⟩
  next d =>
  step as ⟨i0, e0⟩
  have e0 : i0.val = 8 * 2 ^ 17 := by rw [e0]; simp [U64.size, U64.numBits]
  split
  swap
  · next d0 => exact (spec_ok _).2 ⟨nofun, fun a => absurd (show r.most.val ≤ i0.val from e0 ▸ a.2.2.1) d0⟩
  next d0 =>
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have e1 : i1.val = 64 * 4 * 2 ^ 17 := by rw [e1, ei, ht]; simp [U64.size, U64.numBits]
  split
  swap
  · next d' => exact (spec_ok _).2 ⟨nofun, fun a => absurd (show r.hints.val ≤ i1.val from e1 ▸ a.2.2.2.1) d'⟩
  next d' =>
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3 : i3.val = 64 * 256 * 2 ^ 32 := by rw [e3, e2, ht]; simp [U64.size, U64.numBits]
  rw [decide_eq_true_iff, UScalar.le_equiv, e3]
  exact ⟨fun a => ⟨c, ej ▸ d, e0 ▸ d0, e1 ▸ d', a⟩, fun a => a.2.2.2.2⟩
end Refine.RimeEarned
