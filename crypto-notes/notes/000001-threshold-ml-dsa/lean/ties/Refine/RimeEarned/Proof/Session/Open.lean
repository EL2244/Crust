import Refine.RimeEarned.Proof.Session.Pads
import Refine.RimeEarned.Proof.Session.Seated
import Refine.RimeEarned.Proof.Respond.Tags
/-! # Open -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {sx : signer.Signer} {a : Signer} {y : process.Process} {p : Process}

namespace Early
theorem slice_part (l : List U8) (i j n : ℕ) (h : j = i + n) : bytes (List.slice i j l) = part (bytes l) i n := by
  rw [List.slice, part, bytes_take, bytes_drop, h, Nat.add_sub_cancel_left]
theorem part_part {T : Type} (l : List T) (i n j k : ℕ) (h : j + k ≤ n) : part (part l i n) j k = part l (i + j) k := by
  rw [part, part, part, List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
theorem part_add {T : Type} (l : List T) (i j k : ℕ) : part l i (j + k) = part l i j ++ part l (i + j) k := by
  rw [part, part, part, List.take_add, List.drop_drop]
theorem part_length {T : Type} (l : List T) (i n : ℕ) (h : i + n ≤ l.length) : (part l i n).length = n := by
  simp [part]; omega
/-- The place of a member is the number of members below it. -/
theorem idxOf_members {set o : ℕ} (ho : o < 64) (h : set.testBit o) :
    (ρ.members set).idxOf (o + ρ.base) = (ρ.members (set % 2 ^ o)).length := by
  have e : List.range 64 = List.range o ++ o :: List.range' (o + 1) (63 - o) := by
    rw [← List.range'_succ, List.range_eq_range', List.range_eq_range', show 64 = o + (63 - o + 1) by omega, ← List.range'_append_1]
    simp
  have e1 : (List.range o).filter (set % 2 ^ o).testBit = (List.range o).filter set.testBit :=
    List.filter_congr fun i hi => by simp [Nat.testBit_mod_two_pow, List.mem_range.1 hi]
  have e2 : (o :: List.range' (o + 1) (63 - o)).filter (set % 2 ^ o).testBit = [] :=
    List.filter_eq_nil_iff.2 fun i hi => by
      have : ¬ i < o := by simp [List.mem_range'_1] at hi; omega
      simp [Nat.testBit_mod_two_pow, this]
  rw [Row.members, Row.members, e, List.filter_append, List.filter_append, e1, e2, List.filter_cons_of_pos h, List.map_append,
    List.idxOf_append_of_notMem (by simp)]
  simp
theorem own_place_spec (hs : IsSigner sx a) (set : U64) (named : Slice U8) (hn : named.val.length = a.g.ρ.setLen) :
    session.own_place sx set named ⦃ (Gives (fun v _ => v.val = (a.g.ρ.members set.val).idxOf a.i) ·
      (need (bytes named.val = (le 8 set.val).take a.g.ρ.setLen ∧ a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val) .refused)) ⦄ := by
  have row := hs.group.row
  have zN := row.sizes.N
  obtain ⟨p1, p2, p3⟩ := hs.party
  have l8 : a.g.ρ.setLen ≤ 8 := by unfold Row.setLen; split <;> omega
  unfold session.own_place
  refine spec_bind (first_party_spec row) fun i hi => ?_
  step as ⟨own, eo⟩
  have ei : a.i = own.val + a.g.ρ.base := by omega
  simp only [lift, bind_tc_ok]
  step as ⟨s, s1, s2⟩
  step as ⟨b, hb⟩
  have eb : b = true ↔ bytes named.val = (le 8 set.val).take a.g.ρ.setLen := by
    rw [hb, ← u64_to_le, ← bytes_take, bytes_inj, s1, ← hn]; simp [List.slice]
  split
  swap
  · next c => rw [need_neg fun k => c (eb.2 k.1)]; exact (spec_ok _).2 rfl
  next c1 =>
  refine spec_bind (quorum_spec row set) fun q hq => ?_
  split
  swap
  · next c => rw [need_neg fun k => c (hq.2 k.2.1)]; exact (spec_ok _).2 rfl
  next c2 =>
  step as ⟨i2, h2⟩
  have eb1 : (i2 &&& 1#u64).val = if set.val.testBit own.val then 1 else 0 := by
    rw [UScalar.val_and, h2, show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    split <;> rename_i c <;> simp at c <;> omega
  have em : a.i ∈ a.g.ρ.members set.val ↔ set.val.testBit own.val := by
    rw [mem_members, ei, Nat.add_sub_cancel]; exact ⟨fun k => k.2.2, fun k => ⟨by omega, by omega, k⟩⟩
  split
  · next c => rw [need_neg fun k => by rw [c, if_pos (em.1 k.2.2)] at eb1; cases eb1]; exact (spec_ok _).2 rfl
  next c =>
  have bit : set.val.testBit own.val := by
    by_contra k; rw [if_neg k] at eb1; exact c (UScalar.eq_of_val_eq eb1)
  rw [need_pos ⟨eb.1 c1, hq.1 c2, em.2 bit⟩]
  have pw : 2 ^ own.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  step as ⟨i4, h4⟩
  replace h4 : i4.val = 2 ^ own.val := by rw [h4, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using pw)
  have := Nat.two_pow_pos own.val
  step as ⟨i5, h5⟩
  refine spec_bind (members_spec row _) fun v hv => (spec_ok _).2 ?_
  rw [UScalar.val_and, h5, h4, Nat.and_two_pow_sub_one_eq_mod] at hv
  show v.len.val = _
  rw [ei, idxOf_members (by omega) bit, ← hv]; simp

/-- The tests of Open on public values. -/
def tested (p : Process) (d : Committed) (F : File) (set : ℕ) (b : Bytes) : Except Why (Signer × List ℕ) := do
  let a ← d.owner.fits p 2 b
  let ρ := a.g.ρ; let listAt := 137 + ρ.setLen; let stop := listAt + 128 * ρ.T; let list := part b listAt (128 * ρ.T)
  need (b.length = stop + ρ.K * ρ.lenA) .malformed
  let S ← must .malformed (a.g.sums (b.drop stop))
  need (part b 137 ρ.setLen = (le 8 set).take ρ.setLen ∧ ρ.Quorum set ∧ a.i ∈ ρ.members set) .refused
  need (part list (128 * (ρ.members set).idxOf a.i) 128 = d.owner.cm ++ d.cm') .coordinator
  need (F.gid = d.owner.gid ∧ part b 73 64 = F.fd) .refused
  pure (a, S)
/-- What the tests of Open give. -/
def IsTested (φ : Fns) (p : Process) (d : Committed) (F : File) (set : ℕ) (b : Bytes)
    (r : alloc.vec.Vec U8 × alloc.vec.Vec U16 × Array U8 64#usize) (z : Signer × List ℕ) : Prop :=
  let ρ := z.1.g.ρ; let list := part b (137 + ρ.setLen) (128 * ρ.T)
  d.owner.fits p 2 b = .ok z.1 ∧ (ρ.Quorum set ∧ z.1.i ∈ ρ.members set) ∧ b.length ≤ 2 ^ 30 ∧ (Same r.1 list ∧ list.length = 128 * ρ.T) ∧
    (nats r.2.1.val = z.2 ∧ Coarse ρ (ρ.nP * ρ.K) z.2) ∧ bytes r.2.2.val = z.1.g.view φ F.fd set list (b.drop (137 + ρ.setLen + 128 * ρ.T))
theorem open_tests_spec (C : Laws φ) (hy : IsProcess y p) {u d f F} (set : U64) (b : Slice U8) (hu : IsCommitted u d) (hF : IsFile f F) :
    session.open_tests u y f set b ⦃ (Gives (IsTested φ p d F set.val (bytes b.val)) · (tested p d F set.val (bytes b.val))) ⦄ := by
  have := @usize_big
  unfold session.open_tests tested
  refine spec_bind (name_fits_spec hy hu.owner step_vals.2.1 b) fun r hr => ?_
  rcases hr.cases with ⟨sx, a, rfl, e, hs⟩ | ⟨w, rfl, e⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e, err_bind]; exact (spec_ok _).2 rfl
  have hg := hs.group
  have eK := hg.row.k
  have eT := hg.row.t
  have zK := hg.row.sizes.K
  have zT := hg.row.sizes.T
  have zl := hg.row.sizes.len
  have eP : view.PAIR.val = 128 := by simp [view.PAIR]
  have zN : a.g.ρ.setLen ≤ 8 := by unfold Row.setLen; split <;> omega
  have hm : a.g.ρ.K * a.g.ρ.lenA ≤ 129 * 2432 := Nat.mul_le_mul zK.2 zl.1
  simp only [branch_ok, bind_tc_ok, e, ok_bind, head_val, Resp.still_ok hs, hg.sealed, if_true]
  step as ⟨i1, f1⟩
  refine spec_bind (set_len_spec hg.row) fun i2 f2 => ?_
  step as ⟨start, fa⟩
  step as ⟨i5, f5⟩
  step as ⟨stop, fs⟩
  replace fa : start.val = 137 + a.g.ρ.setLen := by omega
  replace fs : stop.val = 137 + a.g.ρ.setLen + 128 * a.g.ρ.T := by rw [eP, eT] at f5; omega
  refine spec_bind (coarse_len_spec hg.row) fun i7 f7 => ?_
  step as ⟨i8, f8⟩
  rw [eK, f7] at f8
  step as ⟨i9, f9⟩
  split
  · next h =>
    rw [need_neg (by simp only [bne_iff_ne] at h; intro k; apply h; simp only [bytes_length] at k; scalar_tac)]
    exact (spec_ok _).2 rfl
  next h =>
  have lb : b.val.length = 137 + a.g.ρ.setLen + 128 * a.g.ρ.T + a.g.ρ.K * a.g.ρ.lenA := by
    simp only [bne_iff_ne, not_not] at h; scalar_tac
  rw [need_pos (by simpa using lb), ok_bind]
  step as ⟨s1, e1, l1⟩
  refine spec_bind (take_sums_spec (g := a.g) hg.row s1 (by scalar_tac)) fun r hr => ?_
  rw [e1, bytes_drop, fs] at hr
  rcases hr.cases with ⟨val, S, rfl, e', hS⟩ | ⟨w, rfl, e'⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e', err_bind]; exact (spec_ok _).2 rfl
  simp only [branch_ok, bind_tc_ok, e', ok_bind]
  step as ⟨i11, f11⟩
  step as ⟨s0, e0, l0⟩
  refine spec_bind (own_place_spec hs set s0 (by scalar_tac)) fun r hr => ?_
  rw [e0, slice_part _ _ _ a.g.ρ.setLen (by omega), show i11.val = 137 by omega] at hr
  rcases hr.cases with ⟨i6, _, rfl, e'', f6⟩ | ⟨w, rfl, e''⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e'', err_bind]; exact (spec_ok _).2 rfl
  have hq : a.g.ρ.Quorum set.val ∧ a.i ∈ a.g.ρ.members set.val := by
    by_contra k; rw [need_neg fun t => k t.2] at e''; cases e''
  have bi : (a.g.ρ.members set.val).idxOf a.i < a.g.ρ.T := (List.idxOf_lt_length_of_mem hq.2).trans_eq hq.1.2
  simp only [branch_ok, bind_tc_ok, e'', ok_bind]
  generalize (a.g.ρ.members set.val).idxOf a.i = n at *
  step as ⟨i12, f12⟩
  rw [f6, eP] at f12
  step as ⟨own, fo⟩
  step as ⟨i13, f13⟩
  step as ⟨s2, e2, l2⟩
  have q1 : bytes s2.val = part (bytes b.val) own.val 64 := by rw [e2]; exact slice_part _ _ _ _ f13
  have sp : part (part (bytes b.val) (137 + a.g.ρ.setLen) (128 * a.g.ρ.T)) (128 * n) 128 =
      part (bytes b.val) own.val 64 ++ part (bytes b.val) (own.val + 64) 64 := by
    rw [part_part _ _ _ _ _ (by omega), ← f12, ← fa, ← fo]; exact part_add _ _ 64 64
  have lc : (part (bytes b.val) own.val 64).length = d.owner.cm.length := by
    rw [part_length _ _ _ (by simp; omega), ← hu.owner.2.2.2.2]; simp
  rw [sp, slice_array_ne, bind_tc_ok]
  split
  · next h =>
    rw [need_neg fun k => (by simpa using h : s2.val ≠ _) (bytes_injective (by rw [q1, hu.owner.2.2.2.2, (List.append_inj k lc).1]))]
    exact (spec_ok _).2 rfl
  next h =>
  have c1 : part (bytes b.val) own.val 64 = d.owner.cm := by rw [← q1, ← hu.owner.2.2.2.2, (by simpa using h : s2.val = _)]
  step as ⟨i14, f14⟩
  step as ⟨i15, f15⟩
  step as ⟨s3, e3, l3⟩
  have q2 : bytes s3.val = part (bytes b.val) (own.val + 64) 64 := by rw [e3, ← f14]; exact slice_part _ _ _ _ (by omega)
  rw [slice_array_ne, bind_tc_ok]
  split
  · next h =>
    rw [need_neg fun k => (by simpa using h : s3.val ≠ _) (bytes_injective (by rw [q2, hu.second, (List.append_inj k lc).2]))]
    exact (spec_ok _).2 rfl
  next h =>
  have c2 : part (bytes b.val) (own.val + 64) 64 = d.cm' := by rw [← q2, ← hu.second, (by simpa using h : s3.val = _)]
  rw [need_pos (by rw [c1, c2]), ok_bind, array_ne, bind_tc_ok]
  split
  · next h =>
    rw [need_neg fun k => (by simpa using h : f.gid ≠ _) (array_val_inj.1 (bytes_injective (by rw [hF.names.1, hu.owner.2.2.1, k.1])))]
    exact (spec_ok _).2 rfl
  next h =>
  have c3 : F.gid = d.owner.gid := by rw [← hF.names.1, ← hu.owner.2.2.1, (by simpa using h : f.gid = _)]
  step as ⟨i17, f17⟩
  step as ⟨s5, e5, l5⟩
  have q5 : bytes s5.val = part (bytes b.val) 73 64 := by rw [e5]; exact slice_part _ _ _ _ f17
  rw [slice_array_ne, bind_tc_ok]
  split
  · next h =>
    rw [need_neg fun k => (by simpa using h : s5.val ≠ _) (bytes_injective (by rw [q5, hF.names.2, k.2]))]
    exact (spec_ok _).2 rfl
  next h =>
  rw [need_pos ⟨c3, by rw [← q5, ← hF.names.2, (by simpa using h : s5.val = _)]⟩, ok_bind]
  step as ⟨s6, e6, l6⟩
  step as ⟨s7, e7, l7⟩
  refine spec_bind (view_spec C hg f.fd set s6 s7 (by scalar_tac)) fun vw hvw => ?_
  step as ⟨s11, e11, l11⟩
  step as ⟨list, el⟩
  have q4 : bytes (List.slice start.val stop.val b.val) = part (bytes b.val) (137 + a.g.ρ.setLen) (128 * a.g.ρ.T) :=
    fa ▸ slice_part _ _ _ _ (by omega)
  refine ⟨e, hq, by rw [bytes_length]; omega, ⟨?_, part_length _ _ _ (by simp; omega)⟩, ⟨hS, sums_range hg.row.1 (of_must e')⟩, ?_⟩
  · show bytes list.val = _
    rw [el, e11]; exact q4
  · show bytes vw.val = _
    rw [hvw, e6, e7, bytes_drop, q4, fs, hF.names.2]

/-- Open after the test on the account. -/
def opening (φ : Fns) (p : Process) (d : Committed) (F : File) (set : ℕ) (b : Bytes) : Except Why (Opened × Bytes × Process) := do
  let z ← tested p d F set b; let ρ := z.1.g.ρ; let list := part b (137 + ρ.setLen) (128 * ρ.T)
  let formed ← must .fault (z.1.form set)
  pure (⟨d, set, formed, F.fd, list, z.2, z.1.g.view φ F.fd set list (b.drop (137 + ρ.setLen + 128 * ρ.T))⟩, echo φ b [] ++ d.seeds.take 48,
    p.set d.owner.gid d.owner.account (min ρ.C (p.credit d.owner.gid d.owner.account + ρ.K)))
theorem open_step_spec (C : Laws φ) (hy : IsProcess y p) {u d f F} (set : U64) (b : Slice U8) (hu : IsCommitted u d) (hF : IsFile f F)
    (hf : Fit p d.owner) : session.open_step u y f set b ⦃ r y' => let s := opening φ p d F set.val (bytes b.val)
      Gives (fun v z => IsOpened v.1 z.1 ∧ Same v.2 z.2.1) r s ∧ IsProcess y' (match s with | .ok z => z.2.2 | .error _ => p) ⦄ := by
  have := @usize_big
  have eS : view.SEED.val = 48 := by simp [view.SEED]
  obtain ⟨-, -, n1, n2, -⟩ := hu.owner
  unfold session.open_step opening
  refine spec_bind (open_tests_spec C hy set b hu hF) fun r hr => ?_
  rcases hr.cases with ⟨⟨list, sums, vw⟩, ⟨a, S⟩, rfl, e, t1, t2, t3, t4, t5, t6⟩ | ⟨w, rfl, e⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e, err_bind]; exact (spec_ok _).2 ⟨rfl, hy⟩
  obtain ⟨eρ, -, g2, g3, ⟨dt, g4⟩, -⟩ := of_fits hy hf t1
  dsimp only at t2 t4 t5 t6
  rw [bytes_length] at t3
  rw [← n1] at g4
  rw [← n2] at g3
  simp only [branch_ok, bind_tc_ok, e, ok_bind]
  step with formed_spec hy u.name.gid g4 set t2.1 t2.2 as ⟨r, y1, m1, m2⟩
  rcases m1.cases with ⟨z, Z, rfl, e', hz⟩ | ⟨w, rfl, e'⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, e', err_bind]; exact (spec_ok _).2 ⟨rfl, m2⟩
  simp only [branch_ok, bind_tc_ok, e', ok_bind, lift]
  refine spec_bind (raise_spec m2 u.name.gid u.name.account g4 g3) fun y2 m3 => ?_
  step as ⟨s8, e8, l8⟩
  step
  refine spec_bind (reply_spec C b _ _ (by simp; omega) (by omega)) fun o0 ⟨eo0, lo0⟩ => ?_
  replace lo0 : o0.val.length = 16 := lo0
  step as ⟨s10, e10, l10⟩
  refine spec_bind (extend_spec _ _ (by scalar_tac)) fun v ev => ?_
  rw [n1, n2] at m3
  refine (spec_ok _).2 ⟨⟨⟨hu, eρ ▸ t4, eρ ▸ t5, t6, ⟨rfl, eρ ▸ t2.1, eρ ▸ g2 ▸ t2.2⟩, mirror_not set, hF.names.2, eρ ▸ hz⟩, ?_⟩, m3⟩
  show bytes v.val = _
  rw [ev, bytes_append, eo0, empty_bytes, e10, eS, ← hu.seeds, ← bytes_take]; simp [List.slice]
theorem open_spec (C : Laws φ) (hy : IsProcess y p) (account) {u d f F} (set : U64) (b : Slice U8) (hu : IsCommitted u d) (hF : IsFile f F)
    (hf : Fit p d.owner) : session.Committed.open u y account f set b ⦃ r y' =>
      let s := d.open φ p (bytes account.val) F set.val (bytes b.val); Ends IsOpened u r s.1 ∧ IsProcess y' s.2 ⦄ := by
  obtain ⟨-, -, -, n2, -⟩ := hu.owner
  unfold session.Committed.open
  rw [array_ne, bind_tc_ok]
  by_cases c : account = u.name.account
  swap
  · rw [if_pos (by simpa using c), Committed.open, Name.runs.eq_def, if_pos fun k => c (array_val_inj.1 (bytes_injective (k.trans n2.symm)))]
    exact (spec_ok _).2 ⟨rfl, hy⟩
  have e : d.open φ p d.owner.account F set.val (bytes b.val) = d.owner.runs p d.owner.account (opening φ p d F set.val (bytes b.val)) := by
    simp only [Committed.open, opening, tested, bind_assoc, pure_bind]
  rw [if_neg (by simp [c]), c, n2, e, Name.runs.eq_def, if_neg (by simp)]
  step with open_step_spec C hy set b hu hF hf as ⟨r, y1, m1, m2⟩
  rcases m1.cases with ⟨v, ⟨o, t, p'⟩, rfl, e', k⟩ | ⟨w, rfl, e'⟩ <;> rw [e'] at m2 ⊢ <;>
    simp only [session.ended, bind_tc_ok]
  · exact (spec_ok _).2 ⟨k, m2⟩
  · exact (spec_ok _).2 ⟨rfl, m2⟩
end Early
end Refine.RimeEarned
