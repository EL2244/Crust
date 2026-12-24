import Refine.NunatakCores.Proof.Layout.Runs.Loops
/-! # The later loops of Layout::new -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)
variable {p : Profile} {o : items.Order} {r : Roles} {c c' : circuit.Builder}

theorem rest_get {α : Type} {A B : List α} (h : A.length < B.length) :
    ∃ h', (A ++ B.drop A.length)[A.length]'h' = B[A.length] := ⟨by simp; omega, by simp⟩
theorem rest_set {α : Type} {A B : List α} (h : A.length < B.length) (y : α) :
    (A ++ B.drop A.length).set A.length y = (A ++ [y]) ++ B.drop (A.length + 1) := by
  rw [List.set_append_right _ _ le_rfl, Nat.sub_self, List.drop_eq_getElem_cons h, List.set_cons_zero]; simp
theorem foldr_max_snoc (l : List ℕ) (a t : ℕ) : (l ++ [t]).foldr max a = max (l.foldr max a) t := by
  induction l with
  | nil => exact max_comm ..
  | cons x l ih => rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons, max_assoc]
theorem setOf_members (x : U32) {s : Finset ℕ} (h : members x.val = s) : word32 (setOf' s) = x := by
  refine (set_eq ?_).symm
  subst h
  have := Finset.sum_toFinset_bitIndices_two_pow x.val
  rw [setOf', ← this]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [List.mem_toFinset, this, Refine.SeedEngine.Proof.mem_members, Nat.mem_bitIndices]
  refine ⟨fun h => ⟨by_contra fun c => ?_, h⟩, And.right⟩
  have : x.val < 2 ^ j := x.bv.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c))
  rw [Nat.testBit_lt_two_pow this] at h; cases h
theorem placesIn_pos (hp : Row p) (side : ℕ) {s : ℕ} (hs : s < p.slots.val) : 0 < placesIn p side s := by
  have key : ∀ x ∈ allRows, ∀ a : Bool, ∀ n ∈ [1280, 1536, 512, 256], let k := (chainOf x.2.2.1 (1 < x.2.1) a).lines.length
      let g := (n + k - 1) / k; (x.2.1 - 1) * ((g + x.2.1 - 1) / x.2.1) < g ∧ g ≤ n := by decide +kernel
  have hn : size p side ∈ [1280, 1536, 512, 256] := by
    unfold size block; rcases hp.stages with h | h | h <;> split <;> simp [h]
  obtain ⟨h1, h2⟩ : (p.slots.val - 1) * each p (size p side) < groups p (size p side) ∧ groups p (size p side) ≤ size p side := by
    have k := key _ hp.mem (decide (0 < p.approvers.val)) _ hn
    dsimp only at k
    have := hp.digits
    simpa only [each, groups, lines, chain, if_neg (show ¬ p.nonce_digits.val = 0 by omega)] using k
  have h3 : s * each p (size p side) < groups p (size p side) := (Nat.mul_le_mul_right _ (by omega)).trans_lt h1
  have h4 : 0 < each p (size p side) := Nat.div_pos (by omega) (by omega)
  refine List.length_pos_of_mem (a := s * each p (size p side)) (mem_inSlot.2 ⟨by omega, ?_⟩)
  rw [slotOf, Nat.mod_eq_of_lt h3, Nat.mul_div_cancel _ h4]
theorem joint_iff (hp : Row p) (h0 : 0 < attempts o) {s} (hs : s < p.slots.val) :
    0 < jointBits p (lanes p o 0 s) (lanes p o 1 s) ↔ 0 < jointBits p 1 1 := by
  have := hp.block_eq
  have a : 0 < lanes p o 0 s := by simpa [lanes, h0] using placesIn_pos hp 0 hs
  have b : 0 < lanes p o 1 s := by
    have := placesIn_pos hp 1 hs
    simp only [lanes, one_ne_zero, if_false]; exact Nat.mul_pos (Nat.mul_pos h0 (by omega)) this
  unfold jointBits
  split <;> simp [a, b]

/-- One turn of the lower part. -/
def lowering (p : Profile) (o : items.Order) (r : Roles) (nonces blocks : List (Option Fresh)) (s : ℕ) : Build (Slot × List ℕ) := do
  turn s
  let l ← lower p o r s nonces[s]! blocks[s]!
  pure (l, ← (l.nonces.elim [] (·.g.val)).mapM fun u => look (Program.ready_public · u))

variable (W : Words64) (hp : Row p) (hr : IsRoles p r) (ho : Short p o)
include W hp hr ho
theorem lowering_shape {nonces blocks s x c d} (e : lowering p o r nonces blocks s c = ok (x, d)) : Shape p o s x.1 := by
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨l, _, e1, e⟩ := run_bind_ok e
  obtain ⟨_, _, -, e⟩ := run_bind_ok e
  obtain ⟨rfl, -⟩ := pure_ok e
  exact (lower_shape W hp hr ho e1).1
theorem lower_loop {nonces blocks low} {old : Array Usize 2#usize} {count : Usize} (hold : nats old.val = [tally o 0 true, tally o 1 true])
    (hc : count.val = attempts o) (h0 : 0 < attempts o) (hg : ∀ s : ℕ, ∀ x ∈ nonces[s]!, x.g.val.length = 3) {v : alloc.vec.Vec Slot}
    (hv : v.val = (List.range p.slots.val).map fun s => blank p s nonces[s]! blocks[s]!)
    (e : (List.range p.slots.val).mapM (lowering p o r nonces blocks) c = ok (low, c')) :
    layout.Layout.new_loop4 ⟨0#usize, p.slots⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots p.approvers p.sealed
      count r old v c 0#usize 1#usize ⦃ w d a b => w.val = low.map (·.1) ∧ d = c' ∧ a.val = (low.flatMap (·.2)).foldr max 0 ∧
        (p.form = .Exact → b.val = sumRound p) ⦄ := by
  unfold layout.Layout.new_loop4
  have := hp.slots_le; have := hp.f_le
  have hl : v.val.length = p.slots.val := by simp [hv]
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ w a b, s = (w, d, a, b) ∧ w.val = pre.map (·.1) ++ v.val.drop (pre.map (·.1)).length ∧
    a.val = (pre.flatMap (·.2)).foldr max 0 ∧ (0 < pre.length → p.form = .Exact → b.val = sumRound p)) (by simp) ⟨_, _, _, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ pre hk c z d hi nx ⟨w, a, b, rfl, hw, ha, -⟩ e
    simp only [List.length_range] at hk
    simp only [List.getElem_range] at e
    have sh := lowering_shape W hp hr ho e
    obtain ⟨_, _, e1, e⟩ := run_bind_ok e
    obtain ⟨l, c₁, e2, e⟩ := run_bind_ok e
    obtain ⟨t, c₂, e3, e⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    have hi' : i.val = (pre.map (·.1)).length := by simpa using hi
    obtain ⟨q, f1, rfl⟩ := turn_ok' (show i.val = pre.length by simpa using hi) e1
    obtain ⟨rfl, e4⟩ := rounded_runs (l := l) (by rw [(lower_shape W hp hr ho e2).2]; exact hg _) e3
    have hk' : (pre.map (·.1)).length < v.val.length := by simpa [hl] using hk
    obtain ⟨h', g⟩ := rest_get hk'
    have : w.val.length = p.slots.val := by simp [hw]; omega
    simp only [layout.Layout.new_loop4.body, nx, f1, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, back, hx, hb⟩
    obtain rfl : x = blank p pre.length nonces[pre.length]! blocks[pre.length]! := by
      simp only [hx, hi', hw, g]; simp [hv]
    step with given_runs W hp hr ho hold hc e2 as ⟨d, y, hd, hy⟩
    subst hd hy
    have hs : (back y).val = (pre.map (·.1) ++ [y]) ++ v.val.drop ((pre.map (·.1)).length + 1) := by
      rw [hb, alloc.vec.Vec.set_val_eq, hi', hw, rest_set hk']
    have : (back y).val.length = p.slots.val := by simp [hs]; omega
    step as ⟨y', hy⟩
    obtain rfl : y = y' := by simp [hy, hs, hi']
    step with e4 as ⟨m, hm⟩
    step as ⟨a', ha'⟩
    step as ⟨y', hy'⟩
    obtain rfl : y = y' := by simp [hy', hs, hi']
    have ej : layout.joint y ⦃ j => p.form = .Exact → (j = true ↔ 0 < jointBits p 1 1) ⦄ := by
      unfold layout.joint
      cases em : y.masks with
      | none => exact .ret fun ex => by have := sh.masks.1.2 ex; simp [em] at this
      | some m => exact .ret fun _ => ((sh.masks.2 m em).1).trans (joint_iff hp h0 hk)
    step with ej as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have : k.val ≤ 1 := by rw [hk]; exact Bool.toNat_le _
    step as ⟨b', hb'⟩
    refine ⟨_, rfl, _, _, _, rfl, by simpa using hs, ?_, fun _ ex => ?_⟩
    · have := Batch.Build.most_append (pre.flatMap (·.2)) t
      simp only [Batch.Build.most] at this
      simp [ha', ha, hm, ← this]
    · rw [hb', hk, sumRound]
      have := hj ex
      cases j
      · rw [if_neg (by simpa using this)]; rfl
      · rw [if_pos (this.1 rfl)]; rfl
  · rintro it it' _ nx ⟨w, a, b, rfl, hw, ha, hb⟩
    have := mapM_length e
    simp only [layout.Layout.new_loop4.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [this, hl] using hw, rfl, ha, hb (by simp [this]; omega)⟩

theorem upper_loop {low : List (Slot × List ℕ)} {high : List (Slot × ℕ)} {«from» : alloc.vec.Vec (alloc.vec.Vec Origin)} {round known least : Usize}
    (hf : lists «from».val = origins o) (hlow : low.length = p.slots.val) (hs : ∀ s (h : s < low.length), Shape p o s low[s].1)
    (hround : p.form = .Exact → round.val = sumRound p) {v : alloc.vec.Vec Slot} (hv : v.val = low.map (·.1))
    (e : (low.zipIdx.mapM (fun x => do turn x.2; upper p o r known.val x.2 x.1.1) : Build _) c = ok (high, c')) :
    layout.Layout.new_loop5 ⟨0#usize, p.slots⟩ p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots p.approvers p.sealed
      r.signers r.preparers r.order «from» v c round known least ⦃ w d a => w.val = high.map (·.1) ∧ d = c' ∧
        a.val = (high.map (·.2)).foldr max least.val ⦄ := by
  unfold layout.Layout.new_loop5
  have := hp.slots_le; have := hp.f_le
  have hl : v.val.length = p.slots.val := by simp [hv, hlow]
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ w a, s = (w, d, a) ∧ w.val = pre.map (·.1) ++ v.val.drop (pre.map (·.1)).length ∧
    a.val = (pre.map (·.2)).foldr max least.val) (by simp [hlow]) ⟨_, _, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ pre hk c ⟨l, t⟩ d hi nx ⟨w, a, rfl, hw, ha⟩ e
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at e
    obtain ⟨_, _, e1, e2⟩ := run_bind_ok e
    have hi' : i.val = (pre.map (·.1)).length := by simpa using hi
    obtain ⟨q, f1, rfl⟩ := turn_ok' (show i.val = pre.length by simpa using hi) e1
    have hk' : (pre.map (·.1)).length < v.val.length := by simpa [hl, ← hlow] using hk
    obtain ⟨h', g⟩ := rest_get hk'
    have : w.val.length = p.slots.val := by simp [hw]; omega
    simp only [layout.Layout.new_loop5.body, nx, f1, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, back, hx, hb⟩
    obtain rfl : x = low[pre.length].1 := by
      simp only [hx, hi', hw, g]; simp [hv]
    step with above_runs W hp hr ho («from» := «from».deref) (by simpa [alloc.vec.Vec.deref] using hf) (hs _ hk) hround e2 as ⟨m, d', y, hm, hd, hy⟩
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, _, _, by rw [hd], ?_, ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq, hi', hw, rest_set hk', hy]; simp
    · rw [List.map_append, List.map_singleton, foldr_max_snoc, ha', ha, hm]
  · rintro it it' _ nx ⟨w, a, rfl, hw, ha⟩
    have := mapM_length e
    simp only [layout.Layout.new_loop5.body, nx, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [this, hl, hlow] using hw, rfl, ha⟩

omit ho in
theorem tags_loop {tags} {count last : Usize} {signers : alloc.vec.Vec Usize} (hsg : nats signers.val = listed r.signers.val)
    (e : ((listed r.signers.val).zipIdx.mapM (fun v => do
      let loose (ring : Ring) := call (Program.loose · ring count (word v.1) (word32 (tagPanel p r v.2)) last)
      pure (⟨← loose .F, ← loose .K⟩ : layout.Tags)) : Build _) c = ok (tags, c')) :
    layout.Layout.new_loop6 ⟨0#usize, signers.len⟩ p.f count r.signers r.preparers r.order c.program last signers (alloc.vec.Vec.new _)
      ⦃ q v => q = c'.program ∧ v.val = tags ⦄ := by
  unfold layout.Layout.new_loop6
  have := hp.f_le
  have hl : signers.val.length = (listed r.signers.val).length := by simp [← hsg, nats]
  have : (listed r.signers.val).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d s => ∃ v, s = (d.program, v) ∧ v.val = pre) (by simp [hl]) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi nx ⟨v, rfl, rfl⟩ e
    simp only [List.length_zipIdx] at hk
    simp only [List.getElem_zipIdx, Nat.zero_add] at e
    obtain ⟨a, _, e1, e⟩ := run_bind_ok e
    obtain ⟨b, _, e2, e⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    obtain ⟨q, f1, rfl⟩ := call_ok e1
    obtain ⟨q', f2, rfl⟩ := call_ok e2
    have hi' : i.val = v.val.length := by simpa using hi
    simp only [layout.Layout.new_loop6.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with panel_spec W r y i hp hr (by omega) (by omega) as ⟨U, hU⟩
    step as ⟨j, hj⟩
    have ej : word (listed r.signers.val)[v.val.length] = j := by simp [← hsg, nats, hj, hi']
    have eU : word32 (tagPanel p r v.val.length) = U := setOf_members U (by rw [hU, hy, hx, hi'])
    rw [ej, eU] at f1 f2
    dsimp only at f2
    simp only [f1, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j', hj'⟩
    obtain rfl : j = j' := by rw [hj, hj']
    simp only [f2, bind_tc_ok, Std.uncurry_apply_pair]
    step*
  · rintro it it' _ nx ⟨v, rfl, rfl⟩
    simp [layout.Layout.new_loop6.body, nx]

omit W hp hr in
theorem sum_runs (ex : p.form = .Exact) {U : U32} {count round : Usize} (hc : count.val = attempts o) {x q}
    (e : Program.sum c.program U (word (attempts o * 1536)) round = ok (x, q)) :
    layout.difference c p U count round ⦃ y d => y = (x, none) ∧ d = { c with program := q } ⦄ := by
  unfold layout.difference
  have := ho.1
  have e0 : profile.CORE.val = 1536 := by simp [profile.CORE]
  simp only [formEq_eq, ex, decide_true, bind_tc_ok, if_true]
  step as ⟨i, hi⟩
  obtain rfl : i = word (attempts o * 1536) := word_eq (by rw [hi, hc, e0])
  simp [e]
omit W hr in
theorem cut_runs (ex : p.form ≠ .Exact) {U : U32} {count round : Usize} (hc : count.val = attempts o) {x q}
    (e : Program.cut c.program U (word (attempts o * 1536)) (cutOf p) round = ok (x, q)) :
    layout.difference c p U count round ⦃ y d => y = ((x.1, x.2.1), some x.2.2) ∧ d = { c with program := q } ⦄ := by
  unfold layout.difference
  have := ho.1; have := hp.f_le; have := hp.digits
  have := hp.coarse (by cases h : p.form <;> simp_all)
  have e0 : profile.CORE = 1536#usize := by simp [profile.CORE]
  simp only [formEq_eq, ex, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, e0]
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  have pw : 2 ^ i.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha' : a.val = 2 ^ (p.cell_bits.val - 5) := by
    rw [ha, Nat.shiftLeft_eq, ← hi, Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  step as ⟨t, ht⟩
  step as ⟨u, hu⟩
  have hu' : u.val = T p := by rw [hu, UScalar.cast_val_eq, ht]; exact Nat.mod_eq_of_lt (by simp [T]; omega)
  step as ⟨v, hv⟩
  have : T p ≤ 9 := by simp [T]; omega
  rw [hi] at pw
  step as ⟨off, hoff⟩
  step as ⟨k, hk⟩
  step as ⟨n, hn⟩
  obtain rfl : n = word (attempts o * 1536) := word_eq (by rw [hn, hc])
  obtain rfl : k = word (p.middle.val + 4) := word_eq hk
  obtain rfl : off = word32 (2 ^ (p.cell_bits.val - 5) + T p / 2) := set_eq (by rw [hoff, ha', hv, hu'])
  obtain ⟨x, y, z⟩ := x
  simp only [cutOf] at e
  simp [e]

end Refine.NunatakCores.Proof.Lay
