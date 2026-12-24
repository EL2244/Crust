import Refine.GlazeLevers.Proof.Session.Hold
/-! # The pads toward each member -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false

theorem flat_size {α : Type} (F : ℕ → List α) {n m : ℕ} (h : ∀ j < n, (F j).length = m) : ((List.range n).flatMap F).length = n * m := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => m) fun j x => h j (List.mem_range.1 x)]; simp
theorem flat_get {α : Type} [Inhabited α] (F : ℕ → List α) {n m k : ℕ} (h : ∀ j < n, (F j).length = m) (hk : k < n * m) : ((List.range n).flatMap F)[k]! = (F (k / m))[k % m]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    have len := flat_size F (n := n) fun j x => h j (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Nat.succ_mul] at *
    by_cases c : k < n * m
    · rw [← ih (fun j x => h j (by omega)) c]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (len ▸ c)]
    · obtain ⟨a, b⟩ := (Nat.div_mod_unique (a := k) (b := m) (d := n) (c := k - n * m) (by omega)).2 ⟨by rw [mul_comm m]; omega, by omega⟩
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show (List.flatMap F (List.range n)).length ≤ k by omega), len, a, b]
variable [X : glaze_lasting_levers.Ext] [Arith.Laws] [Streams.Laws] [Streams.Wide]
omit X [Arith.Laws] [Streams.Laws] [Streams.Wide] in
theorem weights_eq : @session.Session.begun_loop = @glaze_lasting.session.Session.upload_loop0 := by with_unfolding_all rfl
/-- One kind of pads goes to its place in the row of each member. -/
theorem padded_runs {a π t l} (hp : PairsIs a π) (hl : Spells t l) (sid : Std.Array U8 64#usize) (each first count : Usize) (few : each.val ≤ 646) (fit : first.val + count.val ≤ each.val)
    (x : Slice zq.Zq) (lx : x.val.length = π.set.length * each.val) :
    Runs (session.padded a t sid (Array.make 3#usize [each, first, count]) x) (π.padQ l [bytes sid.val] (.replicate (π.set.length * count.val) 0)) fun r y =>
      y.length = π.set.length * count.val ∧ r.val.length = x.val.length ∧ ∀ j < π.set.length, ∀ i < each.val,
        if first.val ≤ i ∧ i < first.val + count.val then IsZ r.val[each.val * j + i]! y[count.val * j + (i - first.val)]! else r.val[each.val * j + i]! = x.val[each.val * j + i]! := by
  have := big_size; have most := hp.2.2.2.1
  have room : π.set.length * count.val ≤ 32 * 646 := Nat.mul_le_mul most (by omega)
  have top : π.set.length * each.val ≤ 32 * 646 := Nat.mul_le_mul most few
  unfold session.padded
  rw [show Array.index_usize (Array.make 3#usize [each, first, count]) 0#usize = ok each from rfl, show Array.index_usize (Array.make 3#usize [each, first, count]) 1#usize = ok first from rfl,
    show Array.index_usize (Array.make 3#usize [each, first, count]) 2#usize = ok count from rfl]
  simp only [bind_tc_ok, secret_new, secret_mut, secret_deref, lift, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  refine Runs.step (spec_mono (Streams.Laws.len hp) fun n hn => Runs.step (spec_mono (Usize.mul_spec (by rw [hn]; omega)) fun m hm =>
    Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun zs ⟨hzs, _⟩ => ?_)))
  rw [hn] at hm
  refine runs_last (pad_one hp hl sid zs.slice (v := .replicate (π.set.length * count.val) 0) (by rw [← hm, show zs.slice.val = _ from hzs]; exact AreZ.replicate isZ_zero _)
    (by simp; omega)) fun z D _ ⟨hD, lD⟩ => ?_
  rw [List.length_replicate] at lD
  have lz := hD.length
  unfold session.padded_loop
  refine index_loop _ (fun k (r : Slice zq.Zq) => r.val.length = x.val.length ∧ ∀ j < π.set.length, ∀ i < each.val,
    if first.val ≤ i ∧ i < first.val + count.val ∧ count.val * j + (i - first.val) < k then IsZ r.val[each.val * j + i]! D[count.val * j + (i - first.val)]!
    else r.val[each.val * j + i]! = x.val[each.val * j + i]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · intro k it it' r hk e ⟨lr, all⟩
    have hk : k.val < π.set.length * count.val := by simp at hk; omega
    have pos : 0 < count.val := Nat.pos_of_ne_zero fun z => by simp [z] at hk
    have lj : k.val / count.val < π.set.length := Nat.div_lt_of_lt_mul (mul_comm π.set.length _ ▸ hk)
    have li := Nat.mod_lt k.val pos; have split := Nat.div_add_mod k.val count.val
    have up : each.val * (k.val / count.val + 1) ≤ each.val * π.set.length := Nat.mul_le_mul_left _ lj
    rw [Nat.mul_succ, mul_comm _ π.set.length] at up
    simp only [session.padded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨y, hy⟩; step as ⟨c, hc⟩
    refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun c1 h1 => ?_
    rw [hc] at h1
    step as ⟨c2, h2⟩; step as ⟨c3, h3⟩; step as ⟨c4, h4⟩; step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, lr], fun j hj i hi => ?_⟩
    rw [hr, Slice.set_val_eq, set_get _ (by omega)]
    have uniq (h : each.val * j + i = c4.val) : j = k.val / count.val ∧ i = first.val + k.val % count.val := by
      have := (Nat.div_mod_unique (a := c4.val) (b := each.val) (by omega)).2 ⟨show i + each.val * j = _ by omega, hi⟩
      have := (Nat.div_mod_unique (a := c4.val) (b := each.val) (d := k.val / count.val) (c := first.val + k.val % count.val) (by omega)).2 ⟨by omega, by omega⟩
      omega
    by_cases z : each.val * j + i = c4.val
    · obtain ⟨rfl, rfl⟩ := uniq z
      rw [if_pos z, if_pos (by omega), show count.val * (k.val / count.val) + (first.val + k.val % count.val - first.val) = k.val by omega, hy]
      exact hD.get _
    · have := all j hj i hi
      rw [if_neg z]
      refine (if_congr (and_congr_right fun a => and_congr_right fun b => ⟨fun h => lt_of_le_of_ne (by omega) fun e => z ?_, fun h => by omega⟩) rfl rfl).mpr this
      have := (Nat.div_mod_unique (a := k.val) (b := count.val) (d := j) (c := i - first.val) pos).2 ⟨by omega, by omega⟩
      rw [h4, h2, h1, h3, this.1, this.2]; omega
  · intro it it' r e ⟨lr, all⟩
    simp only [session.padded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, lD, lr, fun j hj i hi => (if_congr (and_congr_right fun a => (and_iff_left_of_imp fun b => ?_).symm) rfl rfl).mpr (all j hj i hi)⟩
    have := Nat.mul_le_mul_left count.val (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ, mul_comm _ π.set.length] at this
    simp; omega
/-- The three kinds of pads. -/
theorem all_pads {a π} {p : session.Plan} (hp : PairsIs a π) (sid : Std.Array U8 64#usize) (each : Usize) (gs : (planOf p).groups ≤ 64) (he : each.val = (planOf p).pads)
    (x : Slice zq.Zq) (lx : x.val.length = π.set.length * (planOf p).pads) :
    Runs (do let s2 ← session.padded a (Rust.toStr "glaze-levers/early-first") sid (Array.make 3#usize [each, 0#usize, session.CLAIMS]) x
             let s4 ← session.padded a (Rust.toStr "glaze-levers/early-second") sid (Array.make 3#usize [each, session.CLAIMS, session.CLAIMS]) s2
             let i2 ← 2#usize * session.CLAIMS
             let i3 ← 2#usize * session.CLAIMS
             let i4 ← each - i3
             session.padded a (Rust.toStr "glaze-levers/toward") sid (Array.make 3#usize [each, i2, i4]) s4) (pads π (planOf p) (bytes sid.val)) fun r y =>
      AreZ r.val y ∧ y.length = π.set.length * (planOf p).pads := by
  have three := claims_three; have := big_size
  have ep : (planOf p).pads = 6 + 10 * (planOf p).groups := rfl
  unfold pads
  have r1 := padded_runs hp (words "glaze-levers/early-first" (by simp)) sid each 0#usize session.CLAIMS (by omega) (by simp; omega) x (he ▸ lx)
  rw [three] at r1
  refine Runs.bind r1 fun s2 A _ ⟨lA, l2, a2⟩ => ?_
  have r2 := padded_runs hp (words "glaze-levers/early-second" (by simp)) sid each session.CLAIMS session.CLAIMS (by omega) (by omega) s2 (by rw [l2, lx, he])
  rw [three] at r2
  refine Runs.bind r2 fun s4 B _ ⟨lB, l4, a4⟩ => Runs.step ?_
  step as ⟨i2, h2⟩
  refine Runs.step ?_; step as ⟨i3, h3⟩
  refine Runs.step ?_; step as ⟨i4, h4⟩
  have r3 := padded_runs hp (words "glaze-levers/toward" (by simp)) sid each i2 i4 (by omega) (by omega) s4 (by rw [l4, l2, lx, he])
  rw [show i4.val = 10 * (planOf p).groups by omega, show i2.val = 6 by omega] at r3
  rw [← bind_pure (session.padded ..)]
  refine Runs.bind r3 fun s6 C _ ⟨lC, l6, a6⟩ => Runs.some ((spec_ok _).2 ?_)
  generalize hF : (fun r => (A.drop (3 * r)).take 3 ++ (B.drop (3 * r)).take 3 ++ (C.drop (10 * (planOf p).groups * r)).take (10 * (planOf p).groups)) = F
  have cut {D : List ZQ} {c j} (l : D.length = π.set.length * c) (hj : j < π.set.length) : ((D.drop (c * j)).take c).length = c ∧ ∀ i < c, ((D.drop (c * j)).take c)[i]! = D[c * j + i]! := by
    have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ, mul_comm _ π.set.length] at this
    exact ⟨by simp; omega, fun i hi => by simp [List.getElem!_eq_getElem?_getD, hi]⟩
  have lF (j) (hj : j < π.set.length) : (F j).length = each.val := by rw [← hF]; simp only [List.length_append, (cut lA hj).1, (cut lB hj).1, (cut lC hj).1]; omega
  have len : ((List.range π.set.length).flatMap F).length = π.set.length * each.val := flat_size F lF
  refine ⟨AreZ.of_get (by rw [len, l6, l4, l2, lx, he]) fun k hk => ?_, he ▸ len⟩
  rw [l6, l4, l2, lx, ← he] at hk
  have pos : 0 < each.val := by omega
  have hj : k / each.val < π.set.length := Nat.div_lt_of_lt_mul (mul_comm π.set.length _ ▸ hk)
  have hi := Nat.mod_lt k pos
  have b2 := a2 _ hj _ hi; have b4 := a4 _ hj _ hi; have b6 := a6 _ hj _ hi
  rw [Nat.div_add_mod] at b2 b4 b6
  rw [flat_get F lF hk, ← hF]
  generalize k / each.val = j, k % each.val = i at hj hi b2 b4 b6 ⊢
  obtain ⟨c1, d1⟩ := cut lA hj; obtain ⟨c2, d2⟩ := cut lB hj; obtain ⟨c3, d3⟩ := cut lC hj
  simp only [List.getElem!_eq_getElem?_getD] at d1 d2 d3 b2 b4 b6 ⊢
  by_cases x6 : 6 ≤ i
  · rw [if_pos (by omega)] at b6
    rwa [List.getElem?_append_right (by simp [c1, c2]; omega), List.length_append, c1, c2, d3 _ (by omega)]
  rw [if_neg (by omega)] at b6
  rw [b6, List.getElem?_append_left (by simp [c1, c2]; omega)]
  by_cases x3 : 3 ≤ i
  · rw [if_pos (by omega)] at b4
    rwa [List.getElem?_append_right (by omega), c1, d2 _ (by omega)]
  · rw [if_neg (by omega)] at b4; rw [if_pos (by simp; omega)] at b2
    rwa [b4, List.getElem?_append_left (by omega), d1 _ (by omega)]
theorem pads_then {a π} {p : session.Plan} (hp : PairsIs a π) (sid : Std.Array U8 64#usize) (each : Usize) (gs : (planOf p).groups ≤ 64) (he : each.val = (planOf p).pads)
    (x : Slice zq.Zq) (lx : x.val.length = π.set.length * (planOf p).pads) {β δ : Type} {k : Slice zq.Zq → Result β} {g : List ZQ → Option δ} {R}
    (next : ∀ r y, AreZ r.val y → y.length = π.set.length * (planOf p).pads → Runs (k r) (g y) R) :
    Runs (do let s2 ← session.padded a (Rust.toStr "glaze-levers/early-first") sid (Array.make 3#usize [each, 0#usize, session.CLAIMS]) x
             let s4 ← session.padded a (Rust.toStr "glaze-levers/early-second") sid (Array.make 3#usize [each, session.CLAIMS, session.CLAIMS]) s2
             let i2 ← 2#usize * session.CLAIMS
             let i3 ← 2#usize * session.CLAIMS
             let i4 ← each - i3
             let s6 ← session.padded a (Rust.toStr "glaze-levers/toward") sid (Array.make 3#usize [each, i2, i4]) s4
             k s6) (pads π (planOf p) (bytes sid.val) >>= g) R := by
  simpa only [LawfulMonad.bind_assoc] using Runs.bind (all_pads hp sid each gs he x lx) fun r y _ h => next r y h.1 h.2

end Refine.GlazeLevers.Session
