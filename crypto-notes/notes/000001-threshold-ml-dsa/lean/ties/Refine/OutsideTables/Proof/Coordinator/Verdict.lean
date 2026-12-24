import Refine.OutsideTables.Proof.Coordinator.Starts
import Refine.OutsideTables.Proof.Values.Vectors
/-! # The coordinator's own values and the verdict -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Frazil.Desk (shownBytes batchName)
variable {c c' : Coordinator} {b b' : Board} {p : Profile}

theorem one_weight : IsWeight (1#u64, seed_engine.k.K.ONE) 1 := ⟨isP_small (n := 1) rfl (by norm_num) |> (by simpa using ·), elK_one⟩
theorem add_one {l l' : Lens} {x y v v'} (hx : Has l x v) (hy : Has l' y v') (a : l'.1 ≤ l.1) (b : l'.2 ≤ l.2) :
    Both.add x y (1#u64, seed_engine.k.K.ONE) ⦃ z => Has l z (v + upTo l' v') ⦄ :=
  spec_mono (add_has hx hy a b one_weight) fun _ h => by rwa [show scalar ((1 : Vals).1 0) ((1 : Vals).2 0) = 1 from rfl, mul_one] at h
theorem same_list (l m : List U8) : core.cmp.sameList core.cmp.PartialEqU8 l m = ok (decide (l = m)) := by
  unfold core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) l m
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
theorem keepers_at (W : Words64) (hp : Row p) (t i : Usize) (ht : t.val < 2 ^ 32) (hi : i.val < 512) :
    Profile.keepers_of p t i ⦃ r => nats r.val = keepersOf p t.val i.val ∧ r.val.length = keepers p ⦄ :=
  spec_mono (keepers_of_spec W hp t i ht (by omega)) fun r h => ⟨h, by rw [← nats_length, h, keepersOf, arc_length]⟩
theorem sum_zipIdx_take {α R : Type} [AddCommMonoid R] (g : α × ℕ → R) (l : List α) {i : ℕ} (hi : i < l.length) :
    (((l.zipIdx).take (i + 1)).map g).sum = ((l.zipIdx.take i).map g).sum + g (l[i], i) := by
  rw [sum_take_succ g _ (by simpa using hi), List.getElem_zipIdx, zero_add]

section
variable (W : Words64) (kid : Digest) (x : view.Name) (ks : alloc.vec.Vec Usize) {O : List ℕ} {n : ℕ} (hO : nats ks.val = O) (lO : O.length = n) (hn : n ≤ 9)
include W hO lO hn
theorem wraps_loop (s : Both) {v : Vals} (h : Has (6 * n, 2 * n) s v) : Coordinator.verdict_loop0 ⟨0#usize, ks.len⟩ x.rid x.kind x.index s kid ks ⦃ r =>
    Has (6 * n, 2 * n) r (v + (0, (O.zipIdx.map fun a => drawK (wrapTape (bytes kid.val) (item x) a.1 fun j => v.1 (6 * a.2 + j)) 0).sum)) ⦄ := by
  have := umax W
  have lk : ks.val.length = n := by rw [← lO, ← hO, nats_length]
  generalize hT : (fun a : ℕ × ℕ => drawK (wrapTape (bytes kid.val) (item x) a.1 fun j => v.1 (6 * a.2 + j)) 0) = T
  unfold Coordinator.verdict_loop0
  refine index_loop _ (fun j r => Has (6 * n, 2 * n) r (v + (0, ((O.zipIdx.take j).map T).sum))) _ _ _ _ (by simp)
    (Has.congr h (fun i _ => by simp) fun i _ => by simp) ?_ ?_
  · intro j it it' y hj e hy
    have hj : j.val < n := by simpa [lk] using hj
    obtain ⟨lp, lq⟩ := Has.lens hy
    dsimp only at lp lq
    simp only [Coordinator.verdict_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨u, hu, _⟩
    have hu' : Holds 6 u.val fun i => v.1 (6 * j.val + i) := by
      have := (holdsP.1 hy.1).slice (6 * j.val) 6 (by dsimp only; omega)
      refine holdsP.2 ?_
      rw [hu, List.slice, h5, h4, h3, show 6 * j.val + 6 - 6 * j.val = 6 by omega]
      exact this.congr fun i _ => by simp
    step with wrap_spec W kid x a u hu' as ⟨st, hst⟩
    step with lend as ⟨s', back, hs', hb⟩
    step with mix_k_spec W hst s' as ⟨st', o, ho, _⟩
    refine ⟨_, rfl, Holds.congr hy.1 fun _ _ => by simp, ?_⟩
    rw [hb, ho, hs', hy.2, sum_zipIdx_take T O (by omega)]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [← hT, add_assoc, ha, ← hO, nats]
  · intro it it' y e hy
    simp only [Coordinator.verdict_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lk, lO])] at hy⟩
theorem fits_loop (k : alloc.vec.Vec seed_engine.k.K) {κ : ℕ → K} (hk : elsK k.val = (List.range (2 * n)).map κ) (shown : alloc.vec.Vec U8)
    (ls : shown.val.length = 64 * n) : Coordinator.verdict_loop1 ⟨0#usize, k.len⟩ x.rid x.kind x.index k kid (Array.repeat 2#usize true) ks shown ⦃ a =>
      ∀ u < 2, a.val[u]! = true ↔ ∀ y ∈ O.zipIdx, showing (bytes kid.val) (item x) y.1 u (κ (2 * y.2 + u)) = chunk 32 (bytes shown.val) (2 * y.2 + u) ⦄ := by
  have := umax W
  have lk : ks.val.length = n := by rw [← lO, ← hO, nats_length]
  have lq := (holdsK.1 hk).1
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Prop, ∀ j, F j ↔ showing (bytes kid.val) (item x) O[j / 2]! (j % 2) (κ j) = chunk 32 (bytes shown.val) j := ⟨_, fun _ => .rfl⟩
  refine spec_mono (?_ : _ ⦃ a => ∀ u < 2, a.val[u]! = true ↔ ∀ j < 2 * n, j % 2 = u → F j ⦄) fun a ha u hu => ?_
  · unfold Coordinator.verdict_loop1
    refine index_loop _ (fun m (a : Std.Array Bool 2#usize) => ∀ u < 2, a.val[u]! = true ↔ ∀ j < m, j % 2 = u → F j) _ _ _ _ (by simp)
      (fun u hu => by interval_cases u <;> simp [Array.repeat]) ?_ ?_
    · intro j it it' a hj e ha
      have hj : j.val < 2 * n := by simpa [lq] using hj
      simp only [Coordinator.verdict_loop1.body, e, bind_tc_ok]
      step as ⟨i2, e2⟩
      have : i2.val < ks.val.length := by omega
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨y, ey⟩
      step with show_spec W kid x i3 i4 y (by omega) as ⟨sh, hsh⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨u, hu, _⟩
      rw [Array.Insts.CoreCmpPartialEqSlice.eq, same_list, bind_tc_ok]
      step as ⟨i8, e8⟩
      step as ⟨b1, hb1⟩
      step as ⟨a1, ha1⟩
      have fit : sh.val = u.val ↔ F j.val := by
        have ek : elK y = κ j.val := by rw [ey]; exact (holdsK.1 hk).2 _ _
        have : i3.val = O[j.val / 2]! := by rw [← hO, ← e2, getElem!_pos _ _ (by simpa), e3]; simp [nats]
        rw [hF, ← bytes_inj, hsh, hu, ek, e4, this, List.slice, e7, e6, e5, chunk, bytes_take, bytes_drop, show 32 * (j.val + 1) - 32 * j.val = 32 by omega]
      refine ⟨_, rfl, fun u' hu' => ?_⟩
      have hb : b1 = a.val[i8.val]! := by rw [hb1, getElem!_pos]
      by_cases c1 : u' = i8.val
      · subst c1
        rw [ha1, Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, Bool.and_eq_true, hb, ha _ hu', decide_eq_true_eq, fit]
        refine ⟨fun ⟨p1, p2⟩ t ht e => ?_, fun q => ⟨fun t ht => q t (by omega), q _ (by omega) e8.symm⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with c | rfl
        exacts [p1 t c e, p2]
      · rw [ha1, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c1), ← List.getElem!_eq_getElem?_getD, ha _ hu']
        exact ⟨fun q t ht e => q t (by omega) e, fun q t ht e => q t (by omega) e⟩
    · intro it it' a e ha
      simp only [Coordinator.verdict_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa [lq] using ha⟩
  rw [ha u hu]
  refine ⟨fun q y hy => ?_, fun q j hj e => ?_⟩
  · obtain ⟨lt, ey⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hy)
    have := q (2 * y.2 + u) (by omega) (by omega)
    rwa [hF, show (2 * y.2 + u) / 2 = y.2 by omega, show (2 * y.2 + u) % 2 = u by omega, getElem!_pos O _ lt, ey] at this
  · have lt : j / 2 < O.length := by omega
    have := q (O[j / 2], j / 2) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))
    simp only [show 2 * (j / 2) + u = j by omega] at this
    rwa [hF, e, getElem!_pos O _ lt]
end

theorem verdict_spec (W : Words64) (h : Core c b) (x : view.Name) (l : Lies b (item x)) (k0 : (item x).kind = 0) (sum : Both) {v}
    (hs : Has (6 * keepers c.record.profile, 2 * keepers c.record.profile) sum v) : Coordinator.verdict c x sum ⦃ r s =>
      match b.verdict c.record (item x) v with
      | .ok y => ∃ j : Usize, r = .Ok j ∧ j.val = y.1 ∧ j.val < 2 ∧ Has (6 * keepers c.record.profile, 2 * keepers c.record.profile) s y.2
      | .error e => r = .Err e ⦄ := by
  have row := h.row
  have z := sizes row
  obtain ⟨s, K, es, eK, t, li, of⟩ := attempt_at W h x l k0
  unfold Coordinator.verdict
  step with of as ⟨r, hr, lt, hK⟩
  step with keepers_at W row r.order.turn x.index (hr ▸ t) li as ⟨ks, hks, lk⟩
  have eO : b.keepersOf c.record (item x) = nats ks.val := by rw [Board.keepersOf, es, hks, hr]; rfl
  have lO : (nats ks.val).length = keepers c.record.profile := by rw [nats_length, lk]
  step as ⟨kp, hkp⟩
  rw [← hkp] at hK
  simp only [rule.WRAPS]
  step as ⟨w, hw⟩
  rw [holds_eq, bind_tc_ok, if_pos rfl]
  step with add_one hs hK.wraps (by simp) le_rfl as ⟨s1, h1⟩
  have h1 : Has _ s1 (v + (0, K.wraps.2)) := Has.congr h1 (fun i _ => by simp [upTo]) fun i hi => by dsimp only at hi; simp [upTo, hi]
  step with wraps_loop W c.record.kid x ks rfl lO (by omega) s1 h1 as ⟨s2, h2⟩
  simp only [add_assoc, Prod.mk_add_mk, add_zero, Prod.fst_add] at h2
  step with fits_loop W c.record.kid x ks rfl lO (by omega) s2.k h2.2 kp.shown (by rw [← bytes_length, hK.shown.1, hK.shown.2]) as ⟨a, fit⟩
  have f0 := fit 0 (by omega); have f1 := fit 1 (by omega)
  rw [hK.shown.1] at f0 f1
  simp only [Board.verdict, eO, eK, Option.elim, ← f0, ← f1]
  obtain ⟨a0, a1, ea⟩ := List.length_eq_two.1 (show a.val.length = 2 from a.property)
  step as ⟨b1, hb1⟩
  simp only [ea, List.getElem_cons_zero, List.getElem!_cons_zero, List.getElem!_cons_succ] at hb1 ⊢
  subst hb1
  have one : Array.index_usize a 1#usize = ok a1 := by
    obtain ⟨_, e, r⟩ := spec_imp_exists (Array.index_usize_spec a 1#usize (by simp))
    rw [e, r]; simp [ea]
  cases b1 <;> cases a1 <;> simp [one, lift, h2]

/-- The entry can be read on the list. -/
def Ready (f : Live) (kind i : ℕ) : Prop := kind ∈ [0, 2, 3, 4, 5] ∧ i < f.positions.length ∧ (kind = 0 → f.seeds = []) ∧ (kind = 2 → i < f.picks.length) ∧
  (kind = 3 → i < f.picks.length ∧ i < f.numbers.length) ∧ (kind = 4 → i < f.checks.length) ∧ ∀ x ∈ f.numbers, x < P
theorem own_spec (W : Words64) (h : Core c b) {r f} (o : Out c.record.profile b f) (e : IsLive c.record.profile r f) (kind : U8) (i : Usize)
    (rd : Ready f kind.val i.val) : Coordinator.own c r kind i ⦃ s => Has (Board.lens c.record kind.val) s (b.own c.record f kind.val i.val) ⦄ := by
  have row := h.row
  have z := sizes row
  obtain ⟨k, lt, -, r2, r3, r4, nb⟩ := rd
  obtain ⟨x, hx⟩ := o.pool
  obtain ⟨lp, px⟩ := forall₂_at h.pools (e.names.1 ▸ hx : b.pools[r.pool.val]? = some x)
  obtain ⟨u, w, ev, eu, ew⟩ := Paired.at e.names.2.2 lt
  have lv := Paired.length e.names.2.2
  have m := mem_items (List.getElem_mem lt)
  have kd := o.kinds.2 _ (List.getElem_mem lt)
  obtain ⟨s, K, -, eK, -, -, of⟩ := attempt_at W h u (eu ▸ o.lies row m.1) (eu ▸ kd.1)
  obtain ⟨Y, eY, of'⟩ := kit_at W h w (ew ▸ o.lies row m.2) (ew ▸ kd.2)
  unfold Coordinator.own
  step as ⟨q, hq⟩
  step as ⟨a, ha⟩
  step as ⟨u', hu'⟩
  step as ⟨w', hw'⟩
  obtain rfl : u' = u := by simp [hu', ha, ev]
  obtain rfl : w' = w := by simp [hw', ha, ev]
  step with of as ⟨t, ht, l1, hK⟩
  step as ⟨kp, hkp⟩
  step with of' as ⟨t', l2, hY⟩
  step as ⟨kt, hkt⟩
  rw [← hkp] at hK; rw [← hkt] at hY; rw [← hq] at px
  obtain ⟨u0, u1, ek, k0, k1⟩ := hK.u
  simp only [Board.own, List.getElem?_eq_getElem lt, hx, ← eu, ← ew, eK, eY, Option.bind_eq_bind, Option.bind_some]
  have pk : ∀ hi : i.val < f.picks.length, ∃ l : i.val < r.picks.val.length, Picked r.picks.val[i.val].pick f.picks[i.val] := fun hi =>
    let ⟨l, a⟩ := forall₂_at e.picks (List.getElem?_eq_getElem hi); ⟨l, a.2⟩
  split
  · step with keepers_spec W row as ⟨n, hn⟩
    exact zeros_spec W (l := (0, keepers c.record.profile)) (by simp) (by dsimp only; omega) _ (hn ▸ isLens_make 0#usize n)
  · obtain ⟨l, pk⟩ := pk (r2 rfl)
    obtain ⟨y0, y1, ey, hy, -⟩ := hY
    step as ⟨pc, hpc⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy'⟩
    step with mask_spec W row (hpc ▸ pk) v.deref px.2.1 (by simpa [hv, ek] using k0) (show Has _ y _ by simpa [hy', ey] using hy) as ⟨d, hd⟩
    simp only [lift, bind_tc_ok, spec_ok]
    show Has (1, 0) _ (Option.getD (f.picks[i.val]?.bind _) 0)
    rw [List.getElem?_eq_getElem (r2 rfl)]
    exact ⟨by simp [Holds, residues, nats, alloc.slice.Slice.into_vec, Array.make, hd], rfl⟩
  · obtain ⟨l, pk⟩ := pk (r3 rfl).1
    have ln : i.val < r.numbers.val.length := by rw [← nats_length, e.sums.1]; exact (r3 rfl).2
    step as ⟨pc, hpc⟩
    step as ⟨d, hd⟩
    have ed : d.val = f.numbers[i.val]'(r3 rfl).2 := by simp [← e.sums.1, nats, hd]
    step as ⟨v, hv⟩
    show _ ⦃ s => Has (4, 1) s (Option.getD (f.picks[i.val]?.bind fun _ => f.numbers[i.val]?.bind _) 0) ⦄
    rw [List.getElem?_eq_getElem (r3 rfl).1, List.getElem?_eq_getElem (r3 rfl).2, ← ed]
    exact open_spec W row (hpc ▸ pk) d v.deref px.2.1 (ed ▸ nb _ (List.getElem_mem _)) (by simpa [hv, ek] using k1) hY
  · obtain ⟨l, ck⟩ := forall₂_at e.sums.2.1 (List.getElem?_eq_getElem (r4 rfl))
    step as ⟨y, hy⟩
    show _ ⦃ s => Has (6 * _, 2 * _) s (Option.getD (f.checks[i.val]?.bind _) 0) ⦄
    rw [List.getElem?_eq_getElem (r4 rfl)]
    exact answer_spec W row (hy ▸ ck) hY
  · rename_i n0 n2 n3 n4
    have five : kind.val = 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at k
      rcases k with k | k | k | k | k
      exacts [absurd (UScalar.eq_of_val_eq k) n0, absurd (UScalar.eq_of_val_eq k) n2, absurd (UScalar.eq_of_val_eq k) n3,
        absurd (UScalar.eq_of_val_eq k) n4, k]
    rw [five]
    simp [forms.Both.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, Board.lens, Has, Holds, residues, nats, elsK]

end Refine.OutsideTables.Desk.Proof
