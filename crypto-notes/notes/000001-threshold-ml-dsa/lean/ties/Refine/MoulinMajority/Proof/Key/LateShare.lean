import Refine.MoulinMajority.Proof.Key.LateBase
import Refine.MoulinMajority.Proof.Key.Rows
import Refine.MoulinMajority.Proof.Key.Tie
import Refine.MoulinMajority.Proof.Sign.Base
import Refine.MoulinMajority.Proof.Task.Start
open Common Moulin MoulinMajority
/-! # The random sums of round 27, and the tests and the share of round 28 -/
noncomputable section
namespace Refine.Moulin.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Pts
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {role : Role} {ρ : ℕ} {y : Bytes} {sid : Dig} {keep : OutputShares} {s : keygen.KeyGen} {H : Here G}
  {d : wire.Landed} {x : Cut G} {common : Bytes} {g : Weights}

theorem rows_kept_p (h : KeptIs role s keep) {w : Slice (alloc.vec.Vec U8)} (hw : owned w.val = List.ofFn fun l => List.ofFn (g l)) :
    keygen.rows field.Fp.Insts.Moulin_coreFieldScalar w (alloc.vec.Vec.deref s.tied) (alloc.vec.Vec.deref s.masks) ⦃ r =>
      if role = .follower then alloc.vec.Vec.val r = [] else HoldsIn fpLaws false (alloc.vec.Vec.val r) 21 (rowsOn g (movedValues keep)) ⦄ := by
  have h1 := h.tied; have h2 := h.masks
  unfold PointsP at h1 h2
  split_ifs at h1 h2 ⊢
  · exact rows_nil _ _ (by rw [deref_val]; exact h1)
  · refine spec_mono (rows_spec fpLaws hw ((deref_val s.tied).symm ▸ row_p.1 h1) (by omega) ((deref_val s.masks).symm ▸ row_p.1 h2) (by omega))
      fun r e => (row_holds (b := false)).2 (e.congr fun l hl => ?_)
    rw [half_p, rowsOn_fst g _ l hl, rowSum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) (by simp [movedValues, cat, hl])
    have := k.isLt
    simp [movedValues, cat, show k.val < 1280 by omega, show k.val < 2816 by omega]
theorem rows_kept_q (h : KeptIs role s keep) {w : Slice (alloc.vec.Vec U8)} (hw : owned w.val = List.ofFn fun l => List.ofFn (g l))
    {m : Slice U32} (hm : m.val = s.masks_q.val.drop (min s.masks_q.val.length 1280)) :
    keygen.rows field.Fq.Insts.Moulin_coreFieldScalar w (alloc.vec.Vec.deref s.masks_q) m ⦃ r =>
      if role = .follower then alloc.vec.Vec.val r = [] else HoldsIn fqLaws true (alloc.vec.Vec.val r) 21 (rowsOn g (movedValues keep)) ⦄ := by
  have h1 := h.masksQ
  unfold PointsQ at h1
  split_ifs at h1 ⊢
  · exact rows_nil _ _ (by rw [deref_val]; exact h1)
  · have r1 := row_q.1 h1
    rw [r1.1] at hm
    refine spec_mono (rows_spec fqLaws hw ((deref_val s.masks_q).symm ▸ r1) (by omega) (hm ▸ r1.drop 1280) (by omega))
      fun r e => (row_holds (b := true)).2 (e.congr fun l hl => ?_)
    rw [half_q, rowsOn_snd g _ l hl]; rfl
theorem listed_pack (n : ℕ) (v : Vals) (o : OutputShares) : MoulinMajority.pack [(false, n)] v ++ MoulinMajority.pack [(false, 2)] (o .testBits) ++ MoulinMajority.pack [(false, 21)] (rowsOn g (movedValues o)) ++
    MoulinMajority.pack [(true, 21)] (rowsOn g (movedValues o)) = MoulinMajority.pack [(false, n), (false, 2), (false, 21), (true, 21)] (cat (n, 0) v (moreOf g o)) := by
  rw [pack_cons _ (_ :: _), pack_cons _ (_ :: _), pack_cons _ (_ :: _), List.append_assoc, List.append_assoc]
  refine congrArg₂ (· ++ ·) (pack_same fun i hi => ?_) (congrArg₂ (· ++ ·) (pack_same fun i hi => ?_)
    (congrArg₂ (· ++ ·) (pack_same fun i hi => ?_) (pack_same fun i hi => ?_))) <;>
    simp only [moreOf, span, half_skip, half_cat, Bool.false_eq_true, if_false, if_true, Nat.zero_add, Nat.add_assoc, Nat.add_lt_iff_lt_sub_right,
      Nat.not_lt_zero, Nat.sub_zero, add_lt_iff_neg_left, Nat.add_sub_cancel_left, hi]
theorem listed_cut (n : ℕ) (v : Vals) (o : OutputShares) : cat (n, 0) v (moreOf g o) =
    cut (Form.span [(false, n), (false, 2), (false, 21), (true, 21)]) (cat (n, 0) v (moreOf g o)) := funext fun k => twin_ext fun b => by
  rw [half_cut]
  split_ifs with u w w
  · rfl
  · simp only [u, moreOf, half_cat, rowsOn, half_cut, if_true]
    simp [Form.span, span] at w
    simp; omega
  · rfl
  · obtain rfl : b = false := by simpa using u
    simp [Form.span, span] at w
    simp only [moreOf, half_cat, rowsOn, half_cut, Bool.false_eq_true, if_false]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The test of size on the opened image, and the image mod q. -/
theorem small_loop {v : alloc.vec.Vec U64} {z : Vals} (hv : HoldsP v.val 1536 z) {n : Usize} (hn : n.val = 1536) (b : Bool) :
    keygen.KeyGen.share_loop0 ⟨0#usize, n⟩ v b (alloc.vec.Vec.new U32) ⦃ r => (r.1 = true ↔ b = true ∧ ∀ k < 1536, (z k).1.val < 2 ^ 20 * q) ∧
      Rust.Below q r.2.val (Proof.reduced fun k => (z k).1) ⦄ := by
  have big := Rust.usize_big
  have hv := hv.fps
  unfold keygen.KeyGen.share_loop0
  refine span_loop _ (fun i (r : Bool × alloc.vec.Vec U32) => (r.1 = true ↔ b = true ∧ ∀ k < i, (z k).1.val < 2 ^ 20 * q) ∧
    Sign.Tab r.2.val i fun k => (((z k).1.val : ℕ) : Fq)) _ _ _ _ (by simp) ⟨by simp, Sign.tab_nil _⟩
    (fun i it it' ⟨u, t⟩ _ hi e ⟨J, K⟩ => ?_) fun it it' ⟨u, t⟩ e ⟨J, K⟩ => ?_
  · dsimp only at J K
    unfold keygen.KeyGen.share_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Pₘ := fun u' : Bool => u' = true ↔ b = true ∧ ∀ k < i.val + 1, (z k).1.val < 2 ^ 20 * q) ?_ fun u' hu =>
      spec_bind (fps_vec hv i (by omega)) fun f hf => spec_bind (value_p f hf) fun w hw => spec_bind (fq_reduce_spec w) fun f1 h1 => ?_
    · rw [Nat.forall_lt_succ_right, ← and_assoc, ← J]
      split
      · refine spec_bind (fps_vec hv i (by omega)) fun f hf => spec_bind (value_p f hf) fun w hw => ?_
        have qb := quot20
        have e2 : (UScalar.cast .U64 field.Q).val = 8380417 := by unfold field.Q; rfl
        simp only [Std.lift, bind_tc_ok]
        step as ⟨i3, h3⟩
        have e3 : i3.val = 2 ^ 20 * q := by rw [h3, e2, qb]; simp [U64.size, U64.numBits, q]
        rw [decide_eq_true_iff, UScalar.lt_equiv, hw, e3]; simp [‹u = true›]
      · simp [*]
    · have := K.1
      step as ⟨t', et⟩
      refine ⟨_, rfl, hu, et ▸ K.push ?_⟩
      rw [← hw, ← h1.2, fqOf, ZMod.val_cast_of_lt h1.1]
  · unfold keygen.KeyGen.share_loop0.body
    simp only [e, bind_tc_ok]
    rw [hn] at J K
    exact (spec_ok _).2 ⟨_, rfl, J, K.below⟩
theorem narrow_loop {v : alloc.vec.Vec U64} {z : Vals} (hv : HoldsP v.val 1301 z) {n : Usize} (hn : n.val = 1280) :
    keygen.KeyGen.share_loop1 ⟨0#usize, n⟩ v (alloc.vec.Vec.new U32) ⦃ r => Row fqLaws r.val 1280 fun k => narrowQ (z k).1 ⦄ := by
  have big := Rust.usize_big
  have hv := row_p.1 hv
  unfold keygen.KeyGen.share_loop1
  refine span_loop _ (fun i (r : alloc.vec.Vec U32) => Row fqLaws r.val i fun k => narrowQ (z k).1) _ _ _ _ (by simp) (row_nil _)
    (fun i it it' t _ hi e K => ?_) fun it it' t e K => ?_
  · unfold keygen.KeyGen.share_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (hv.vec i (by omega)) fun f hf => spec_bind (narrow_spec f hf.1) fun f1 h1 => ?_
    have := K.1
    step as ⟨t', et⟩
    exact ⟨_, rfl, et ▸ K.push ⟨h1.1, h1.2.trans (by rw [← hf.2]; rfl)⟩⟩
  · unfold keygen.KeyGen.share_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ K⟩
theorem tie_loop {u w : alloc.vec.Vec U64} {p a b : alloc.vec.Vec U32} {fu fw : ℕ → Fp} {fp fa fb : ℕ → Fq} (hu : Row fpLaws u.val 1301 fu)
    (hw : Row fpLaws w.val 21 fw) (hp : Row fqLaws p.val 21 fp) (ha : Row fqLaws a.val 21 fa) (hb : Row fqLaws b.val 21 fb) :
    keygen.KeyGen.share_loop2 ⟨0#usize, key.ROWS⟩ u w p a b true ⦃ r =>
      r = true ↔ ∀ l < 21, narrowQ (fw l - fu (1280 + l)) - fa l = fp l + fb l ⦄ := by
  have rv := rows21
  unfold keygen.KeyGen.share_loop2
  refine span_loop _ (fun i (r : Bool) => r = true ↔ ∀ l < i, narrowQ (fw l - fu (1280 + l)) - fa l = fp l + fb l) _ _ _ _ (by simp) (by simp)
    (fun i it it' t _ hi e K => ?_) fun it it' t e K => ?_
  · unfold keygen.KeyGen.share_loop2.body
    simp only [e, bind_tc_ok, secret_deref]
    split
    · refine spec_bind (hw.vec i (by omega)) fun f hf => spec_bind Fips.len_l_spec fun n hn => ?_
      step as ⟨j, hj⟩
      refine spec_bind (hu.vec j (by omega)) fun f1 h1 => spec_bind (fp_sub_spec _ _ hf.1 h1.1) fun f2 h2 => spec_bind (narrow_spec f2 h2.1) fun f3 h3 =>
        spec_bind (ha.vec i (by omega)) fun f4 h4 => spec_bind (fq_sub_spec _ _ h3.1 h4.1) fun f5 h5 => spec_bind (hp.vec i (by omega)) fun f6 h6 =>
        spec_bind (hb.vec i (by omega)) fun f7 h7 => spec_bind (fq_add_spec _ _ h6.1 h7.1) fun f8 h8 => spec_bind (fq_eq f5 f8) fun r hr =>
        (spec_ok _).2 ⟨r, rfl, ?_⟩
      simp only [fpLaws_val, fqLaws_val] at hf h1 h4 h6 h7
      have e5 : fqOf f5 = narrowQ (fw i.val - fu (1280 + i.val)) - fa i.val := by rw [h5.2, h3.2, h2.2, hf.2, h1.2, h4.2, hj, hn]; rfl
      have e8 : fqOf f8 = fp i.val + fb i.val := by rw [h8.2, h6.2, h7.2]
      rw [Nat.forall_lt_succ_right, hr, ← e5, ← e8]
      exact ⟨fun q => ⟨K.1 ‹_›, q ▸ rfl⟩, fun q => fqLaws.inj h5.1 h8.1 q.2⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun q => ‹¬ _› (K.2 fun j hj => q j (by omega))⟩
  · unfold keygen.KeyGen.share_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rv ▸ K⟩
theorem sum_loop {m u a : alloc.vec.Vec U32} {fm fu fa : ℕ → Fq} {k : ℕ} (hm : Row fqLaws m.val k fm) (hu : Row fqLaws u.val 1301 fu)
    (ha : Row fqLaws a.val 1280 fa) {n : Usize} (hn : n.val ≤ k) (hn' : n.val ≤ 1280) :
    keygen.KeyGen.share_loop3 ⟨0#usize, n⟩ m u a (alloc.vec.Vec.new U32) ⦃ r => Row fqLaws (alloc.vec.Vec.val r) n.val fun i => fm i + fa i + fu i ⦄ := by
  have big := Rust.usize_big
  unfold keygen.KeyGen.share_loop3
  refine span_loop _ (fun i (r : alloc.vec.Vec U32) => Row fqLaws r.val i fun i => fm i + fa i + fu i) _ _ _ _ (by simp) (row_nil _)
    (fun i it it' t _ hi e K => ?_) fun it it' t e K => ?_
  · unfold keygen.KeyGen.share_loop3.body
    simp only [e, bind_tc_ok, secret_deref]
    exact spec_bind (hm.vec i (by omega)) fun f hf => spec_bind (ha.vec i (by omega)) fun f1 h1 => spec_bind (fqLaws.add _ _ hf.1 h1.1) fun f2 h2 =>
      spec_bind (hu.vec i (by omega)) fun f3 h3 => spec_bind (fqLaws.add _ _ h2.1 h3.1) fun f4 h4 =>
      spec_bind (secret_push _ t f4 (by rw [K.1]; omega)) fun o ho => (spec_ok _).2 ⟨o, rfl, ho ▸ K.push ⟨h4.1, by rw [h4.2, h2.2, hf.2, h1.2, h3.2]⟩⟩
  · unfold keygen.KeyGen.share_loop3.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, K⟩

theorem skip_p (a b : ℕ) (v : Vals) : skip (b, 0) (skip (a, 0) v) = skip (a + b, 0) v := funext fun k => by simp [skip, Nat.add_assoc]
/-- The list of round 27 fits just when each of its four vectors does. -/
theorem fit_four {S : Finset (Party G)} {f n : ℕ} {w : Party G → Vals} (hw : ∀ j ∈ S, w j = cut (n + 23, 21) (w j)) :
    (fit G.point S f w).isSome ↔ FitsIn false S f n w ∧ FitsIn false S f 2 (fun j => skip (n, 0) (w j)) ∧
      FitsIn false S f 21 (fun j => skip (n + 2, 0) (w j)) ∧ FitsIn true S f 21 fun j => skip (n + 23, 0) (w j) := by
  have a := fitsIn_add (h := false) (s := S) (f := f) (w := w) (n := 23) (n, 0)
  have b := fitsIn_add (h := false) (s := S) (f := f) (w := fun j => skip (n, 0) (w j)) (n := 21) (2, 0)
  simp only [Bool.false_eq_true, if_false, skip_p] at a b
  rw [fit_iff_halves hw, a, b, and_assoc, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (fitsIn_congr fun j _ k _ => by simp [half_skip]).symm))
theorem flat_blocks (w : ℕ) : ∀ (n : ℕ) (l : Bytes), l.length = w * n → l = (List.range n).flatMap fun p => blockAt w p l
  | 0, l, h => List.length_eq_zero_iff.1 h
  | n + 1, l, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    conv_lhs => rw [← List.take_append_drop (w * n) l]
    congr 1
    · rw [flat_blocks w n (l.take (w * n)) (by rw [List.length_take, h, Nat.mul_succ]; omega)]
      refine List.flatMap_congr fun p hp => ?_
      have : w * p + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (List.mem_range.1 hp)
      rw [blockAt, blockAt, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · rw [blockAt, List.take_of_length_le (by rw [List.length_drop, h, Nat.mul_succ]; omega)]
/-- Indices count the places from 1. -/
theorem point_at (hG : Laid G) (ρ : ℕ) {p : ℕ} (hp : p < ((G.members ρ).sort (· ≤ ·)).length) : G.point ((G.members ρ).sort (· ≤ ·))[p] = p + 1 := by
  have e : ((G.members ρ).sort (· ≤ ·)).map G.point = List.range' 1 #(G.members ρ) := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ u v => by omega) ?_ List.pairwise_lt_range' ?_
    · exact List.pairwise_map.2 ((Finset.sortedLT_sort _).pairwise.imp_of_mem fun a b u =>
        (hG.ok.2 ρ).1 ((Finset.mem_sort _).1 a) ((Finset.mem_sort _).1 b) u)
    · refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup ..).map_on fun a u b v =>
        (hG.ok.2 ρ).1.injOn ((Finset.mem_sort _).1 u) ((Finset.mem_sort _).1 v)) (List.nodup_range' ..)).2 fun a => ?_
      have := congrArg (a ∈ ·) (hG.dense ρ)
      simp only [mem_image, mem_Icc, eq_iff_iff] at this
      simp only [List.mem_map, Finset.mem_sort, this, List.mem_range'_1]; omega
  have := List.getElem_of_eq e (i := p) (by simpa using hp)
  simp only [List.getElem_map, List.getElem_range'] at this
  omega
/-- The row of pair keys, by index. -/
theorem stored_keys (h : Lately .live ρ y sid keep s H) (key share) : bytes s.ch.pair_keys.val =
    (List.range #(G.members ρ)).flatMap (fun p => (storedAt H key share).keys (p + 1)) ∧ ∀ p, ((storedAt H key share).keys p).length = 64 := by
  have hk := h.ch.keys
  rw [if_pos rfl] at hk
  have st : partyList H.l.task = (G.members ρ).sort (· ≤ ·) := by rw [h.task]; simp [partyList, Task.partyList, Task.receiverList, Task.parties, Task.receivers]
  have hm : G.committee H.l.party = ρ := by have := h.party; rw [h.task] at this; simpa [Task.parties, Setup.members] using this
  have mem : ∀ j, j ∈ partyList H.l.task ↔ j ∈ G.members ρ := fun j => by rw [st, Finset.mem_sort]
  refine ⟨?_, fun p => ?_⟩
  · rw [flat_blocks 64 #(G.members ρ) (bytes s.ch.pair_keys.val) (by rw [bytes_length, hk.1, st, Finset.length_sort])]
    refine List.flatMap_congr fun p hp => ?_
    have hp : p < (partyList H.l.task).length := by rw [st, Finset.length_sort]; exact List.mem_range.1 hp
    have pt : G.point (partyList H.l.task)[p] = p + 1 := by simp only [st]; exact point_at h.laid ρ _
    have pl := h.ch.group.sound.placeOf_at hp
    have mj := List.getElem_mem hp
    generalize (partyList H.l.task)[p] = j at pt pl mj
    have inj := (h.laid.ok.2 ρ).1.injOn
    simp only [storedAt, hm]
    split_ifs with u
    · obtain ⟨a, b⟩ := u.choose_spec
      have : u.choose = j := inj (mem_of_mem_erase a) ((mem j).1 mj) (b.trans pt.symm)
      rw [this] at a ⊢
      rw [← pl]; exact hk.2 j mj (ne_of_mem_erase a) (h.keyed j mj (ne_of_mem_erase a))
    · obtain rfl : j = H.l.party := by_contra fun ne => u ⟨j, mem_erase.2 ⟨ne, (mem j).1 mj⟩, pt⟩
      rw [← pl]; exact h.ch.own rfl (h.keys rfl).1
  · simp only [storedAt, hm]
    split_ifs with u
    · exact (h.keys rfl).2 _ ((mem _).2 (mem_of_mem_erase u.choose_spec.1)) (ne_of_mem_erase u.choose_spec.1)
    · simp
theorem stops {T U : Type} (e : Abort) (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) T → Result U) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T Abort) >>= f) = f (.Break (.Err e)) := by rw [try_err, bind_tc_ok]
/-- The tests of round 28, and the share. -/
theorem share_spec (h : Lately role ρ y sid keep s H) (hn : H.l.n = 26) (hd : LandedIs role H.l d x common) {o : Host} {c : channel.Channel}
    (hc : ChannelIs role false 0 c (H.afterAt X o x common)) {D ω} (hD : SumsAre s D) (hW : DrawnAre X sid s ω) :
    keygen.KeyGen.share { s with ch := c } d ⦃ z => z.2.ch = c ∧
      (fit G.point H.l.task.parties H.l.task.f (H.landingAt X x common).r.list).elim (z.1 = .Err .Inconsistent) fun cf =>
        if Small H.l.task cf then if Tied H.l.task (X.ora (.tie sid ω)) D cf then
          ∃ sx, z.1 = .Ok sx ∧ MadeShare X role y (H.afterAt X o x common) (keyMade H.l.task ω cf) (shareOf D keep) sx
        else z.1 = .Err .FalseRelation else z.1 = .Err .Retry ⦄ := by
  let _ := X.ext
  have a := after_of (X := X) h.past o x common
  have h1 := h.after a hc
  have mx := h.ch.group.sound.max
  have w64 := h.ch.group.sound.wide
  have f0 := (fields_at h.task h.attempts).2.2.2.1 hn
  have r0 := rows_echo (X := X) (b := false) side_p hd f0 0#usize rfl
  have r1 := rows_echo (X := X) (b := false) side_p hd f0 1#usize rfl
  have r2 := rows_echo (X := X) (b := false) side_p hd f0 2#usize rfl
  have r3 := rows_echo (X := X) (b := true) side_q hd f0 3#usize rfl
  have lc := list_cut (X := X) hd f0
  generalize (H.landingAt X x common).r = r at *
  generalize H.afterAt X o x common = H1 at *
  rw [← a.t] at r0 r1 r2 r3 lc ⊢
  generalize hg : H1.l.task.groups 1536 = n at *
  have sp : ∀ k, Form.span (List.take k [(false, n), (false, 2), (false, 21), (true, 21)]) =
    if k = 0 then (0, 0) else if k = 1 then (n, 0) else if k = 2 then (n + 2, 0) else if k = 3 then (n + 23, 0) else (n + 23, 21) := fun k => by
    rcases k with _ | _ | _ | _ | k <;> simp [Form.span, span] <;> rfl
  rw [sp] at r0 r1 r2 r3
  rw [← List.take_length (l := [(false, n), (false, 2), (false, 21), (true, 21)]), sp] at lc
  have ft := fit_four (f := H1.l.task.f) lc
  simp only [show (0#usize : Usize).val = 0 from rfl, if_true, skip_zero] at r0
  replace r1 : RowsAre (h := false) fpLaws d 0#usize 1#usize H1.l.task H1.l.task.partyList 2 fun j => skip (n, 0) (r.list j) := r1
  replace r2 : RowsAre (h := false) fpLaws d 0#usize 2#usize H1.l.task H1.l.task.partyList 21 fun j => skip (n + 2, 0) (r.list j) := r2
  replace r3 : RowsAre (h := true) fqLaws d 0#usize 3#usize H1.l.task H1.l.task.partyList 21 fun j => skip (n + 23, 0) (r.list j) := r3
  unfold keygen.KeyGen.share
  rcases es : s.sums with ⟨u, uq⟩
  have up : HoldsP u.val 1301 D := by have := hD.1; rwa [es] at this
  have uq' : Row fqLaws uq.val 1301 fun k => (D k).2 := by have := row_q.1 hD.2; rwa [es] at this
  simp only [Std.uncurry_apply_pair]
  refine spec_bind Fips.len_k_spec fun i hi => spec_bind (gathered_spec (h := false) w64 hc.group i (by omega) (by rw [hi, hg]; exact r0)) fun z0 o0 => ?_
  rw [hi, hg] at o0
  cases z0 with
  | Err e => obtain ⟨rfl, no⟩ := o0; rw [stops, fit_none_iff.2 fun q => no (ft.1 q).1]; simp [residual_eq]
  | Ok v0 =>
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (listed_spec (h := false) w64 hc.group r1 (by omega)) fun z1 o1 => ?_
  cases z1 with
  | Err e => obtain ⟨rfl, no⟩ := o1; rw [stops, fit_none_iff.2 fun q => no (ft.1 q).2.1]; simp [residual_eq]
  | Ok v1 =>
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (listed_spec (h := false) w64 hc.group r2 (by omega)) fun z2 o2 => ?_
  cases z2 with
  | Err e => obtain ⟨rfl, no⟩ := o2; rw [stops, fit_none_iff.2 fun q => no (ft.1 q).2.2.1]; simp [residual_eq]
  | Ok v2 =>
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (listed_spec (h := true) w64 hc.group r3 (by omega)) fun z3 o3 => ?_
  cases z3 with
  | Err e => obtain ⟨rfl, no⟩ := o3; rw [stops, fit_none_iff.2 fun q => no (ft.1 q).2.2.2]; simp [residual_eq]
  | Ok v3 =>
  simp only [try_ok, bind_tc_ok]
  obtain ⟨cf, hcf⟩ := Option.isSome_iff_exists.1 (ft.2 ⟨o0.1, o1.1, o2.1, o3.1⟩)
  rw [hcf]
  simp only [Option.elim_some]
  have rest : restOf H1.l.task cf = skip (n, 0) (cf 0) := by rw [restOf, hg, per_zero]
  have a0 : HoldsP v0.val 1536 (tzOf H1.l.task cf) :=
    holdsIn_p.1 ((o0.2 cf (onCurve_of_fit hcf _ _)).congr fun k hk => by rw [tzOf, half_cut, if_pos (by exact hk)])
  have a1 := (row_holds (b := false)).1 (o1.2 _ (OnCurve.skip (a := (n, 0)) (onCurve_of_fit hcf _ _)))
  have a2 := (row_holds (b := false)).1 (o2.2 _ (OnCurve.skip (a := (n + 2, 0)) (onCurve_of_fit hcf _ _)))
  have a3 := (row_holds (b := true)).1 (o3.2 _ (OnCurve.skip (a := (n + 23, 0)) (onCurve_of_fit hcf _ _)))
  have one := one_fp
  have eq1 : ∀ f : U64, ∀ u : Fp, fpLaws.good f ∧ fpLaws.val f = u → field.Fp.Insts.CoreCmpPartialEqFp.eq f field.Fp.ONE ⦃ b => b = true ↔ u = 1 ⦄ :=
    fun f u q => eq_p _ _ q one
  refine spec_bind (a1.vec 0#usize (by simp)) fun f hf => spec_bind (eq1 f _ hf) fun b hb =>
    spec_bind (Pₘ := fun sm : Bool => sm = true ↔ (restOf H1.l.task cf 0).1 = 1 ∧ (restOf H1.l.task cf 1).1 = 1) ?_ fun sm hsm => ?_
  · rw [rest]
    split
    · exact spec_bind (a1.vec 1#usize (by simp)) fun f1 h1 => spec_mono (eq1 f1 _ h1) fun b' q => q.trans (and_iff_right (hb.1 ‹_›)).symm
    · exact (spec_ok _).2 ⟨fun q => absurd q Bool.false_ne_true, fun q => absurd (hb.2 q.1) ‹_›⟩
  refine spec_bind Fips.len_k_spec fun i1 n1 => spec_bind (small_loop a0 n1 sm) fun ⟨sm1, T⟩ ⟨s1, hT⟩ => ?_
  have s1 : sm1 = true ↔ Small H1.l.task cf := by rw [show sm1 = true ↔ _ from s1, hsm, Small, and_assoc]
  simp only [Std.uncurry_apply_pair, require_eq, bind_tc_ok]
  by_cases small : Small H1.l.task cf
  swap
  · rw [if_neg (mt s1.1 small), stops]; simp [residual_eq, small]
  rw [if_pos (s1.2 small)]
  simp only [try_ok, bind_tc_ok, Std.lift, if_pos small]
  generalize eg : X.ora (.tie sid ω) = g at *
  have w : owned (alloc.vec.Vec.deref s.weights).val = List.ofFn fun l => List.ofFn (g l) := by rw [deref_val, ← eg]; exact hW.2
  have zs : Row fqLaws (Array.repeat 21#usize field.Fq.ZERO).to_slice.val 21 0 := ⟨by simp, fun i hi => by
    simp only [to_slice_val, Array.repeat_val, List.getElem_replicate]; unfold field.Fq.ZERO; exact ⟨by unfold fqLaws FqOk; decide, rfl⟩⟩
  refine spec_bind Fips.len_l_spec fun i2 n2 => spec_bind (narrow_loop up n2) fun mv hmv =>
    spec_bind (rows_spec fqLaws w ((deref_val mv).symm ▸ hmv) le_rfl zs le_rfl) fun left hl => spec_bind Fips.len_l_spec fun i3 n3 =>
    spec_bind (vec_from uq i3 (by rw [uq'.1]; omega)) fun s5 e5 =>
    spec_bind (rows_spec fqLaws w ((deref_val uq).symm ▸ uq') (by omega) (by rw [e5, n3]; exact uq'.drop 1280) (by omega)) fun right hr => ?_
  simp only [keygen.secret, secret_new, bind_tc_ok]
  refine spec_bind (tie_loop (row_p.1 up) a2 a3 hl hr) fun td htd => ?_
  have s2 : td = true ↔ Tied H1.l.task g D cf := by
    rw [htd, Tied, Fin.forall_iff]
    refine forall₂_congr fun l hl => ?_
    rw [← t26_row_iff, rest, rowsOn_snd g D l hl, show (⟨l, hl⟩ : Fin 21) = .ofNat 21 l from Fin.ext (Nat.mod_eq_of_lt hl).symm]
    simp only [half_p, half_q, skip, rowSum, Pi.zero_apply, add_zero, zero_add, Nat.add_assoc, Fin.val_ofNat, Nat.mod_eq_of_lt hl]
  by_cases tied : Tied H1.l.task g D cf
  swap
  · rw [if_neg (mt s2.1 tied), stops]; simp [residual_eq, tied]
  rw [if_pos (s2.2 tied)]
  obtain ⟨M, em, hM⟩ := hW.1
  simp only [if_pos tied, try_ok, bind_tc_ok, secret_deref, em, core.option.Option.take, Std.uncurry_apply_pair, committee_clone]
  have kq : ∃ k fm, Row fqLaws s.masks_q.val k fm ∧ (role = .live → k = 1301 ∧ fm = fun i => (keep .tieMask i).2) := by
    have := h.kept.masksQ
    unfold PointsQ at this
    split_ifs at this with u
    · exact ⟨0, 0, this ▸ row_nil _, fun e => by simp [e] at u⟩
    · exact ⟨_, _, row_q.1 this, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨kq, fm, rq, lq⟩ := kq
  have lt : s.tied.val.length ≤ 4352 ∧ s.gram.val.length ≤ 128 := by
    have b1 := h.kept.tied; have b2 := h.kept.gram
    unfold PointsP at b1 b2
    split_ifs at b1 b2
    · simp [b1, b2]
    · exact ⟨b1.fps.1.le, b2.fps.1.le⟩
  refine spec_bind Fips.len_l_spec fun i5 n5 => spec_bind (min_spec _ i5) fun i6 n6 =>
    spec_bind (sum_loop rq uq' hmv (by rw [n6, ← rq.1]; simp) (by omega)) fun mq hmq => spec_bind (min_spec _ _) fun i8 n8 =>
    spec_bind (vec_to s.tied i8 (by rw [n8]; simp)) fun s6 e6 => spec_bind (fp_to_vec s6) fun v3' e3 =>
    spec_bind (secret_extend _ (fun _ => rfl) v3' _ (by rw [deref_val, e3, e6, List.length_take]; omega)) fun mp emp =>
    spec_bind (Fips.new_spec hM hT) fun pk hpk => spec_bind (hc.group.point_spec c.me) fun ix hix =>
    spec_bind (to_vec_spec _) fun pr epr => (spec_ok _).2 ⟨rfl, _, rfl, ?_⟩
  have pub : SharedIs (G := G) X ⟨c.view, s.committee, pk⟩ H1.l.digest (keyMade H1.l.task ω cf) y :=
    ⟨hc.view h1.past, by rw [keyMade, h1.plain.2.2]; exact h.committee, hpk⟩
  refine ⟨pub, fun lv => ?_⟩
  subst lv
  obtain ⟨rfl, rfl⟩ := lq rfl
  have sk := stored_keys h1 (keyMade H1.l.task ω cf) (shareOf D keep)
  have hm : G.committee H1.l.party = ρ := by have := h1.party; rw [h1.task] at this; simpa [Task.parties, Setup.members] using this
  have t1 := row_p.1 (show HoldsP _ _ _ from h.kept.tied)
  have t2 := row_p.1 (show HoldsP _ _ _ from h.kept.gram)
  refine ⟨pub, ⟨rfl, rfl⟩, hm.trans h1.plain.2.2.symm, ?_, row_p.2 ?_, row_q.2 ?_, ?_, ?_, sk.2⟩
  · show ix.val = _
    rw [hix, hc.me_eq (by simp), party_at hc.member]; rfl
  · show Row fpLaws (alloc.vec.Vec.val mp) _ _
    rw [show alloc.vec.Vec.val mp = _ from emp, deref_val, e3, e6, n8, vec_len_val, t1.1, coords2816]
    refine ((t1.take (k := 2816) (by omega)).congr fun k hk => ?_).append (t2.congr fun k hk => ?_)
    · simp [storedAt, shareOf, cut, hk, show k < 2944 by omega]
    · simp [storedAt, shareOf, cut, after, show 2816 + k < 2944 by omega]
  · show Row fqLaws (alloc.vec.Vec.val mq) _ _
    rw [show i6.val = 1280 by rw [n6, vec_len_val, rq.1, n5]; rfl] at hmq
    exact hmq.congr fun k hk => by simp [storedAt, shareOf, cut, hk, narrowQ]
  · funext k; simp only [storedAt, shareOf, cut]; split_ifs <;> rfl
  · show bytes pr.val = _
    rw [epr, deref_val, keyMade, h1.plain.2.2]; exact sk.1
end Refine.Moulin.Key
