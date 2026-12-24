import Refine.GraupelReshare.Proof.ListOf
import Refine.GraupelReshare.Proof.Dealt
/-! # Round 4: a new party adds its points -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Deal
theorem limbBytes_congr {n : ℕ} {x y : ℕ → ZQ} (h : ∀ k < n, x k = y k) : limbBytes n x = limbBytes n y := by
  unfold limbBytes
  exact congrArg _ (List.flatMap_congr fun i _ => List.map_congr_left fun k hk => by rw [h k (List.mem_range.1 hk)])
theorem exists_flat (y : ℕ → ZQ) : ∃ p : Point, ∀ k < 15400, flat p k = y k := by
  refine ⟨(ofFirst 15360 y, fun l => y (15360 + l.val)), fun k hk => ?_⟩
  unfold flat
  split
  · rename_i c; rw [coefficient_ofFirst _ _ c, if_pos c]
  · exact congrArg y (by simp only [Fin.val_ofNat]; omega)
theorem flat_inj {p q : Point} (h : limbBytes 15400 (flat p) = limbBytes 15400 (flat q)) : p = q := by
  have e := limbBytes_inj h
  refine Prod.ext (coefficients.injective (funext fun k => ?_)) (funext fun l => ?_)
  · have := e k.val (by have := k.2; omega)
    simpa only [flat, coefficient, if_pos (show k.val < 15360 from k.2), dif_pos k.2] using this
  · have := e (15360 + l.val) (by omega)
    simpa only [flat, if_neg (show ¬ 15360 + l.val < 15360 by omega), Nat.add_sub_cancel_left, Fin.ofNat_val_eq_self] using this
theorem pieces_join (y : Bytes) (m k : ℕ) : (List.range k).flatMap (fun i => (y.drop (m * i)).take m) = y.take (m * k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Prepared.take_piece]
/-- Piece k of a list of points, and the point that it encodes. -/
abbrev chunk (y : Bytes) (k : ℕ) : Bytes := (y.drop (323400 * k)).take 323400
def Reads (y : Bytes) (k : ℕ) : Prop := ∃ p : Point, limbBytes 15400 (flat p) = chunk y k
def dec (y : Bytes) (k : ℕ) : Point := if h : Reads y k then h.choose else 0
theorem dec_spec {y : Bytes} {k : ℕ} (h : Reads y k) : limbBytes 15400 (flat (dec y k)) = chunk y k := by
  rw [dec, dif_pos h]; exact h.choose_spec
theorem points_length {S : Finset Party} {x : ByParty Point} (h : On (· ∈ S) x) : (pointsBytes x).length = 323400 * #S := by
  rw [pointsBytes, Prepared.flat_length _ _ 323400 fun p _ => limbBytes_length _ _, entries_length h]
theorem points_chunk {S : Finset Party} {x : ByParty Point} (h : On (· ∈ S) x) {j : Party} (hj : j ∈ S) :
    Reads (pointsBytes x) (place S j) ∧ dec (pointsBytes x) (place S j) = (x j).getD 0 := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ((h j).2 hj)
  have e : chunk (pointsBytes x) (place S j) = limbBytes 15400 (flat p) :=
    Prepared.flat_piece _ _ 323400 _ (fun p _ => limbBytes_length _ _) p (by rw [entries_place h hj, hp])
  exact ⟨⟨p, e.symm⟩, flat_inj (by rw [dec_spec ⟨p, e.symm⟩, e, hp, Option.getD_some])⟩
theorem exists_points (S : Finset Party) (y : Bytes) (hl : y.length = 323400 * #S) (h : ∀ k < #S, Reads y k) :
    ∃ x : ByParty Point, On (· ∈ S) x ∧ y = pointsBytes x := by
  obtain ⟨x, h1, h2⟩ := exists_entries S ((List.range #S).map (dec y)) (by simp)
  refine ⟨x, h1, ?_⟩
  rw [pointsBytes, h2, List.flatMap_map, List.flatMap_congr fun k hk => dec_spec (h k (List.mem_range.1 hk)), pieces_join,
    List.take_of_length_le hl.le]

variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (x : graupel_reshare.Run) (o : Role C.L)
/-- The stream between this participant and k. -/
def stream (rid : Digest) (k : Number) (pad : Bool) : Point := C.F.prf (g.made r k) (.point rid (min o.me k) (max o.me k) pad)
theorem stream_spec (other : Usize) (word : Slice U8) (k : Number) (rid : Digest) (pad : Bool) (hx : C.Joined c g r x o rid)
    (hk : o.q.Keyed o.me k) (ho : other.val = place (members o.q) k) (hw : bytes word.val = ascii (if pad then "pad" else "point")) :
    @graupel_reshare.Run.point_stream C.X x other word ⦃ out => Limbs 15400 out.val.val (flat (stream C g r o rid k pad)) ⦄ := by
  have := point_stream_spec C c g r x o other word k rid pad hx (mem_members.2 (hk.2.symm.imp And.left id)) hk.1 ho hw
  rwa [Setting.pairKey, if_pos hk] at this
theorem keyed_old (hme : 128 ≤ o.me.val) {j : Party} (hj : j ∈ o.q.signers) : o.q.Keyed o.me (oldNo j) :=
  ⟨fun e => by have := congrArg Fin.val e; rw [old_val] at this; omega, .inr ⟨⟨j.2, by rwa [old_party]⟩, hme⟩⟩
theorem add_padded_spec (point : Slice U32) (k : Usize) (y : Slice U8) (j : Party) (rid : Digest) (p : Point)
    (hx : C.Joined c g r x o rid) (hme : 128 ≤ o.me.val) (hj : j ∈ o.q.signers) (hk : k.val = place o.q.signers j)
    (hp : Limbs 15400 point.val (flat p)) : @graupel_reshare.Run.add_padded C.X x C.loaded.ring point k y ⦃ b out =>
      (b ↔ ∃ q : Point, limbBytes 15400 (flat q) = bytes y.val) ∧ ∀ q : Point, limbBytes 15400 (flat q) = bytes y.val →
        Limbs 15400 out.val (flat (p + (q - stream C g r o rid (oldNo j) true))) ⦄ := by
  unfold graupel_reshare.Run.add_padded
  step with point_val as ⟨n, hn⟩
  refine spec_bind (read_any y n (by omega)) fun v hv => ?_
  rcases v with v | e
  · obtain ⟨z, h1, h2⟩ := hv
    rw [hn] at h1 h2
    simp only [Residues.zz_get, bind_tc_ok, lift]
    step with Ring.add_limbs C.ring point v.val.deref 15400 _ _ hp (dl h1) as ⟨a, ha⟩
    refine spec_bind (stream_spec C c g r x o k _ (oldNo j) rid true hx (keyed_old C o hme hj) (by rw [place_old hj, hk])
      (by decide)) fun s hs => ?_
    step with Ring.subtract_limbs C.ring a s.val.deref 15400 _ _ ha (dl hs) as ⟨b, hb⟩
    obtain ⟨q, hq⟩ := exists_flat z
    refine ⟨by simpa using ⟨q.1, q.2, (limbBytes_congr hq).trans h2⟩, fun q hq => limbs_congr hb fun k hk => ?_⟩
    rw [← limbBytes_inj (hq.trans h2.symm) k hk, ← flatAt_apply, ← flatAt_apply, ← flatAt_apply, ← flatAt_apply, map_add, map_sub,
      add_sub_assoc]
  · rw [hn] at hv
    exact (spec_ok _).2 ⟨by simpa using fun a b => hv.2 (flat (a, b)), fun q hq => (hv.2 _ hq).elim⟩
theorem add_loop_spec (reply : Slice U8) (far : Bool) (old : Usize) (point : zeroize.Zeroizing (alloc.vec.Vec U32)) (rid : Digest)
    (hx : C.Joined c g r x o rid) (hme : 128 ≤ o.me.val) (ho : old.val = #o.q.signers)
    (hl : far → reply.val.length = 323400 * #o.q.signers) (hp : Limbs 15400 point.val.val (flat 0)) :
    @graupel_reshare.NewJoined.add_loop C.X ⟨0#usize, old⟩ x.task.id x.task.old x.task.new.threshold x.task.new.order
      x.task.new.keys x.task.signers x.place x.numbers x.lasting x.fresh x.keys x.id C.loaded.ring far reply point true ⦃ out b =>
      (b ↔ far → ∀ k < #o.q.signers, Reads (bytes reply.val) k) ∧ (b → Limbs 15400 out.val.val (flat (∑ j ∈ o.q.signers,
        if far then dec (bytes reply.val) (place o.q.signers j) - stream C g r o rid (oldNo j) true
        else stream C g r o rid (oldNo j) false))) ⦄ := by
  have hc := card_le o.q.signers
  unfold graupel_reshare.NewJoined.add_loop
  refine index_loop _ (fun n (s : Bool × zeroize.Zeroizing (alloc.vec.Vec U32) × Bool) => s.1 = far ∧
    (s.2.2 ↔ far → ∀ k < n, Reads (bytes reply.val) k) ∧ (s.2.2 → Limbs 15400 s.2.1.val.val
      (flat (∑ j ∈ o.q.signers with place o.q.signers j < n,
        if far then dec (bytes reply.val) (place o.q.signers j) - stream C g r o rid (oldNo j) true
        else stream C g r o rid (oldNo j) false)))) _ _ _ _ (by simp) ⟨rfl, by simp, fun _ => by simpa using hp⟩ ?_ ?_
  · rintro k it it' ⟨f, pt, b⟩ hk en ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨j, hj, e⟩ := exists_place (S := o.q.signers) (k := k.val) (by omega)
    unfold graupel_reshare.NewJoined.add_loop.body
    simp only [en, bind_tc_ok, Residues.zz_mut, Residues.zz_get, alloc.vec.Vec.deref_mut, lift, Std.uncurry_apply_pair]
    have next (F : Party → Point) : ∑ i ∈ o.q.signers with place o.q.signers i < k.val + 1, F i =
        (∑ i ∈ o.q.signers with place o.q.signers i < k.val, F i) + F j := by
      rw [← e, Coord.filter_succ hj, sum_insert (by simp), add_comm]
    cases f
    · simp only [Bool.false_eq_true, if_false, false_imp_iff, iff_true] at h1 h2 ⊢
      refine spec_bind (stream_spec C c g r x o k _ (oldNo j) rid false hx (keyed_old C o hme hj) (by rw [place_old hj, e])
        (by decide)) fun s hs => ?_
      refine spec_bind (Ring.add_limbs C.ring pt.val.slice s.val.deref 15400 _ _ (h2 h1) (dl hs)) fun a ha => ?_
      refine (spec_ok _).2 ⟨_, rfl, rfl, h1, fun _ => limbs_congr ha fun k _ => ?_⟩
      rw [next, ← flatAt_apply _ (_ + _), map_add]; rfl
    cases b
    · simp only [Bool.false_eq_true, if_false, if_true] at h1 ⊢
      exact (spec_ok _).2 ⟨_, rfl, rfl, ⟨fun a => by simp at a, fun a => (h1.2 fun _ i hi => a trivial i (by omega)).elim⟩, by simp⟩
    simp only [if_true, true_iff, forall_const] at h1 h2 ⊢
    step with point_val as ⟨n, hn⟩
    step with length_any n (by omega) as ⟨m, hm⟩
    have hm' : m.val = 323400 := by omega
    step with piece_spec reply m k (by rw [hm', Slice.length, hl rfl]; omega) (by omega) as ⟨s, hs⟩
    have hs' : bytes s.val = chunk (bytes reply.val) k.val := by rw [hs, bytes_take, bytes_drop, hm']
    refine spec_bind (add_padded_spec C c g r x o pt.val.slice k s j rid _ hx hme hj e.symm h2) ?_
    rintro ⟨b, out⟩ ⟨hb, hout⟩
    rw [hs'] at hb hout
    refine (spec_ok _).2 ⟨_, rfl, rfl, hb.trans ⟨fun a i hi => ?_, fun a => a _ (by omega)⟩, fun a => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [h1 i hi, a]
    · rw [next, e]; exact hout _ (dec_spec (hb.1 a))
  · rintro it it' ⟨f, pt, b⟩ en ⟨-, h1, h2⟩
    unfold graupel_reshare.NewJoined.add_loop.body
    simp only [en, bind_tc_ok]
    rw [ho, Coord.filter_all] at h2
    exact (spec_ok _).2 ⟨_, rfl, ho ▸ h1, h2⟩
/-- The model's round 4. -/
theorem advance_points {rid : Digest} (hrun : c.runs r = .joined o rid) (hme : 128 ≤ o.me.val) (y : ByParty Point)
    (hy : On (fun j => j ∈ o.q.signers ∧ o.me.party ∉ Reshare.low (C.L.t o.q.new)) y) (t : Number → Option Key)
    (ht : On (fun k => o.q.Old k ∧ k ≠ o.me) t) :
    let b := C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .bytes rid)
    C.run c g (advance c r (.points y t)) = if t = Dealt.due C g r o rid then ((.bytes b, c.put r (.added o rid (∑ j ∈ o.q.signers,
      if o.me.party ∈ Reshare.low (C.L.t o.q.new) then stream C g r o rid (oldNo j) false
      else (y j).getD 0 - stream C g r o rid (oldNo j) true) b)), g) else ((.dropped, c.put r .idle), g) := by
  have ne (k : Number) (hk : o.q.Old k) : k ≠ o.me := fun e => by have := hk.1; rw [e] at this; omega
  have e : (∀ k, o.q.Old k ∧ k ≠ o.me → t k = some (C.tagOf g r o rid .dealt rid k k)) ↔ t = Dealt.due C g r o rid := by
    refine ⟨fun h => funext fun k => ?_, fun h k hk => by rw [h, Dealt.due, if_pos hk.1]⟩
    unfold Dealt.due
    split
    · exact h k ⟨‹_›, ne k ‹_›⟩
    · exact Option.not_isSome_iff_eq_none.1 (mt (ht k).1 fun a => ‹¬ _› a.1)
  simp only [advance, hrun]
  rw [if_pos ⟨hme, hy⟩, run_bind, run_heard C c g 0 r o _ rid .dealt rid t ht]
  by_cases h : t = Dealt.due C g r o rid
  swap
  · rw [if_neg h]; dsimp only; rw [if_neg (mt e.1 h), run_pure]
  rw [if_pos h]; dsimp only
  rw [if_pos (e.2 h), run_bind, run_whenever C c g 0 _ _
    (fun j => stream C g r o rid (oldNo j) (decide (o.me.party ∉ Reshare.low (C.L.t o.q.new)))) fun _ _ => by rw [run_keys]; rfl]
  simp only [run_bind, run_keys, run_pure]
  refine Prod.ext (Prod.ext rfl (congrArg (c.put r) ?_)) rfl
  congr 1
  refine sum_congr rfl fun j hj => ?_
  split_ifs with h <;> simp [h]
end Deal
open Deal
theorem adds' (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) : C.Adds c g r := by
  rintro st x ⟨o, rid, hrun, hj, ht⟩
  have := usize_big
  have hc := card_le o.q.signers
  have hme : 128 ≤ o.me.val := ht.1
  have hmem := hj.1.2.2.2.2.1
  have hmeq : o.me = newNo o.me.party := by
    rcases number_cases o.me with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha, old_val] at hme; omega
    · rw [ha, new_party]
  have hold : st.run.task.signers.len.val = #o.q.signers := by rw [vec_len_val, ← bytes_length, hj.1.2.2.1, numbers_length]
  have hpl : st.run.place.val = #o.q.signers + o.me.party.val := by
    rw [hj.1.2.2.2.2.2.2.1]; show place (members o.q) o.me = _
    conv_lhs => rw [hmeq]
    exact place_new (new_mem.1 (hmeq ▸ hmem))
  have hT : st.run.task.new.threshold.val = C.L.t o.q.new := hj.1.2.1.1
  have hrole : C.role c r = some o := by simp [Setting.role, hrun]
  have ho := Lead.card_olds (q := o.q)
  have olds' {t : Number → Option Key} : On (fun k => o.q.Old k ∧ k ≠ o.me) t ↔ On (· ∈ olds o.q) t := by
    refine forall_congr' fun k => iff_congr Iff.rfl (.trans ?_ Lead.mem_olds.symm)
    exact and_iff_left_of_imp fun hk e => by have := hk.1; rw [e] at this; omega
  obtain ⟨far, hfar0⟩ : ∃ far : Bool, far = true ↔ o.me.party ∉ Reshare.low (C.L.t o.q.new) := ⟨_, decide_eq_true_iff⟩
  have main : @graupel_reshare.NewJoined.add C.X st C.loaded.ring x ⦃ out =>
      if x.val.length ≠ 32 * #o.q.signers + (if far then 323400 * #o.q.signers else 0) then out = .Err .Malformed
      else if (bytes x.val).take (32 * #o.q.signers) ≠ row (entries (Dealt.due C g r o rid)) then out = .Err .BadTag
      else if far → ∀ k < #o.q.signers, Reads ((bytes x.val).drop (32 * #o.q.signers)) k then
        ∃ pt m, out = .Ok (⟨st.run, st.group, pt⟩, m) ∧ bytes m.val =
          List.ofFn (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh .bytes rid)) ∧ Limbs 15400 pt.val.val (flat (∑ j ∈ o.q.signers,
          if far then dec ((bytes x.val).drop (32 * #o.q.signers)) (place o.q.signers j) - stream C g r o rid (oldNo j) true
          else stream C g r o rid (oldNo j) false))
      else out = .Err .Malformed ⦄ := by
    unfold graupel_reshare.NewJoined.add
    rw [tag_eq]
    step as ⟨i1, h1⟩
    step as ⟨index, h2⟩
    step as ⟨i2, h3⟩
    step as ⟨i4, h4⟩
    have hfar : index ≥ i2 ↔ far = true := by
      have : i2.val = st.run.task.new.threshold.val := by rw [h3]; simp
      simp only [hfar0, Reshare.low, mem_filter, mem_univ, true_and]
      show i2.val ≤ index.val ↔ _
      omega
    have test : (if index ≥ i2 then (do
        let i5 ← graupel_reshare.POINT
        let i6 ← graupel.sharing.length i5
        let i7 ← st.run.task.signers.len * i6
        .ok (true, i7)) else .ok (false, 0#usize) : Result (Bool × Usize)) ⦃ f n =>
        f = far ∧ n.val = if far then 323400 * #o.q.signers else 0 ⦄ := by
      split
      · have := hfar.1 ‹_›
        step with point_val as ⟨n, hn⟩
        step with length_any n (by omega) as ⟨m, hm⟩
        have : st.run.task.signers.len.val * m.val ≤ 128 * 323400 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨k, hk⟩
        simp only [*, if_true, true_and]; omega
      · have : far = false := by simpa using mt hfar.2 ‹_›
        simp [this]
    step with test as ⟨f, n, hf, hn⟩
    subst f
    have : n.val ≤ 323400 * 128 := by rw [hn]; split <;> omega
    step as ⟨n', hn'⟩
    have hn2 : n'.val = 32 * #o.q.signers + if far then 323400 * #o.q.signers else 0 := by rw [hn', h4, hn, hold]
    have hne : (x.len != n') = true ↔ x.val.length ≠ n'.val := by
      rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val]
    split
    · exact (spec_ok _).2 (by rw [if_pos (hn2 ▸ hne.1 ‹_›)])
    have hl : x.val.length = 32 * #o.q.signers + if far then 323400 * #o.q.signers else 0 := (not_not.1 (mt hne.2 ‹_›)).trans hn2
    simp only [if_neg (show ¬ x.val.length ≠ _ from not_not.2 hl)]
    refine spec_bind (Dealt.dealt_hold_spec C c g r st.run o x rid hj hme (by omega)) fun v hv => ?_
    by_cases htag : (bytes x.val).take (32 * #o.q.signers) = row (entries (Dealt.due C g r o rid))
    swap
    · rw [if_neg htag] at hv
      simp only [hv, Coord.branch_err, bind_tc_ok, Coord.residual_err]
      exact (spec_ok _).2 (by rw [if_pos htag])
    rw [if_pos htag] at hv
    simp only [hv, Coord.branch_ok, bind_tc_ok, if_neg (show ¬ (bytes x.val).take _ ≠ _ from not_not.2 htag)]
    step as ⟨i7, h7⟩
    have h7' : i7.val = 32 * #o.q.signers := by rw [h7, hold]
    step as ⟨vals, hvals, _⟩
    have hb : bytes vals.val = (bytes x.val).drop (32 * #o.q.signers) := by rw [hvals, bytes_drop, h7']
    rw [← hb]
    step with point_val as ⟨n1, hn1⟩
    rw [Residues.limbs_val]
    step as ⟨n6, hn6⟩
    step as ⟨v, hv⟩
    simp only [Residues.zz_new, Residues.zz_get, bind_tc_ok, lift]
    refine spec_bind (add_loop_spec C c g r st.run o vals far _ ⟨v⟩ rid hj hme hold
      (fun a => by rw [hvals, List.length_drop, hl, if_pos a]; omega)
      ⟨by show v.val.length = _; rw [hv, List.length_replicate]; omega, fun i hi k hk => ?_⟩) ?_
    · have : 15400 * i + k < n6.val := by omega
      show v.val[15400 * i + k]!.val = _
      rw [← flatAt_apply, map_zero, hv, getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]; simp
    rintro ⟨pt, read⟩ ⟨hr, hpt⟩
    cases read
    · exact (spec_ok _).2 (by rw [if_neg fun a => by simpa using hr.2 a])
    refine spec_bind (coins_spec C c g st.run o _ st.run.id graupel_reshare.FRESH .bytes hj.1 (by decide)
      (by simp [drawBytes, graupel_reshare.FRESH])) fun z hz => ?_
    step as ⟨m, hm⟩
    rw [if_pos (hr.1 rfl)]
    exact ⟨pt, m, rfl, by rw [hm, dv, hz, hj.2.1]; rfl, hpt rfl⟩
  refine ⟨?_, fun hno => spec_mono main fun out h => ?_⟩
  · rintro m ⟨⟨y, t, rfl⟩, o', ho', hot, hon, hx⟩
    rw [hrole, Option.mem_some_iff] at ho'; subst ho'
    rw [advance_points C c g r o hrun hme y hon t hot]
    refine spec_mono main fun out h => ?_
    have tl : (row (entries t)).length = 32 * #o.q.signers := by rw [Relay.row_on_length (olds'.1 hot), ho]
    have yl : (pointsBytes y).length = if far then 323400 * #o.q.signers else 0 := by
      by_cases near : o.me.party ∈ Reshare.low (C.L.t o.q.new)
      · have e : far = false := by simpa using fun a => hfar0.1 a near
        rw [points_length (S := ∅) fun j => (hon j).trans (by simp [near])]; simp [e]
      · rw [if_pos (hfar0.2 near), points_length (S := o.q.signers) fun j => (hon j).trans (by simp [near])]
    rw [if_neg (not_not.2 (by rw [← bytes_length, hx, List.length_append, tl, yl])), hx, List.take_left' tl, List.drop_left' tl] at h
    by_cases htag : t = Dealt.due C g r o rid
    swap
    · rw [if_pos fun a => htag (entries_inj (olds'.1 hot) (Dealt.on_due C g r o rid) (row_inj (by decide) a))] at h
      rw [if_neg htag, h]; exact ⟨rfl, rfl⟩
    rw [if_neg (not_not.2 (by rw [htag]))] at h
    rw [if_pos htag]
    by_cases near : o.me.party ∈ Reshare.low (C.L.t o.q.new)
    · have e : far = false := by simpa using fun a => hfar0.1 a near
      rw [if_pos (by simp [e])] at h
      obtain ⟨pt, m, rfl, h1, h2⟩ := h
      simp only [e, Bool.false_eq_true, if_false] at h2
      exact ⟨congrArg some h1.symm, ⟨o, rid, _, _, by simp only [Core.put, near, Function.update_self, if_true, if_false]; rfl, hj, ht, h2, rfl⟩, rfl⟩
    · have e : far = true := hfar0.2 near
      have hon' : On (· ∈ o.q.signers) y := fun j => (hon j).trans (by simp [near])
      rw [if_pos fun _ k hk => by
        obtain ⟨j, hj, rfl⟩ := exists_place hk
        exact (points_chunk hon' hj).1] at h
      obtain ⟨pt, m, rfl, h1, h2⟩ := h
      simp only [e, if_true] at h2
      rw [sum_congr rfl fun j hj => by rw [(points_chunk hon' hj).2]] at h2
      exact ⟨congrArg some h1.symm, ⟨o, rid, _, _, by simp only [Core.put, near, Function.update_self, if_true, if_false]; rfl, hj, ht, h2, rfl⟩, rfl⟩
  · have len : (32 + if o.me.party ∈ Reshare.low (C.L.t o.q.new) then 0 else 323400) * #o.q.signers =
        32 * #o.q.signers + if far then 323400 * #o.q.signers else 0 := by
      by_cases near : o.me.party ∈ Reshare.low (C.L.t o.q.new)
      · have e : far = false := by simpa using fun a => hfar0.1 a near
        simp [near, e]
      · rw [if_neg near, if_pos (hfar0.2 near)]; omega
    have same : (fun k : Number => if o.q.Old k then some (C.F.prf (g.made r k) (.tag (o.tagIn rid .dealt rid k k))) else none) =
        Dealt.due C g r o rid := funext fun k => by
      unfold Dealt.due
      split
      · rename_i hk
        have : o.q.Keyed o.me k := ⟨fun e => by have := hk.1; rw [e] at this; omega, .inr ⟨hk, hme⟩⟩
        rw [Setting.tagOf, Setting.pairKey, if_pos this]
      · rfl
    simp only [Setting.unread, hrun]
    rw [same, len, bytes_length]
    by_cases h1 : x.val.length = 32 * #o.q.signers + if far then 323400 * #o.q.signers else 0
    swap
    · rw [if_pos h1] at h; rw [h, if_neg fun a => h1 a.1]
    rw [if_neg (not_not.2 h1)] at h
    by_cases h3 : (bytes x.val).take (32 * #o.q.signers) = row (entries (Dealt.due C g r o rid))
    swap
    · rw [if_pos h3] at h; rw [h, if_pos ⟨h1, h3⟩]
    rw [if_neg (not_not.2 h3)] at h
    rw [if_neg fun a => a.2 h3]
    rw [if_neg] at h; · exact h
    intro h2
    have split : bytes x.val = row (entries (Dealt.due C g r o rid)) ++ (bytes x.val).drop (32 * #o.q.signers) := by
      rw [← h3, List.take_append_drop]
    have dl' : ((bytes x.val).drop (32 * #o.q.signers)).length = if far then 323400 * #o.q.signers else 0 := by
      rw [List.length_drop, bytes_length, h1, Nat.add_sub_cancel_left]
    by_cases near : o.me.party ∈ Reshare.low (C.L.t o.q.new)
    · have e : far = false := by simpa using fun a => hfar0.1 a near
      refine hno (.points (fun _ => none) _) ⟨⟨_, _, rfl⟩, o, hrole, olds'.2 (Dealt.on_due C g r o rid), fun j => by simp [near], ?_⟩
      rw [split, List.length_eq_zero_iff.1 (dl'.trans (by simp [e]))]
      exact congrArg _ (List.length_eq_zero_iff.1 (by rw [points_length (S := ∅) fun j => by simp]; simp)).symm
    · have e : far = true := hfar0.2 near
      obtain ⟨y, y1, y2⟩ := exists_points o.q.signers _ (by rw [dl', if_pos e]) (h2 e)
      exact hno (.points y _) ⟨⟨_, _, rfl⟩, o, hrole, olds'.2 (Dealt.on_due C g r o rid),
        fun j => (y1 j).trans (by simp [near]), split.trans (congrArg _ y2)⟩
end Refine.GraupelReshare
