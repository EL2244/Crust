import Refine.GraupelReshare.Proof.Run
/-! # Round 5: the weights -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Weigh
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ)
theorem spec_ok_of {α : Type} {x : α} {P : α → Prop} (h : P x) : (.ok x : Result α) ⦃ y => P y ⦄ := by simpa using h

/-- The model's round 5. -/
theorem advance_bytes (o : Role C.L) (rid : Digest) (p : Point) (b : Digest) (hrun : c.runs r = .added o rid p b)
    (x : ByParty Digest) (s : Seed) : C.run c g (advance c r (.bytes x)) s =
      if On (·.val < C.L.n o.q.new) x ∧ x o.me.party = some b then
        let view := C.F.hash (.inr (.view rid x))
        ((.tags fun k => if o.q.New k ∧ k ≠ o.me then some (C.tagOf g r o rid .weights view k o.me) else none,
          c.put r (.weighed o rid view p fun l k => (C.W (.inr (rid, x)) l k).val - 128)), g)
      else ((.dropped, c.put r .idle), g) := by
  simp only [advance, hrun]
  split_ifs with h
  · simp only [run_bind, run_digest, run_map, run_tags]
    erw [run_oracle]
  · simp only [run_pure]

/-- Putting a stage leaves a run's relation to the machine's keys. -/
theorem joined_put (x : graupel_reshare.Run) (o : Role C.L) (rid : Digest) (st : Stage C.L) :
    C.Joined (c.put r st) g r x o rid ↔ C.Joined c g r x o rid := Iff.rfl

theorem sent_coins_spec (x : graupel_reshare.Run) (o : Role C.L) (word : Slice U8) (view : Str 64#usize) (length : Usize)
    (d : Draw) (hx : C.HoldsRun c g x o) (hw : bytes word.val = ascii (drawName d))
    (hl : length.val = (drawBytes d (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh d (dig view)))).length) :
    @graupel_reshare.Run.sent_coins C.X x word view length ⦃ v =>
      bytes v.val.val = drawBytes d (C.F.prf (C.coin c g o.me) (.draw o.me o.fresh d (dig view))) ⦄ := by
  unfold graupel_reshare.Run.sent_coins
  step with coins_spec C c g x o word view length d hx hw hl as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step*

theorem weights_loop_spec (v : alloc.vec.Vec U8) (n : Usize) (hn : n.val = v.val.length) (w₀ : alloc.vec.Vec I8) (h0 : w₀.val = []) :
    graupel_reshare.weights_of_loop ⟨0#usize, n⟩ v w₀ ⦃ w => ints w.val = v.val.map fun b => (b.val : ℤ) - 128 ⦄ := by
  have := usize_big
  unfold graupel_reshare.weights_of_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec I8) => ints w.val = (v.val.take k).map fun b => (b.val : ℤ) - 128) _ _ _ _
    (by simp) (by simp [h0, ints]) ?_ ?_
  · intro k it it' w hk hit hw
    have hk' : k.val < v.val.length := by omega
    have hwl : w.val.length = k.val := by
      have := congrArg List.length hw; simp [ints] at this; omega
    have hi1 : ∀ (i : U8), ((UScalar.hcast IScalarTy.I16 i : I16) : ℤ) = i.val := fun i => by
      rw [UScalar.hcast_val_eq]; have : i.val < 256 := by scalar_tac
      exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    simp only [graupel_reshare.weights_of_loop.body, hit, bind_tc_ok]
    step*
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk']
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, ← hw, out1_post, ints, List.map_append]
    congr 1
    simp only [List.cons.injEq, and_true, i3_post]
    have : (i2 : ℤ) = (v.val[k.val] : U8).val - 128 := by rw [i2_post, i1_post, hi1, i_post]
    have hb : (v.val[k.val] : U8).val < 256 := by scalar_tac
    rw [IScalar.cast_val_eq, this]
    exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  · intro it it' w hit hw
    simp only [graupel_reshare.weights_of_loop.body, hit, bind_tc_ok]
    exact spec_ok_of ⟨_, rfl, by rw [hw, List.take_of_length_le (by omega)]⟩

/-- The old signers come first. -/
theorem sort_old {q : Request C.L} (hN : C.L.n q.new ≤ 128) {j : Number} (h : j ∈ (members q).sort.take #q.signers) : ¬ q.New j := by
  intro hj
  obtain ⟨i, rfl⟩ : ∃ i, j = newNo i := by
    rcases number_cases j with ⟨a, rfl⟩ | h'; · exact absurd hj.1 (by simp [old_val])
    exact h'
  have hm : newNo i ∈ members q := (mem_members).2 (.inr hj)
  have hp := place_new (q := q) (new_mem.1 hm)
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
  simp only [List.getElem_take, List.length_take] at e hk
  have h1 := sort_place hm
  rw [hp] at h1
  have hl : #q.signers + i.val < (members q).sort.length := by
    have := List.getElem?_eq_some_iff.1 h1; exact this.1
  have e2 : (members q).sort[#q.signers + i.val] = (members q).sort[k] := by
    rw [e]; exact (List.getElem?_eq_some_iff.1 h1).2
  have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 e2
  omega
theorem sort_new {q : Request C.L} {i : Party} (h : i.val < C.L.n q.new) :
    (members q).sort[#q.signers + i.val]? = some (newNo i) := by
  rw [← place_new h]; exact sort_place (new_mem.2 h)

/-- The tags that a new party sends on the weights. -/
def weightTags (o : Role C.L) (rid view : Digest) (k : Number) : Option Key :=
  if o.q.New k ∧ k ≠ o.me then some (C.tagOf g r o rid .weights view k o.me) else none
theorem weigh_loop_spec (x : graupel_reshare.Run) (o : Role C.L) (rid : Digest) (view : Str 64#usize)
    (hx : C.Joined c g r x o rid) (old e : Usize) (hold : old.val = #o.q.signers) (he : e.val = #o.q.signers + C.L.n o.q.new) :
    @graupel_reshare.NewAdded.weigh_loop C.X ⟨old, e⟩ x.task.id x.task.old x.task.new.threshold x.task.new.order x.task.new.keys
      x.task.signers x.place x.numbers x.lasting x.fresh x.keys x.id view (alloc.vec.Vec.new U8) ⦃ tags =>
      bytes tags.val = row (entries (weightTags C g r o rid (dig view))) ⦄ := by
  have hN := (C.sizes o.q.new).2.2
  have hcard := card_members (q := o.q) hN
  have hsupp : ∀ j ∉ members o.q, weightTags C g r o rid (dig view) j = none := fun j hj => by
    simp only [weightTags]; rw [if_neg]; rintro ⟨h, -⟩; exact hj (mem_members.2 (.inr h))
  have hme : o.me ∈ members o.q := hx.1.2.2.2.2.1
  unfold graupel_reshare.NewAdded.weigh_loop
  refine index_loop _ (fun k (tags : alloc.vec.Vec U8) => old.val ≤ k ∧
      bytes tags.val = row (((members o.q).sort.take k).filterMap (weightTags C g r o rid (dig view)))) _ _ _ _
    (by omega) ⟨le_rfl, ?_⟩ ?_ ?_
  · rw [hold, List.filterMap_eq_nil_iff.2 fun j hj => ?_]; · simp [row]
    simp only [weightTags]; rw [if_neg]; rintro ⟨h, -⟩; exact sort_old C (q := o.q) hN hj h
  · rintro k it it' tags hk hit ⟨hk0, ht⟩
    obtain ⟨i, hi, ek⟩ : ∃ i : Party, i.val < C.L.n o.q.new ∧ k.val = #o.q.signers + i.val :=
      ⟨⟨k.val - #o.q.signers, by omega⟩, by simp; omega, by simp; omega⟩
    have hs := sort_new C (q := o.q) hi
    have htake : ((members o.q).sort.take (k.val + 1)) = (members o.q).sort.take k.val ++ [newNo i] := by
      rw [List.take_add_one, ek, hs]; rfl
    have hpl : x.place.val = place (members o.q) o.me := hx.1.2.2.2.2.2.2.1
    have hmi : newNo i ∈ members o.q := new_mem.2 hi
    simp only [graupel_reshare.NewAdded.weigh_loop.body, hit, bind_tc_ok]
    step*
    · -- the participant at k is another new party
      rename_i hkp
      have hkp' : k ≠ x.place := by simpa using hkp
      have hne : newNo i ≠ o.me := fun e => by
        apply hkp'; apply UScalar.eq_of_val_eq; rw [hpl, ← e, place_new hi, ek]
      step with tag_spec C c g r x o k s view (newNo i) rid .weights hx hmi hne (by rw [ek, place_new hi])
        (by rw [s_post]; decide) as ⟨a, ha⟩
      have hl1 : tags.val.length ≤ 32 * k.val := by
        rw [← bytes_length, ht]; refine (row_filterMap_length_le _ _).trans (Nat.mul_le_mul_left _ ?_); simp
      step*
      refine ⟨_, rfl, by omega, ?_⟩
      rw [tags1_post, bytes_append, ht, htake, List.filterMap_append]
      simp only [weightTags, row_append]
      congr 1
      have hnew : o.q.New (newNo i) := (mem_members.1 hmi).resolve_left (fun h => by simp [Request.Old, new_val] at h)
      have hw : weightTags C g r o rid (dig view) (newNo i) = some (C.tagOf g r o rid .weights (dig view) (newNo i) o.me) := by
        simp only [weightTags]; rw [if_pos ⟨hnew, hne⟩]
      simp only [List.filterMap_cons, List.filterMap_nil, hw, row_single, s1_post]
      simpa [Are] using ha
    · rename_i hkp
      have hne : newNo i = o.me := by
        have := (by simpa using hkp : k.val = x.place.val); rw [hpl, ek, ← place_new hi] at this
        exact Coord.place_inj hmi hme this
      refine ⟨_, rfl, by omega, ?_⟩
      rw [ht, htake, List.filterMap_append]
      simp [weightTags, hne, row]
  · intro it it' tags hit ht
    simp only [graupel_reshare.NewAdded.weigh_loop.body, hit, bind_tc_ok]
    refine spec_ok_of ⟨_, rfl, ?_⟩
    rw [ht.2, he, ← hcard, Coord.take_all, ← entries_eq_sort hsupp]

@[step] theorem weights_spec : graupel_reshare.WEIGHTS ⦃ x => x.val = 46080 ⦄ := by
  have := usize_big
  have z : graupel.table.ZERO_ROWS.val = 3 := by unfold graupel.table.ZERO_ROWS; rfl
  unfold graupel_reshare.WEIGHTS
  step*
theorem blinds_val : graupel_reshare.BLINDS.val = 40 := by unfold graupel_reshare.BLINDS; rfl
theorem weights_of_spec (id : Str 64#usize) (fresh : Slice U8) (y : ByParty Digest) (n : ℕ) (hy : On (·.val < n) y)
    (hf : bytes fresh.val = row (entries y)) : @graupel_reshare.weights_of C.X id fresh ⦃ w =>
      ints w.val = (List.ofFn fun l k => ((C.W (.inr (dig id, y)) l k).val : ℤ) - 128).flatMap List.ofFn ⦄ := by
  unfold graupel_reshare.weights_of
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  · rw [blinds_val, h0]; scalar_tac
  unfold graupel_reshare.hash.reshare_weights
  step with C.weighs id fresh i1 y n hy hf (by rw [h1, blinds_val, h0]) as ⟨v, hv⟩
  refine spec_mono (weights_loop_spec v (alloc.vec.Vec.len v) (by simp) _ rfl) fun w hw' => ?_
  rw [hw']
  have : v.val.map (fun b => (b.val : ℤ) - 128) = (bytes v.val).map fun b => (b.val : ℤ) - 128 := by simp [bytes]
  rw [this, hv, row, List.map_flatMap]
  have e : (List.ofFn fun l k => ((C.W (.inr (dig id, y)) l k).val : ℤ) - 128) =
      (List.ofFn (C.W (.inr (dig id, y)))).map fun a k => ((a k).val : ℤ) - 128 := by rw [List.map_ofFn]; rfl
  rw [e, List.flatMap_map]
  exact List.flatMap_congr fun a _ => List.map_ofFn

theorem weighs : C.Weighs c g r := by
  rintro st x ⟨o, rid, p, b, hrun, hj, ht, hp, hb⟩
  have hJ := hj
  have hF : graupel_reshare.FRESH.val = 64 := by unfold graupel_reshare.FRESH; rfl
  have hN := (C.sizes o.q.new).2.2
  have := usize_big
  obtain ⟨⟨hso, hsn, hsig, hadm, hmem, hparty, hplace, -, -, -, -, -⟩, hid, -⟩ := hj
  have hme : 128 ≤ o.me.val := ht.1
  have hmeq : o.me = newNo o.me.party := by
    rcases number_cases o.me with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [ha, old_val] at hme; omega
    · rw [ha, new_party]
  have hpn : o.me.party.val < C.L.n o.q.new := new_mem.1 (hmeq ▸ hmem)
  have hold : st.run.task.signers.val.length = #o.q.signers := by rw [← bytes_length, hsig, numbers_length]
  have hn : st.run.task.new.keys.val.length = C.L.n o.q.new := by
    have := congrArg List.length hsn.2.2; rw [List.length_map, List.length_map, List.length_range] at this; exact this
  have hpl : st.run.place.val = #o.q.signers + o.me.party.val := by
    rw [hplace]; show place (members o.q) o.me = _
    conv_lhs => rw [hmeq]
    exact place_new hpn
  have hrole : C.role c r = some o := by simp [Setting.role, hrun]
  -- the lengths that a reply of new parties' bytes has
  have hlen : ∀ y : ByParty Digest, On (·.val < C.L.n o.q.new) y → (row (entries y)).length = 64 * C.L.n o.q.new := by
    intro y hy; rw [row_length, entries_length (S := {i : Party | i.val < C.L.n o.q.new}) (fun j => by simpa using hy j), card_below _ hN]
  refine ⟨?_, ?_⟩
  · rintro m ⟨⟨y, rfl⟩, o', ho', hon, hx⟩
    rw [hrole, Option.mem_some_iff] at ho'; subst ho'
    rw [advance_bytes C c g r o rid p b hrun]
    have hlx : x.val.length = 64 * C.L.n o.q.new := by rw [← bytes_length, hx, hlen y hon]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((hon o.me.party).2 hpn)
    have hplace' : place ({i : Party | i.val < C.L.n o.q.new} : Finset Party) o.me.party = o.me.party.val := by
      show #{i ∈ ({i : Party | i.val < C.L.n o.q.new} : Finset Party) | i < o.me.party} = _
      rw [filter_filter]
      have : ∀ a : Party, (a.val < C.L.n o.q.new ∧ a < o.me.party) ↔ a.val < o.me.party.val :=
        fun a => ⟨fun h => Fin.lt_def.1 h.2, fun h => ⟨by omega, Fin.lt_def.2 h⟩⟩
      simp only [this]
      exact card_below _ (by omega)
    have hpiece : ((bytes x.val).drop (64 * o.me.party.val)).take 64 = List.ofFn v := by
      rw [hx]; apply row_piece
      rw [← hplace', entries_place (S := {i : Party | i.val < C.L.n o.q.new}) (fun j => by simpa using hon j) (by simpa using hpn), hv]
    unfold graupel_reshare.NewAdded.weigh
    simp only
    step as ⟨i1, h1⟩
    rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; apply UScalar.eq_of_val_eq; simp [h1, hF, hn, hlx])]
    step as ⟨i2, h2⟩
    have e2 : i2.val = o.me.party.val := by rw [h2]; simp [hpl, hold]
    step with piece_spec x graupel_reshare.FRESH i2 (by rw [hF, e2]; simp [Slice.length, hlx]; nlinarith) (by omega) as ⟨s, hs⟩
    step as ⟨s1, hs1⟩
    step with sent_coins_spec C c g st.run o s1 st.run.id graupel_reshare.FRESH .bytes hJ.1 (by rw [hs1]; decide)
      (by simp [hF, drawBytes]) as ⟨z, hz⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, vec_full]
    have hs' : bytes s.val = List.ofFn v := by rw [hs, hF, e2, bytes_take, bytes_drop]; exact hpiece
    have hs2' : bytes z.val.slice.val = List.ofFn b := by
      rw [show z.val.slice.val = z.val.val from rfl, hz, hb, hid]; rfl
    have hne : core.cmp.PartialEq.ne.trait_default (graupel_reshare.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) s z.val.slice =
        .ok (decide (v ≠ b)) := by
      rw [ne_of_eq _ (slice_eq s _)]
      congr 1
      have : s.val = z.val.slice.val ↔ v = b := by rw [← bytes_inj, hs', hs2', List.ofFn_inj]
      simp [this]
    rw [hne]
    simp only [bind_tc_ok]
    by_cases hvb : v = b
    · subst hvb
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      simp only [hon, hv, and_self, if_true]
      unfold graupel_reshare.hash.reshare_view
      step with C.hashes.view st.run.id x y _ hon hx as ⟨view, hview⟩
      have hcs := card_le o.q.signers
      step as ⟨i3, h3⟩
      step with weigh_loop_spec C c g r st.run o rid view hJ st.run.task.signers.len i3 (by simp [hold]) (by simp [h3, hold, hn]) as ⟨tags, htags⟩
      step with weights_of_spec C st.run.id x y _ hon hx as ⟨w, hw⟩
      rw [hid] at hview hw
      refine ⟨?_, o, rid, _, p, _, Function.update_self .., hJ, ht, hp, hview, hw⟩
      rw [htags, hview]; rfl
    · have : ¬ (On (·.val < C.L.n o.q.new) y ∧ y o.me.party = some b) := fun h => hvb (Option.some.inj (hv.symm.trans h.2))
      simp [hvb, this]
  · intro hno
    have hl : x.val.length ≠ 64 * C.L.n o.q.new := fun e => by
      obtain ⟨l, h1, h2⟩ := exists_row (m := 64) (bytes x.val) _ (by rw [bytes_length]; exact e)
      obtain ⟨y, h3, h4⟩ := exists_entries ({i : Party | i.val < C.L.n o.q.new} : Finset Party) l (by rw [h1, card_below _ hN])
      exact hno (.bytes y) ⟨⟨y, rfl⟩, o, by rw [hrole]; rfl, fun j => by simpa using h3 j, by rw [h4, h2]⟩
    unfold graupel_reshare.NewAdded.weigh
    simp only
    step as ⟨i1, h1⟩
    rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro e; apply hl; have := congrArg UScalar.val e; simpa [h1, hF, hn] using this)]
    simp
end Weigh
end Refine.GraupelReshare
