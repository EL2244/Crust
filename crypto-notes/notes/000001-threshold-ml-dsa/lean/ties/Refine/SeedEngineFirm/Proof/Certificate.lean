import Refine.SeedEngineFirm.Proof.Certificate.Off
/-! # Certificates -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.firm.spot (Spot Signed)
open Signers Sketches
namespace Certificates

theorem signers_spec {t} (ht : Valid t) (l : Slice Signed) : firm.certificate.signers t l ⦃ x => let L := l.val.map entryIn
    if Rising t L then ∃ U, x = .Ok U ∧ U.val = signerSet L else x = .Err .Malformed ⦄ := by
  unfold firm.certificate.signers firm.certificate.signers_loop
  have n31 := ht.2.2.1
  refine span_loop stepsSize _ (fun k (U : U32) => let L := (l.val.map entryIn).take k; Rising t L ∧ U.val = signerSet L) _ _ _ _
    (by simp [Rising, signerSet]) ?_ ?_
  · rintro i it it' U - hi e ⟨h1, h2⟩
    have hi' : i.val < l.val.length := by simpa using hi
    have t' := take_snoc (l := l.val.map entryIn) (i := i.val) (by simpa)
    rw [List.getElem_map] at t'
    have bad : ¬ Rising t ((l.val.map entryIn).take (i.val + 1)) → ¬ Rising t (l.val.map entryIn) := mt fun k => Rising.take k _
    simp only [t', rising_snoc, ← h2] at bad
    simp only [t', firm.certificate.signers_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    subst hs
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg (bad fun k => by have := k.2.1; simp only [entryIn] at this; scalar_tac)]⟩)
    have lt : (l.val[i.val]).«by».val < t.n.val := by scalar_tac
    step as ⟨s1, hs1⟩
    subst hs1
    step as ⟨y, hy, _⟩
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [if_neg (bad fun k => by have := shr_zero.2 k.2.2; simp only [entryIn] at this; scalar_tac)]⟩)
    have low : U.val < 2 ^ (l.val[i.val]).«by».val := shr_zero.1 (by scalar_tac)
    step as ⟨s2, hs2⟩
    subst hs2
    step as ⟨w, hw, _⟩
    step as ⟨U1, hU, _⟩
    exact .inl ⟨_, rfl, (rising_snoc ..).2 ⟨h1, lt, h2 ▸ low⟩, by rw [Spots.signerSet_append, hU, UScalar.val_or, one_shl (by omega) hw, h2]; rfl⟩
  · rintro it it' U e h
    simp only [firm.certificate.signers_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, by rw [if_pos h.1]; exact ⟨_, rfl, h.2⟩⟩
/-- A loop that keeps a flag while each entry passes a test. -/
theorem all_loop {body : Span × Bool → Result (ControlFlow (Span × Bool) Bool)} (l : Slice Signed) (p : Entry → Prop) (g : Bool)
    (hs : ∀ (i : Usize) it it' x (h : i.val < l.val.length), nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ b : Bool, r = cont (it', x && b) ∧ (b = true ↔ p (entryIn l.val[i.val])) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, l.len⟩, g) ⦃ x => (x = true ↔ g = true ∧ ∀ e ∈ l.val.map entryIn, p e) ⦄ := by
  refine index_loop _ (fun k x => x = true ↔ g = true ∧ ∀ e ∈ (l.val.map entryIn).take k, p e) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    have hi' : i.val < l.val.length := by simpa using hi
    refine spec_mono (hs i it it' x hi' e) ?_
    rintro _ ⟨b, rfl, hb⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, h, hb, take_snoc (by simpa), List.getElem_map]; simp only [List.mem_append, List.mem_singleton, or_imp, forall_and,
      forall_eq, and_assoc]⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun r k => ⟨x, k, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem values_hold_spec (W : Words64) {r b} (hr : IsRoster r b) (sm : Array U8 64#usize) (mark : U8) (l : Slice Signed) (g : Bool)
    (hl : ∀ c ∈ l.val, c.values.val.length < 2 ^ 59) : firm.certificate.values_hold r sm mark l g ⦃ x => (x = true ↔ g = true ∧
      ∀ e ∈ l.val.map entryIn, Signs b .Value e.by' (bytes sm.val) (le 1 mark.val ++ e.values) e.sig) ⦄ := by
  unfold firm.certificate.values_hold firm.certificate.values_hold_loop
  have := Reader.usize_max W
  refine all_loop l _ g (fun i it it' x h e => ?_) fun it it' x e => by simp [firm.certificate.values_hold_loop.body, e]
  have := hl _ (List.getElem_mem h)
  simp only [firm.certificate.values_hold_loop.body, e, bind_tc_ok, Std.lift, alloc.slice.Slice.into_vec]
  step as ⟨s, hs⟩
  subst hs
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o ho => ?_
  step as ⟨s2, hs2⟩
  step as ⟨s4, hs4⟩
  subst hs2 hs4
  refine spec_bind (Claims.holds_spec W hr .Value _ sm _ _ (by simp [ho]; omega)) fun z hz => (spec_ok _).2 ⟨z, rfl, ?_⟩
  rw [hz, le_one]; simp [ho, entryIn]
theorem points_hold_spec (W : Words64) {r b} (hr : IsRoster r b) (on : Array U8 64#usize) (l : Slice Signed) (g : Bool)
    (hl : ∀ c ∈ l.val, c.values.val.length < 2 ^ 59) : firm.certificate.points_hold r on l g ⦃ x => (x = true ↔ g = true ∧
      ∀ e ∈ l.val.map entryIn, Signs b .Point e.by' (bytes on.val) e.values e.sig) ⦄ := by
  unfold firm.certificate.points_hold firm.certificate.points_hold_loop
  refine all_loop l _ g (fun i it it' x h e => ?_) fun it it' x e => by simp [firm.certificate.points_hold_loop.body, e]
  have := hl _ (List.getElem_mem h)
  simp only [firm.certificate.points_hold_loop.body, e, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨s2, hs2⟩
  step as ⟨s4, hs4⟩
  subst hs hs2 hs4
  refine spec_bind (Claims.holds_spec W hr .Point _ on _ _ (by simp; omega)) fun z hz => (spec_ok _).2 ⟨z, rfl, ?_⟩
  rw [hz]; simp [entryIn]
theorem all_off_spec (W : Words64) {t} (ht : Valid t) (h3 : t.n.val ≤ 3 * t.f.val + 1) (rings : Slice Ring) (hr : ∀ r ∈ rings.val, r ∈ accountRings)
    (l : Slice Signed) (j : Usize) (U : U32) (R : Rising t (l.val.map entryIn)) (hU : U.val = signerSet (l.val.map entryIn)) (hj : j.val < t.n.val)
    (out : j.val ∉ (l.val.map entryIn).map (·.by')) (hl : ∀ c ∈ l.val, c.values.val.length = eachBytes rings.val) (small : eachBytes rings.val < 2 ^ 32) :
    firm.certificate.all_off t rings l U j ⦃ x => Matches (·.val = ·) x ((List.range rings.val.length).foldlM (init := 0) fun V i =>
      (V ||| ·) <$> offIn t rings.val[i]! (l.val.map entryIn) j.val (eachBytes (rings.val.take i))) ⦄ := by
  unfold firm.certificate.all_off firm.certificate.all_off_loop
  have := usize_big
  refine span_loop stepsSize _ (fun k (y : Usize × U32) => y.1.val = eachBytes (rings.val.take k) ∧ (List.range k).foldlM (init := 0) (fun V i =>
    (V ||| ·) <$> offIn t rings.val[i]! (l.val.map entryIn) j.val (eachBytes (rings.val.take i))) = .ok y.2.val) _ _ _ _ ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, V⟩ - hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hi' : i.val < rings.val.length := by simpa using hi
    have m := hr _ (List.getElem_mem hi')
    have next : eachBytes (rings.val.take (i.val + 1)) = a.val + ringBytes rings.val[i.val] 1 := by
      rw [take_snoc hi', h1]; simp only [eachBytes, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have le : eachBytes (rings.val.take (i.val + 1)) ≤ eachBytes rings.val := ((List.take_sublist ..).map _).sum_le_sum (by simp)
    simp only [firm.certificate.all_off_loop.body, e, bind_tc_ok]
    step as ⟨r, er⟩
    subst er
    step with off_spec W ht h3 m l a j U R hU hj out (fun c hc => by rw [hl c hc]; omega) as ⟨x, k0⟩
    have step' : ∀ n, (List.range (i.val + 1 + n)).foldlM (init := 0) (fun V i => (V ||| ·) <$> offIn t rings.val[i]! (l.val.map entryIn) j.val
        (eachBytes (rings.val.take i))) = ((V.val ||| ·) <$> offIn t rings.val[i.val] (l.val.map entryIn) j.val a.val) >>= fun V' =>
        ((List.range n).map (i.val + 1 + ·)).foldlM (fun V i => (V ||| ·) <$> offIn t rings.val[i]! (l.val.map entryIn) j.val (eachBytes (rings.val.take i))) V' :=
      fun n => by rw [List.range_add, List.foldlM_append, List.range_succ, List.foldlM_append, h2, h1, ← getElem!_pos rings.val i.val hi']
                  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]; rfl
    rcases matches_cases k0 with ⟨z, rfl, k⟩ | ⟨u, v, rfl, k, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok]
    · refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [show rings.val.length = i.val + 1 + (rings.val.length - (i.val + 1)) by omega, step', k]; rfl
    step as ⟨V1, hV, _⟩
    step as ⟨r3, e3⟩
    subst e3
    step with ringBytes_spec W _ 1#usize (Entries.check_ok (ring_check m).1) (by simp) as ⟨n, hn⟩
    replace hn : n.val = ringBytes rings.val[i.val] 1 := hn
    step as ⟨a1, ha⟩
    exact .inl ⟨_, rfl, by rw [next, ha, hn], by rw [show i.val + 1 = i.val + 1 + 0 from rfl, step', k, hV, UScalar.val_or]; rfl⟩
  · rintro it it' ⟨a, V⟩ e ⟨-, h⟩
    simp only [firm.certificate.all_off_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by erw [h]; rfl⟩
theorem filter_none {o : Option (List Entry)} {p : List Entry → Bool} (h : ∀ l, p l = false) : o.filter p = none := by simp [Option.filter_eq_none_iff, h]
theorem account_spec (W : Words64) {t r b} (x : Slice U8) (ht : Valid t) (h3 : t.n.val ≤ 3 * t.f.val + 1) (hr : IsRoster r b) (hk : b.keys.length = t.n.val) :
    firm.certificate.account t r x ⦃ z => Matches (·.val = ·) z (accountNames t b (bytes x.val)) ⦄ := by
  unfold firm.certificate.account accountNames
  have s : firm.claims.SIGNATURE_BYTES.val = 4627 := by simp [firm.claims.SIGNATURE_BYTES]
  have c6 := count_val
  have n31 := ht.2.2.1
  have := usize_big
  step as ⟨head, hh⟩
  replace hh : head.val = 4693 := by omega
  simp only [bytes_length]
  split
  · rw [filter_none fun _ => by simp; scalar_tac]; exact (spec_ok _).2 rfl
  have lx : 4693 ≤ x.val.length := by scalar_tac
  step as ⟨i1, h1⟩
  step as ⟨m, hm⟩
  have em : ((bytes x.val).getD 4692 0).val = m.val := by rw [bytes_getD (by omega), hm]; simp only [show i1.val = 4692 by omega]
  have same : ∀ (i : Usize) (y : U8) (h : i.val < x.val.length), i.val = 4692 → y = x.val[i.val] → y = m := fun i y h e k => by
    rw [k, hm]; simp only [e, show i1.val = 4692 by omega]
  simp only [em]
  split
  · rw [filter_none fun _ => by simp; scalar_tac]; exact (spec_ok _).2 rfl
  have m0 : m.val ≠ 0 := by scalar_tac
  step as ⟨i3, h3'⟩
  step as ⟨m1, hm1⟩
  obtain rfl := same _ _ _ (by omega) hm1
  step as ⟨y, hy, _⟩
  rw [c6] at hy
  split
  · rw [filter_none fun _ => by have : ¬ m1.val < 2 ^ 6 := fun k => by have := shr_zero.2 k; scalar_tac
                                simp; omega]
    exact (spec_ok _).2 rfl
  have m64 : m1.val < 2 ^ 6 := shr_zero.1 (by scalar_tac)
  step as ⟨u, hu⟩
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨i7, h7⟩
  step as ⟨m2, hm2⟩
  obtain rfl := same _ _ _ (by omega) hm2
  step with marked_spec m2 as ⟨rings, hrings⟩
  step as ⟨s1, e1, l1⟩
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp at l1 ⊢; omega)) fun s2 e2 => ?_
  step as ⟨s3, e3, _⟩
  have inn : ∀ r ∈ rings.deref.val, r ∈ accountRings := by rw [deref_val, hrings]; exact marked_in
  have l6 : rings.deref.val.length ≤ 6 := by rw [deref_val, hrings, markedBy, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
  step with elements_spec W rings.deref (fun r k => (ring_check (inn r k)).1) (by omega) as ⟨n, hn⟩
  have small : n.val ≤ 6 * 2 ^ 11 := by
    rw [hn]; exact (List.sum_le_card_nsmul _ (2 ^ 11) (by simpa using fun r k => Entries.check_bytes (ring_check (inn r (by simpa using k))).1)).trans (by simp at l6 ⊢; omega)
  step with Spots.list_spec W s3 n (by omega) as ⟨o, ho⟩
  rw [e3, bytes_drop, hh, hn, deref_val, hrings] at ho
  rcases Take.cases ho with ⟨rfl, k⟩ | ⟨l, _, rfl, k, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
  · exact (spec_ok _).2 rfl
  have lens : ∀ c ∈ l.deref.val, c.values.val.length = eachBytes rings.deref.val := fun c hc => by
    have := (entries_length k _ (List.mem_map_of_mem (by simpa using hc))).1; simpa [entryIn, hrings] using this
  step with signers_spec ht l.deref as ⟨o, ho⟩
  rw [deref_val] at ho
  by_cases R : Rising t (l.val.map entryIn)
  swap; · rw [if_neg R] at ho; subst ho; rw [Option.filter_some, if_neg (by simp [R])]; simp only [branch_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [if_pos R] at ho
  obtain ⟨U, rfl, hU⟩ := ho
  rw [Option.filter_some, if_pos (by simp only [lx, R, m0]; simp; omega), bind_some]
  simp only [branch_ok, bind_tc_ok]
  have sm : bytes (Array.from_slice (Array.repeat 64#usize 0#u8) s2).val = ((bytes x.val).drop 1).take 64 := by
    rw [Array.from_slice_val _ _ (by simp [e2] at l1 ⊢; omega), e2, slice_bytes e1]
  have ej : (UScalar.cast .Usize u).val = ((bytes x.val).getD 0 0).val := by rw [bytes_getD (by omega), hu]; scalar_tac
  generalize Array.from_slice _ s2 = d at sm ⊢
  generalize UScalar.cast .Usize u = j at ej ⊢
  rw [← sm, ← ej]
  step as ⟨i10, h10⟩
  step as ⟨s7, e7, _⟩
  step with Claims.holds_spec W hr .Summary j d (Std.Array.empty U8).to_slice s7 (by simp) as ⟨g, hg⟩
  rw [slice_bytes e7, show i10.val - 65 = 4627 by omega, show bytes (Std.Array.empty U8).to_slice.val = [] from rfl] at hg
  step as ⟨i11, h11⟩
  step as ⟨m3, hm3⟩
  obtain rfl := same _ _ _ (by omega) hm3
  step with values_hold_spec W hr d m3 l.deref g (fun c hc => by rw [lens c hc, ← hn]; omega) as ⟨v, hv⟩
  rw [deref_val, hg] at hv
  split
  swap; · rename_i c; rw [if_neg fun k => c (hv.2 ⟨k.1, k.2.1⟩)]; exact (spec_ok _).2 rfl
  obtain ⟨v1, v2⟩ := hv.1 ‹_›
  have lt : j.val < t.n.val := hk ▸ v1.1
  step as ⟨a, ha, _⟩
  have bit := has_bit (b := a &&& 1#u32) ha rfl
  rw [hU, signerSet_eq, bit_gather] at bit
  split
  · rw [if_neg fun k => k.2.2 (bit.1 ‹_›)]; exact (spec_ok _).2 rfl
  · rename_i k
    rw [if_pos ⟨v1, v2, mt bit.2 k⟩, ← hrings, ← deref_val rings, ← deref_val l]
    exact all_off_spec W ht h3 _ inn _ j U (by rwa [deref_val]) (by rwa [deref_val]) lt (by rw [deref_val]; exact mt bit.2 k) lens (by omega)
theorem key_spec (W : Words64) {t r b} (setup : Array U8 64#usize) (x : Slice U8) (ht : Valid t) (h3 : t.n.val ≤ 3 * t.f.val + 1) (hr : IsRoster r b) :
    firm.certificate.key t setup r x ⦃ z => Matches (·.val = ·) z (keyNames t (bytes setup.val) b (bytes x.val)) ⦄ := by
  unfold firm.certificate.key keyNames
  have s : firm.claims.SIGNATURE_BYTES.val = 4627 := by simp [firm.claims.SIGNATURE_BYTES]
  have n : firm.spot.BYTES.val = 147 := by simp [firm.spot.BYTES]
  have := usize_big
  dsimp only
  split
  · rw [show spotOf t ((bytes x.val).take 147) = none from if_neg fun c => by simp at c; scalar_tac]; exact (spec_ok _).2 rfl
  step as ⟨y, hy, _⟩
  step with Spots.decode_spec' W t y ht as ⟨o, ho⟩
  rw [slice_bytes hy, n, List.drop_zero, Nat.sub_zero] at ho
  rcases Take.cases ho with ⟨rfl, e⟩ | ⟨p, _, rfl, e, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, e]
  · exact (spec_ok _).2 rfl
  rw [bind_some]
  have B := Spots.bounded_of e
  step as ⟨i1, h1⟩
  step with Spots.bytes_spec' W p B as ⟨len, hl, _⟩
  step as ⟨i3, h3'⟩
  step as ⟨z, hz⟩
  simp only [← hl, bytes_length, show 148 + len.val + 4627 = z.val by omega]
  split
  · rw [filter_none fun _ => by simp; scalar_tac]; exact (spec_ok _).2 rfl
  have lx : z.val ≤ x.val.length := by scalar_tac
  step as ⟨s1, e1, _⟩
  step with Spots.bytes_spec' W p B as ⟨len', hl', _⟩
  step with Spots.list_spec W s1 len' (by omega) as ⟨o, ho⟩
  rw [slice_bytes e1, n, show z.val - 147 = 1 + len.val + 4627 by omega, hl', ← hl, entries_one _ _ _ (by simp; omega)] at ho
  rcases Take.cases ho with ⟨-, k⟩ | ⟨v, _, rfl, k, ev⟩
  · cases k
  obtain rfl := Option.some.inj k
  obtain ⟨cl, ecl, ee⟩ := List.map_eq_singleton_iff.1 ev
  simp only [branch_ok, bind_tc_ok]
  step as ⟨s2, e2, _⟩
  step with Spots.list_spec W s2 32#usize (by simp) as ⟨o, ho⟩
  rw [e2, bytes_drop] at ho
  rcases Take.cases ho with ⟨rfl, k⟩ | ⟨l, _, rfl, k, rfl⟩ <;> simp only [branch_ok, branch_err, passed_on, bind_tc_ok, k]
  · exact (spec_ok _).2 rfl
  step with signers_spec ht l.deref as ⟨o, ho⟩
  rw [deref_val] at ho
  by_cases R : Rising t (l.val.map entryIn)
  swap; · rw [if_neg R] at ho; subst ho; rw [Option.filter_some, if_neg (by simp [R])]; simp only [branch_err, passed_on, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [if_pos R] at ho
  obtain ⟨U, rfl, hU⟩ := ho
  rw [Option.filter_some, if_pos (by simp only [lx, R]; simp), bind_some]
  simp only [branch_ok, bind_tc_ok]
  have ee' : entryIn cl = ⟨((bytes x.val).getD 147 0).val, ((bytes x.val).drop 148).take len.val, ((bytes x.val).drop (148 + len.val)).take 4627⟩ := ee
  rw [← ee']
  step with Spots.digest_spec' W p setup as ⟨on, hon⟩
  have : 0 < v.val.length := by simp [ecl]
  step as ⟨c, hc⟩
  obtain rfl : c = cl := by simp [hc, ecl]
  step with Spots.holds_spec' W p setup B c hr as ⟨g, hg⟩
  step with points_hold_spec W hr on l.deref g (fun c hc => by
    have := (entries_length k _ (List.mem_map_of_mem (by simpa using hc))).1; simp [entryIn] at this; omega) as ⟨g2, hg2⟩
  rw [deref_val, hg, hon] at hg2
  split
  swap; · rename_i q; rw [if_neg (mt hg2.2 q)]; exact (spec_ok _).2 rfl
  rw [if_pos (hg2.1 ‹_›)]
  step with Spots.values_spec l.deref as ⟨vs, hvs⟩
  obtain ⟨s1', -, s3, s4⟩ := Rising.set ht R
  step with Spots.named_spec W t U vs.deref ht (hU ▸ s1') (by rw [hU]; omega) (by simp [hvs, hU, s3]) p setup v.deref B
    (fun a ha => by simp only [deref_val, ecl, List.mem_singleton] at ha; exact ha ▸ (mem_members.1 (hg2.1 ‹_›).1.1).1) as ⟨o, ho⟩
  rw [deref_val, deref_val, hvs, deref_val, ecl, hU, List.map_map, List.map_singleton] at ho
  rw [List.map_map, show (fun e : Entry => e.values) ∘ entryIn = (fun v : alloc.vec.Vec U8 => bytes v.val) ∘ fun c : Signed => c.values from rfl, ← ho]
  cases o <;> exact (spec_ok _).2 rfl
end Certificates
open Certificates

theorem attests_holds : Attests := by
  refine fun W s p h => ⟨fun kid sm rings values n sig hv g => ?_, fun k r b request hk hr => ?_⟩
  · unfold firm.certificate.sign_value
    have := Reader.usize_max W
    step with mark_spec rings as ⟨m, hm⟩
    simp only [Std.lift, bind_tc_ok, alloc.slice.Slice.into_vec]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o ho => ?_
    exact Claims.sign_spec W h kid sm .Value _ (by simp [ho]; omega) (by rw [← hm, le_one] at g; simpa [ho] using g)
  · obtain ⟨x, e, hx⟩ := spec_imp_exists (Spots.point_spec W k r b request hk hr)
    have len : ∀ y, pointFor k b (bytes request.val) = .ok y → y.2.length = 32 := fun y c => by
      simp only [pointFor, Bind.bind, Except.bind] at c
      split at c; · cases c
      split at c; · cases c
      split at c
      · cases c; exact kBytes_length _
      · cases c
    unfold firm.certificate.sign_point
    rcases matches_cases hx with ⟨z, rfl, c⟩ | ⟨⟨on, out⟩, y, rfl, c, rfl⟩ <;> simp only [e, c, branch_ok, branch_err, passed_on, bind_tc_ok]
    · simp
    intro n sig g
    have l := len _ c
    have := usize_big
    simp only [bytes_length] at l
    simp only [uncurry_apply_pair, firm.claims.Roster.impl.kid, bind_tc_ok]
    step with Claims.sign_spec W h r.kid on .Point out.deref (by simp [l]) (by rw [hr.1, deref_val]; exact g) as ⟨v, s', h1, h2⟩
    have lv : v.val.length = 4627 := by rw [← bytes_length, h1, Claims.gives_length g]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o ho => (spec_ok _).2 ?_
    exact ⟨⟨_, rfl, by simp [ho, h1]⟩, h2⟩

theorem certifies_holds : Certifies := by
  refine fun W => ⟨marked_spec, fun l => ⟨fun j sm sig rings hs h => ?_, fun s c h => ?_⟩⟩ <;> have M := Reader.usize_max W
  · unfold firm.certificate.of_account
    simp only [Std.lift, bind_tc_ok, alloc.slice.Slice.into_vec]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun o2 h2 => ?_
    have l2 : o2.val.length = 66 + sig.val.length := by simp [h2, h1]; omega
    step with mark_spec rings as ⟨m, hm⟩
    step as ⟨o3, h3⟩
    exact spec_mono (Spots.put_all_spec W l o3 (by simp [h3]; omega) h) fun r hr => by
      rw [hr, h3, h2, h1, ← hm, le_one, ← low_byte]; simp; rfl
  · unfold firm.certificate.of_key
    simp only [Brief, List.map_cons, List.sum_cons] at h
    simp only [Std.lift, bind_tc_ok, alloc.slice.Slice.into_vec]
    step with Spots.encode_spec W s as ⟨v, hv⟩
    have lv : v.val.length = 147 := by rw [← bytes_length, hv, Spots.spot_length]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => ?_
    have l1 : o1.val.length = 148 := by simp [h1, lv]
    step with Spots.put_spec W c o1 (by omega) as ⟨o2, h2⟩
    have := congrArg List.length h2
    simp only [Entry.bytes, entryIn, bytes_length, List.length_append, le_length] at this
    exact spec_mono (Spots.put_all_spec W l o2 (by omega) (by unfold Brief; omega)) fun r hr => by rw [hr, h2, h1]; simp [hv]; rfl

theorem judges_holds : Judges := by
  intro W t setup r b x ht h3 hr hk
  have tail : ∀ (f : Slice U8 → Result (core.result.Result U32 Abort)) (g : Bytes → Except Abort ℕ), 1 ≤ x.val.length →
      (∀ s, f s ⦃ z => Matches (·.val = ·) z (g (bytes s.val)) ⦄) → (do
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) x { start := 1#usize }
        let r ← f s
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => if val = 0#u32 then ok (core.result.Result.Err Abort.Test) else ok (core.result.Result.Ok val)
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U32 (core.convert.FromSame Abort) residual)
      ⦃ z => Matches (·.val = ·) z (do let U ← g (bytes (x.val.drop 1)); if U = 0 then throw .Test else pure U) ⦄ := fun f g l h => by
    step as ⟨s, hs, _⟩
    step with h s as ⟨z, hz⟩
    rw [show s.val = x.val.drop 1 from hs] at hz
    rcases matches_cases hz with ⟨e, rfl, c⟩ | ⟨u, v, rfl, c, rfl⟩ <;> simp only [c, branch_ok, branch_err, passed_on, bind_tc_ok]
    · exact (spec_ok _).2 rfl
    by_cases k : u = 0#u32
    · subst k; exact (spec_ok _).2 rfl
    · rw [if_neg k]; exact (spec_ok _).2 (by simp only [Bind.bind, Except.bind]; rw [if_neg (by scalar_tac)]; rfl)
  unfold firm.certificate.judge
  simp only [core.slice.Slice.first, bind_tc_ok]
  cases e : x.val with
  | nil => exact (spec_ok _).2 rfl
  | cons c l =>
    have l1 : 1 ≤ x.val.length := by simp [e]
    simp only [List.head?_cons, bytes_cons, judged, show l = x.val.drop 1 by simp [e]]
    split
    · exact tail _ _ l1 fun s => account_spec W s ht h3 hr hk
    · exact tail _ _ l1 fun s => key_spec W setup s ht h3 hr
    · rename_i k0 k1
      rw [if_neg fun k : byte c = 0 => k0 (UScalar.eq_of_val_eq (congrArg Fin.val k)), if_neg fun k : byte c = 1 => k1 (UScalar.eq_of_val_eq (congrArg Fin.val k))]
      exact (spec_ok _).2 rfl

end Refine.SeedEngineFirm.Proof
