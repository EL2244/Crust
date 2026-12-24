import Refine.GraupelKeygen.Proof.LateSend
/-! # src/late.rs: an uploader's integers, streams, and round 23 -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
variable {s : late.Late} {st : Late}
omit X in theorem zz : (∀ {Z} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z),
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩)) ∧
    (∀ {Z} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z), zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val) ∧
    ∀ {Z} (i : zeroize.Zeroize Z) (x : Z), zeroize.Zeroizing.new i x = ok ⟨x⟩ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
omit X in theorem add_narrowed_spec (out : alloc.vec.Vec I64) (x : Slice I128) (n : ℕ) (f : ℕ → ℤ) (hx : ints x.val = upTo n f)
    (small : ∀ i, |f i| < 2 ^ 62) (room : out.val.length + n ≤ 2 ^ 20) :
    late.add_narrowed out x ⦃ r => ints r.val = ints out.val ++ upTo n f ⦄ := by
  have hl : x.val.length = n := by simpa using congrArg List.length hx
  have big := usize_big
  unfold late.add_narrowed late.add_narrowed_loop
  refine spec_mono (run_loop _ (fun k (v : alloc.vec.Vec I64) => ints v.val = ints out.val ++ upTo k f) id (by simp) (by simp [upTo])
    (fun i it it' v _ h2 e hv => ?_) fun it it' v e => by simp only [late.add_narrowed_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi : i.val < x.val.length := by simpa using h2
    have vl : v.val.length = out.val.length + i.val := by simpa using congrArg List.length hv
    have xi : x.val[i.val].val = f i.val := by
      have := congrArg (·[i.val]?) hx
      simpa [ints, upTo, hi, show i.val < n by omega] using this
    simp only [late.add_narrowed_loop.body, e, plumb]
    step as ⟨a, ha⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_⟩
    have := abs_lt.1 (small i.val)
    have c : (IScalar.cast .I64 a).val = f i.val := by
      rw [← xi, ← ha]; exact Refine.Graupel.Sampler.cast64 a (by rw [ha, xi]; omega) (by rw [ha, xi]; omega)
    rw [hv', upTo_succ, ← List.append_assoc, ← hv, ← c]; simp [ints]
  · rintro r ⟨_, hv, rfl⟩
    simpa [hl] using hv
omit X in theorem ints_slice {ty} {l : List (IScalar ty)} {n} {f : ℕ → ℤ} (h : ints l = upTo n f) {a b : ℕ} (hb : b ≤ n) :
    ints (l.slice a b) = upTo (b - a) fun i => f (a + i) := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine List.ext_getElem (by simp [List.slice, hl]; omega) fun i h1 h2 => ?_
  have hi : i < b - a := by simpa using h2
  have := congrArg (·[a + i]?) h
  simpa [ints, upTo, List.slice, show a + i < l.length by omega, show a + i < n by omega] using this
theorem own_new_spec (h : Forms U) (m) (f) (hm : MasksAre m f) : late.Own.new m ⦃ o => OwnIs o f ⦄ := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  have sz := fun k c => mask_sizes f k c
  have l1 : m.secrets.val.val.length = 222784 := by simpa using congrArg List.length m1
  have dv (v : alloc.vec.Vec I128) : ints v.deref.val = ints v.val := by rw [deref_val]
  have ln {a b : List I64} {n g} (e : ints a = ints b ++ upTo n g) : a.length = b.length + n := by simpa using congrArg List.length e
  have big := usize_big
  simp only [late.Own.new, zz, plumb]
  step as ⟨r, r1, r2⟩
  step as ⟨a, ha⟩
  refine spec_bind (gamma_share_spec a _ (fun k => secretMask f (At.a + k)) (gammaNoise f)
    (by rw [ha, ints_slice m1 (by simp only [At.bits]; omega), r1, r2]) (by simpa using m2)
    (fun k => by have := (sz (At.a + k) 0).1; omega) fun k => (sz k 0).2.1) fun g hg => ?_
  step as ⟨nb, _⟩
  refine spec_bind (add_narrowed_spec _ _ 28672 _ ((dv _).trans m3) (fun i => (sz i 0).2.2.1.trans (by norm_num)) (by simp)) fun b1 h1 => ?_
  have e1 : b1.val.length = 28672 := by rw [ln h1, with_capacity_val, List.length_nil]
  refine spec_bind (add_narrowed_spec _ _ 512 _ ((dv _).trans m4) (fun i => (sz i 0).2.2.2.1.trans (by norm_num)) (by omega)) fun b2 h2 => ?_
  have e2 : b2.val.length = 29184 := by rw [ln h2, e1]
  refine spec_bind (add_narrowed_spec _ _ 512 _ ((dv _).trans m5) (fun i => (sz i 0).2.2.2.2.1.trans (by norm_num)) (by omega)) fun b3 h3 => ?_
  have e3 : b3.val.length = 29696 := by rw [ln h3, e2]
  refine spec_bind (add_narrowed_spec _ _ 4364 _ ((dv _).trans m6)
    (fun i => (sz (ofDigit i).2 (ofDigit i).1).2.2.2.2.2.1.trans (by norm_num)) (by omega)) fun b4 h4 => ?_
  have e4 : b4.val.length = 34060 := by rw [ln h4, e3]
  step as ⟨rn, n1, n2⟩
  step as ⟨sl, back, hsl, hlen, hback⟩
  refine spec_bind (claims_spec h) fun cl hcl => ?_
  have cut : ints sl.val = upTo 4364 fun d => drawnDigit f (ofDigit d).1 (ofDigit d).2 := by
    rw [hsl, n1, n2, List.slice, ints, List.map_take, List.map_drop, ← ints, h4, ← e3, ← ints_length, List.drop_left, List.take_of_length_le (by simp [e3])]
  refine spec_bind (adjust_digits_spec sl _ f (by simpa using hcl) cut fun c j => (sz j c).2.2.2.2.2.1) fun ad had => ?_
  have la : ad.val.length = 4364 := by simpa using congrArg List.length had
  have lg : g.val.length = 128 := by simpa using congrArg List.length hg
  have whole : ints (back ad).val = ints b3.val ++ ints ad.val := by
    have e : (back ad).val = b4.val.take 29696 ++ ad.val := by
      rw [hback, n1, show (b4.setSlice! 29696 ad.val).val = b4.val.setSlice! 29696 ad.val by simp [alloc.vec.Vec.setSlice!, vec_slice]]
      simp only [List.setSlice!, la, e4]
      rw [List.drop_of_length_le (by omega), List.take_of_length_le (l := ad.val) (by omega), List.append_nil]
    rw [e, ints, List.map_append, List.map_take, ← ints, h4, ← e3, ← ints_length, List.take_left]; rfl
  have lb : (back ad).val.length = 34060 := by simpa [e3, la] using congrArg List.length whole
  refine spec_bind (extend_spec' core.clone.CloneI64 (fun _ => rfl) _ g.deref (by simp [lb, lg]; omega)) fun b6 h6 => ?_
  step as ⟨ns, _⟩
  refine spec_bind (add_narrowed_spec _ _ At.bits _ ((dv _).trans m1) (fun i => (sz i 0).1.trans (by norm_num)) (by simp [At.bits])) fun sc hsc => ?_
  refine (spec_ok _).2 ⟨?_, ?_⟩
  · refine hsc.trans ?_
    rw [with_capacity_val, ints, List.map_nil, List.nil_append]
    exact upTo_congr fun i hi => by rw [own, if_pos hi]
  · have : ints b6.val = ints (back ad).val ++ ints g.val := by simp [h6, ints]
    simp only [this, whole, h3, h2, h1, had, hg, with_capacity_val]
    rw [show At.long - At.m = 28672 + 512 + 512 + 4364 + 128 from rfl, upTo_add, upTo_add, upTo_add, upTo_add]
    simp only [ints, List.map_nil, List.nil_append]
    refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_) ?_
    all_goals refine upTo_congr fun i hi => ?_
    all_goals simp only [own, At.bits, At.m, At.m2, At.m3, At.n, At.gamma]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 222786 + i - 222786 = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 222786 + (28672 + i) - 251458 = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 222786 + (28672 + 512 + i) - 251970 = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 222786 + (28672 + 512 + 512 + i) - 252482 = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 222786 + (28672 + 512 + 512 + 4364 + i) - 256846 = i by omega, gammaShare]
theorem stream_spec (h : Points U) {ch} (hc : ChannelIs s.channel ch) (hp : ch.party) (e : ch = st.ch) (hN : ch.parties = first st.com.N)
    (h128 : st.com.N ≤ 128) (word : Slice U8) (pad : Bool) (i j : Usize)
    (hw : word = if pad then hash.label.ENCRYPT else hash.label.POINT) (hij : i.val ≠ j.val) (hi : i.val < st.com.N) (hj : j.val < st.com.N)
    (me : i.val = ch.place ∨ j.val = ch.place) : late.Late.stream s word i j ⦃ v => Limbs 15420 v.val.val (st.stream U pad i.val j.val) ⦄ := by
  subst e
  have big := usize_big
  have lab : bytes word.val = Wire.ascii (if pad then "graupel/keygen/encrypt" else "graupel/keygen/point") := by
    rw [hw]; cases pad
    · unfold hash.label.POINT; decide
    · unfold hash.label.ENCRYPT; decide
  obtain ⟨o, eo, ho⟩ : ∃ o, late.Late.other s i j = ok o ∧ o.val = if i.val = st.ch.place then j.val else i.val := by
    unfold late.Late.other
    split
    · exact ⟨_, rfl, by rw [if_pos (by rw [← hc.place]; scalar_tac)]⟩
    · exact ⟨_, rfl, by rw [if_neg (by rw [← hc.place]; scalar_tac)]⟩
  have mem : o.val ∈ st.ch.parties.others .all st.ch.place := mem_others.2 ⟨by rw [ho]; split <;> omega, by
    rw [places_all_iff, ho]; simp only [hN, Parties.places, first]; split <;> simp <;> omega⟩
  have kl : (st.ch.key o.val).length = 32 := by
    obtain ⟨-, k1, k2⟩ := hc.keys hp
    have := places_all_iff.1 (mem_others.1 mem).2
    rw [k2 _ mem]; simp; omega
  unfold late.Late.stream
  rw [eo, bind_tc_ok]
  refine spec_bind (key_spec hc hp mem) fun k hk => ?_
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  refine spec_mono (h word k _ a b _ n pad lab (by rw [← kl, ← hk, bytes_length]) (by omega) (by omega) hn) fun v hv => ?_
  rwa [hk, ho, ha, hb, hc.sid, hc.dg] at hv
omit X in theorem own_value_spec (o : Option late.Own) (masks : Option Lines) (h : Option.Rel OwnIs o masks) (k : Usize) (hk : k.val < 256974) :
    late.own_value o k ⦃ v => v.val = (masks.map (own · k.val)).getD 0 ⦄ := by
  cases h with
  | none => exact (spec_ok _).2 rfl
  | @some o f h =>
    have l1 : o.secrets.val.val.length = 222784 := by simpa using congrArg List.length h.1
    have l2 : o.bare.val.val.length = 34188 := by have := congrArg List.length h.2; rwa [ints_length, upTo_length] at this
    simp only [late.own_value, zz, plumb, Option.map_some, Option.getD_some]
    step as ⟨i, hi⟩
    split
    · have lt : k.val < 222784 := by scalar_tac
      step as ⟨v, hv⟩
      have := congrArg (·[k.val]?) h.1
      simpa [ints, upTo, hv, l1, lt, At.bits] using this
    step as ⟨j, hj⟩
    split
    · step as ⟨j', hj'⟩
      step as ⟨d, hd⟩
      step as ⟨v, hv⟩
      have lt : d.val < 34188 := by scalar_tac
      have := congrArg (·[d.val]?) h.2
      rw [show k.val = At.m + d.val by simp only [At.m]; scalar_tac]
      simpa [ints, upTo, hv, l2, lt, At.long, At.m] using this
    · exact (spec_ok _).2 (by rw [own, if_neg (by simp only [At.bits]; scalar_tac), if_pos (by simp only [At.m]; scalar_tac)]; rfl)
theorem begin_spec (hU : Lawful U) (c : early.Checked) (x : Checked) (com C) (hk) (hc : ChannelIs c.channel x.ch) (hp : x.ch.party)
    (hN : x.ch.parties = first C.N) (ht : x.ch.task = none) (hcoins : CoinsIs c.coins x.coins) (hrows : Keeps (x.ch.place = 0) c.rows x.rows)
    (hm : Option.Rel MasksAre c.masks x.masks) (hu : x.masks.isSome ↔ x.ch.place < C.T) (hcom : ComIs com C) (hv : C.Valid U) :
    late.Late.begin c com hk (some upload.TRIAL_BOUND) ⦃ r => let z := Late.begin calls x.ch x.coins x.rows x.masks C (bytes hk.val.val)
      ∃ s m, r = .Ok (s, m) ∧ MoveIs m z.1 ∧ ∃ st ∈ z.2, LateIs U s st ⦄ := by
  obtain ⟨w, -, -, -, hF⟩ := hU
  have big := usize_big
  have lv := long_val
  have cv := coin_val
  have lim : graupel_fhe.opening.LIMBS.val = 6 := by unfold graupel_fhe.opening.LIMBS; rfl
  have mask : rounds.MASK.val = 23 := by unfold rounds.MASK; rfl
  set st : Late := ⟨x.ch, x.coins, C, bytes hk.val.val, x.rows, 23, ⟨[], []⟩, x.masks, 0, ⟨x.ch.sid, [], [], [], 0, 0⟩, [], [], 0,
    ⟨"stored", none⟩, none⟩ with hst
  have r23 : st.round = 23 := rfl
  unfold late.Late.begin
  refine spec_bind (Pₘ := fun o => Option.Rel OwnIs o x.masks) ?_ fun o ho => ?_
  · generalize c.masks = a, x.masks = b at hm
    cases hm with
    | none => exact (spec_ok _).2 .none
    | some h => exact spec_bind (own_new_spec hF _ _ h) fun o ho => (spec_ok _).2 (.some ho)
  step as ⟨pt, hpt⟩
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  have zl : z.val.length = 6 * 15420 := by rw [hz, List.length_replicate, hn, lim, hpt]
  have zero : ∀ a ∈ z.val, a = 0#u32 := fun a ha => List.eq_of_mem_replicate (hz ▸ ha)
  simp only [zz, moulin_mpc.check.MacCheck.idle, plumb]
  generalize hs : late.Late.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = s
  have rows : s.rows = some (c.rows.1, c.rows.2) := by rw [← hs]
  have keeps : Keeps st.least (c.rows.1, c.rows.2) st.rows := hrows
  simp only [kept_eq rows, plumb, branch_ok]
  step as ⟨cap, _⟩
  unfold late.Late.begin_loop
  refine spec_bind (push_values _ (fun k => st.carried k - (x.masks.map (own · k)).getD 0) (by simp) rfl
    (fun i it it' v h1 h2 e hv => ?_) fun it it' v e => by simp only [late.Late.begin_loop.body, e, bind_tc_ok]; rfl) fun sh hsh => ?_
  · simp only [late.Late.begin_loop.body, e, plumb]
    refine spec_bind (value_word keeps (k := i) (by omega)) fun a ha => ?_
    refine spec_bind (own_value_spec o _ ho i (by omega)) fun b hb => ?_
    refine spec_bind (signed_spec b ?_) fun d hd => ?_
    · rw [hb]; cases x.masks with
      | none => simp
      | some f => have := (mask_sizes f i.val 0).2.2.2.2.2.2.2.2.1; simp only [Option.map_some, Option.getD_some]; omega
    refine spec_bind (fp_sub ha hd) fun m hm => ?_
    exact spec_bind (secret_push _ v m hv) fun v' hv' => (spec_ok _).2 ⟨_, m, rfl, hv', hb ▸ hm⟩
  refine spec_bind (coin_share_spec rows keeps 0#usize (by simp)) ?_
  rintro _ ⟨cs, rfl, hcs⟩
  simp only [plumb, branch_ok]
  have l1 : sh.val.length = 256974 := by simpa [lv] using hsh.size_eq
  have l2 : (alloc.vec.Vec.val cs).length = 12 := by simpa [Late.coinShare] using hcs.size_eq
  refine spec_bind (secret_extend _ (fun _ => rfl) sh (alloc.vec.Vec.deref cs) (by simp [l1, l2]; omega)) fun all hall => ?_
  have leave : Leaving U s st := by
    subst hs
    refine ⟨hc, hp, hN, hv, mask, fun c' r h1 h2 h3 => ?_⟩
    exact {
      channel := ⟨h1, hp, hN, ht⟩
      held := ⟨hcoins, hcom, hv, rfl, rfl⟩
      round := ⟨mask, le_rfl, by dsimp only; rw [r23]; decide⟩
      waits := fun _ _ => ⟨h2, h3⟩
      rows := fun _ => ⟨_, rfl, hrows⟩
      own := by
        show Option.Rel _ o x.masks
        generalize x.masks = b at ho
        cases ho with
        | none => exact .none
        | some h => exact .some ⟨h, fun c => absurd c (by dsimp only; rw [r23]; decide)⟩
      uploads := hu.trans ⟨fun h => ⟨show 23 < 26 by decide, h⟩, (·.2)⟩
      coins := ⟨hc.sid, rfl, rfl, by dsimp only; rw [r23]; rfl⟩
      forms := ⟨rfl, rfl⟩
      points := ⟨zl, fun i hi k hk => by
        have : 15420 * i + k < z.val.length := by omega
        rw [getElem!_pos z.val _ this, zero _ (List.getElem_mem this)]
        show 0 = (0 : ZQ).val % _
        rw [ZMod.val_zero, Nat.zero_mod]⟩
      opened := by rw [if_pos rfl]; exact ⟨rfl, rfl⟩
      table := ⟨fun c => absurd c (by dsimp only; rw [r23]; decide), fun c => absurd c (by dsimp only; rw [r23]; decide)⟩
      matrix := fun c => absurd c (by dsimp only; rw [r23]; decide)
      shown := by rw [if_pos (by dsimp only; rw [r23]; decide)]; rfl
      totals := ⟨fun _ => rfl, fun c => absurd c (by dsimp only; rw [r23]; decide)⟩
      check := ⟨fun c => absurd c (by dsimp only; rw [r23]; decide), fun c => absurd c (by dsimp only; rw [r23]; decide), fun c => absurd c (by dsimp only; rw [r23]; decide)⟩ }
  refine spec_bind (send_values_spec w leave all (upTo At.long (fun k => st.carried k - (x.masks.map (own · k)).getD 0) ++ st.coinShare 0) _
    (by rw [hall]; exact holding_append (by simpa [lv] using hsh) (by simpa using hcs)) ⟨[], by simp [Late.coinShare]; rfl⟩
    (by simp [Late.coinShare, At.long]) (show 23 < 64 by decide) (.inl ⟨rfl, show 23 ≠ 29 by decide⟩)) ?_
  rintro ⟨r, s'⟩ hr
  cases r with
  | Err a => exact hr.elim
  | Ok m =>
    simp only [plumb, branch_ok]
    exact (spec_ok _).2 ⟨_, _, rfl, hr⟩
end Refine.GraupelKeygen
