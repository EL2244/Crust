import Refine.GraupelKeygen.Proof.LateBase
import Refine.GraupelKeygen.Proof.Shares
import Refine.GraupelKeygen.Proof.LateCommitFactors
import Refine.MoulinUnaided.Proof.DealLists
import Refine.MoulinUnaided.Proof.KeyEnd
/-! # src/late.rs: the lists of round 29, K5 and the sets of the MAC check -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Finset
open _root_.MoulinUnaided (el group)
variable {s : late.Late} {st : Late} {ch : Chan} {L : moulin_mpc.channel.Landed} {l : Landed}

/-! ## The lists of round 29 -/
omit X in
theorem fits_split {a b : List Form} : ∀ {y}, Fits (a ++ b) y → Fits a (y.take (len a)) ∧ Fits b (y.drop (len a)) := by
  induction a with
  | nil => intro y h; exact ⟨⟨by simp [len], .nil⟩, by simpa [len] using h⟩
  | cons f a ih =>
    rintro y ⟨h1, h2⟩
    have e : len (f :: a) = f.len + len a := by simp [len]
    have e' : len (f :: a ++ b) = f.len + len (a ++ b) := by simp [len]
    have e'' : len (a ++ b) = len a + len b := by simp [len]
    simp only [List.cons_append, List.map_cons, cut, List.forall₂_cons] at h2
    obtain ⟨k1, k2⟩ := ih (y := y.drop f.len) ⟨by simp; omega, h2.2⟩
    refine ⟨⟨by simp; omega, ?_⟩, by rwa [e, ← List.drop_drop]⟩
    simp only [List.map_cons, cut, List.forall₂_cons]
    rw [e, List.take_take, min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left]
    exact ⟨h2.1, k1.2⟩
omit X in
theorem fits_piece {fs : List Form} : ∀ {n k y}, Fits ((List.range' k n).flatMap fun _ => fs) y → ∀ j < n,
    Fits fs ((cut (List.replicate n (len fs)) y).getD j [])
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, y, h, j, hj => by
    rw [List.range'_succ, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := fits_split h
    cases j with
    | zero => simpa [List.replicate_succ, cut] using h1
    | succ j => simpa [List.replicate_succ, cut] using fits_piece h2 j (by omega)
omit X in
theorem formsQ_fine : len (formsQ 10) = 210 ∧ (formsQ 10).length = 6 ∧ ∀ f ∈ formsQ 10, f.Sane ∧ f.bits = 28 ∧ f.len = 35 := by
  unfold Form.Sane; decide +kernel
omit X in
theorem entry_fits {N} (hl : Heard ch (ofAll 29) L l) (hN : ch.parties = first N ∧ ch.place < N) {j} (hj : j < N) :
    (l.common.getD 1 []).length = len ((plain .listed (formsQ 10) .signers .signers).common l.parties) ∧ Fits (formsQ 10) (l.entry 1 j) := by
  obtain ⟨-, ⟨hp, formed⟩, hf⟩ := hl
  have f1 : l.fields[1]? = some (plain .listed (formsQ 10) .signers .signers) := by rw [hf]; rfl
  have fit := (formed 1 _ f1).1 fun _ => .inl (by simp [hN, first, Parties.IsNew])
  have pl : l.parties.places .signers = List.range' 0 N := by simp [hp, hN.1, first, Parties.places, List.range_eq_range']
  have en (k) : (plain .listed (formsQ 10) .signers .signers).entryOf l.parties k = formsQ 10 := by simp [Field.entryOf, plain]
  refine ⟨hp ▸ fit.1, ?_⟩
  rw [Landed.entry, f1]
  show Fits _ ((cut (List.map _ (l.parties.places .signers)) _).getD ((l.parties.places .signers).idxOf j) [])
  rw [← hp, Field.common] at fit
  simp only [plain] at fit
  rw [show Field.entryOf ⟨.listed, formsQ 10, formsQ 10, .signers, .signers⟩ l.parties = fun _ => formsQ 10 from funext en, pl] at fit
  simp only [en, pl, List.map_const', List.length_range']
  rw [show (List.range' 0 N).idxOf j = j by
    have := List.Nodup.idxOf_getElem (List.nodup_range' (s := 0) (n := N)) j (by simpa)
    rwa [List.getElem_range', Nat.zero_add, Nat.one_mul] at this]
  exact fits_piece fit j hj
omit X in
theorem one_list (w : Wide) (forms : alloc.vec.Vec _) (hf : formsOf forms.val = formsQ 10) (y : Slice U8) (hy : y.val.length = 210)
    (v : alloc.vec.Vec U64) (hv : v.val.length ≤ 2 ^ 20) : late.lists_loop0_loop0 ⟨0#usize, forms.len⟩ forms v y 0#usize ⦃ r =>
      nats r.val = nats v.val ++ (read (formsQ 10) (bytes y.val)).flatten ∧ r.val.length = v.val.length + 60 ⦄ := by
  have big := usize_big
  obtain ⟨q1, q2, q3⟩ := formsQ_fine
  have lf : forms.val.length = 6 := by rw [← q2, ← hf, formsOf, List.length_map]
  have cnt : ∀ f ∈ formsQ 10, f.count = 10 := by decide +kernel
  unfold late.lists_loop0_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × Usize) => x.2.val = 35 * k ∧ x.1.val.length = v.val.length + 10 * k ∧
    nats x.1.val ++ (read ((formsQ 10).drop k) ((bytes y.val).drop (35 * k))).flatten = nats v.val ++ (read (formsQ 10) (bytes y.val)).flatten)
    _ _ _ _ (by simp) ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨u, a⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 6 := by simpa [lf] using hi
    dsimp only at h1 h2 h3
    simp only [late.lists_loop0_loop0.body, e, bind_tc_ok]
    have ef : formOf forms.val[i.val] = (formsQ 10)[i.val]'(by omega) := by simp only [← hf, formsOf, List.getElem_map]; rfl
    have mem : formOf forms.val[i.val] ∈ formsQ 10 := ef ▸ List.getElem_mem _
    obtain ⟨sane, bits, ln⟩ := q3 _ mem
    have c := cnt _ mem
    have vl : moulin_core.pack.Vector.len forms.val[i.val] ⦃ r => r.val = 35 ⦄ :=
      spec_mono (vector_len (by simp only [formOf] at bits c; rw [bits, c]; omega)) fun r hr => hr.trans ln
    step as ⟨f, rf⟩
    step as ⟨f', rf'⟩
    subst rf rf'
    refine spec_bind vl fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (slice_range y (by omega) (by omega)) fun p hp => ?_
    have lp : p.val.length = 35 := by rw [← bytes_length, hp]; simp; omega
    refine spec_bind (read_words (sane_fine w sane) (by simp only [formOf] at bits; omega) (lp.trans ln.symm)) fun z hz => ?_
    have lz : z.val.length = 10 := by rw [← nats_length, hz, Form.read, ← c]; simp [Wire.unpack]
    refine spec_bind (extend_spec' _ (fun _ => rfl) u z.deref (by simp; omega)) fun u' hu' => ?_
    step as ⟨f', rf'⟩
    subst rf'
    refine spec_bind vl fun i3 e3 => ?_
    step as ⟨a', ha'⟩
    refine ⟨_, rfl, by dsimp only; omega, by simp [hu']; omega, ?_⟩
    rw [← h3, List.drop_eq_getElem_cons (show i.val < (formsQ 10).length by omega), read_cons]
    erw [← ef]
    dsimp only
    rw [ln, hu', nats_append, deref_val, hz, hp,
      List.flatten_cons, List.append_assoc, List.drop_drop, h1, show i2.val - 35 * i.val = 35 by omega, Nat.mul_succ]
  · rintro it it' ⟨u, a⟩ e ⟨-, h2, h3⟩
    simp only [late.lists_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simpa [lf] using h2⟩
    rw [← h3, List.drop_of_length_le (by simp [lf, q2])]; simp [read]
theorem lists_spec (w : Wide) {N} (hl : Heard ch (ofAll 29) L l) (hN : ch.parties = first N ∧ ch.place < N) (n : Usize) (hn : n.val = N) (few : N ≤ 128) :
    late.lists L n ⦃ v => nats v.val = (List.range N).flatMap fun i => (read (formsQ 10) (l.entry 1 i)).flatten ⦄ := by
  have f1 : l.fields[1]? = some (plain .listed (formsQ 10) .signers .signers) := by rw [hl.2.2]; rfl
  obtain ⟨hi, ef⟩ := List.getElem?_eq_some_iff.1 f1
  have hi' : 1 < L.fields.val.length := hl.1.fields.size ▸ hi
  unfold late.lists moulin_mpc.channel.Landed.field late.lists_loop0
  step as ⟨f, e⟩
  have ent : formsOf f.entry.val = formsQ 10 := congrArg Field.entry ((e ▸ hl.1.fields.get hi' : fieldOf f = _).trans ef)
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = 60 * k ∧
    nats v.val = (List.range k).flatMap fun i => (read (formsQ 10) (l.entry 1 i)).flatten) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    simp only [late.lists_loop0.body, e, bind_tc_ok]
    obtain ⟨c1, c2⟩ := entry_fits hl hN (j := j.val) (by omega)
    refine spec_bind (entry_spec w hl.1 (i := 1#usize) f1 trivial c1 (by
      simp [hl.2.1.1, hN.1, first, Parties.places, plain]; omega)) fun y hy => ?_
    refine spec_bind (one_list w _ ent y (by rw [← bytes_length, hy]; exact c2.1.trans formsQ_fine.1) v (by omega)) fun v' hv' =>
      (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [hv'.1, h2, List.range_succ, List.flatMap_append, List.flatMap_singleton, hy]; rfl
  · rintro it it' v e ⟨-, h2⟩
    simp only [late.lists_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h2⟩
omit X in
/-- A list that fits is ten values below each prime. -/
theorem read_list {y} (h : Fits (formsQ 10) y) : (∀ (a : Fin 6) k, ((read (formsQ 10) y).getD a []).getD k 0 < primeQ a) ∧
    read (formsQ 10) y = List.ofFn fun a : Fin 6 => upTo 10 fun k => ((read (formsQ 10) y).getD a []).getD k 0 := by
  have all := (read_fits h).2
  generalize read (formsQ 10) y = v at all
  have lv : v.length = 6 := by simpa [formsQ] using all.length_eq.symm
  have one (a : Fin 6) : (v.getD a []).length = 10 ∧ ∀ x ∈ v.getD a [], x < primeQ a := by
    have := (List.forall₂_iff_get.1 all).2 a (by simp [formsQ]) (by omega)
    have pos : primeQ a ≠ 0 := NeZero.ne _
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [formsQ, List.get_eq_getElem, List.getElem_ofFn, Form.mod] at this
    exact ⟨this.1, fun x hx => (this.2 x hx).2.resolve_left pos⟩
  refine ⟨fun a k => getD_lt (one a).2 (Nat.pos_of_ne_zero (NeZero.ne _)) k, List.ext_getElem (by simp [lv]) fun a h1 h2 => ?_⟩
  have := (one ⟨a, lv ▸ h1⟩).1
  rw [List.getD_eq_getElem _ _ h1] at this
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h1]
  exact List.ext_getElem (by simp [this]) fun k k1 k2 => by rw [upTo_getElem, List.getD_eq_getElem _ _ k1]

omit X in
theorem value_loop {v : alloc.vec.Vec U64} {u : alloc.vec.Vec _} {x : ℕ → F} {y : List Fp} (n : Usize) (hn : n.val = 5390)
    (hu : Ent u.val 5390 x) (hv : Holding v.val y) (ly : y.length = 5390) :
    late.Late.commit_loop ⟨0#usize, n⟩ v u moulin_core.field.F3.ZERO ⦃ r => Elt r (∑ f ∈ range 5390, x f * el (y.getD f 0)) ⦄ := by
  have lv : v.val.length = 5390 := hv.length.trans ly
  unfold late.Late.commit_loop
  rw [sum_range, ← zero_add (∑ _, _)]
  refine sum_loop Elt _ _ (o := 0) rfl (by simp [hn]) f3_zero (fun j k it it' r z hj e h => ?_) fun it it' s e => ?_
  · simp only [late.Late.commit_loop.body, e, bind_tc_ok]
    have := k.2
    refine spec_bind (hu.index (by omega)) fun f hf => ?_
    step as ⟨f1, h1⟩
    have w := hv.word (i := j.val) (by omega)
    rw [getElem!_pos v.val j.val (by omega), ← h1] at w
    refine spec_bind (f3_scale hf w) fun f2 h2 => spec_bind (f3_add h h2) fun s' hs => (spec_ok _).2 ⟨_, rfl, hs.congr ?_⟩
    rw [show j.val = k by omega]
  · simp only [late.Late.commit_loop.body, e, bind_tc_ok]; rfl

omit X in
theorem omega_same (v : Public) (x : List Fp) (h : 36 ≤ v.omega.length) {k} (hk : k < 3) : ({ v with omega := v.omega ++ x } : Public).coin k = v.coin k := by
  simp only [Public.coin]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
omit X in
theorem values_twelve {N} (hl : Heard ch (ofAll 29) L l) (hN : ch.parties = first N ∧ ch.place < N) :
    (l.common.getD 0 []).length = 66 ∧ (l.values Moulin.P 0).length = 12 := by
  have f0 : l.fields[0]? = some (.values 12) := by rw [hl.2.2]; rfl
  have e : (l.common.getD 0 []).length = 66 := by
    rw [((hl.2.1.2 0 _ f0).1 fun _ => .inl (by simp [hN, first, Parties.IsNew])).1]
    simp [Field.values, Field.common, Form.summed, Form.mod, len, Form.len, bitsOf_P]
  exact ⟨e, by rw [Landed.values, readMod_length, e, bitsOf_P]⟩
omit X in
/-- The two sets of the check, as the specification sums them. -/
theorem sets_check {first} {S : RowsOf 1 256974} {T : RowsOf 16 3} {o o'} {a : Fin 256974 → F} {c y : F} {x x' : alloc.vec.Vec U64} {ω : List Fp}
    (ho : Opens o first S (fun _ => a) fun _ => c) (ho' : Opens o' first T (fun _ k => basis (k.castLE le_rfl)) 0)
    (hx : Below Moulin.P x.val (coords y)) (hx' : Holding x'.val ω) (lω : ω.length = 48) :
    List.Forall₂ (SetChecks first) [(o, x), (o', x')] [(S.held first 0).check ⟨a, y - c⟩,
      ∑ r : Fin 16, (T.held first r).check ⟨basis, group (chunk 48 ω 0) r⟩] := by
  refine .cons ⟨1, _, S, _, _, coords y, ho, .inl hx, ?_⟩ (.cons ⟨16, 3, T, _, _, chunk 48 ω 0, ho', .inl ?_, ?_⟩ .nil)
  · rw [Fin.sum_univ_one]
    congr 3
    exact coords.injective (funext fun i => (coords_group (m := 3 * 1) (coords y) i (by simp)).trans (congrArg _ (Fin.ext (by simp)))) |>.symm
  · exact (hx'.below lω).congr (funext fun i => by simp [chunk])
  · exact sum_congr rfl fun r _ => by rw [Pi.zero_apply, sub_zero]; rfl

theorem fit_spec (hU : Lawful U) (h0 : LateIs U s st) (hr : st.round = 29) (hl : Heard ch (ofAll 29) L l)
    (hN : ch.parties = first st.com.N ∧ ch.place < st.com.N) (c2 sums : Slice U64) (o : Slice I64) (v : alloc.vec.Vec U64)
    (hc : Holding c2.val (st.pub.coin 2)) (hs : sums.val = s.forms.val.drop 1026) (ho : o.val = (s.opened.val.drop 122880).take (138240 - 122880))
    (hv : nats v.val = (List.range st.com.N).flatMap fun i => (read (formsQ 10) (l.entry 1 i)).flatten) :
    claims.shares_fit s.public.sid c2 sums o v.deref (UScalar.cast .Usize s.committee.threshold) ⦃ b => b = true ↔
      st.pub.K5 U st.com.T st.com.N (st.forms.drop 1026) fun i a k => (((read (formsQ 10) (l.entry 1 (i - 1))).getD a []).getD k 0 : ℕ) ⦄ := by
  obtain ⟨-, hcom, valid, -⟩ := h0.held
  obtain ⟨sid, -, -, lω⟩ := h0.coins
  obtain ⟨forms, lf⟩ := h0.forms
  have opened := h0.opened
  rw [hr] at lω lf opened
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at lf
  rw [if_neg (by omega)] at opened
  have eT : (UScalar.cast .Usize s.committee.threshold).val = st.com.T := by rw [← hcom.1]; simp
  refine spec_mono (shares_fit_spec (v := st.pub) hU _ c2 sums o v.deref _ st.com.N (st.forms.drop 1026)
    (fun i a k => ((read (formsQ 10) (if i - 1 < st.com.N then l.entry 1 (i - 1) else l.entry 1 0)).getD a []).getD k 0) sid hc
    (by simp [Public.coin, lω]) (by rw [hs, Holding, nats, List.map_drop, List.map_drop]; exact congrArg _ forms) (by simp [lf]) ?_
    (eT ▸ ⟨valid.1, valid.2.1, valid.2.2.1⟩) (fun i a k => ?_) ?_) fun fit hfit => ?_
  · rw [ho, ints, List.map_take, List.map_drop]
    exact (congrArg (fun x => (List.drop 122880 x).take _) opened.1).trans (List.ext_getElem (by simp [At.bits]) fun k k1 k2 => by simp)
  · split
    · exact (read_list (entry_fits hl hN ‹_›).2).1 a k
    · exact (read_list (entry_fits hl hN (by omega)).2).1 a k
  · rw [deref_val, hv]
    refine List.flatMap_congr fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [Nat.add_sub_cancel, if_pos hj]
    exact congrArg _ (read_list (entry_fits hl hN hj).2).2
  · rw [hfit, eT]
    refine forall_congr' fun a => forall₂_congr fun k _ => exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun i hi => ?_
    have := Finset.mem_Icc.1 hi
    dsimp only
    rw [if_pos (by omega)]

end Refine.GraupelKeygen
