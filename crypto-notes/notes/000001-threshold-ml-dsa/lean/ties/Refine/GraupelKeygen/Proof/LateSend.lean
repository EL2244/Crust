import Refine.GraupelKeygen.Proof.Draws
import Refine.GraupelKeygen.Proof.Projection
import Refine.GraupelKeygen.Proof.Upload
import Refine.GraupelKeygen.Proof.LatePad
import Refine.MoulinUnaided.Proof.ToolsCheck
import Refine.MoulinUnaided.Proof.Scalar
import Refine.MoulinUnaided.Proof.PrepBase
/-! # src/late.rs: sending, shares, and replies with uploads -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {s : late.Late} {st : Late}
omit X in theorem late_label : bytes hash.label.LATE.val = Wire.ascii "graupel/keygen/late" := by
  unfold hash.label.LATE; exact ascii_lit _ _
theorem padded_spec (w : Wide) {c ch} (hc : ChannelIs c ch) (hp : ch.party) (r : Usize) (hr : r.val = st.round ∧ r.val < 64) (e : ch = st.ch)
    (x : alloc.vec.Vec U64) (v : List Fp) (hx : Holding x.val v) (hn : v.length ≤ 2 ^ 24) :
    late.padded c r x ⦃ y => bytes y.val = st.padded calls v ⦄ := by
  subst e
  simp only [late.padded, plumb, to_vec_eq]
  refine spec_bind (add_zero_any (O := relabel calls (Wire.ascii "graupel/keygen/late")) (s := "") hc
    (fun hp j hj => late_stream_spec hc answers late_label (by simp) hp hj) (draws_p w) (x := x.slice) hx (by omega)) fun z hz => ?_
  have cast : (UScalar.cast .U16 r).val = st.round := by have := hr.1; have := hr.2; scalar_tac
  have hz' : Holding z.val (st.ch.pad (relabel calls (Wire.ascii "graupel/keygen/late")) "" [Wire.le 2 st.round, st.ch.dg] v) := by
    simpa [owned, vec_mk, hc.dg, u16_le, cast] using hz
  refine spec_mono (write_values_p (x := (⟨z⟩ : alloc.vec.Vec U64).deref) (v := st.ch.pad (relabel calls (Wire.ascii "graupel/keygen/late")) "" [Wire.le 2 st.round, st.ch.dg] v) (by simpa using hz') (by rw [w]; simp [Chan.pad]; omega)) fun y hy => hy
omit X in theorem ofAll_src (r : ℕ) : ∀ f ∈ ofAll r, f.src = .signers := by
  unfold ofAll; split <;> simp [Field.values, echo, plain]
omit X in theorem senders_ofAll (r : ℕ) : senders (ofAll r) = .signers := by
  have := ofAll_src r
  cases e : ofAll r with
  | nil => rfl
  | cons f fs =>
    rw [e] at this
    have a := this f (by simp)
    rw [senders, if_pos fun g hg => by rw [a, this g (by simp [hg])], a]
omit X in theorem place_lt {c ch} {N} (hc : ChannelIs c ch) (hp : ch.party) (hN : ch.parties = first N) : ch.place < N := by
  have := (hc.keys hp).1
  simpa [hN, Parties.places, first] using this
theorem send_spec' (w : Wide) (h : Leaving U s st) {R r} (hr : RoundIs R st.ch r) (hf : r.fields = ofAll st.round) :
    late.Late.send s R ⦃ x => Stepped U x (.ok (st.send calls r)) ⦄ := by
  obtain ⟨hc, hp, hN, -, -, next⟩ := h
  unfold late.Late.send
  refine spec_bind (send_spec w answers hc hp hr) ?_
  rintro ⟨o, c⟩ ⟨h1, h2, h3⟩
  have lt := place_lt hc hp hN
  rw [hf, senders_ofAll, if_pos (by simpa [hN, Parties.places, first] using lt)] at h3
  obtain ⟨y, rfl, hy⟩ := Option.map_eq_some_iff.1 h3
  simp only [plumb, asks]
  exact (spec_ok _).2 ⟨hy, _, rfl, next c r h1 h2 hf⟩
omit X in theorem formsQ_len : len (formsQ 10) = 210 := by decide +kernel
/-- more is empty, or it is the list of round 29. -/
theorem send_values_spec (w : Wide) (h : Leaving U s st) (x : alloc.vec.Vec U64) (v : List Fp) (more) (hx : Holding x.val v)
    (hf : ∃ rest, ofAll st.round = .values v.length :: rest) (hn : v.length ≤ 2 ^ 24) (hr : st.round < 64)
    (hm : more.val = [] ∧ st.round ≠ 29 ∨ st.round = 29 ∧ (owned more.val).map List.length = [210]) :
    late.Late.send_values s x more ⦃ r => Stepped U r (.ok (st.sendValues calls v (owned more.val))) ⦄ := by
  have h' := h
  obtain ⟨hc, hp, hN, -, hround, -⟩ := h'
  have ml : more.val.length ≤ 1 := by
    rcases hm with ⟨e, -⟩ | ⟨-, e⟩
    · simp [e]
    · have := congrArg List.length e; simp [owned] at this; omega
  have lt := place_lt hc hp hN
  have old : ¬ st.ch.parties.IsNew st.ch.place := by simp [Parties.IsNew, hN, first, lt]
  have pl : (st.padded calls v).length = len (Field.values v.length).entry := by
    simp [Late.padded, packMod, Chan.pad, Field.values, Wire.pack, Form.len, Form.mod, len]
  have key : (st.padded calls v :: owned more.val).length ≤ (ofAll st.round).length ∧
      List.Forall₂ (Wire.Sized st.ch) (ofAll st.round) (withFirst (ofAll st.round) (st.padded calls v :: owned more.val)).data := by
    obtain ⟨rest, e⟩ := hf
    have one : Wire.Sized st.ch (.values v.length) (st.padded calls v) := fun _ c => by
      rw [pl]; simp only [Field.values] at c ⊢; simp [Field.sent, c, Field.entryOf]
    rcases hm with ⟨m, n29⟩ | ⟨r29, m⟩
    · have r : rest = [] ∨ rest = [echo "weights" [] .signers .signers] := by
        revert e n29; unfold ofAll; split <;> simp_all [Field.values, echo, plain]
      rcases r with rfl | rfl <;> simp only [e, m, owned, List.map_nil, withFirst] <;> refine ⟨by simp, .cons one ?_⟩
      · exact .nil
      · exact .cons (fun _ _ => by simp [echo, Field.entryOf, len]) .nil
    · obtain ⟨y, ey⟩ : ∃ y, owned more.val = [y] := List.length_eq_one_iff.1 (by simpa using congrArg List.length m)
      rw [ey] at m ⊢
      have e' := e
      rw [r29] at e'
      obtain ⟨-, rfl⟩ := List.cons.inj e'
      simp only [e, withFirst]
      refine ⟨by simp, .cons one (.cons (fun _ c => ?_) .nil)⟩
      simp only [plain] at c ⊢
      simpa [Field.sent, c, Field.entryOf, formsQ_len] using m
  unfold late.Late.send_values
  refine spec_bind (padded_spec w hc hp s.round ⟨hround, by omega⟩ rfl x v hx hn) fun y hy => ?_
  simp only [plumb]
  refine spec_bind (entries_spec y more (by omega)) ?_
  rintro ⟨d, _⟩ hd
  simp only [plumb]
  refine spec_bind (of_all_spec s.round st.ch.parties) fun fs hfs => ?_
  rw [hround] at hfs
  refine spec_bind (first_round w hfs (x := st.padded calls v :: owned more.val) (by simpa [hy] using hd) key.1 fun _ => key.2) fun R hR => ?_
  exact send_spec' w h hR rfl
omit X in theorem kept_eq {y} (hs : s.rows = some y) : late.Late.kept s = ok (.Ok y) := by
  simp [late.Late.kept, hs, core.option.Option.as_ref, due_some, branch_ok]
omit X in
/-- A loop that pushes the values f a, f (a + 1), … on a vector of field elements. -/
theorem push_values (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64)))
    (f : ℕ → Fp) {a b : Usize} (hab : a.val ≤ b.val) {v₀ : alloc.vec.Vec U64} (h0 : v₀.val = [])
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec U64), a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → v.val.length < Usize.max →
      body (it, v) ⦃ r => ∃ v' x, r = cont (it', v') ∧ v'.val = v.val ++ [x] ∧ Word x (f i.val) ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) = ok (done v)) :
    loop body (⟨a, b⟩, v₀) ⦃ r => Holding r.val (upTo (b.val - a.val) fun i => f (a.val + i)) ⦄ := by
  refine spec_mono (run_loop body (fun k v => Holding v.val (upTo (k - a.val) fun i => f (a.val + i))) id hab (by simp [h0, Holding, nats, upTo])
    (fun i it it' v h1 h2 e hv => ?_) hd) ?_
  · have hl : v.val.length = i.val - a.val := by simpa using hv.size_eq
    refine spec_mono (hs i it it' v h1 h2 e (by have := b.hBounds; scalar_tac)) ?_
    rintro _ ⟨v', x, rfl, e1, e2⟩
    refine ⟨v', rfl, ?_⟩
    rw [e1, show i.val + 1 - a.val = i.val - a.val + 1 by omega, upTo_succ]
    refine holding_append hv ?_
    simpa [Holding, nats, Word, show a.val + (i.val - a.val) = i.val by omega] using e2
  · rintro r ⟨_, h, rfl⟩; exact h
omit X in theorem coin_val : claims.COIN.val = 12 := by unfold claims.COIN; rfl
omit X in theorem long_val : layout.LONG_MASKS.val = 256974 := by unfold layout.LONG_MASKS; rfl
theorem coin_share_spec {y} (hs : s.rows = some y) (hy : Keeps st.least y st.rows) (k : Usize) (hk : k.val < 4) :
    late.Late.coin_share s k ⦃ r => ∃ x, r = .Ok x ∧ Holding (alloc.vec.Vec.val x) (st.coinShare k.val) ⦄ := by
  obtain ⟨y₁, y₂⟩ := y
  have c := coin_val
  have big := usize_big
  simp only [late.Late.coin_share, kept_eq hs, plumb, branch_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  rw [c] at ha hd
  unfold late.Late.coin_share_loop
  refine spec_bind (push_values _ (fun i => st.rows.2.mask (.ofNat 16 (i / 3)) (.ofNat 3 i)) (by scalar_tac) rfl
    (fun i it it' v h1 h2 e hv => ?_) fun it it' v e => by simp only [late.Late.coin_share_loop.body, e, bind_tc_ok]; rfl) fun r hr => ?_
  · simp only [late.Late.coin_share_loop.body, e, plumb]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    refine spec_bind (rows_mask hy.2 (r := p) (k := q) (by scalar_tac) (by scalar_tac)) fun m hm => ?_
    refine spec_bind (secret_push _ v m hv) fun v' hv' => (spec_ok _).2 ⟨_, m, rfl, hv', ?_⟩
    convert hm using 2 <;> apply Fin.ext <;> simp [hp, hq]
    scalar_tac
  · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show d.val - a.val = 12 by scalar_tac] at hr
    convert hr using 1
    refine upTo_congr fun i _ => ?_
    rw [show a.val = 12 * k.val by scalar_tac]
    congr 1; apply Fin.ext; simp; omega
theorem value_word {y} (hy : Keeps st.least y st.rows) {k : Usize} (hk : k.val < 256974) :
    moulin_mpc.mac.Rows.value y.1 0#usize k ⦃ m => Word m (st.carried k.val) ⦄ := by
  refine spec_mono (rows_value hy.1 (r := 0#usize) (k := k) (by simp) hk) fun m hm => ?_
  have e : Fin.ofNat 256974 k.val = ⟨k.val, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  have z : (⟨(0#usize).val, by simp⟩ : Fin 1) = 0 := rfl
  rw [z] at hm
  unfold Late.carried Late.one
  rw [e]
  cases e' : st.least <;> simpa [e'] using hm
omit X in theorem shift_of_spec (x : Slice U64) (v : Public) (hh : Holding x.val (upTo (At.long - At.m) fun k => v.shift (At.m + k)))
    (k : Usize) (hk : k.val < 256974) : late.shift_of x k ⦃ y => Word y (v.shift k.val) ⦄ := by
  have hl : x.val.length = 34188 := by rw [hh.size_eq, upTo_length]; rfl
  unfold late.shift_of
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 (by rw [Public.shift, if_pos (by simp only [At.m]; scalar_tac)]; exact fp_zero)
  · step as ⟨j, hj⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    have lt : d.val < x.val.length := by scalar_tac
    have := congrArg (·[d.val]?) hh
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simp only [upTo_length, At.long, At.m]; omega), upTo_getElem] at this
    rw [show k.val = At.m + d.val by simp only [At.m]; scalar_tac, hy]
    simpa [Word] using this
theorem values_spec {y} (hs : s.rows = some y) (hy : Keeps st.least y st.rows) (hp : s.channel.place.val = st.ch.place)
    (hh : Holding s.shift.val (upTo (At.long - At.m) fun k => st.pub.shift (At.m + k))) : late.Late.values s ⦃ r => ∃ x, r = .Ok x ∧
      Holding (alloc.vec.Vec.val x) (upTo At.long fun i => st.carried i + st.one * st.pub.shift i) ⦄ := by
  obtain ⟨y₁, y₂⟩ := y
  have c := long_val
  simp only [late.Late.values, kept_eq hs, plumb, branch_ok]
  unfold late.Late.values_loop
  refine spec_bind (push_values _ (fun i => st.carried i + st.one * st.pub.shift i) (by simp) rfl
    (fun i it it' v h1 h2 e hv => ?_) fun it it' v e => by simp only [late.Late.values_loop.body, e, bind_tc_ok]; rfl) fun r hr => ?_
  · simp only [late.Late.values_loop.body, e, plumb]
    refine spec_bind (value_word hy (k := i) (by omega)) fun a ha => ?_
    refine spec_bind (shift_of_spec _ st.pub (by simpa using hh) i (by omega)) fun b hb => ?_
    refine spec_bind (Pₘ := fun z => Word z (st.one * st.pub.shift i.val)) ?_ fun z hz => ?_
    · unfold late.Late.constant Late.one Late.least
      split
      · exact (spec_ok _).2 (by rw [if_pos (by simp [← hp, *]), one_mul]; exact hb)
      · exact (spec_ok _).2 (by rw [if_neg (by simp only [← hp, decide_eq_true_eq]; scalar_tac), zero_mul]; exact fp_zero)
    refine spec_bind (fp_add ha hz) fun m hm => ?_
    exact spec_bind (secret_push _ v m hv) fun v' hv' => (spec_ok _).2 ⟨_, m, rfl, hv', hm⟩
  · exact (spec_ok _).2 ⟨_, rfl, by simpa [c] using hr⟩
omit X in theorem sizes_eq {C} (h : ComIs s.committee C) : ∃ t n, late.Late.sizes s = ok (t, n) ∧ t.val = C.T ∧ n.val = C.N :=
  ⟨UScalar.cast .Usize s.committee.threshold, s.committee.keys.len, by simp only [late.Late.sizes, Std.lift, bind_tc_ok], by rw [← h.1]; scalar_tac,
    by rw [Committee.N, ← h.2.2]; simp [owned]⟩
/-- The form of a summed field in the common part, for any number of sane forms. -/
theorem common_summed {f : moulin_mpc.wire.Field} {p ps} (h : PartiesAre p ps) {fs : List Form}
    (hf : fieldOf f = plain .summed fs .signers .signers) (hl : fs.length ≤ 2 ^ 20) (sane : ∀ v ∈ fs, v.Sane) :
    moulin_mpc.wire.Field.common_in f p ⦃ e => formsOf e.val = fs.map (·.summed ps.signers.length) ⦄ := by
  have e1 : formsOf f.entry.val = fs := congrArg Field.entry hf
  have e2 : sideOf f.from = .signers := congrArg Field.src hf
  have e3 : f.route = .Summed := by
    have := congrArg Field.route hf
    cases hr : f.route <;> simp [fieldOf, plain, hr] at this ⊢
  have hl' : f.entry.val.length ≤ 2 ^ 20 := by rw [← e1] at hl; simpa [formsOf] using hl
  unfold moulin_mpc.wire.Field.common_in
  refine spec_bind (places_spec h _) fun _ _ => ?_
  simp only [e3]
  unfold moulin_mpc.wire.Field.common_in_loop1
  refine spec_mono (append_loop (formsOf ·.val) (fun i => [(formOf f.entry.val[i]!).summed (ps.places (sideOf f.from)).length])
    1 (fun _ => True) _ (by simp) trivial (fun _ _ _ => le_rfl)
    (fun i it it' t _ hi e _ _ c => ?_) fun it it' t e => by
      simp only [moulin_mpc.wire.Field.common_in_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => ?_
  · have hi : i.val < f.entry.val.length := by simpa using hi
    simp only [moulin_mpc.wire.Field.common_in_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ hi]
    refine spec_bind (size_spec h _) fun n hn => spec_bind (summed_spec (sane _ ?_) (hn ▸ h.fine.places _)) fun x hx => ?_
    · rw [← e1]; simp only [formsOf, List.mem_map]; exact ⟨_, by simp [hi], rfl⟩
    refine spec_bind (push_form x (by simp [formsOf] at c ⊢; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, trivial, ?_⟩
    rw [hr, hx, hn]
  · rw [hr.2, ← e1, e2]
    simpa [formsOf, List.flatMap_singleton', ← List.map_eq_flatMap, Function.comp_def, Parties.places] using
      flatMap_range f.entry.val fun v => [(formOf v).summed ps.signers.length]
omit X in theorem summed_sane {f : Form} (h : f.Sane ∧ f.bits ≤ 38) {n} (hn : n ≤ 128) : (f.summed n).Sane := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have : Nat.clog 2 n ≤ 7 := (Nat.clog_le_iff_le_pow (by norm_num)).2 hn
  refine ⟨h1, ?_, ?_, fun m => ?_⟩ <;> simp only [Form.summed] at *
  · omega
  · split <;> omega
  · simpa [m] using h4 m
theorem receive_uploads_spec (hU : Lawful U) (h : LateIs U s st) (hr : st.round = 24 ∨ st.round = 26) (y : Slice U8) (n : Usize) (hn : n.val < 2 ^ 40) :
    let fs := (ofUploaders st.round).map (·.summed st.com.T)
    late.Late.receive_uploads s y n ⦃ r => Gives (fun v st' => formsOf v.val = fs ∧ ChannelIs r.2.channel st'.ch ∧
      r.2 = { s with channel := r.2.channel }) r.1 (st.takeSums calls (fs ++ if st.round = 26 then [.mod Moulin.P 1024] else []) n.val (bytes y.val)) ⦄ := by
  intro fs
  obtain ⟨w, -, -, -, hF⟩ := hU
  obtain ⟨hc, hp, hN, -⟩ := h.channel
  obtain ⟨-, hcom, ⟨-, v2, v3, -⟩, -⟩ := h.held
  obtain ⟨t, N, es, ht, hN'⟩ := sizes_eq hcom
  obtain ⟨u1, -, u3⟩ := uploads_sane st.round
  have hround := h.round.1
  set all := fs ++ if st.round = 26 then [.mod Moulin.P 1024] else [] with hall
  have sane : ∀ v ∈ all, v.Sane := fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hv
      exact summed_sane (u3 f hf) (by omega)
    · split at hv
      · rw [List.mem_singleton.1 hv]; exact (sane_small (by norm_num)).2
      · cases hv
  have al : all.length ≤ 1398 := by
    simp only [hall, fs, List.length_append, List.length_map]; split <;> simp <;> omega
  have short : len all ≤ 2 ^ 44 := (sane_len sane).trans (by omega)
  unfold late.Late.receive_uploads
  simp only [es, plumb]
  refine spec_bind (of_uploaders_spec hF s.round) fun o ho => ?_
  rw [hround, if_pos hr] at ho
  obtain ⟨f, rfl, hf⟩ := Option.map_eq_some_iff.1 ho
  simp only [plumb, asks]
  refine spec_bind (first_spec t (by omega)) fun p hp' => ?_
  refine spec_bind (common_summed hp'.1 hf (by omega) fun v hv => (u3 v hv).1) fun sums hsums => ?_
  have hs : formsOf sums.val = fs := by simpa [first, ht, fs] using hsums
  refine spec_bind (Pₘ := fun c => c.val = sums.val) ?_ fun c hcl => ?_
  · exact spec_mono (alloc.slice.Slice.to_vec_spec _ sums.slice fun x _ => vclone x) fun r hr => by rw [← vec_slice, ← hr]; rfl
  refine spec_bind (of_all_spec s.round (first N.val)) fun fl hfl => ?_
  refine spec_bind (Pₘ := fun c => formsOf c.val = all) ?_ fun c1 hc1 => ?_
  · unfold late.Late.receive_uploads_loop
    refine spec_mono (run_loop _ (fun k (v : alloc.vec.Vec moulin_core.pack.Vector) =>
      formsOf v.val = fs ++ ((ofAll st.round).take k).flatMap (·.common (first N.val))) id (by simp) (by simp [hcl, hs])
      (fun i it it' v _ h2 e hv => ?_) fun it it' v e => by simp only [late.Late.receive_uploads_loop.body, e, bind_tc_ok]; rfl) ?_
    · have hi : i.val < fl.val.length := by simpa using h2
      have sz := hfl.size
      rw [hround] at hfl sz
      have r26 : st.round = 26 := hr.resolve_left fun r => by rw [r] at sz; change _ = 0 at sz; omega
      have i0 : i.val = 0 := by rw [r26] at sz; change _ = 1 at sz; omega
      have fe := hfl.get hi
      simp only [late.Late.receive_uploads_loop.body, e, plumb, vec_at _ hi]
      refine spec_bind (first_spec N (by omega)) fun p hp'' => ?_
      have fe' : fieldOf fl.val[i.val]! = Field.values 1024 := by
        rw [getElem!_pos fl.val i.val hi, fe]; simp [i0, r26, ofAll]
      refine spec_bind (common_in_spec hp''.1 (fe' ▸ hfl.fine _ (by simp [r26, ofAll]))) fun x hx => ?_
      rw [fe'] at hx
      refine spec_bind (extend_forms (by simp [hv, hx, i0, fs, Field.common, Field.values]; omega)) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp [hv', hv, hx, i0, r26, ofAll]
    · rintro r ⟨_, hv, rfl⟩
      have sz := hfl.size
      rw [hround] at sz
      rw [show fl.len.val = (ofAll st.round).length by simpa using sz, List.take_length] at hv
      refine hv.trans ?_
      rw [hall]
      rcases hr with r | r <;> simp [r, ofAll, Field.common, Field.values, Form.summed, Form.mod]
  have fine : ∀ v ∈ formsOf c1.deref.val, v.Fine := fun v hv => sane_fine w (sane v (by simpa [hc1] using hv))
  refine spec_bind (len_ok w fine (by simp [hc1]; omega)) fun cut hcut => ?_
  have hcut : cut.val = len all := by simpa [hc1] using hcut
  simp only [core.convert.IntoFrom.into, error.Abort.Insts.CoreConvertFromAbort.from, plumb]
  refine spec_bind (Usize.add_spec (by rw [w]; omega)) fun e he => ?_
  refine spec_bind (Pₘ := fun b => b = true ↔ (bytes y.val).length = len all + n.val ∧ Fits all ((bytes y.val).take (len all))) ?_ fun b hb => ?_
  · split
    · have yl : y.val.length = len all + n.val := by scalar_tac
      step as ⟨z, hz⟩
      refine spec_mono (fits_spec fine (by simp [hc1]; rw [w]; omega) z) fun b hb => ?_
      rw [hb]; simp [hc1, hz, yl, hcut, bytes_take]
    · exact (spec_ok _).2 ⟨nofun, fun c => absurd c.1 (by simp; scalar_tac)⟩
  unfold error.check Late.takeSums test
  cases b
  · rw [if_neg (by simp), if_neg (by simpa using hb)]
    simp only [plumb, branch_err, residual_err]
    exact (spec_ok _).2 rfl
  · have yes := hb.1 rfl
    rw [if_pos rfl, if_pos yes]
    simp only [plumb, branch_ok]
    have yl : y.val.length = len all + n.val := by simpa using yes.1
    step as ⟨z, hz⟩
    have lab : bytes moulin_mpc.labels.VIEW.val = purpose "view" := by unfold moulin_mpc.labels.VIEW; exact ascii_lit _ _
    refine spec_bind (answers.hash _ _) fun d hd => (spec_ok _).2 ⟨hs, ?_, rfl⟩
    refine ⟨hc.parties, hc.fine, hc.place, hc.sid, ?_, hc.party, hc.next, hc.task, hc.listed, hc.crs, hc.kind, hc.keys⟩
    rw [hd, lab]
    simp [Calls.digest, parts, hc.dg, hz, hcut, bytes_take]
end Refine.GraupelKeygen
