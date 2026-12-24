import Refine.MoulinHelped.Proof.Channel.Draw
import Refine.MoulinHelped.Proof.Rounding.Dither
import Refine.MoulinHelped.Proof.Rounding.Sums
open Common Refine.Moulin MoulinMajority MoulinHelped
/-! # The rounding field and the answer to the audit -/
noncomputable section
namespace Refine.Helped.Audit
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {role : Role} {e : prepare.Early} {H : Here G}

theorem pack_both (a b : ℕ) (v : Vals) : MoulinHelped.pack [(false, a)] v ++ MoulinHelped.pack [(true, b)] v = MoulinHelped.pack [(false, a), (true, b)] v := by
  simp only [MoulinHelped.pack, List.append_nil, if_true, Bool.false_eq_true, if_false, skip, span, Nat.zero_add]
theorem rounders_old (t : MoulinHelped.Task G) : t.rounders ⊆ t.parties := fun _ h => t.holders_subset ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)))
theorem EarlyIs.new (h : EarlyIs X role e H) : H.l.task.receivers = ∅ := by obtain ⟨_, _, _, c⟩ := h.task.batch; rw [c]; rfl
theorem rounder_partners (h : EarlyIs X role e H) (hm : H.l.party ∈ H.l.task.rounders) : ∀ j ∈ H.l.task.rounders.erase H.l.party, j ∈ H.l.task.partners H.l.party := by
  intro j hj
  have s := h.ch.group.sound
  rw [Task.partners, if_pos (.inl (List.mem_toFinset.1 (rounders_subset s.setup s.task hm))), s.good_all.1.mem_erase_iff]
  exact ⟨(mem_erase.1 hj).1, mem_partiesOf.2 (.inl (rounders_old _ (mem_erase.1 hj).2))⟩
theorem additive_spec (h : EarlyIs X role e H) (hr : role ≠ .follower) (hn : H.l.n ≠ 0) (hm : H.l.party ∈ H.l.task.rounders) {R : Slice Usize}
    (hR : nats R.val = placesOf H.l.task (H.l.task.rounders.sort (· ≤ ·))) {w : field.Fp} {v} (hw : IsP w v) {x : Slice field.Fp} {n f}
    (hx : Tab IsP x.val n f) (hc : n ≤ 2 ^ 21) : rounding.additive (X := X.ext) e.ch R w x ⦃ y =>
      Tab IsP (show alloc.vec.Vec field.Fp from y).val n fun k => v * f k + (padOver H.l.party H.l.task.rounders H.own.streams .rounding k).1 ⦄ := by
  unfold rounding.additive
  have lx := hx.1
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO x.len rfl as ⟨z, ez, lz⟩
  erw [secret_new, bind_tc_ok]
  have first : rounding.additive_loop ⟨0#usize, x.len⟩ w x z ⦃ y => Tab IsP (show alloc.vec.Vec field.Fp from y).val n fun k => v * f k ⦄ := by
    unfold rounding.additive_loop
    refine index_loop _ (fun p (y : alloc.vec.Vec field.Fp) => y.val.length = n ∧ ∀ i (h : i < y.val.length), i < p → IsP y.val[i] (v * f i))
      _ _ _ _ (by simp) ⟨by scalar_tac, fun _ _ h => absurd h (by simp)⟩ ?_ ?_
    · rintro p it it' y hp k ⟨l, J⟩
      have hp : p.val < n := by scalar_tac
      simp only [rounding.additive_loop.body, k, bind_tc_ok]
      refine spec_bind (tab_slice x p hx hp) fun a ha => spec_bind (fpLaws.mul w a hw.1 ha.1) fun b hb => ?_
      erw [secret_deref_mut, bind_tc_ok]
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, by simp [eb, l], fun i hi h => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · subst_vars; exact ⟨hb.1, by rw [hb.2, hw.2, ha.2]⟩
      · exact J i _ (by omega)
    · rintro it it' y k ⟨l, J⟩
      simp only [rounding.additive_loop.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, fun i hi => J i hi (by scalar_tac)⟩
  refine spec_bind first fun y hy => ?_
  erw [secret_deref_mut, bind_tc_ok]
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (h.ch.pad_holds hr (h.named hn) side_p (.rounding label_round_pad rfl) (rounders_old _) hm
    (by simpa using rounder_partners X h hm) hR (z := ofP fun k => v * f k) ((tab_iff (h := false)).1 hy) hc) fun r hr => (spec_ok _).2 ?_
  exact (tab_iff (h := false)).2 hr
theorem seed_block (h : EarlyIs X role e H) (hr : role ≠ .follower) {c : ℕ} (hc : c < H.seeds.length) :
    blockAt 64 c (bytes (show alloc.vec.Vec U8 from e.seeds).val) = H.seeds[c] := by
  rw [h.seeds, if_neg hr]
  have := h.seedsSized.2
  generalize H.seeds = l at *
  induction l generalizing c with
  | nil => cases hc
  | cons a l ih =>
    have la : a.length = 64 := this a (by simp)
    cases c with
    | zero => simp [blockAt, la]
    | succ c =>
      rw [List.getElem_cons_succ, ← ih (by simpa using hc) fun s hs => this s (by simp [hs])]
      simp [blockAt, Nat.mul_succ, Nat.add_comm, ← la, List.drop_append]
theorem seeds_length (h : EarlyIs X role e H) (hr : role ≠ .follower) : (show alloc.vec.Vec U8 from e.seeds).val.length = 64 * H.seeds.length := by
  have := congrArg List.length h.seeds
  rw [if_neg hr, bytes_length, List.length_flatten, List.map_congr_left h.seedsSized.2] at this
  simpa [Nat.mul_comm] using this
/-- The field of rounded candidates. x and y hold the points of the candidates in the two fields. -/
theorem round_spec (h : EarlyIs X role e H) (hn : 2 ≤ H.l.n) (P : Plan) {l : Link G} (hl : l.task = H.l.task) {seeds : Slice U8}
    (hs : seeds.val = (show alloc.vec.Vec U8 from e.seeds).val) {x : Slice field.Fp} {y : Slice field.Fq} {nx ny : ℕ} {zx zy : Vals}
    (hx : role ≠ .follower → H.l.party ∈ H.l.task.rounders → HoldsP x.val nx zx ∧ HoldsQ y.val ny zy ∧ 2816 * H.l.task.candidates ≤ nx ∧ 2816 * H.l.task.candidates ≤ ny ∧
      ∀ k < 2816 * H.l.task.candidates, (zx k).1 = (P.nonceMask H.l.task H.l.party H.own k).1 ∧ (zy k).2 = (P.nonceMask H.l.task H.l.party H.own k).2)
    {count : Usize} (hc : count.val = H.l.task.candidates) :
    rounding.Dithers.round (X := X.ext) e.dithers e.ch e.params seeds x y count ⦃ r =>
      FieldIs l r.1 (.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 2816 * H.l.task.candidates)]) ∧ (role ≠ .follower → H.l.party ∈ H.l.task.rounders →
        bytes (show alloc.vec.Vec U8 from r.2).val = MoulinHelped.pack [(true, 2816 * H.l.task.candidates)] (P.roundingMessage H.l.task H.l.party H.own)) ⦄ := by
  unfold rounding.Dithers.round
  have hg := h.ch.group; have s := hg.sound; have co := coordinates_val; have ke := key_val
  have ca : H.l.task.candidates ≤ 64 := by have := s.attempts_le; have := s.audits_le; unfold Task.candidates; omega
  refine spec_bind (hg.rounders_spec (EarlyIs.new X h)) fun R hR => ?_
  replace hR : nats R.deref.val = placesOf H.l.task (H.l.task.rounders.sort (· ≤ ·)) := by rwa [deref_val]
  step as ⟨i, ei⟩
  rw [co, hc] at ei
  step as ⟨v, hv⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (plain_spec (l := l) (f := .toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 2816 * H.l.task.candidates)]) (hl ▸ hg) rfl rfl (hl ▸ hR)
    fun j _ => by simpa [ShapesAre, ShapeIs, entryShape, Array.make, ei] using hv) fun fd hf => ?_
  refine spec_bind (h.ch.among good_rounders.2 hR) fun b hb => ?_
  split
  swap
  · erw [empty_eq, bind_tc_ok]; refine (spec_ok _).2 ?_; exact ⟨hf, fun a c => by simp_all⟩
  obtain ⟨hr, hm⟩ : role ≠ .follower ∧ H.l.party ∈ H.l.task.rounders := by simp_all
  obtain ⟨h1, h2, n1, n2, ag⟩ := hx hr hm
  have me := h.ch.me_eq hr
  have rs : H.l.task.rounders.sort (· ≤ ·) ⊆ H.l.task.partyList := fun j a => mem_olds.2 (rounders_old _ ((mem_sort _).1 a))
  refine spec_bind (hg.weight_spec (b := false) fpLaws (sort_nodup _ _) (.inl rs) hR h.ch.member me) fun w hw =>
    spec_bind (hg.weight_spec (b := true) fqLaws (sort_nodup _ _) (.inl rs) hR h.ch.member me) fun wq hwq => ?_
  rw [sort_toFinset] at hw hwq
  step as ⟨i1, e1⟩
  rw [co, hc] at e1
  have lx := (tab_p.2 h1).1
  step as ⟨x', ex⟩
  have tx : Tab IsP x'.val (2816 * H.l.task.candidates) fun k => (P.nonceMask H.l.task H.l.party H.own k).1 := by
    rw [ex, List.slice, List.drop_zero, Nat.sub_zero, e1]; exact ((tab_p.2 h1).take n1).congr fun k hk => (ag k hk).1
  refine spec_bind (additive_spec X h hr (by omega) hm hR hw tx (by omega)) fun sh hsh => ?_
  replace hsh : Tab IsP (show alloc.vec.Vec field.Fp from sh).val (2816 * H.l.task.candidates) (P.additiveShare H.l.task H.l.party H.own) := hsh
  erw [secret_new, bind_tc_ok]
  set z : ℕ → Fq := fun n => ((flat (P.roundedShare H.l.task H.l.party H.own (n / 2816)) (n % 2816) : ℤ) : Fq) - (P.weightedMask H.l.task H.l.party H.own n).2
  have sl : H.seeds.length = H.l.task.candidates := by rw [h.seedsSized.1, if_pos hm]
  have lp : rounding.Dithers.round_loop (X := X.ext) ⟨0#usize, count⟩ e.dithers e.ch.group e.ch.me e.params seeds y wq sh (alloc.vec.Vec.new _) ⦃ o =>
      Tab IsQ (show alloc.vec.Vec field.Fq from o).val (2816 * H.l.task.candidates) z ⦄ := by
    unfold rounding.Dithers.round_loop
    refine index_loop _ (fun p (o : alloc.vec.Vec field.Fq) => Tab IsQ o.val (2816 * p) z) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
    · intro c it it' o hp k J
      rw [hc] at hp
      simp only [rounding.Dithers.round_loop.body, k, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a1, f1⟩
      step as ⟨a2, f2⟩
      step as ⟨a3, f3⟩
      rw [ke] at f1; rw [ke, f2] at f3
      refine spec_bind (block_spec seeds 64 c a1 a3 f1 f3 (by rw [hs, seeds_length X h hr]; omega)) fun sd ⟨hsd, _⟩ => ?_
      rw [hs, seed_block X h hr (by omega)] at hsd
      refine spec_bind (hg.number_spec h.ch.member me) fun no hno => spec_bind (of_spec X s
        ⟨h.session (by omega), (h.salt hn).1, h.widths⟩ sd no hno c (by omega)) fun d hd => ?_
      have ed : H.own.dither c.val = dithersOf X H.l.task.roundingRow H.l.sid H.l.ditherSalt (bytes sd.val) (H.l.task.number H.l.party) c.val := by
        show H.dith c.val = _
        rw [h.dith hn, hsd]
        simp only [List.getElem?_eq_getElem (show c.val < H.seeds.length by omega), Option.elim, dithersOf, ditherOf]
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [drawGa, after] <;>
          rw [nth, dif_pos (by omega)] <;> rfl
      step as ⟨b1, g1⟩
      step as ⟨b2, g2⟩
      step as ⟨b3, g3⟩
      rw [co] at g1; rw [co, g2] at g3
      refine spec_bind (vec_range' hsh b1 b3 2816 (by omega) (by omega)) fun xs hxs =>
        spec_bind (rounded_spec h.params hxs hd.deref fun g hg => dithers_lt X s _ _ _ _ _ hg) fun rd hrd => ?_
      step as ⟨c1, k1⟩
      step as ⟨c2, k2⟩
      step as ⟨c3, k3⟩
      rw [co] at k1; rw [co, k2] at k3
      refine spec_bind (slice_range (tab_q.2 h2) c1 c3 2816 (by omega) (by omega)) fun ys hys =>
        spec_bind (less_spec o J (by omega) hrd.deref hwq hys fun g hg => ?_) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
      simp only [z, show (2816 * c.val + g) / 2816 = c.val by omega, show (2816 * c.val + g) % 2816 = g by omega, Plan.roundedShare]
      rw [rounded_flat _ _ _ hg, ed, k1, g1, (ag _ (by omega)).2]; rfl
    · intro it it' o k J
      simp only [rounding.Dithers.round_loop.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hc ▸ J⟩
  refine spec_bind lp fun o ho => ?_
  erw [secret_deref_mut, bind_tc_ok]
  simp only [alloc.vec.Vec.deref_mut]
  refine spec_bind (h.ch.pad_holds hr (h.named (by omega)) side_q (.field label_field_pad rfl) (rounders_old _) hm
    (by simpa using rounder_partners X h hm) hR (z := ofQ z) ((tab_iff (h := true)).1 ho) (by omega)) fun r hr' => ?_
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (entry_spec side_q (z := P.roundingMessage H.l.task H.l.party H.own) (n := 2816 * H.l.task.candidates) ?_ (by scalar_tac)) fun out hout =>
    (spec_ok _).2 ⟨hf, fun _ _ => hout⟩
  rw [deref_val]
  refine HoldsIn.congr hr' fun k hk => ?_
  simp [Plan.roundingMessage, hm, cut, hk, half, z, ofQ]
  rfl

/-- The two fields of the answer to the audit follow the message m. -/
theorem answer_spec (h : EarlyIs X role e H) (hn : 3 ≤ H.l.n) (P : Plan) {l : Link G} (hl : l.task = H.l.task) (hl2 : 2 ≤ l.n) {seeds : Slice U8}
    (hs : seeds.val = (show alloc.vec.Vec U8 from e.seeds).val) {x : Slice field.Fp} {y : Slice field.Fq} {nx ny : ℕ} {zx zy : Vals}
    (hx : role ≠ .follower → H.l.party ∈ H.l.task.holders → HoldsP x.val nx zx ∧ HoldsQ y.val ny zy ∧ 2816 * H.l.task.candidates ≤ nx ∧ 2816 * H.l.task.candidates ≤ ny ∧
      ∀ k < 2816 * H.l.task.candidates, (zx k).1 = (P.nonceMask H.l.task H.l.party H.own k).1 ∧ (zy k).2 = (P.nonceMask H.l.task H.l.party H.own k).2)
    (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) (hm : m.1.val.length ≤ 8 ∧ m.2.val.length ≤ 8) :
    rounding.Audit.answer e.audit e.ch e.params seeds x y m ⦃ r => ∃ c₁ c₂, ∃ e₁ e₂ : alloc.vec.Vec U8,
      r.1.val = m.1.val ++ [c₁, c₂] ∧ r.2.val = m.2.val ++ [e₁, e₂] ∧ FieldIs l c₁ (.octets (H.l.task.rounders.sort (· ≤ ·))) ∧
      FieldIs l c₂ (.toCoordinator (H.l.task.holders.sort (· ≤ ·)) [(false, 40), (true, 40)]) ∧
      (role ≠ .follower → H.l.party ∈ H.l.task.rounders → bytes e₁.val = (H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []) ∧
      (role ≠ .follower → H.l.party ∈ H.l.task.holders →
        bytes e₂.val = MoulinHelped.pack [(false, 40), (true, 40)] (P.audit H.l.task H.l.party H.own (H.reply 3)).toCoordinator) ⦄ := by
  obtain ⟨fs, es⟩ := m
  unfold rounding.Audit.answer
  have hg := h.ch.group; have s := hg.sound; have co := coordinates_val; have ke := key_val; have r40 := rows_val
  obtain ⟨ha, au⟩ := h.audit hn
  have hK := s.audits_le; have ta := audited_tab ha; have la := ta.1
  simp only [empty_eq, bind_tc_ok, Std.lift]
  refine spec_bind (hg.rounders_spec (EarlyIs.new X h)) fun R hR => ?_
  step as ⟨i1, e1⟩
  have e1 : i1.val = 64 * H.l.task.audits := by scalar_tac
  step as ⟨v1, hv1⟩
  refine spec_bind (plain_spec (l := l) (f := .octets (H.l.task.rounders.sort (· ≤ ·))) (hl ▸ hg) rfl rfl (by rw [deref_val, hl]; exact hR)
    fun j _ => by simpa [ShapesAre, ShapeIs, entryShape, Array.make, e1, hl, show l.n ≠ 0 by omega, show l.n ≠ 1 by omega] using hv1) fun c₁ h₁ => ?_
  step as ⟨fs1, ef1⟩
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  have hW : nats e.ch.group.holders.deref.val = placesOf H.l.task (H.l.task.holders.sort (· ≤ ·)) := by rw [deref_val]; exact hg.holders
  refine spec_bind (plain_spec (l := l) (f := .toCoordinator (H.l.task.holders.sort (· ≤ ·)) [(false, 40), (true, 40)]) (hl ▸ hg) rfl rfl (hl ▸ hW)
    fun j _ => by simpa [ShapesAre, ShapeIs, entryShape, Array.make, r40] using And.intro hv2 hv3) fun c₂ h₂ => ?_
  dsimp only at hm
  refine spec_bind (alloc.vec.Vec.push_spec fs1 c₂ (by rw [ef1]; simp; scalar_tac)) fun fs2 ef2 => ?_
  have ef : fs2.val = fs.val ++ [c₁, c₂] := by simp [ef2, ef1]
  have shown : (do let b ← core.slice.Slice.is_empty seeds
                   let i2 ← if b then ok 0#usize else ok e.audit.audited.len
                   rounding.Audit.answer_loop0 ⟨0#usize, i2⟩ e.audit.audited seeds (alloc.vec.Vec.new U8)) ⦃ o =>
      role ≠ .follower → H.l.party ∈ H.l.task.rounders → bytes (show alloc.vec.Vec U8 from o).val = (H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c [] ⦄ := by
    step as ⟨b, eb⟩
    have lA : (H.l.audited.sort (· ≤ ·)).length = H.l.task.audits := by rw [au, length_sort, ha.card.1]
    have T1 : 1 ≤ H.l.task.attempts := by obtain ⟨S, key, K, c⟩ := h.task.batch; have := s.task; rw [c] at this ⊢; have := this.2.2.2.1; show 1 ≤ K.attempts; omega
    unfold rounding.Audit.answer_loop0
    split
    · rw [bind_tc_ok]
      refine index_loop _ (fun _ (o : alloc.vec.Vec U8) => True) _ _ _ _ le_rfl trivial (fun _ _ _ _ c => absurd c (by simp)) fun it it' o k _ => ?_
      simp only [rounding.Audit.answer_loop0.body, k, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun a c => ?_⟩
      have := seeds_length X h a
      rw [h.seedsSized.1, if_pos c, ← hs, Task.candidates] at this
      scalar_tac
    · have hr : role ≠ .follower := fun c => by
        have := congrArg List.length h.seeds; rw [if_pos c, ← hs, bytes_length] at this; simp_all
      have ls := seeds_length X h hr
      have sl : H.seeds.length = H.l.task.candidates := by
        have := h.seedsSized.1; split at this
        · exact this
        · rw [← hs, this] at ls; simp_all
      rw [bind_tc_ok]
      refine index_loop _ (fun p (o : alloc.vec.Vec U8) => bytes o.val = ((H.l.audited.sort (· ≤ ·)).take p).flatMap (fun c => H.seeds.getD c []) ∧
        o.val.length = 64 * p) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
      · rintro p it it' o hp k ⟨J, lo⟩
        have hp : p.val < H.l.task.audits := by scalar_tac
        have lt := audited_lt ha hp
        simp only [rounding.Audit.answer_loop0.body, k, bind_tc_ok]
        refine spec_bind (tab_vec _ p ta hp) fun c ec => ?_
        step as ⟨a1, f1⟩
        refine spec_bind (tab_vec _ p ta hp) fun c' ec' => ?_
        obtain rfl : c' = c := UScalar.eq_of_val_eq (ec'.trans ec.symm)
        have ca : H.l.task.candidates ≤ 64 := by have := s.attempts_le; unfold Task.candidates; omega
        step as ⟨a2, f2⟩
        step as ⟨a3, f3⟩
        rw [ke] at f1; rw [ke, f2] at f3
        refine spec_bind (block_spec seeds 64 c' a1 a3 f1 f3 (by rw [hs, ls]; omega)) fun sd ⟨hsd, lsd⟩ =>
          spec_bind (secret_extend _ (fun _ => rfl) o sd (by scalar_tac)) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eo]; simp; omega⟩
        rw [hs, seed_block X h hr (by omega)] at hsd
        rw [eo, bytes_append, J, hsd, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton,
          List.getD_eq_getElem _ _ (by rw [← List.getD_eq_getElem _ 0, au]; omega)]
        congr 2
        rw [← List.getD_eq_getElem _ 0, au, ec]
      · rintro it it' o k ⟨J, -⟩
        simp only [rounding.Audit.answer_loop0.body, k, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, fun _ _ => by rw [J, List.take_of_length_le (by scalar_tac)]⟩
  have next {β : Type} {go : alloc.vec.Vec U8 → Result β} {Q : β → Prop} (h : ∀ o : alloc.vec.Vec U8, (role ≠ .follower → H.l.party ∈ H.l.task.rounders →
      bytes o.val = (H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []) → go o ⦃ Q ⦄) := spec_bind shown h
  simp only [LawfulMonad.bind_assoc] at next
  refine next fun e₁ he₁ => spec_bind (h.ch.among (ls := H.l.task.holders.sort (· ≤ ·)) good_keepers.2 hW) fun b hb => ?_
  split
  swap
  · step as ⟨es1, ee1⟩
    refine spec_bind (alloc.vec.Vec.push_spec es1 _ (by rw [ee1]; simp; scalar_tac)) fun es2 ee2 => (spec_ok _).2 ?_
    exact ⟨c₁, c₂, e₁, alloc.vec.Vec.new U8, ef, by simp [ee2, ee1], h₁, h₂, he₁, fun a c => by simp_all⟩
  obtain ⟨hr, hk⟩ : role ≠ .follower ∧ H.l.party ∈ H.l.task.holders := by simp_all
  obtain ⟨h1, h2, n1, n2, ag⟩ := hx hr hk
  have tx := tab_p.2 h1; have ty := tab_q.2 h2; have lx := tx.1; have ly := ty.1; have := y.property
  have ll : e.audit.live.val.length + H.l.task.audits = H.l.task.candidates := by
    have a := congrArg List.length ha.live
    rw [nats_length, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range] at a
    have b := card_sdiff_add_card_eq_card ha.card.2
    rw [card_range, sdiff_eq_filter, ha.card.1] at b
    simp only [decide_eq_true_eq] at a; omega
  have ca : H.l.task.candidates ≤ 64 := by have := s.attempts_le; unfold Task.candidates; omega
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have e5 : i5.val = 2816 * H.l.task.candidates := by rw [e5, e4, co]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
  step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO i5 rfl as ⟨z, ez, lz⟩
  erw [secret_new, bind_tc_ok, secret_deref, bind_tc_ok]
  have lift : rounding.Audit.answer_loop1 ⟨0#usize, z.len⟩ e.params x z ⦃ u => Tab IsP (show alloc.vec.Vec field.Fp from u).val i5.val
      fun k => (zx k).1 * liftAt H.l.task.row (k % 2816) ⦄ := by
    unfold rounding.Audit.answer_loop1
    refine index_loop _ (fun p (u : alloc.vec.Vec field.Fp) => u.val.length = i5.val ∧ ∀ i (h : i < u.val.length), i < p →
      IsP u.val[i] ((zx i).1 * liftAt H.l.task.row (i % 2816))) _ _ _ _ (by simp) ⟨lz, fun _ _ h => absurd h (by simp)⟩ ?_ ?_
    · rintro p it it' u hp k ⟨lu, J⟩
      have hp : p.val < i5.val := by scalar_tac
      simp only [rounding.Audit.answer_loop1.body, k, bind_tc_ok]
      refine spec_bind (tab_slice x p tx (by omega)) fun a ha' => ?_
      step as ⟨g, eg⟩
      refine lifted_spec h.params a ha' g _ _ fun w hw => ?_
      erw [secret_deref_mut, bind_tc_ok]
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, by simp [eb, lu], fun i hi h => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · subst_vars; rwa [eg, co] at hw
      · exact J i _ (by omega)
    · rintro it it' u k ⟨lu, J⟩
      simp only [rounding.Audit.answer_loop1.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lu, fun i hi => J i hi (by scalar_tac)⟩
  refine spec_bind lift fun u hu => ?_
  erw [secret_deref, bind_tc_ok]
  have lt (k) (hk : k < H.l.task.audits) := audited_lt ha hk
  set told := (P.audit H.l.task H.l.party H.own (H.reply 3)).toCoordinator
  have inside (n) (hn : n ∈ range (2816 * H.l.task.audits)) :
      2816 * ((H.reply 3).audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816 < 2816 * H.l.task.candidates := by
    have := lt (n / 2816) (by have := mem_range.1 hn; omega); omega
  refine spec_bind (sums_spec fpLaws (by decide) ha hK hu.deref ta.deref fun k hk => by have := lt k hk; omega) fun sp hsp => ?_
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (entry_spec side_p (z := told) (n := 40) ((tab_iff (h := false)).1 (hsp.deref.congr fun g hg => ?_)) (by scalar_tac)) fun a ha1 => ?_
  · simp only [told, Plan.audit, cut, hg, if_true, half, onRow, Prod.fst_sum, Prod.fst_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [(ag _ (inside n (mem_filter.1 hn).1)).1, mul_comm, Nat.mul_add_mod, Nat.mod_mod, liftAt]; split <;> rfl
  refine spec_bind (sums_spec fqLaws (by decide) ha hK ty ta.deref fun k hk => by have := lt k hk; omega) fun sq hsq => ?_
  erw [secret_deref, bind_tc_ok]
  refine spec_bind (entry_spec side_q (z := told) (n := 40) ((tab_iff (h := true)).1 (hsq.deref.congr fun g hg => ?_)) (by scalar_tac)) fun b' hb1 => ?_
  · simp only [told, Plan.audit, cut, hg, if_true, half, onRow, Prod.snd_sum, Prod.snd_mul, one_mul]
    exact sum_congr rfl fun n hn => (ag _ (inside n (mem_filter.1 hn).1)).2
  erw [secret_deref, bind_tc_ok]
  have l1 := congrArg List.length ha1; have l2 := congrArg List.length hb1
  rw [bytes_length, Byte.pack_length] at l1 l2
  refine spec_bind (secret_extend _ (fun _ => rfl) a _ (by rw [deref_val, l1, l2]; simp [Form.size, width]; scalar_tac)) fun e₂ he₂ => ?_
  step as ⟨es1, ee1⟩
  refine spec_bind (alloc.vec.Vec.push_spec es1 _ (by rw [ee1]; simp; scalar_tac)) fun es2 ee2 => (spec_ok _).2 ?_
  refine ⟨c₁, c₂, e₁, e₂, ef, by simp [ee2, ee1], h₁, h₂, he₁, fun _ _ => ?_⟩
  rw [he₂, deref_val, bytes_append, ha1, hb1, pack_both]
end Refine.Helped.Audit
