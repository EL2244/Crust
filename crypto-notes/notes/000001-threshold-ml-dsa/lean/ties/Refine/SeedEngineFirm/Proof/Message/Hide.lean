import Refine.SeedEngineFirm.Proof.Message.Plain
/-! # Terms under words and covers -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors Gather Terms
variable {r : run.Run} {y : Party} {x : Member} {P : Plan} {m c : ℕ} {ring : Batch.Ring}

/-- The vectors w of the code hold the words ws of the places of round n. Those modulo 2^n have 32 bits. -/
def _root_.Refine.SeedEngineFirm.Proof.HoldWords (P : Plan) (n : ℕ) (w : List store.Data) (ws : List Vec) : Prop :=
  ∀ i < (worded P n).length, ∃ h : i < w.length, IsVec (deg P) (deg P) (askRing (asks P n)[i]!) (asks P n)[i]!.count.val w[i] ws[i]! ∧
    ws[i]!.There ∧ ∀ k l, ws[i]! = .two k l → k = 32
theorem word_at {n i a : ℕ} {w ws} (H : HoldWords P n w ws) (h1 : 1 ≤ n) (hi : i < (loads P n).length) {z} (hz : IsLoad z (loads P n)[i]!)
    (e : (loads P n)[i]!.word = some a) : ∃ h : a < w.length, IsVec (deg P) (deg P) (unitRing (classOf (loads P n)[i]!.ring)) (loads P n)[i]!.count
      w[a] ws[a]! ∧ ws[a]!.There ∧ ∀ k l, ws[a]! = .two k l → k = 32 := by
  obtain ⟨lt, ea⟩ := worded_at h1 hi e
  obtain ⟨h, v, t⟩ := H a lt
  refine ⟨h, ?_, t⟩
  rw [asks, getElem!_pos _ a (by rw [List.length_append]; omega), List.getElem_append_left lt, ← getElem!_pos (worded P n) a lt, ea] at v
  have b : (loads P n)[i]!.count ≤ Usize.max := (fields hz).2.2.2.1 ▸ by scalar_tac
  generalize (loads P n)[i]! = l at v b
  rw [show (askFor l.ring l.count l.slots).count.val = l.count from usize_mk_val _ b] at v
  rwa [show askRing (askFor l.ring l.count l.slots) = unitRing (classOf l.ring) by unfold askFor askRing; cases l.ring <;> rfl] at v

theorem read_elL {n k : ℕ} (le : n ≤ k) (a : Array U64 256#usize) : readAt (genL n) (elL k a) = elL n a := by
  rw [← down_eq le, elL, along_map, down_gen, elL]
theorem less_zero {R : Type} [CommRing R] (w : R) (l : List R) {n : ℕ} (h : l.length = n) :
    List.zipWith (fun a b => w * (a - b)) l (List.replicate n 0) = l.map (w * ·) :=
  List.ext_getElem (by simp [h]) fun i _ _ => by simp

theorem add_words_spec (W : Words64) (B : Below) (h : FirmOk y.plan) (R : Core r y) (hz : Powers y.plan r.z.val) {z l} (hl : IsLoad z l) {p : ℕ}
    (hp : p < y.plan.steps.val.length) (e : l.carry = .plain p) (er : l.ring = (step y.plan p).ring) (es : l.senders = (step y.plan p).senders.val)
    (nb : l.ring ≠ .Bit) (nz : ∀ n, l.ring ≠ .Z n) {d u} (hd : IsVec (deg y.plan) (deg y.plan) (unitRing (classOf l.ring))
      (wordCount (deg y.plan) l.ring (step y.plan p).count.val) d u) (t : u.There) (two : ∀ k s, u = .two k s → k = 32) {part v}
    (hv : IsPart l.ring (step y.plan p).count.val part v) : run.firm.Run.add_words r z part d ⦃ r' part' => Frame r r' ∧ Core r' y ∧
      IsPart l.ring (step y.plan p).count.val part' (v.add ((narrowed l.ring (wholeOf (deg y.plan) l.ring (step y.plan p).count.val u)).scale
        (weightsAt y.plan.terms l.senders y.me 0))) ⦄ := by
  obtain ⟨f1, f2, f3, -⟩ := fields hl
  have hc := (h.toFramed.sized hp).count
  have pad := er ▸ padded h hp
  unfold run.firm.Run.add_words
  step with core_weight W h.toFramed R z.senders 0#usize (by rw [f3, es]; exact Gather.senders_lt h.toFramed hp) h.toFramed.slots_bounds.1
    as ⟨w, r1, hw, R1, g1⟩
  rw [f3] at hw
  have fr : Frame r r1 := by rw [g1]; rfl
  rw [e] at f1
  cases ec : z.carry <;> rw [ec] at f1 <;> cases f1
  rename_i q
  simp only [show r1.plan = y.plan from R1.fixed.1]
  refine spec_bind (Pₘ := (· = (r1, (step y.plan q.val).count))) (spec_bind (step_at q hp) fun s es => (spec_ok _).2 (by rw [es])) ?_
  rintro _ rfl
  simp only [Std.uncurry_apply_pair, show r1.plan = y.plan from R1.fixed.1, f2]
  have dvd : (step y.plan q.val).count.val * 256 / deg y.plan = 256 / deg y.plan * (step y.plan q.val).count.val := by
    rcases h.toFramed.degree with d | d | d <;> rw [d] <;> omega
  refine spec_bind ((B.wholes W).1 y.plan.terms l.ring _ d u h.terms hc t ?_ two) fun wh hwh => ?_
  · rcases pad with (d | d | d | d) | (d | d) | ⟨n, d | d, -⟩ <;> rw [d] at hd ⊢ <;>
      first | exact (nb d).elim | exact (nz _ d).elim | exact hd | (rw [wordCount, dvd] at hd; exact hd)
  have fin {u'} {a : Result terms.Part} (ha : a ⦃ o => IsPart l.ring (step y.plan q.val).count.val o u' ⦄) : (do
      let a ← a; let b ← terms.Part.join part a; ok (r1, b) : Result (run.Run × terms.Part)) ⦃ r' part' => Frame r r' ∧ Core r' y ∧
        IsPart l.ring (step y.plan q.val).count.val part' (v.add u') ⦄ :=
    spec_bind ha fun a ha => spec_bind (join_spec (by rcases pad with (d | d | d | d) | (d | d) | ⟨n, d | d, -⟩ <;> simp [d]) hv ha)
      fun b hb => (spec_ok _).2 ⟨fr, R1, hb⟩
  have weigh {k u'} (hr : l.ring = .Residue ∨ l.ring = .K ∨ l.ring = .F) (hw' : IsVec (deg y.plan) k l.ring (step y.plan q.val).count.val wh u')
      (t : u'.There) := fin (weighed_eq (.inr hr) wh .None w ▸ weigh_spec W (m' := 0) (n' := 0) (b := weightsAt y.plan.terms l.senders y.me 0) hr hc
        hw' t (isVec_none.2 rfl) (.inl ⟨rfl, rfl⟩) w.k w.residue hw.k hw.residue)
  rcases pad with (d | d | d | d) | (d | d) | ⟨n, d | d, n32⟩ <;> simp only [d] at hd hwh fin weigh ⊢
  · exact (nb d).elim
  · rw [if_neg (by simp)] at hwh
    exact weigh (by simp) (hwh ▸ hd) t
  · rw [if_pos (by simp)] at hwh
    exact weigh (by simp) hwh nofun
  · rw [if_pos (by simp)] at hwh
    exact weigh (by simp) hwh nofun
  · rw [if_neg (by simp)] at hwh
    obtain ⟨a, rfl, rfl, la, ra⟩ := IsVec.ten (hwh ▸ hd) t
    replace la : a.val.length = (step y.plan q.val).count.val := la
    refine fin ?_
    simp only [terms.weighed, ringEq_eq, bind_tc_ok, decide_true, if_true]
    refine spec_mono (Dots.weighShort_spec W hw.short a (la ▸ hc) ra (mask := .None) rfl) ?_
    rintro _ ⟨o, rfl, ro, eo⟩
    rw [less_zero _ _ (List.length_map _)] at eo
    exact ⟨by simpa [la] using congrArg List.length eo, ro, congrArg Vec.ten eo.symm⟩
  · rw [if_pos (by simp)] at hwh
    obtain ⟨a, rfl, ea, la, ra⟩ := IsVec.p26 hwh nofun
    refine fin ?_
    simp only [terms.weighed, ringEq_eq, bind_tc_ok, decide_true, if_true, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
    refine spec_mono (Dots.weighWhole_spec W hw.short a (la ▸ hc) ra (mask := .None) rfl) ?_
    rintro _ ⟨o, rfl, ro, lo, eo⟩
    rw [less_zero _ _ (show (elsP a.val).length = _ from List.length_map _), la] at eo
    exact ⟨la ▸ lo, ro, by rw [eo, narrowed, show wholeOf (deg y.plan) _ _ _ = _ from ea]; exacts [rfl, nofun, nofun]⟩
  · exact (nz _ d).elim
  · rw [if_pos (by simp)] at hwh
    obtain ⟨a, rfl, ea, -, la, -⟩ := IsVec.lam (n := 32#usize) hwh nofun
    obtain ⟨n1, n2⟩ := RingOk.bits (.inr (d ▸ er ▸ (h.toFramed.sized hp).ring))
    obtain ⟨-, -, -, -, -, bits⟩ := wide_step h.toFramed hp (.inr (er ▸ d))
    rw [Powers, ← bits n (er ▸ d), if_neg (by omega), ← (frame_z fr).1] at hz
    refine spec_bind (dataL_spec _) fun s es => ?_
    replace es : s.val = a.val := es
    simp only [lift, bind_tc_ok]
    refine spec_bind ((((inLam_holds W n n1 (by omega)).2.2.2 _ _ R.fixed.2.2.2.2).2 _ (by rwa [deref_val])).1 _) fun k hk => fin ?_
    refine spec_mono ((weighedWide_holds W).2 n s _ k n1 n2 (es ▸ la ▸ hc) (.inl rfl)) fun o ho => ?_
    rw [es, la, hk.2, elG, intoL_along h.toFramed.degree n1] at ho
    have ls : (Vec.two (32#usize).val (a.val.map (elL (32#usize).val))).ls n.val = a.val.map (elL n.val) :=
      List.map_map.trans (List.map_congr_left fun y _ => read_elL n32 y)
    rw [narrowed, show wholeOf (deg y.plan) _ _ _ = _ from ea, ls]
    convert ho using 1
    refine congrArg (Vec.two n.val) (List.ext_getElem (by simp) fun i _ _ => ?_)
    rw [List.getElem_map, List.getElem_map, List.getElem_mapIdx, show (List.map (elL n.val) (Std.Array.empty lam.Lam).to_slice.val).getD i 0 = 0 from rfl,
      sub_zero]
    exact congrArg (· * _) (hw.ring _ n1 (by omega)).symm

/-! ## What a term reads -/
/-- The stars of all packed places of the next round were kept last. -/
def Starred (y : Party) : Prop := ∃ S Q, y.mem.stars = S ++ starsOf y Q ∧ (∀ q ∈ Q, q < y.plan.steps.val.length) ∧
  ∀ p ∈ places y.plan (y.done + 1), (step y.plan p).packed.isSome → p ∈ Q
theorem star_ring (h : FirmOk P) {p : ℕ} (hp : p < P.steps.val.length) {a} (ha : a ∈ (step P p).form.bind (·.star)) :
    ∃ n k, (step P p).ring = .Z n ∧ IsWire P a.2.val (.Z n) (256 * k) ∧ IsWire P a.1.val (.Z n) (k * (step P p).count.val) := by
  obtain ⟨f, ef, es⟩ := Option.bind_eq_some_iff.1 ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hf, -⟩ := h.steps p hp
  obtain ⟨k, w2, ⟨⟨n, e⟩, -, w1⟩ | ⟨e, -⟩⟩ := (hf f ef).1.1 a es
  · exact ⟨n, k, e, e ▸ w2, e ▸ w1⟩
  · rcases padded h hp with (d | d | d | d) | (d | d) | ⟨n, d | d, -⟩ <;> simp [d] at e
theorem last_star (h : FirmOk y.plan) (K : Starred y) {p : ℕ} (hp : p < y.plan.steps.val.length)
    (pk : (∃ n, (step y.plan p).ring = .Z n) → p ∈ places y.plan (y.done + 1) ∧ (step y.plan p).packed.isSome) :
    ∀ a ∈ (step y.plan p).form.bind (·.star), ∀ e ∈ (y.mem.stars.filter (·.1 = (a.1.val, a.2.val))).getLast?,
      e.2 = starred (step y.plan p).ring (step y.plan p).count.val (y.mem.points a.1.val) (y.mem.points a.2.val) := by
  intro a ha e he
  obtain ⟨S, Q, eS, lt, mem⟩ := K
  obtain ⟨n, k, er, w2, w1⟩ := star_ring h hp ha
  have own : ((a.1.val, a.2.val), starred (step y.plan p).ring (step y.plan p).count.val (y.mem.points a.1.val) (y.mem.points a.2.val)) ∈
      (starsOf y Q).filter (·.1 = (a.1.val, a.2.val)) := List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p, mem p (pk ⟨n, er⟩).1 (pk ⟨n, er⟩).2, by
        simp [keptStar, er, Option.mem_def.1 ha]⟩, by simp⟩
  rw [eS, List.filter_append, List.getLast?_append_of_ne_nil _ (List.ne_nil_of_mem own)] at he
  obtain ⟨e1, e2⟩ := List.mem_filter.1 (List.mem_of_getLast? he)
  obtain ⟨q, hq, e1⟩ := List.mem_flatMap.1 e1
  unfold keptStar at e1
  split at e1
  swap; · cases e1
  rename_i b _ hb
  obtain rfl := List.mem_singleton.1 e1
  obtain ⟨b1, b2⟩ := Prod.mk.inj (of_decide_eq_true e2)
  obtain ⟨n', k', er', v2, v1⟩ := star_ring h (lt q hq) hb
  rw [b1] at v1
  rw [b2] at v2
  obtain rfl : n' = n := by have := v2.2.1.symm.trans w2.2.1; cases this; rfl
  obtain rfl : k' = k := by have := v2.2.2.symm.trans w2.2.2; omega
  have pos := (h.nodes _ w2.1).2.1
  rw [w2.2.2] at pos
  have := Nat.eq_of_mul_eq_mul_left (by omega) (v1.2.2.symm.trans w1.2.2)
  rw [b1, b2, er, er', this]
theorem mask_there (h : FirmOk y.plan) (hd : y.done < rounds y.plan) (M : Masked y) {p : ℕ} (hp : p ∈ places y.plan (y.done + 1))
    (k : ∀ j, (step y.plan p).kind ≠ .Input j) : ∀ a ∈ (step y.plan p).mask, (y.mem.points a.val).There := by
  have lt := ((h.toFramed.mem_places (by omega) hd).1 hp).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o⟩ := h.steps p lt
  cases e : (step y.plan p).kind <;> simp only [e] at o
  · exact (k _ e).elim
  · rw [o.2.2.2.2.1]; nofun
  · exact M p hp e
  · rw [o.1.1]; nofun
  · exact ((h.places _ (step_eq lt ▸ List.getElem_mem lt)).2.2.1 _ e).elim
  · rw [o.2.2.1]; nofun
  · exact (no_cut h lt _ e).elim
theorem readable (h : FirmOk y.plan) (hd : y.done < rounds y.plan) (me : y.me ∈ allTargets y.plan) (M : Masked y) (K : Starred y)
    (need : ∀ p ∈ places y.plan (y.done + 1), Sends (step y.plan p) y.me → ∀ f ∈ (step y.plan p).form,
      ∀ a ∈ reads f ++ dotWires (step y.plan p) ++ nats (step y.plan p).parts.val, (y.mem.points a).There)
    {l : Load} (hl : l ∈ loads y.plan (y.done + 1)) (hi : InPoints y.plan l) (sd : l.senders.testBit y.me) :
    ∀ e ∈ l.places y.plan, Readable y.mem (step y.plan e.1) := by
  have key {p : ℕ} (hp : p ∈ places y.plan (y.done + 1)) (s : Sends (step y.plan p) y.me) (f : (step y.plan p).form.isSome)
      (k : (step y.plan p).kind = .Kept ∨ (step y.plan p).kind = .Open) (z : (∃ n, (step y.plan p).ring = .Z n) → (step y.plan p).packed.isSome) :
      Readable y.mem (step y.plan p) := by
    obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 f
    exact ⟨sendable (mask_there h hd M hp fun j e => by simp [e] at k) f (need p hp s),
      fun a ha => need p hp s g eg _ (List.mem_append_right _ (List.mem_map_of_mem ha)),
      last_star h K ((h.toFramed.mem_places (by omega) hd).1 hp).1 fun c => ⟨hp, z c⟩⟩
  intro e he
  rcases mem_loads hl with c | ⟨p, hp, w, rfl⟩
  · obtain ⟨s, _, B, -, mem⟩ := bundle_is h (by omega) hd c
    rw [Load.places, B.carry] at he
    obtain ⟨lt, -, pk, -⟩ := B.places e he
    have pk : (step y.plan e.1).packed.isSome := by cases d : (step y.plan e.1).packed <;> simp_all
    obtain ⟨a, b, k⟩ := sends_packed h me lt pk
    exact key (mem e he) a b k fun _ => pk
  · obtain ⟨p1, lt, p3⟩ := mem_unpacked h (by omega) hd hp
    have S := single_is (w := w) lt p3
    obtain rfl : e = (p, _, 0) := List.mem_singleton.1 (S.places ▸ he)
    have sd : Sends (step y.plan p) y.me := by rw [Sends, ← S.senders]; exact sd
    rcases hi with c | ⟨q, c⟩ | ⟨⟨q, c⟩, run, b⟩
    · exact (S.unpacked c).elim
    · have nl : ¬ IsList (step y.plan p) := fun d => by rw [(single_list d).1] at c; cases c
      have bare : IsBare y.plan p := by
        by_contra d
        cases run : y.plan.run
        · rw [(single_batch nl d run).1] at c; cases c
        · rw [(single_run nl d run).1] at c; cases c
      cases run : y.plan.run
      · exact ((h.batch run).alone.2.1 p bare).elim
      obtain ⟨-, k, q, -, -, -, -, g, f⟩ := (h.online run).bare p bare
      exact key p1 sd (by simp [f]) (.inr k) fun ⟨n, d⟩ => by simp [q] at d
    · have k := ((h.online run).places p lt).1.1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o⟩ := h.steps p lt
      rw [S.ring] at b
      refine key p1 sd (Option.isSome_iff_ne_none.2 fun f => ?_) k fun ⟨n, d⟩ => by simp [b] at d
      rcases k with k | k <;> simp only [k] at o <;> exact o.2 f b

/-! ## The term -/
theorem factor_one (h : Degree m) (cl : firm.pads.Class) : IsFactor m cl 1#u32 1 := by
  cases cl
  exacts [isE_one h, Residue.isQ_one, isS_one, Residue.isQ_one, Residue.isQ_one]
theorem put_term_spec (W : Words64) (B : Below) (h : FirmOk x.plan) (R : Core r x.toParty) {s} (e : r.firm = some s) (ec : s.crew = x.crew)
    (hc : ∀ c ∈ x.crew, Manned x.plan.terms c ∧ x.plan.run = false) (n : Usize) (hn : n.val = x.done + 1) (hd : x.done < rounds x.plan)
    {i : ℕ} (hi : i < (loads x.plan (x.done + 1)).length) {z l} (el : (loads x.plan (x.done + 1))[i]! = l) (hz : IsLoad z l)
    (kind : l.Packed ∨ l.Plain ∧ x.plan.run ∧ l.ring = .Bit) (read : ∀ e ∈ l.places x.plan, Readable x.mem (step x.plan e.1))
    (words : Slice store.Data) {ws} (H : HoldWords x.plan (x.done + 1) words.val ws) (cover : Slice U64) {o}
    (C : Covered x.toParty x.crew (loads x.plan (x.done + 1)) o) (hcover : cover.val = wideOf o[i]!) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 59) : let b := putPoints (deg x.plan) l.ring (x.hidden ws (loads x.plan (x.done + 1)) i)
    run.firm.Run.put_term r n z words cover out ⦃ o => bytes o.val = bytes out.val ++ b ∧ b.length = l.bytes ⦄ := by
  intro b
  have mem : l ∈ loads x.plan (x.done + 1) := by rw [← el, getElem!_pos _ i hi]; exact List.getElem_mem hi
  have me := R.me_lt h.toFramed
  have em : r.me.val = x.me := R.fixed.2.1
  have word {a} (e : l.word = some a) := word_at H (by omega) hi (el ▸ hz) (el ▸ e)
  simp only [el] at word
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fields hz
  obtain ⟨V1, V2, V3, -⟩ := (B.vectors W _ h.carried (x.done + 1) (by omega) hd).1 z l mem hz (kind.imp_right .inr)
  have ring : (LaneRing l.ring ∨ l.Packed ∧ ∃ k, l.ring = .Z k ∧ 1 ≤ k.val) ∧ l.count < cap := by
    rcases kind with c | ⟨c, run, d⟩
    · obtain ⟨_, most, B⟩ := packed_is (spaced h.laid) (by omega) hd mem c
      have := upto_le (a := most) (m := deg x.plan) (by have := h.toFramed.deg_bounds; omega)
      refine ⟨B.ring.imp_right fun ⟨k, a, b, _⟩ => ⟨c, k, a, b⟩, lt_of_le_of_lt ?_ B.full.2⟩
      rw [B.count]
      rcases B.ring with (d | d | d) | ⟨k, d, -⟩ <;> rw [d] <;> first | exact this | exact le_rfl
    · obtain ⟨p, -, -, e1, -, e2, -⟩ := plain_is (spaced h.laid) (by omega) hd mem c run d
      exact ⟨.inl (.inl d), e1 ▸ (upto_le (by have := h.toFramed.deg_bounds; omega)).trans_lt e2⟩
  unfold run.firm.Run.put_term
  rw [show r.plan = x.plan from R.fixed.1]
  refine spec_bind (V1 r.store x.mem r.me R.store (em ▸ me) (kind.imp_right (·.1)) read) fun d hd' => ?_
  rw [em] at hd'
  rw [ne_of_eq _ (class_eq _ _), bind_tc_ok]
  refine spec_bind (Pₘ := fun (u : Option Usize × store.Data) => u.1 = z.word ∧
    IsPoints (deg x.plan) l.ring l.count u.2 (x.hidden ws (loads x.plan (x.done + 1)) i)) ?_ ?_
  swap
  · rintro ⟨_, u⟩ ⟨rfl, hu⟩
    exact V3 u _ out hu ho
  unfold Member.hidden
  simp only [el, ← f5]
  rcases ring.1 with lane | ⟨pk, k, er, k1⟩
  · rw [if_pos (by rw [f6]; rcases lane with d | d | d <;> simp [d, classAt, classOf])]
    refine spec_bind ?_ fun u hu => (spec_ok _).2 ⟨rfl, hu⟩
    unfold run.firm.Run.hide
    cases ew : z.word with
    | none =>
      simp only [state_eq e, bind_tc_ok, holds_eq, if_true, ec, Option.map_none, Option.elim_none]
      step as ⟨_, _⟩
      cases ek : x.crew with
      | none => exact (spec_ok _).2 hd'
      | some c =>
        obtain ⟨man, run⟩ := hc c ek
        have pk : l.Packed := kind.resolve_right fun d => by simp [run] at d
        rw [show r.plan = x.plan from R.fixed.1]
        refine spec_mono (V2 c r.me ⟨r.setup, n, r.g, z.ask.class⟩ d _ man (em ▸ me) pk lane f6 hd') fun u hu => ?_
        rw [hn, em, show bytes r.setup.val = x.setup from R.fixed.2.2.1, show bytes r.g.val = x.g from R.view.1] at hu
        have (a : ℕ) : coverOf x.plan c x.setup (x.done + 1) x.g l a x.me = coverOf x.plan c x.setup (x.done + 1) x.g l 0 x.me := by
          unfold coverOf coverRow
          rcases lane with d | d | d <;> simp only [d]
        rw [Option.elim_some, this]
        exact hu
    | some a =>
      obtain ⟨lt, v1, v2, -⟩ := word (a := a.val) (by rw [← f5, ew]; rfl)
      simp only [Option.map_some, Option.elim_some, show r.plan = x.plan from R.fixed.1, f6]
      refine spec_bind (Pₘ := fun b : Bool => b = true ↔ l.Plain) ?_ fun pl hpl => ?_
      · unfold Load.Plain
        rw [← f1]
        cases z.carry <;> simp [carryOf]
      refine spec_bind (Pₘ := fun f => IsFactor (deg x.plan) (classAt l.ring) f (if l.Plain then weightsAt x.plan.terms l.senders x.me 0 else 1))
        (ite_spec (fun c => ?_) fun c => (spec_ok _).2 (by rw [if_neg fun g => c (hpl.2 g)]; exact factor_one h.toFramed.degree _)) fun f hf => ?_
      · rw [if_pos (hpl.1 c), ← em, ← f3]
        exact ((B.factors x.plan.terms r.me 0#usize 0#usize z.senders h.terms (em ▸ me) (by simp)
          (f3 ▸ senders_lt h (by omega) hd mem)).2.2 0#usize h.toFramed.slots_bounds.1).2.2 _
          (by rcases lane with d | d | d <;> simp [d, classAt, classOf, classNo])
      step as ⟨u, hu⟩
      refine B.scales W _ l.ring l.count d u f _ _ _ h.terms lane ring.2 hd' ?_ hf
      rcases lane with c | c | c <;> rw [c] at v1 ⊢ <;> rw [hu] <;> exact ⟨v1, v2⟩
  · have k32 := narrow h (by omega) hd mem er
    rw [if_neg (by rw [f6, er]; simp [classAt, classOf])]
    rw [er] at hd' ⊢
    cases ew : z.word with
    | none =>
      simp only [Option.map_none, Option.elim_none]
      unfold Covered at C
      cases ek : x.crew <;> rw [ek] at C
      · obtain rfl : o = [] := C
        exact spec_bind (add_none d cover hcover) fun u hu => (spec_ok _).2 ⟨rfl, hu ▸ hd'⟩
      · have := C.2 i (C.1 ▸ hi)
        rw [el, if_pos ⟨pk, k, er⟩, er] at this
        obtain ⟨u, eu, lu, ev⟩ := this
        rw [getElem!_pos o i (C.1 ▸ hi), eu] at hcover
        replace hcover : cover.val = u.val := hcover
        refine spec_bind (add_points (by omega) hd' cover (hcover ▸ lu) fun t et => ?_) fun u hu => (spec_ok _).2 ⟨rfl, hu⟩
        rw [et, ev, hcover, Vec.add, map_readAt_self]
    | some a =>
      obtain ⟨lt, v1, v2, -⟩ := word (a := a.val) (by rw [← f5, ew]; rfl)
      rw [er] at v1
      obtain ⟨u, j, eu, ev, ⟨-, j1, -⟩, lu, -⟩ := IsVec.z (n := 32#usize) v1 v2
      simp only [Option.map_some, Option.elim_some]
      step as ⟨d1, hd1⟩
      step as ⟨t, ht⟩
      replace ht : t.val = u.val := by rw [ht, hd1, eu]; rfl
      refine spec_bind (add_points (by omega) hd' t (ht ▸ lu) fun t' et => ?_) fun u hu => (spec_ok _).2 ⟨rfl, hu⟩
      obtain ⟨S, eS⟩ := pk
      rw [et, ev, if_neg (fun ⟨_, c⟩ => by rw [eS] at c; cases c), ht, ← map_pointsZ h.toFramed.degree k1 (show k.val ≤ j from k32.trans j1)]
      simp only [Vec.scale, Vec.add, show (1 : Weights).l j = 1 from rfl, one_mul, List.map_id']

end Refine.SeedEngineFirm.Proof.Message
