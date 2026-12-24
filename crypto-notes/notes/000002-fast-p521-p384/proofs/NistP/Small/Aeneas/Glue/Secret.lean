import NistP.Small.Aeneas.Glue.Comb
import NistP.Small.Aeneas.Glue.Runs
/-! # public_key, sign, ecdh and ecdh_prepared -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

open Dump

def fineSecret (D : Dump) : Bool := D.form.size ≤ 72 && Seam.words D 2 ≤ 704

/-- Inputs that describe the tables t. -/
def listing (t : List (List (C.F × C.F))) (f : ℕ → List ℕ) (h : ℕ) : List ℕ :=
  if h < 100 then f h else (t.getD ((h - 100) / 2) []).map fun x => (if h % 2 = 0 then x.1 else x.2).val
theorem listing_describes (s t f) : Describes (C := C) s (listing t f) t := fun m _ => by
  constructor <;> simp only [listing] <;> rw [if_neg (by omega)]
  · simp [show (100 + 2 * m) % 2 = 0 by omega]
  · simp [show (101 + 2 * m) % 2 = 1 by omega, show (101 + 2 * m - 100) / 2 = m by omega]

theorem secret_call (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) {i} (hi : i < K.D.count) {bef k n1 no cmb} (hk : k ∈ [1, 2, 3]) (hm : ∀ x ∈ cmb, x = k)
    (e : K.D.run i = { K.D.make i bef [] cmb K.D.form.size n1 no true with keeps := ([] : List Item).flatMap K.D.cells })
    {j : Usize} (hj : j.val = K.D.place i) {m u₀} {tb : Slice U64} {a b out : Slice U8} {Z P t} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free u₀) (hb : ∀ x ∈ bef, In K m (listing t ι) x)
    (s : Begun Z (K.D.comb k).shape P t) (ht : cmb ≠ none → Tabled C K.D K.X K.split k tb.val t) (h0 : a.length = L.val ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val))
    (ho : out.length = no) {Q : List (List ℕ) → Prop} (q : ∀ v, Says C K.D.consts (listing t ι) i v → Q v) (q0 : ¬ Q []) (hu : u₀ ∈ K.D.highs i := by exact zero_high (by decide))
    (ha : cmb = none → K.D.ahead ≤ tb.length := by simp) :
    curve.Curve.run c j m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Q (status y.1 :: shown (bl y.2.2.val)) ⦄ := by
  have meets : Meets C K.D.consts (listing t ι) i := fun h => q0 (q _ (h []))
  refine spec_mono (run_of (call_items g f r hi e hj (listing t ι) hc hb (fun _ e => ?_) (.inr ⟨h0.1.trans (r.size.trans g.ok.1.2.2.1.symm), h0.2⟩) h1 ho (.inl meets) hu fun e _ => ha e)) ?_
  · cases hm _ e; exact ⟨hk, Z, P, t, s, ht (by rintro rfl; cases e), listing_describes _ _ _⟩
  · rintro y ⟨b, e, -, l, -, -, h, -⟩
    obtain ⟨_, rfl, h⟩ := h meets
    exact ⟨l, e ▸ q _ (by simpa using h)⟩

theorem flattened (x : Std.Array (Std.Array U8 L) 2#usize) (s : Slice (Std.Array U8 L)) (e : s.val = x.val) (h : L.val ≤ 72) :
    core.slice.SliceArray.as_flattened_mut s ⦃ y => y.1.length = 2 * L.val ∧ ∀ o : Slice U8, o.length = 2 * L.val →
      bl o.val = half (x.from_slice (y.2 o)) 0 ++ half (x.from_slice (y.2 o)) 1 ⦄ := by
  obtain ⟨a, b, hx⟩ : ∃ a b, x.val = [a, b] := List.length_eq_two.1 x.property
  have l : ((s.val.map (·.val)).flatten).length = 2 * L.val := by simp [e, hx]; omega
  unfold core.slice.SliceArray.as_flattened_mut core.slice.SliceArray.as_flattened
  simp only [dif_pos (show ((s.val.map (·.val)).flatten).length ≤ Usize.max by rw [l]; scalar_tac), bind_tc_ok, spec_ok]
  refine ⟨by simpa using l, fun o ho => ?_⟩
  have n : s.val.length = 2 := by simp [e, hx]
  have v : (unflatten s o).val.map (·.val) = [o.val.take L.val, o.val.drop L.val] := by
    rw [unflatten, dif_pos (by rw [n]; exact ho)]
    refine List.ext_getElem (by simp [n]) fun i h1 _ => ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [n] at h1; omega
    · simp
    · simp [List.take_of_length_le (show (o.val.drop L.val).length ≤ L.val by simp; scalar_tac)]
  have w : (x.from_slice (unflatten s o)).val = (unflatten s o).val := Array.from_slice_val _ _ (by simpa using congrArg List.length v)
  have := congrArg (List.map bl) v
  simp only [List.map_map, Function.comp_def] at this
  simp only [half, w, this]; simp [bl]

theorem Answer.refuses {d k h x y r s ok a o} (ha : a = 0 ∨ a = 2) (e : Answer C d k h x y r s ok a ([1] :: o)) : Answer C d k h x y r s ok a (refusal (2 * C.bytes)) := by
  rcases ha with rfl | rfl <;> simp only [Answer] at e ⊢ <;> split at e <;> simp_all
theorem Answer.ne {d k h x y r s ok a} : ¬ Answer C d k h x y r s ok a [] := by
  unfold Answer; split <;> (try dsimp only) <;> (try split) <;> simp [refusal]
theorem bl_length (l) : (bl l).length = l.length := by simp [bl]
theorem shown_zero (n) : shown (bl (List.replicate n 0#u8)) = .replicate n [0] := by simp [shown, bl]

variable (g : K.Good) (f : Fine K) (fs : fineSecret K.D)
include g fs in
theorem Ready.le {c : curve.Curve L} (r : Ready K c) : L.val ≤ 72 := by
  simp only [fineSecret, Bool.and_eq_true, decide_eq_true_eq] at fs; exact (r.size.trans g.ok.1.2.2.1.symm).trans_le fs.1
include g f fs

omit fs in
theorem base_spec' {c : curve.Curve L} (r : Ready K c) : curve.Curve.base c ⦃ s => if K.D.has 2 then K.D.ahead ≤ s.length else s = c.secret ⦄ := by
  unfold curve.Curve.base
  step as ⟨i, hi⟩
  rw [r.params.field]
  refine spec_bind (has_spec g i (by omega)) fun b e => ?_
  rw [hi] at e
  split
  · exact spec_mono (text_spec f) fun _ _ => by simp_all
  · exact (spec_ok _).2 (by simp_all)

theorem public_key_spec {c : curve.Curve L} (r : Made K c) w d : curve.Curve.public_key c w d ⦃ y => Answer C (bl d.val) [] [] [] [] [] [] 0 0 (pairOut C.bytes y.1) ⦄ := by
  obtain ⟨t, sc, ht⟩ := r.secret
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans r.size.symm
  unfold curve.Curve.public_key arch.drain
  rw [bind_tc_ok, r.params.field]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩
  refine spec_bind (either_spec g i (by omega) _ _) fun j hj => spec_bind (base_spec' g f r.ready) fun tb e => ?_
  refine spec_bind (base_memory g f r.params w.p) fun ⟨m, _⟩ ⟨u, hu, hc, _⟩ => ?_
  step as ⟨s, hs⟩; step as ⟨s1, _⟩; step as ⟨s2, _, h2, hback⟩
  refine spec_bind (flattened (Array.repeat 2#usize (Array.repeat L 0#u8)) _ h2 (r.ready.le g fs)) fun ⟨o, back⟩ ⟨ho, hb⟩ => ?_
  refine spec_bind (secret_call g f r.ready (i := 0) (few _ (by decide)) (k := 1) (by decide) (by split <;> simp) rfl (by rw [hj, hi, Dump.place]; split <;> simp_all [curve.PUBLIC_KEY, cNumber])
    (fun _ => values (bl d.val)) hc nofun sc (fun n => by split at n <;> simp_all) (by simp [*]) (.inl rfl) (by rw [size]; exact ho) (Q := Answer C (bl d.val) [] [] [] [] [] [] 0 0)
    (fun v h => h _ rfl (by simp [bl_length, r.size]) ⟨1, t, one_ne_zero, sc, listing_describes _ _ _, rfl⟩) Answer.ne (hu.base (by simp)) fun n => by split at n <;> simp_all) fun ⟨y, _, o⟩ ⟨l, h⟩ => ?_
  cases y with
  | Ok => step*; simpa [pairOut, status, *, hb o (l.trans ho)] using h
  | Err => step* <;> simpa [pairOut, *] using Answer.refuses (.inl rfl) h

theorem sign_spec {c : curve.Curve L} (r : Made K c) w d k h : curve.Curve.sign c w d k h ⦃ y => Answer C (bl d.val) (bl k.val) (bl h.val) [] [] [] [] 0 2 (pairOut C.bytes y.1) ⦄ := by
  obtain ⟨t, sc, ht⟩ := r.secret
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans r.size.symm
  unfold curve.Curve.sign arch.drain
  rw [bind_tc_ok]
  refine spec_bind (base_memory g f r.params w.p) fun ⟨m, _⟩ ⟨u, hu, hc, _⟩ => ?_
  refine spec_bind (pair_spec g f r.params hu hc) fun m ⟨u, u2, u100, hc⟩ => ?_
  refine spec_bind (digest_spec g f r.params hc h u100) fun m ⟨e, hc, _⟩ => ?_
  rw [r.params.field]
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
  refine spec_bind (either_spec g i (by omega) _ _) fun j hj => spec_bind (base_spec' g f r.ready) fun tb eb => ?_
  step as ⟨s, hs⟩; step as ⟨s1, hs1⟩; step as ⟨s2, _, h3, hback⟩
  refine spec_bind (flattened (Array.repeat 2#usize (Array.repeat L 0#u8)) _ h3 (r.ready.le g fs)) fun ⟨o, back⟩ ⟨ho, hb⟩ => ?_
  refine spec_bind (secret_call g f r.ready (i := 2) (few _ (by decide)) (k := 1) (by decide) (by split <;> simp) rfl (by rw [hj, hi, Dump.place]; split <;> simp_all [cNumber])
    (fun i => if i = 0 then values (bl d.val) else if i = 1 then values (bl k.val) else [slotOf m 19])
    hc (List.forall_mem_singleton.2 rfl) sc (fun n => by split at n <;> simp_all) (by simp [*]) (.inr (by simp [*])) (by rw [size]; exact ho) (Q := Answer C (bl d.val) (bl k.val) (bl h.val) [] [] [] [] 0 2)
    (fun v x => x _ _ _ rfl rfl (congrArg ([·]) e) (by simp [bl_length, r.size]) (by simp [bl_length, r.size]) (bits2int_lt C _) ⟨1, t, one_ne_zero, sc, listing_describes _ _ _, rfl⟩)
    Answer.ne u2 fun n => by split at n <;> simp_all) fun ⟨y, _, o⟩ ⟨l, h⟩ => ?_
  cases y with
  | Ok => step*; simpa [pairOut, status, *, hb o (l.trans ho)] using h
  | Err => step* <;> simpa [pairOut, *] using Answer.refuses (.inr rfl) h

omit g f fs in
open Classical in
theorem Answer.shared {d x y ok a} {P : C.Point} {v} (ha : a = 1 ∨ a = 5 ∧ ok = 1) (n : Names C x y P)
    (h : if InRange C d then ∃ u : C.F, C.EcdhSecret (beNat d) P u ∧ v = [0] :: shown (beBytes C.bytes u.val) else v = refusal C.bytes) : Answer C d [] [] x y [] [] ok a v := by
  rcases ha with rfl | ⟨rfl, rfl⟩ <;> simp only [Answer] <;> split at h
  all_goals first | (rw [if_pos ⟨‹_›, by simp, P, n⟩]; obtain ⟨u, h⟩ := h; exact ⟨P, u, n, h⟩) | (rw [if_neg fun e => ‹¬ _› e.1]; exact h)

omit g f fs in
theorem Answer.zeros {d x y ok a} {o : List U8} (ha : a = 1 ∨ a = 5) (n : ¬ ((a = 5 → ok ≠ 0) ∧ ∃ P, Names C x y P)) (e : L.val = C.bytes) (h : o = .replicate L.val 0#u8) :
    Answer C d [] [] x y [] [] ok a (status (.Err ()) :: shown (bl o)) := by
  rcases ha with rfl | rfl <;> simp only [Answer] <;> rw [if_neg fun e => n e.2, h, shown_zero, e] <;> rfl

theorem peer_point_spec (fc : fineComb K.D) {c : curve.Curve L} (r : Ready K c) (hw : c.windows.val.map (·.val) = [0, 0]) w point seed : curve.Curve.peer_point c w point seed ⦃ z => ∃ u, Lean K.D (K.D.has 3) 4 u ∧ Constant K.D z.2.p.m K.free u ∧
    match z.1 with
    | .Ok _ => ∃ P, Names C (half point 0) (half point 1) P ∧
        if K.D.has 3 then slotOf z.2.p.m 25 = beNat (half point 0) ∧ slotOf z.2.p.m 26 = beNat (half point 1) ∧ 0 < slotOf z.2.p.m 19 ∧ slotOf z.2.p.m 19 < C.p
        else ∃ Z t, Z ≠ 0 ∧ Begun Z (K.D.comb 2).shape P t ∧ Tabled C K.D K.X K.split 2 z.2.once.val t ∧ Scale K z.2.p.m Z (startOf (K.D.comb 2).shape t)
    | .Err _ => ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄ := by
  have room : Seam.words K.D 2 ≤ 704 := by simp only [fineSecret, Bool.and_eq_true, decide_eq_true_eq] at fs; exact fs.2
  unfold curve.Curve.peer_point
  step as ⟨i, hi⟩
  rw [r.params.field]
  refine spec_bind (g.named i (by omega) (by omega)) fun q e => ?_
  rw [hi] at e
  split <;> rename_i z
  · step as ⟨tb, back, htb, hback⟩
    refine spec_bind (point_words point (r.le g fs)) fun a ⟨x, y, ha, hx, hy⟩ => ?_
    step as ⟨i, hi⟩
    refine spec_bind (comb_of_spec g f fc r (i := 2) (by decide) w.p hi tb (by simpa [Slice.length, htb] using room) a ha seed nofun fun _ _ => hw) fun ⟨u, p, tb'⟩ ⟨hc, l, _, h⟩ => ?_
    rw [hx, hy] at h
    refine (spec_ok _).2 ⟨0, .off (e.1 z), hc, ?_⟩
    cases u with
    | Ok =>
      obtain ⟨bx, by', P, Z, t, aff, z0, sc, ht, s⟩ := h
      rw [if_pos rfl] at s
      exact ⟨P, ⟨bx, by', aff⟩, (if_neg (by simp [e.1 z])).mpr ⟨Z, t, z0, sc, by simpa [hback, Array.from_slice_val w.once tb' (by simpa [Slice.length, htb] using l)] using ht, s⟩⟩
    | Err => exact fun ⟨P, a, b, c⟩ => h ⟨a, b, P, c⟩
  · have t : K.D.has 3 = true := by simpa [e] using z
    step as ⟨tb, _, _, _⟩
    refine spec_bind (point_words point (r.le g fs)) fun a ⟨x, y, ha, hx, hy⟩ => ?_
    refine spec_bind (bare_spec g f r w.p tb a ha seed true) fun ⟨u, p, _⟩ ⟨hc, h⟩ => ?_
    rw [hx, hy] at h
    refine spec_bind (lean_spec f r.params hc _ (n := 4) (by unfold machine.NO_INVERT; decide)) fun m ⟨v, hv, cm, o⟩ => ?_
    rw [← t] at hv
    cases u with
    | Ok =>
      obtain ⟨l1, l2, sx, sy, -, sb, fl⟩ := h
      have lt := And.intro l1 l2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have same {i} (h : 12 ≤ i) : slotOf m i = slotOf p.m i := o.slot (.inr (by omega))
      rw [← same (by decide)] at sx sy sb fl
      step as ⟨s1, _⟩; step as ⟨s2, _⟩; step as ⟨s3, _⟩; step as ⟨s4, _, l4, _⟩; step as ⟨j, hj⟩
      refine spec_bind (run_of (run16 g f r cm (out := s4) (by simp [Slice.length, l4]) (.inl t) hj (sx ▸ lt.1) (sy ▸ lt.2) sb (hv.times (by simp)))) fun ⟨_, m1, _⟩ ⟨b, _, e1, c1, pt, s19, on⟩ => (spec_ok _).2 ⟨v, hv, c1, ?_⟩
      rw [sx, sy] at on
      simp only at e1 s19 on ⊢
      cases b <;> rw [e1]
      · exact fun ⟨_, h⟩ => nomatch on.2 (offBy_zero.2 h.2.2.eqn)
      · obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (offBy_zero.1 (on.1 rfl))
        exact ⟨P, ⟨lt.1, lt.2, hP⟩, (if_pos t).mpr ⟨(pt 0 (by decide)).trans sx, (pt 1 (by decide)).trans sy, s19 ▸ fl⟩⟩
    | Err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, core.convert.FromSame.from]
      exact (spec_ok _).2 ⟨v, hv, cm, fun ⟨_, a, b, _⟩ => h ⟨a, b⟩⟩

theorem ecdh_spec (fc : fineComb K.D) (m0 : K.D.method = 0) {c : curve.Curve L} (r : Made K c) w shared d point seed : curve.Curve.ecdh c w shared d point seed ⦃ y =>
    Answer C (bl d.val) [] [] (half point 0) (half point 1) [] [] 0 1 (status y.1 :: shown (bl y.2.2.val)) ⦄ := by
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans r.size.symm
  unfold curve.Curve.ecdh arch.drain
  rw [bind_tc_ok]
  refine spec_bind (peer_point_spec g f fs fc r.ready ((if_pos m0).mp r.windows) w point seed) fun ⟨z, w1⟩ ⟨v, hv, hc, h⟩ => ?_
  cases z with
  | Ok =>
    obtain ⟨P, n, h⟩ := h
    rw [r.params.field]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (either_spec g i (by omega) _ _) fun j hj => ?_
    replace hj : j.val = K.D.place 1 := by rw [hj, hi, Dump.place]; split <;> simp_all [cNumber]
    step*
    split at h <;> rename_i t
    · obtain ⟨sx, sy, fl⟩ := h
      let ι := laid [(12, [slotOf w1.p.m 19]), (16, [slotOf w1.p.m 25]), (17, [slotOf w1.p.m 26])] fun _ => values (bl d.val)
      have A (v) (x : Says C K.D.consts ι 1 v) : Answer C (bl d.val) [] [] (half point 0) (half point 1) [] [] 0 1 v := Answer.shared (.inl rfl) n (x _ P rfl (by simp [bl_length, r.size]) n.2.2.ne_zero
        ((if_pos (c := K.D.consts.times = true) t).mpr ⟨⟨_, _, congrArg ([·]) sx, congrArg ([·]) sy, n⟩, _, rfl, fl⟩))
      have M : Meets C K.D.consts ι 1 := fun s => Answer.ne (A _ (s []))
      refine spec_bind (run_of (call_items g f r.ready (i := 1) (kp := []) (bef := [.number 2, .point 0, .point 1]) (aft := []) (cmb := none) (n1 := 0) (sec := true) (few _ (by decide))
        (by simp only [Dump.run, Dump.plain, t, if_true]; rfl) hj ι hc (by simp [ι, In, laid, List.lookup]) nofun (.inr ⟨by simp [*], by simp [*, ι, laid, List.lookup]⟩) (.inl rfl) (by simp [*]) (.inl M) (hv.times (by simp))))
        fun ⟨y, _, o⟩ ⟨b, e, _, l, _, _, h, _⟩ => ?_
      obtain ⟨_, rfl, h⟩ := h M
      have := A _ h
      simp only at e l
      simpa [*, Array.from_slice_val shared o (by simpa [*] using l)] using this
    · obtain ⟨Z, u, z0, sc, ht, z⟩ := h
      refine spec_bind (secret_call g f r.ready (i := 1) (few _ (by decide)) (k := 2) (by decide) (cmb := some 2) (bef := Dump.scale) (by simp) (by simp only [Dump.run, Dump.plain, t, m0, Bool.false_eq_true, if_false, if_true]; rfl) hj
        (laid [(24, [(Z ^ 2).val]), (25, [(Z ^ 3).val]), (26, [(startOf (K.D.comb 2).shape u).1.val]), (27, [(startOf (K.D.comb 2).shape u).2.val])] fun _ => values (bl d.val))
        hc (by simpa [Dump.scale, In, listing, laid, List.lookup, Scale, -CharP.cast_eq_zero] using z) sc (fun _ => by simpa [*] using ht) ⟨by simp [*], by simp [*, laid, List.lookup]⟩ (.inl rfl) (by simp [*])
        (Q := Answer C (bl d.val) [] [] (half point 0) (half point 1) [] [] 0 1)
        (fun v x => Answer.shared (.inl rfl) n (x _ P rfl (by simp [bl_length, r.size]) n.2.2.ne_zero
          ((if_neg (c := K.D.consts.times = true) t).mpr <| (if_pos (c := K.D.consts.method = 0) m0).mpr ⟨Z, u, z0, sc, listing_describes _ _ _, ⟨rfl, rfl⟩, rfl, rfl⟩))) Answer.ne (hv.times (by simp))) fun ⟨y, _, o⟩ ⟨l, h⟩ => ?_
      simpa [*, Array.from_slice_val shared o (by simpa [*] using l)] using h
  | Err =>
    refine spec_bind (clear_spec g r.ready hc (hv.times (by simp))) fun _ _ => ?_
    step*
    exact Answer.zeros (.inl rfl) (fun ⟨_, n⟩ => h n) r.size (by rw [‹to_slice_mut_back = _›, Array.from_slice_val _ _ (by simp_all)]; simp_all)

theorem ecdh_prepared_spec {c : curve.Curve L} (r : Made K c) {T} re mu w shared d (peer : curve.Peer T L) x y seed ok
    (k : ok = 1 ∧ seed.length = 32 ∧ Peered K re (L := L) peer x y seed ∨ ok = 0 ∧ Foreign K re peer 10379) :
    curve.Curve.ecdh_prepared re mu c w shared d peer ⦃ z => Answer C (bl d.val) [] [] x y [] [] ok 5 (status z.1 :: shown (bl z.2.2.val)) ⦄ := by
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans r.size.symm
  unfold curve.Curve.ecdh_prepared arch.drain
  rw [bind_tc_ok]
  step as ⟨n, hn⟩
  have T := tables_spec r.ready re peer n (by omega)
  rw [hn] at T
  rcases k with ⟨rfl, ls, P, t, names, sc, comb⟩ | ⟨rfl, no⟩
  · refine spec_bind (T.1 _ _ _ comb) fun _ ⟨tb, e, len, ht, sd⟩ => ?_
    subst e
    refine spec_bind (tables_memory f r.params w.p) fun ⟨m, _⟩ ⟨hc, _⟩ => ?_
    step as ⟨i1, e1⟩; step as ⟨m₀, _, kept₀, top⟩
    simp only [e1] at kept₀ top
    replace top : Topped m₀ := by simpa [Topped, List.drop_take] using congrArg (List.drop 4) top
    step as ⟨s0, back, es, eb⟩
    simp only [machine.SLOT, curve.SEED_AT]
    step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨s1, p1, p2⟩; step as ⟨s2, e2'⟩
    have four : s1.val = (tb.val.drop 10368).take 4 := by simp [p1, e3, List.slice]
    have l4 : s1.val.length = 4 := by simp [four]; scalar_tac
    generalize hm : back s2 = m'
    obtain ⟨e, -, kept₁⟩ := seeded (r := m') l4 top (by rw [← hm, eb, Array.from_slice_val _ _ (by simp [e2', l4, es, e2, e1]), e2', e2, e1, es])
    replace hc := kept₁.constant f (by decide) (kept₀.constant f (by decide) hc)
    rw [four] at e
    rename' m => m₁, m' => m
    have F : factorFor true seed = slotOf m 19 := by rw [e, sd, factorFor, if_pos rfl, List.take_of_length_le ls.le]
    have lt : slotOf m 19 < C.p := by
      have := beNat_lt seed; have := (g.ok.of false).small.2.1; rw [ls] at *; omega
    have vl : ((slotOf m 19 : ℕ) : C.F).val = slotOf m 19 := ZMod.val_cast_of_lt lt
    rw [F] at sc
    step*
    refine spec_bind (secret_call g f r.ready (i := 12) (few _ (by decide)) (k := 3) (by decide) (by simp) rfl ‹_› (fun i => if i = 0 then values (bl d.val) else [slotOf m 19])
      hc (List.forall_mem_singleton.2 rfl) sc (fun _ => ht) (by simp [*]) (.inl rfl) (by simp [*]) (Q := Answer C (bl d.val) [] [] x y [] [] 1 5)
      (fun v h => Answer.shared (.inr ⟨rfl, rfl⟩) names (h _ P rfl (by simp [bl_length, r.size]) names.2.2.ne_zero
        ⟨_, t, fun z => by rw [z, ZMod.val_zero] at vl; omega, sc, listing_describes _ _ _, congrArg ([·]) vl.symm⟩)) Answer.ne) fun ⟨y, _, o⟩ ⟨l, h⟩ => ?_
    simpa [*, Array.from_slice_val shared o (by simpa [*] using l)] using h
  · refine spec_bind (T.2 no) fun _ e => ?_
    subst e
    step*
    exact Answer.zeros (.inr rfl) (fun ⟨e, _⟩ => e rfl rfl) r.size (by rw [‹to_slice_mut_back = _›, Array.from_slice_val _ _ (by simp_all)]; simp_all)

end NistP.Small.Aeneas
