import NistP.Small.Aeneas.Extra.SecretApi
import NistP.Small.Aeneas.Extra.Digests
import NistP.Small.Aeneas.Glue.Secret
import NistP.Small.Aeneas.Extra.Numbers
/-! # check_point, multiply, multiples, public_keys8 and sign8 -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}
open Dump Expect Classical
set_option exponentiation.threshold 600

/-- Facts on the curve, the field and the dump that are checked by evaluation -/
structure FineExtra (K : Kit C) : Prop where
  sized : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66
  unit : K.f.unit.val = K.D.form.unit ∧ K.D.form.unit ≤ 12
  there : ∀ j ∈ [0, 5, 6], K.D.extras.getD j [] ≠ []

omit [Routines] in
theorem flat_count {T N} (l : List (Std.Array T N)) : (flat l).length = l.length * N.val := by
  induction l with
  | nil => simp [flat]
  | cons a l ih => simp only [flat, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢; rw [ih, a.property]; ring
omit [Routines] in
theorem chunks {T} (N : ℕ) : ∀ (n : ℕ) (l : List T), l.length = n * N → (List.ofFn fun i : Fin n => (l.drop (i * N)).take N).flatten = l
  | 0, l, h => by simpa [eq_comm] using h
  | n + 1, l, h => by
    rw [List.ofFn_succ, List.flatten_cons]
    have := chunks N n (l.drop N) (by rw [List.length_drop, h]; simp [Nat.add_mul])
    simp only [List.drop_drop] at this
    simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ, Nat.add_mul, Nat.one_mul, Nat.add_comm _ N, this, List.take_append_drop]
omit [Routines] in
theorem flattened_any {T N} (s : Slice (Std.Array T N)) (h : s.length * N.val ≤ Usize.max) : core.slice.SliceArray.as_flattened s ⦃ y => y.val = flat s.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  simp only [dif_pos (show ((s.val.map (·.val)).flatten).length ≤ Usize.max from (flat_count s.val).trans_le h), spec_ok]
  simp [flat]
omit [Routines] in
theorem flattened_mut_any {T N} (s : Slice (Std.Array T N)) (h : s.length * N.val ≤ Usize.max) : core.slice.SliceArray.as_flattened_mut s ⦃ y => y.1.length = s.length * N.val ∧
    ∀ o : Slice T, o.length = y.1.length → (y.2 o).length = s.length ∧ flat (y.2 o).val = o.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  refine spec_bind (flattened_any s h) fun y e => (spec_ok _).2 ?_
  have l : y.length = s.length * N.val := by rw [Slice.length, e, flat_count]
  refine ⟨l, fun o ho => ?_⟩
  simp only [unflatten, dif_pos (ho.trans l)]
  exact ⟨by simp, by simpa [flat, List.map_ofFn, Function.comp_def] using chunks N.val _ o.val (ho.trans l)⟩
omit [Routines] in
theorem flattened_spec {T N} (s : Slice (Std.Array T N)) (h : s.length * N.val ≤ 5000) : core.slice.SliceArray.as_flattened s ⦃ y => y.val = flat s.val ⦄ := flattened_any s (by scalar_tac)
omit [Routines] in
theorem flattened_mut {T N} (s : Slice (Std.Array T N)) (h : s.length * N.val ≤ 5000) : core.slice.SliceArray.as_flattened_mut s ⦃ y => y.1.length = s.length * N.val ∧
    ∀ o : Slice T, o.length = y.1.length → (y.2 o).length = s.length ∧ flat (y.2 o).val = o.val ⦄ := flattened_mut_any s (by scalar_tac)

omit [Routines] in
/-- The bytes of an array of eight pairs are lent, and come back. -/
theorem sixteen (x : Std.Array (Std.Array (Std.Array U8 L) 2#usize) 8#usize) (h : L.val ≤ 72) {β} (k : _ → _ → _ → _ → Result β) {Q}
    (q : ∀ (o : Slice U8) b0 b1 b2, o.length = 16 * L.val → (∀ o' : Slice U8, o'.length = o.length → flat (flat (b0 (b1 (b2 o'))).val) = o'.val) → k b0 b1 o b2 ⦃ Q ⦄) :
    (do let (s, b0) ← lift (Array.to_slice_mut x)
        let (s1, b1) ← core.slice.SliceArray.as_flattened_mut s
        let (o, b2) ← core.slice.SliceArray.as_flattened_mut s1
        k b0 b1 o b2) ⦃ Q ⦄ := by
  step as ⟨s, b0, hs, hb⟩
  have l : s.length = 8 := by simp [Slice.length, hs]
  refine spec_bind (flattened_mut s (by simp [l])) fun ⟨s1, b1⟩ ⟨l1, h1⟩ => ?_
  replace l1 : s1.length = 16 := by simpa [l] using l1
  refine spec_bind (flattened_mut s1 (by rw [l1]; omega)) fun ⟨o, b2⟩ ⟨l2, h2⟩ => q o b0 b1 b2 (l1 ▸ l2) fun o' e => ?_
  obtain ⟨a, b⟩ := h2 o' e
  obtain ⟨c, d⟩ := h1 _ a
  rw [hb, Array.from_slice_val x _ (c.trans l), d, b]

theorem check_point_spec (g : K.Good) (f : Fine K) {c : curve.Curve L} (r : Ready K c) (h : L.val ≤ 72) w point :
    curve.public.Curve.check_point c w point ⦃ y => Extra.Answer C 0 [] [] [] (half point 0) (half point 1) 7 [status y.1] ⦄ := by
  unfold curve.public.Curve.check_point
  refine spec_bind (memory_spec f r.params w.p) fun ⟨m, _⟩ ⟨hm, _⟩ => spec_bind (point_words point h) fun a ⟨x, y, ha, hx, hy⟩ => ?_
  refine spec_bind (enter_spec g f r hm a ha _) fun ⟨u, _⟩ ⟨_, q⟩ => (spec_ok _).2 ?_
  rw [hx, hy] at q
  cases u with
  | Ok => obtain ⟨a, b, ⟨P, c⟩, -⟩ := q; exact congrArg ([[·]]) (if_pos ⟨P, a, b, c⟩).symm
  | Err => exact congrArg ([[·]]) (if_neg fun ⟨P, a, b, c⟩ => q ⟨a, b, P, c⟩).symm

variable (g : K.Good) (f : Fine K) (fe : FineExtra K) (o : Further C K.D K.X (system.Field.run K.f) K.free) {e : curve.public.Extra L} (r : Extended K e)
include fe r in
theorem Extended.le : L.val ≤ 72 := by have := r.curve.size; have := fe.sized; omega
include g f fe o r

/-- A run on secrets with one comb, whose answer is Q -/
theorem secret_run {i k bef n0 n1 no} (hi : i ∈ further) (hk : k ∈ [1, 2, 3]) {j : Usize} (hj : j.val ∈ [0, 5, 6])
    (q : K.D.run i = { K.D.make i bef [] (some k) n0 n1 no true with prog := K.D.extras.getD j.val [], keeps := ([] : List Item).flatMap K.D.cells })
    {m} {tb : Slice U64} {a b out : Slice U8} {Z P t} (ι : ℕ → List ℕ) (hc : Constant K.D m K.free) (hb : ∀ x ∈ bef, In K m (listing t ι) x)
    (s : Begun Z (K.D.comb k).shape P t) (ht : Tabled C K.D K.X K.split k tb.val t) (h0 : a.length = n0 ∧ ι 0 = values (bl a.val)) (h1 : n1 = 0 ∨ b.length = n1 ∧ ι 1 = values (bl b.val))
    (ho : out.length = no) {Q : List (List ℕ) → Prop} (y : ∀ v, Says C K.D.consts (listing t ι) i v → Q v) (q0 : ¬ Q []) :
    curve.public.Extra.call e j m tb (a, b) out ⦃ y => y.2.2.length = out.length ∧ Q (st y.1 :: shown (bl y.2.2.val)) ⦄ := by
  unfold curve.public.Extra.call
  refine spec_mono (plan_items g f r.plan (o.runs i hi) (by simp at hj; omega) (fe.there _ hj) q nofun (listing t ι) hc hb
    (fun _ e => by cases e; exact ⟨hk, Z, P, t, s, ht, listing_describes _ _ _⟩) (.inr h0) h1 ho fun h => q0 (y _ (h []))) ?_
  rintro z ⟨l, -, -, _, rfl, h⟩
  exact ⟨l, y _ (by simpa using h)⟩

omit g f fe o r [Routines] in
theorem status_check (b : Bool) : status (if b then .Ok () else .Err ()) = st b := by cases b <;> rfl

theorem multiply_spec (fc : fineComb K.D) (fs : fineSecret K.D) w product d point seed : curve.public.Extra.multiply e w product d point seed ⦃ y =>
    Extra.Answer C 0 (bl d.val) [] [] (half point 0) (half point 1) 6 (status y.1 :: shown (bl (flat y.2.2.val))) ⦄ := by
  have rd := r.curve.ready
  have le := r.le fe
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans rd.size.symm
  have room : Seam.words K.D 2 ≤ 704 := by simp only [fineSecret, Bool.and_eq_true, decide_eq_true_eq] at fs; exact fs.2
  unfold curve.public.Extra.multiply arch.drain
  rw [bind_tc_ok]
  refine spec_bind (memory_spec f rd.params w.p) fun ⟨m, _⟩ ⟨hm, eb⟩ => spec_bind (point_words point le) fun a ⟨x, y, ha, hx, hy⟩ => ?_
  subst eb
  refine spec_bind (enter_spec g f rd hm a ha _) fun ⟨u, m5⟩ ⟨c5, q⟩ => ?_
  rw [hx, hy] at q
  cases u with
  | Err =>
    refine spec_bind (clear_spec g rd c5) fun _ _ => ?_
    step as ⟨s, b0, hs, hb⟩
    have l : s.length = 2 := by simp [Slice.length, hs]
    refine spec_bind (flattened_mut s (by rw [l]; omega)) fun ⟨s1, b1⟩ ⟨l1, h1⟩ => ?_
    step as ⟨s2, l2, e2⟩
    obtain ⟨a, b⟩ := h1 s2 l2
    rw [Extra.Answer, if_neg fun ⟨_, P, a, b, c⟩ => q ⟨a, b, P, c⟩, hb, Array.from_slice_val product _ (a.trans l), b, e2, shown_zero, l1, l, rd.size]; rfl
  | Ok =>
    obtain ⟨lt1, lt2, ⟨P, hP⟩, m4, e0, j, hj, c4, s16, s17, s19, -, fl, e5⟩ := q
    have oc := on_curve g f rd hj e0 c4 (s16 ▸ lt1) (s17 ▸ lt2) s19
    rw [e5, spec_ok, s16, s17] at oc
    obtain ⟨-, b5, k5, -, σ, η, τ, H, pl, en⟩ := oc
    obtain ⟨sa, sb, sc, sd', es, -, -, hc, -⟩ := rd.params.shapes
    have fo : fineOnce K.D := of_decide_eq_true (Bool.and_eq_true_iff.1 fc).1
    simp only
    step as ⟨e1, _⟩; step as ⟨j', hj'⟩
    refine spec_bind (once_comb g f rd hj' e1 c5 b5 (by rwa [k5]) hP.ne_zero pl (en P hP)) fun m6 ⟨c6, Z, l, z0, hl, sc6, len, el⟩ => ?_
    step as ⟨i1, h1⟩; step as ⟨s, es'⟩
    obtain rfl : s = sc := by simp [es', es, h1]
    step as ⟨tb, back, htb, hback⟩
    have ht : Seam.words K.D 2 ≤ tb.length := by simpa [Slice.length, htb] using room
    rw [rd.params.field]
    refine spec_bind (once_tables g f fo hc m6 tb ht rd.made ⟨fo.2.2.1, fo.2.2.2.2.2.2.2⟩ len el) fun t d' => ?_
    obtain ⟨T, h1, h2, h3⟩ := d'.tabled (once := true) (tail := true) rfl (g.ok.writable 2 (by decide)) ((g.ok.of false).room 2 (by decide)).count.1 ht (f.tables (by decide)) hl
    have z := sc6 _ (h3 rfl)
    step as ⟨s4, e4⟩; step as ⟨s5, e5⟩; step as ⟨s6, _⟩; step as ⟨s7, b0, e7, hb⟩
    have l7 : s7.length = 2 := by simp [Slice.length, e7]
    refine spec_bind (flattened_mut s7 (by rw [l7]; omega)) fun ⟨s8, b1⟩ ⟨l8, h8⟩ => ?_
    have n : Names C (half point 0) (half point 1) P := ⟨lt1, lt2, hP⟩
    refine spec_bind (secret_run g f fe o r (i := 20) (k := 2) (by decide) (by decide) (by unfold curve.public.MULTIPLY; decide) (by unfold curve.public.MULTIPLY; rfl)
      (laid [(24, [(Z ^ 2).val]), (25, [(Z ^ 3).val]), (26, [(startOf (K.D.comb 2).shape T).1.val]), (27, [(startOf (K.D.comb 2).shape T).2.val])] fun _ => values (bl d.val))
      c6 (by simpa [Dump.scale, In, listing, laid, List.lookup, Scale, -CharP.cast_eq_zero] using z) h1
      (by simpa [e4, hback, Array.from_slice_val w.once t (by simpa [Slice.length, htb] using d'.1)] using h2) ⟨by simp [Slice.length, e5, size], by simp [e5, laid, List.lookup]⟩ (.inl rfl) (by rw [l8, l7, size])
      (Q := Extra.Answer C 0 (bl d.val) [] [] (half point 0) (half point 1) 6) (fun v x => ?_) (by unfold Extra.Answer; split <;> simp [refusal])) fun ⟨b, _, s9⟩ ⟨l9, h⟩ => ?_
    · have := x _ P rfl (by simp [bl_length, rd.size]) hP.ne_zero ⟨Z, T, z0, h1, listing_describes _ _ _, ⟨rfl, rfl⟩, rfl, rfl⟩
      simp only [Extra.Answer]
      split at this <;> rename_i v
      · rw [if_pos ⟨v, P, n⟩]; obtain ⟨u, z, a⟩ := this; exact ⟨P, u, z, n, a⟩
      · rwa [if_neg fun c => v c.1]
    · obtain ⟨a, b⟩ := h8 s9 l9
      step as ⟨r1, e1⟩
      rwa [e1, status_check, hb, Array.from_slice_val product _ (a.trans l7), b]

theorem keys8_spec w out d : curve.public.Extra.public_keys8 e w out d ⦃ y => Extra.Answer C 0 (bl (flat d.val)) [] [] [] [] 8 (status y.1 :: shown (bl (flat (flat y.2.2.val)))) ⦄ := by
  have rd := r.curve.ready
  have le := r.le fe
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans rd.size.symm
  obtain ⟨t, sc, ht⟩ := r.curve.secret
  unfold curve.public.Extra.public_keys8 arch.drain
  rw [bind_tc_ok]
  refine spec_bind (memory_spec f rd.params w.p) fun ⟨m, _⟩ ⟨hm, _⟩ => sixteen out le _ fun s b0 b1 b2 l hb => ?_
  step as ⟨s2, e2⟩
  refine spec_bind (flattened_spec s2 (by simp [Slice.length, e2]; omega)) fun s3 e3 => ?_
  replace e3 : s3.val = flat d.val := by simpa [e2] using e3
  have l3 : s3.length = 8 * L.val := by rw [Slice.length, e3, flat_count, d.property]; rfl
  step as ⟨s4, _⟩
  refine spec_bind (Pₘ := fun j : Usize => j.val = 5) (by unfold curve.public.EIGHT_KEYS; step*) fun j hj => ?_
  refine spec_bind (secret_run g f fe o r (i := 21) (k := 1) (by decide) (by decide) (by rw [hj]; decide) (by rw [hj]; rfl) (fun _ => values (bl s3.val)) hm (by simp) sc ht
    ⟨by rw [l3, size], rfl⟩ (.inl rfl) (by rw [l, size]) (Q := Extra.Answer C 0 (bl (flat d.val)) [] [] [] [] 8)
    (fun v x => by simp only [Extra.Answer, Extra.written, ← e3]; convert x _ rfl (by rw [bl_length, ← rd.size]; exact l3) ⟨1, t, one_ne_zero, sc, listing_describes _ _ _, rfl⟩) (by unfold Extra.Answer; split <;> simp [refusal])) fun ⟨b, _, s9⟩ ⟨l9, h⟩ => ?_
  step as ⟨r1, e1⟩
  rwa [e1, status_check, hb _ l9]

omit r in
/-- The digests modulo n wait for the signatures. -/
theorem digests_run {l} (hl : l ≤ 65) {prog m} {tb : Slice U64} {a b out : Slice U8} (hp : (List.range 8).flatMap (digestWords K.D.form.size K.D.form.unit l) ++ [0] <+: nl prog.val)
    (hc : Constant K.D m K.free) (la : a.length = 8 * l) (ho : out.length = 0) (lt : ∀ i < 8, beNat ((part l (bl a.val) i).take C.bytes) < 2 * C.n) :
    system.Field.run K.f prog m tb (a, b) out ⦃ y => Constant K.D (cool y.2.1) K.free ∧ ∀ i < 8, El K (cool y.2.1) 0 (568 + i) (beNat ((part l (bl a.val) i).take C.bytes) % C.n : ℕ) ⦄ := by
  let K' : Kit C := { K with D := { K.D with stride := l } }
  have S {v} (s : Says C K'.D.consts (fun _ => values (bl a.val)) 98 v) := s _ rfl (by rw [bl_length]; exact la) lt
  refine spec_mono (further_items (K := K') (o.digests l hl) (bef := []) (aft := digested) (cmb := none) (ks := List.range (slot 17) ++ []) rfl (fun _ => values (bl a.val)) hp hc nofun (Nat.zero_le _) nofun (.inr ⟨la, rfl⟩) (.inl rfl) ho
    fun s => by cases S (s [])) ?_
  rintro y ⟨l0, k, -, v, ov, s⟩
  refine ⟨(hc.of f.constants fun c h => k c (by simpa [slot] using h)).cool f.free.2, ?_⟩
  have z := (List.cons.inj (S s)).2
  rw [List.eq_nil_of_length_eq_zero (l0.trans ho)] at z
  obtain rfl : v = _ := z
  have go : ∀ (u : List ℕ) (n : ℕ → ℕ), Out K' (cool y.2.1) (u.map fun i => .element (568 + i) 0 (50 + i)) (u.map fun i => [n i]) → ∀ i ∈ u, El K (cool y.2.1) 0 (568 + i) (n i) := by
    intro u n
    induction u with
    | nil => nofun
    | cons j u ih =>
      rintro ⟨x, _, e, hx, h⟩
      obtain ⟨e1, rfl⟩ := List.cons.inj e
      refine List.forall_mem_cons.2 ⟨?_, ih h⟩
      rwa [List.singleton_injective e1, ZMod.natCast_zmod_val]
  exact fun i hi => go _ _ ov i (List.mem_range.2 hi)

theorem sign8_spec w out d k h : curve.public.Extra.sign8 e w out d k h ⦃ y => let r := status y.1 :: shown (bl (flat (flat y.2.2.val)))
    if 8 ∣ h.length then Extra.Answer C (h.length / 8) (bl (flat d.val)) (bl (flat k.val)) (bl h.val) [] [] 9 r else r = refusal (16 * C.bytes) ⦄ := by
  have rd := r.curve.ready
  have le := r.le fe
  have size : K.D.form.size = L.val := g.ok.1.2.2.1.trans rd.size.symm
  have bits : K.f.bits.val = C.bits := f.bits.trans (g.ok.of false).bits
  obtain ⟨t, sc, ht⟩ := r.curve.secret
  unfold curve.public.Extra.sign8 arch.drain
  rw [bind_tc_ok]
  refine sixteen out le _ fun s b0 b1 b2 l hb => ?_
  have zero {z : Slice U8} (a : z.length = s.length) (b : z.val = .replicate s.length 0#u8) : status (.Err ()) :: shown (bl (flat (flat (b0 (b1 (b2 z))).val))) = refusal (16 * C.bytes) := by
    rw [hb _ a, b, shown_zero, l, rd.size]; rfl
  step as ⟨n, hn⟩
  replace hn : n.val = h.length / 8 := by simpa using hn
  step as ⟨n8, h8⟩
  split <;> rename_i c
  · step as ⟨z, a, b⟩
    rw [if_neg (by scalar_tac)]; exact zero a b
  have lh : h.length = 8 * n.val := by scalar_tac
  have sz := fe.sized
  have rs := rd.size
  split <;> rename_i c
  · step as ⟨z, a, b⟩
    rw [if_pos (by omega), zero a b, Extra.Answer, if_neg fun x => absurd (show h.length / 8 ≤ 65 from x.1) (hn ▸ not_le.2 c)]
  have ln : n.val ≤ Extra.longest C.bits := not_lt.1 c
  have n65 : n.val ≤ 65 := ln
  refine spec_bind (memory_spec f rd.params w.p) fun ⟨m, _⟩ ⟨hm, eb⟩ => ?_
  subst eb
  simp only [rd.params.field]
  refine spec_bind (eight_digests_spec K.f n n65 (n := K.D.form.size) (by omega) (fe.unit.1 ▸ fe.unit.2)) fun p2 hp => ?_
  step as ⟨s2, e2⟩; step as ⟨s3, _⟩; step as ⟨s4, _⟩; step as ⟨s5, _, e5, _⟩
  have bi (i) : beNat ((part n.val (bl h.val) i).take C.bytes) = Exec.bits2int C.toParams (part n.val (bl h.val) i) := by
    have : ((part n.val (bl h.val) i).take C.bytes).length ≤ min n.val C.bytes := by simp [part]
    have s : 8 * min n.val C.bytes ≤ C.bits := by omega
    rw [← bits2int_take, Exec.bits2int, show 8 * ((part n.val (bl h.val) i).take C.bytes).length - C.toParams.bits = 0 from Nat.sub_eq_zero_of_le (le_trans (by omega) s), Nat.shiftRight_zero]
  refine spec_bind (digests_run g f fe o n65 (by rw [← fe.unit.1, ← hp, e2]; simp) hm lh (by simp [Slice.length, e5]) fun i _ => bi i ▸ bits2int_lt C _) fun ⟨_, m1, _⟩ ⟨c1, el⟩ => ?_
  have l1 := m1.property
  step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨x, hx⟩; step as ⟨z, hz⟩; step as ⟨a, hk⟩
  obtain rfl : j = 119#usize := UScalar.eq_of_val_eq hj
  obtain rfl : a = cool m1 := by rw [hk, cool, UScalar.eq_of_val_eq hz, hx, hu, getElem!_pos m1.val 119 (by simp)]; unfold machine.COLD; rfl
  step as ⟨s6, e6⟩
  refine spec_bind (flattened_spec s6 (by simp [Slice.length, e6]; omega)) fun s7 e7 => ?_
  step as ⟨s8, e8⟩
  refine spec_bind (flattened_spec s8 (by simp [Slice.length, e8]; omega)) fun s9 e9 => ?_
  replace e7 : s7.val = flat d.val := by simpa [e6] using e7
  replace e9 : s9.val = flat k.val := by simpa [e8] using e9
  have l7 : s7.length = 8 * L.val := by rw [Slice.length, e7, flat_count, d.property]; rfl
  have l9 : s9.length = 8 * L.val := by rw [Slice.length, e9, flat_count, k.property]; rfl
  refine spec_bind (Pₘ := fun j : Usize => j.val = 6) (by unfold curve.public.EIGHT_SIGNATURES; step*) fun j hj => ?_
  let E (i : ℕ) := beNat ((part n.val (bl h.val) i).take C.bytes) % C.n
  have at' (i) (hi : i < 8) : listing t (fun i => if i = 0 then values (bl s7.val) else if i = 1 then values (bl s9.val) else [E (i - 50)]) (50 + i) = [E i] := by
    simp [listing, show 50 + i < 100 by omega, show 50 + i ≠ 1 by omega]
  refine spec_bind (secret_run g f fe o r (i := 22) (k := 1) (by decide) (by decide) (by rw [hj]; decide) (by rw [hj]; rfl)
    (fun i => if i = 0 then values (bl s7.val) else if i = 1 then values (bl s9.val) else [E (i - 50)]) c1
    (by simp only [digested, List.forall_mem_map, List.mem_range, In]; exact fun i hi => by rw [at' i hi]; exact el i hi) sc ht
    ⟨by rw [l7, size], rfl⟩ (.inr ⟨by rw [l9, size], rfl⟩) (by rw [l, size]) (Q := Extra.Answer C n.val (bl (flat d.val)) (bl (flat k.val)) (bl h.val) [] [] 9)
    (fun v x => ?_) (by unfold Extra.Answer; dsimp only; split <;> simp [refusal])) fun ⟨b, _, s9⟩ ⟨l9, q⟩ => ?_
  · have := x _ _ E rfl rfl (fun i hi => ⟨at' i hi, Nat.mod_lt _ C.n_prime.pos⟩) (by rw [bl_length, ← rs]; exact l7) (by rw [bl_length, ← rs]; exact l9) ⟨1, t, one_ne_zero, sc, listing_describes _ _ _, rfl⟩
    have ce (i) : ((E i : ℕ) : C.S) = (Exec.bits2int C.toParams (part n.val (bl h.val) i) : ℕ) := by simp only [E]; rw [ZMod.natCast_mod, bi i]
    rw [e7, e9] at this
    simp only [ce] at this
    simpa only [Extra.Answer, ln, true_and] using this
  · step as ⟨r1, e1⟩
    rwa [if_pos (by omega), e1, status_check, hb _ l9, ← hn]

theorem multiples_from_spec (fc : fineComb K.D) (fs : fineSecret K.D) (point : curve.Point L) {n} (hn : n ∈ [2, 3, 6]) : ∀ (c : ℕ) w (out : Slice (curve.Point L)) (j : Usize), out.length = n → j.val + c = n → 1 ≤ j.val →
    curve.public.Extra.multiples_from e w out point j ⦃ y => y.2.2.length = n ∧ y.2.2.val.take j.val = out.val.take j.val ∧
      if c = 0 ∨ ∃ P, Names C (half point 0) (half point 1) P then y.1 = .Ok () ∧ ∀ P, Names C (half point 0) (half point 1) P → ∃ u v : ℕ → C.F, (∀ i ∈ List.range' j.val c, IsAff ((2 ^ Extra.place C.bits n i : C.S) • P) (u i) (v i)) ∧
        bl (flat (flat (y.2.2.val.drop j.val))) = Extra.written C (List.range' j.val c) u v
      else y.1 = .Err () ∧ y.2.2 = out ⦄
  | 0, w, out, j, l, hj, _ => by
    rw [curve.public.Extra.multiples_from, if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨l, rfl, (if_pos (.inl rfl)).mpr ⟨rfl, fun _ _ => ⟨0, 0, nofun, by rw [List.drop_of_length_le (by scalar_tac)]; rfl⟩⟩⟩
  | c + 1, w, out, j, l, hj, j1 => by
    have rd := r.curve.ready
    have bits : K.f.bits.val = C.bits := f.bits.trans (g.ok.of false).bits
    have sz := fe.sized
    have small : Extra.place C.bits n j.val < C.bits - 1 := by
      unfold Extra.place; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> rcases sz with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> omega
    have n6 : 2 ≤ n ∧ n ≤ 6 := by simp at hn; omega
    rw [curve.public.Extra.multiples_from, if_neg (by scalar_tac)]
    step as ⟨i, ei⟩
    have i3 : i.val = 6 / n := by scalar_tac
    have : j.val * i.val ≤ 6 * 6 := Nat.mul_le_mul (by omega) (i3 ▸ Nat.div_le_self ..)
    step as ⟨i1, e1⟩
    unfold curve.public.columns_once
    step as ⟨i2, e2⟩
    rw [rd.params.field, bits] at e2
    have : i1.val * i2.val ≤ 36 * 100 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3', e3⟩
    have pl : i3'.val = Extra.place C.bits n j.val := by rw [e3, e1, e2, i3]; rfl
    refine spec_bind (power_num i3' (by omega)) fun a2 p2 => spec_bind (to_bytes_spec L a2 (r.le fe)) fun a3 p3 => ?_
    have lj : 2 ^ Extra.place C.bits n j.val < C.n := (Nat.pow_lt_pow_right one_lt_two small).trans C.n_lower
    have bn : beNat (bl a3.val) = 2 ^ Extra.place C.bits n j.val := by rw [p3, p2, pl, rd.size]; exact beNat_beBytes (lj.trans C.n_lt_bytes)
    simp only [system.Secret.zero, bind_tc_ok]
    refine spec_bind (multiply_spec g f fe o r fc fs w _ a3 point _) fun ⟨y, w1, q⟩ h => ?_
    unfold Extra.Answer at h
    have rg : InRange C (bl a3.val) := ⟨by rw [bn]; positivity, by rwa [bn]⟩
    simp only [rg, true_and] at h
    split at h <;> rename_i v
    · obtain ⟨P, u0, v0, hP, a0, h⟩ := h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      obtain rfl : y = .Ok () := by cases y <;> simp_all [status]
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step as ⟨o1, eo⟩; step as ⟨j', ej⟩
      refine spec_mono (multiples_from_spec fc fs point hn c w1 o1 j' (by simp [eo, l]) (by omega) (by omega)) fun y ⟨a, b, d⟩ => ?_
      rw [if_pos (.inr v)] at d ⊢
      have jl : j.val < out.val.length := by scalar_tac
      have tk : y.2.2.val.take (j.val + 1) = out.val.take j.val ++ [q] := by
        rw [← ej, b, ej, eo, Slice.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self jl]; rfl
      refine ⟨a, by simpa [List.take_take, jl.le] using congrArg (·.take j.val) tk, d.1, fun Q hQ => ?_⟩
      obtain rfl := Extra.Names.unique hP hQ
      obtain ⟨u, z, a1, b1⟩ := d.2 P hP
      rw [ej] at a1 b1
      rw [bn, Nat.cast_pow, Nat.cast_ofNat] at a0
      refine ⟨fun i => if i = j.val then u0 else u i, fun i => if i = j.val then v0 else z i, fun i hi => ?_, ?_⟩
      · rcases List.mem_cons.1 (List.range'_succ ▸ hi) with rfl | hi
        · simpa using a0
        · simpa [show i ≠ j.val by have := List.mem_range'_1.1 hi; omega] using a1 i hi
      · have dr : y.2.2.val.drop j.val = q :: y.2.2.val.drop (j.val + 1) := by
          conv_lhs => rw [← List.take_append_drop (j.val + 1) y.2.2.val, tk, List.append_assoc, List.drop_left' (by simp [jl.le])]
          rfl
        have e0 : bl (flat q.val) = beBytes C.bytes u0.val ++ beBytes C.bytes v0.val := List.map_injective_iff.2 (fun _ _ e => UInt8.toNat_inj.1 (List.singleton_injective e)) h2
        rw [dr, List.range'_succ, Extra.written, List.flatMap_cons, if_pos rfl, if_pos rfl, ← e0, show flat (flat (q :: y.2.2.val.drop (j.val + 1))) = flat q.val ++ flat (flat (y.2.2.val.drop (j.val + 1))) by simp [flat], bl, List.map_append, ← bl, ← bl, b1]
        exact congrArg _ (List.flatMap_congr fun i hi => by simp [show i ≠ j.val by have := List.mem_range'_1.1 hi; omega])
    · obtain rfl : y = .Err () := by cases y <;> simp_all [status, refusal]
      simp only [Std.uncurry, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, core.convert.FromSame.from]
      refine (spec_ok _).2 ?_
      exact ⟨l, rfl, by rw [if_neg (by simpa using v)]; exact ⟨rfl, rfl⟩⟩

theorem multiples_spec (fc : fineComb K.D) (fs : fineSecret K.D) w out point : curve.public.Extra.multiples e w out point ⦃ y => if out.length ∈ [2, 3, 6] then
    Extra.Answer C out.length [] [] [] (half point 0) (half point 1) 10 (status y.1 :: shown (bl (flat (flat y.2.2.val)))) else y.1 = .Err () ∧ y.2.2 = out ⦄ := by
  unfold curve.public.Extra.multiples
  refine spec_bind (Pₘ := fun b => b = decide (out.length ∈ [2, 3, 6])) ?_ fun b eb => ?_
  · unfold curve.public.divides_six
    split <;> rename_i c
    · step as ⟨i, ei⟩
      have two : 2 ≤ out.length := by scalar_tac
      have : i = 0#usize ↔ 6 % out.length = 0 := by scalar_tac
      simp only [this, decide_eq_decide]
      refine ⟨fun z => ?_, fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false] at z; rcases z with z | z | z <;> rw [z]⟩
      have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero z)
      generalize out.length = n at *; interval_cases n <;> simp_all
    · have : out.length < 2 := by scalar_tac
      exact (spec_ok _).2 (decide_eq_false (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).symm
  step as ⟨r0, e0⟩
  subst eb e0
  by_cases c : out.length ∈ [2, 3, 6]; swap
  · simp [c, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have n6 : 2 ≤ out.length := by simp only [List.mem_cons, List.not_mem_nil, or_false] at c; omega
  simp only [c, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (core.slice.Slice.fill.spec _ out _ ((spec_ok _).2 rfl)) fun z ⟨lz, ez⟩ => ?_
  refine spec_bind (multiples_from_spec g f fe o r fc fs point c (out.length - 1) w z 1#usize lz (show 1 + _ = _ by omega) le_rfl) fun ⟨y, _, q⟩ ⟨a, _, d⟩ => ?_
  unfold Extra.Answer
  by_cases v : ∃ P, Names C (half point 0) (half point 1) P
  · rw [if_pos (.inr v)] at d
    obtain ⟨P, hP⟩ := v
    obtain ⟨rfl, d⟩ := d
    obtain ⟨u, x, a1, b1⟩ := d P hP
    step as ⟨q1, e1⟩
    rw [if_pos ⟨P, hP⟩]
    refine ⟨P, u, x, hP, a1, congrArg (_ :: shown ·) ?_⟩
    obtain ⟨q0, qs, eq⟩ := List.exists_cons_of_length_pos (show 0 < q.val.length by scalar_tac)
    obtain ⟨p0, p1, ep⟩ : ∃ a b, point.val = [a, b] := List.length_eq_two.1 point.property
    rw [← show _ = Extra.written C (List.range' 1 (out.length - 1)) u x from b1, e1, Slice.set_val_eq, eq]
    simp [flat, bl, half, ep]
  · rw [if_neg (by simp only [v, or_false]; omega)] at d
    obtain ⟨rfl, rfl : q = z⟩ := d
    simp only [Std.uncurry, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, core.convert.FromSame.from, spec_ok, if_neg v]
    rw [ez, show flat (flat (List.replicate out.length (Array.repeat 2#usize (Array.repeat L 0#u8)))) = .replicate (2 * C.bytes * out.length) 0#u8 by
      refine List.eq_replicate_iff.2 ⟨by rw [flat_count, flat_count, ← r.curve.size, List.length_replicate]; show _ * 2 * _ = _; ring, ?_⟩
      simp +contextual [flat], shown_zero]; rfl

/-- STATUS: the five calls give the answers of the specification. -/
theorem multiplies (fc : fineComb K.D) (fs : fineSecret K.D) : Multiplies C e :=
  ⟨check_point_spec g f r.curve.ready (r.le fe), multiply_spec g f fe o r fc fs, multiples_spec g f fe o r fc fs, keys8_spec g f fe o r, sign8_spec g f fe o r⟩

end NistP.Small.Aeneas
