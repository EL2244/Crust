import Refine.SeedEngineFirm.Proof.Dispute.PadsSent
import Refine.SeedEngineFirm.Proof.Dispute.Turns
/-! # The answers on pads, one by one -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {a : walk.pads.Under} {p i e : ℕ} {c : Carrier} {sets : List ℕ} {base : field.Base} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))}
  {y : List Bytes}
/-- The factor of a place in the element of holder h. -/
def factorAt (C : Dead R T) (P : Plan) (l : Load) (h : ℕ) (a : ℕ × ℕ × ℕ × ℕ) : R := C.pick (indicatorAt P.terms l.slots h a.1) * C.z ^ a.2.1
theorem ok_then {α β : Type} {g : Result α} {z} (e : g = ok z) {f : α → Result β} {post} (h : f z ⦃ post ⦄) : (g >>= f) ⦃ post ⦄ := by
  rw [e, bind_tc_ok]; exact h
theorem four_at {z : Array Usize 4#usize} {z0 z1 z2 z3} (e : z.val = [z0, z1, z2, z3]) : z.index_usize 0#usize = ok z0 ∧ z.index_usize 1#usize = ok z1 ∧
    z.index_usize 2#usize = ok z2 ∧ z.index_usize 3#usize = ok z3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Array.index_usize, e]
theorem Under.entry (h : Under C b a p i c e sets) (k : Usize) (hk : k.val < (entries b.P c.load e).length) : ∃ z, ∃ z0 z1 z2 z3 : Usize,
    a.all.index_usize k = ok z ∧ z.val = [z0, z1, z2, z3] ∧ (z0.val, z1.val, z2.val, z3.val) = (entries b.P c.load e)[k.val] := by
  have l := h.length
  obtain ⟨z, e1, ez⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec a.all k (by simpa [l] using hk))
  have := congrArg (·[k.val]?) h.all.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (show k.val < a.all.val.length by omega), ← ez, Option.map_some,
    Option.some.injEq] at this
  obtain ⟨z0, z1, z2, z3, e⟩ : ∃ z0 z1 z2 z3, z.val = [z0, z1, z2, z3] := List.length_eq_four.1 z.property
  exact ⟨z, z0, z1, z2, z3, e1, e, by simpa [e, nats, Prod.ext_iff] using this⟩
theorem Under.packed (h : Under C b a p i c e sets) {k} (hk : k < (entries b.P c.load e).length) : c.load.Packed := by
  by_contra n; simp [(h.bundle.2 n).2] at hk
theorem bundle_spec (h : On C I u b) (hb : IsBase C b.P base) (ha : Under C b a p i c e sets) (me : Usize) (hm : me.val < b.P.terms.n.val)
    {own : Slice (Array U64 8#usize)} {l} (ho : List.Forall₂ C.IsPt own.val l) (hl : l.length = (entries b.P c.load e).length) :
    walk.pads.bundle b.P.terms base a me own ⦃ r => C.IsPt r (List.zipWith (factorAt C b.P c.load me.val · * ·) (entries b.P c.load e) l).sum ⦄ := by
  have hP := h.framed.terms
  have S := h.laws.smalls hP _ hb
  have lo := ho.length_eq
  unfold walk.pads.bundle walk.pads.bundle_loop
  refine spec_bind ha.load fun ld hld => ?_
  refine index_loop _ (fun k r => C.IsPt r ((List.zipWith (factorAt C b.P c.load me.val · * ·) (entries b.P c.load e) l).take k).sum) _ _ _ _ (by simp)
    (near_zero h.laws hP hb (by simp [nats])) ?_ ?_
  · intro k it it' s hk e' hs
    have hk : k.val < (entries b.P c.load e).length := by simpa [lo, hl] using hk
    obtain ⟨f1, -, -, -, f2⟩ := ha.all.2.2 _ (List.getElem_mem hk)
    have sl := hld.fields.2.2.2.2.1
    obtain ⟨z, j, j1, _, _, e1, ez, et⟩ := ha.entry k hk
    simp only [walk.pads.bundle_loop.body, e', bind_tc_ok]
    refine ok_then e1 (ok_then (four_at ez).1 ?_)
    rw [← et] at f1 f2
    refine spec_bind (indicator_spec h.laws hP hb me j _ hm (by have := (ha.bundle.1 (ha.packed hk)).1; rwa [← sl] at this) f1) fun f hf => ?_
    refine ok_then e1 (ok_then (four_at ez).2.1 ?_)
    refine spec_bind (S.power j1 f2) fun g hg => spec_bind (S.mul _ _ _ _ hf (S.near _ _ hg)) fun m1 h1 => ?_
    step as ⟨o, eo⟩
    have hv : C.IsPt o (l[k.val]'(by omega)) := by rw [eo]; exact (List.forall₂_iff_get.1 ho).2 k.val (by omega) (by omega)
    refine spec_bind (S.mul _ _ _ _ (S.near _ _ h1) (S.near _ _ hv)) fun m2 h2 => spec_bind (S.add _ _ _ _ (S.near _ _ hs) (S.near _ _ h2)) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.sum_append, List.sum_singleton, List.getElem_zipWith, ← et, factorAt, ← sl]
    exact hr
  · intro it it' s e' hs
    simp only [walk.pads.bundle_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo, hl])] at hs⟩
theorem repeats_spec (h : On C I u b) (hb : IsBase C b.P base) (ha : Under C b a p i c e sets) (n : Usize) (hn : n.val ≤ 22)
    {own : Slice (Array U64 8#usize)} {l} (ho : List.Forall₂ C.IsPt own.val l) (hl : l.length = (entries b.P c.load e).length) {z t}
    (hz : c.load.Packed → C.IsPt z t) : walk.pads.repeats base a n own z ⦃ r =>
      (r = true ↔ ∀ s ∈ (entries b.P c.load e).zip l, s.1.2.2 = (p, i) → C.Agree n.val s.2 t) ⦄ := by
  have hP := h.framed.terms
  have S := h.laws.smalls hP _ hb
  have lo := ho.length_eq
  unfold walk.pads.repeats walk.pads.repeats_loop
  refine index_loop _ (fun k (r : Bool) => r = true ↔ ∀ s ∈ ((entries b.P c.load e).zip l).take k, s.1.2.2 = (p, i) → C.Agree n.val s.2 t) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro k it it' g hk e' hg
    have hk : k.val < (entries b.P c.load e).length := by simpa [lo, hl] using hk
    obtain ⟨w, _, _, j, j1, e1, ez, et⟩ := ha.entry k hk
    simp only [walk.pads.repeats_loop.body, e', bind_tc_ok]
    refine ok_then e1 (ok_then (four_at ez).2.2.1 (ok_then e1 (ok_then (four_at ez).2.2.2 ?_)))
    step as ⟨o, eo⟩
    have hv : C.IsPt o (l[k.val]'(by omega)) := by rw [eo]; exact (List.forall₂_iff_get.1 ho).2 k.val (by omega) (by omega)
    refine spec_bind (agree_spec h.laws hP hb (S.near _ _ hv) (S.near _ _ (hz (ha.packed hk))) n hn) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.forall_mem_append, List.forall_mem_singleton, List.getElem_zip, ← et, ← hg,
      Bool.and_eq_true, ← ha.place.1, ← ha.place.2.1]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, UScalar.eq_equiv, hr, Prod.mk.injEq, List.get_eq_getElem]
    tauto
  · intro it it' g e' hg
    simp only [walk.pads.repeats_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo, hl])] at hg⟩
theorem bits_spec' {bits ring} (h : FirmRing bits ring) (hb : bits ≤ 22) : walk.bits ring ⦃ n => n.val = bitsOf ring ∧ n.val ≤ 22 ⦄ := by
  rcases h with (r | r | r | r) | (r | r) | ⟨_, -, ⟨r, c⟩ | ⟨r, c⟩⟩ <;> subst r <;> simp [walk.bits, bitsOf]; omega

/-- What an answer holds, and whether it gives the message of holder h. -/
def saidAt (C : Dead R T) (v : View R) (p i : ℕ) (c : Carrier) (e : ℕ) (sets : List ℕ) (h : ℕ) (z : Bytes) : Option (List R × List (ℕ × Bytes × R)) :=
  let own := sets.filter (·.testBit h)
  ((readAll z (itemsTo C v p i c e own) (some 0)).bind fun q => if q.2 = z.length then some q.1 else none).map (saidOf (entries v.P c.load e).length own)
def Gives' (C : Dead R T) (v : View R) (log : ℕ → ℕ → Bytes) (p i : ℕ) (c : Carrier) (e : ℕ) (t : R) (h : ℕ) (s : Option (List R × List (ℕ × Bytes × R))) : Prop :=
  let all := entries v.P c.load e; let ring := (step v.P p).ring
  ∃ y ∈ s, ∃ m ∈ vectorOf log v.P p c h,
    let sum := (if c.load.Packed then (List.zipWith (factorAt C v.P c.load h · * ·) all y.1).sum else t) +
      (y.2.map fun a => keyWeight C v c.load h a.1 * a.2.2).sum
    (∀ a ∈ all.zip y.1, a.1.2.2 = (p, i) → C.Agree (bitsOf ring) a.2 t) ∧
      if IsWhole ring then C.lane ring m e = sum else C.Agree (bitsOf ring) (C.lane ring m e) sum
theorem readAll_prefix {z : Bytes} : ∀ {l l' : List (ℕ × (Bytes → Option R))} {k q}, readAll z (l ++ l') k = some q →
    ∃ q' ∈ readAll z l k, q'.1 = q.1.take l.length
  | [], _, k, s, e => by cases k <;> simp_all [readAll, readAll_none]
  | t :: l, l', k, _, e => by
    obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨w, ew, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨s, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨q', h1, h2⟩ := readAll_prefix e'
    exact ⟨((b, w) :: q'.1, q'.2), by simp [readAll, eb, ew, Option.mem_def.1 h1], by simp [h2]⟩
theorem hear_spec (h : On C I d.v v.toSeen) (hl : Full v.P ⟨d.log⟩) (ha : Under C v.toSeen a p i c e sets) (hx : Answered x y) (me j : Usize)
    (m : me.val ∈ listed (step v.P p).senders.val) (hj : j.val < y.length) {l : Slice (sums.Value T)} {terms}
    (ht : List.Forall₂ (IsValue C (IsWhole (step v.P p).ring)) l.val terms) (hr : ByRank v.P terms) {t}
    (hs : Safe y (step v.P p).senders.val sets.length me.val 0 t) : walk.pads.hear I (d, a) (me, j) l x t ⦃ r t' =>
      let s := saidAt C v p i c e sets me.val y[j.val]!
      ∃ own good, r = .Ok (own, good) ∧ (∃ w, List.Forall₂ C.IsPt own.val w ∧ w.length = (entries v.P c.load e).length ∧ ∀ z ∈ s, z.1 = w) ∧
        (good = true ↔ Gives' C v (logOf ⟨d.log⟩) p i c e (terms.getD (rank v.P me.val) 0) me.val s) ∧
        Safe y (step v.P p).senders.val sets.length me.val sets.length t' ∧
        ∀ q, Hears y sets t q → ∀ z ∈ s, Hears y sets t' (q ++ z.2.map fun a => (a.1, me.val, a.2.1)) ⦄ := by
  have L := h.laws
  have hP := h.framed.terms
  obtain ⟨lt, bit⟩ := mem_listed.1 m
  have sub := (h.framed.steps _ ha.lane.1).2.2.2.2.2.2.1
  have mp : me.val ∈ listed (preparers v.P) := mem_listed.2 ⟨lt, by rw [← sub, Nat.testBit_and] at bit; simpa using (Bool.and_eq_true _ _ ▸ bit).2⟩
  have hm := h.member mp
  have rk := rank_below mp
  have lt' := ht.length_eq
  have fr := h.facts.rings p ha.lane.1
  unfold ByRank at hr
  unfold walk.pads.hear
  simp only [uncurry_apply_pair, L.rings.1, bind_tc_ok, lift]
  refine spec_bind h.base fun base hb => ?_
  have S := L.smalls hP _ hb
  rw [h.sees.1]
  refine spec_bind (step_at _ (ha.place.1 ▸ ha.lane.1)) fun s es => ?_
  rw [ha.place.1] at es
  subst es
  have := Nat.pow_pos (n := me.val) (show 0 < 2 by omega)
  refine spec_bind (one_shift me lt) fun i0 e0 => spec_bind (U32.sub_spec (by simp [e0])) fun i1 e1 => ?_
  refine spec_bind (rank_spec v.P i1 (me := me.val) (by simpa [e0] using e1.1)) fun i3 er => ?_
  generalize UScalar.cast .Usize i3 = r at er ⊢
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (hx.at j hj)
  obtain ⟨z, ez, eb, -⟩ := spec_imp_exists ho
  refine spec_bind (reader_new z) fun r1 h1 => ?_
  simp only [eo, ez, bind_tc_ok]
  refine spec_bind (smalls_spec L hP hb _ (by simpa using ha.all.2.1) h.words h1) ?_
  rintro ⟨own, r2⟩ ⟨h2, w, w1, w2, w3⟩
  simp only [vec_len_val, ha.length, eb] at h2 w2 w3
  step as ⟨tv, etv⟩
  have htv : IsValue C (IsWhole (step v.P p).ring) tv (terms.getD (rank v.P me.val) 0) := by
    rw [etv, List.getD_eq_getElem _ _ (by omega)]; simpa [er] using (List.forall₂_iff_get.1 ht).2 r.val (by omega) (by omega)
  refine spec_bind (Pₘ := fun s => Acc C (IsWhole (step v.P p).ring) s (if c.load.Packed then
    (List.zipWith (factorAt C v.P c.load me.val · * ·) (entries v.P c.load e) w).sum else terms.getD (rank v.P me.val) 0)) ?_ fun sum hsum => ?_
  · unfold walk.pads.before
    refine spec_bind ha.load fun ld hld => spec_bind (packed_spec hld) fun pk hpk => ?_
    split
    · next k =>
      obtain ⟨zz, hz, zero⟩ := L.whole.zero
      simp only [L.rings.1, bind_tc_ok, hz, if_pos (hpk.1 k)]
      refine spec_bind (h.sees.1 ▸ h.base) fun b1 hb1 => spec_bind (bundle_spec h hb1 ha me hm (own := own.deref) (by simpa using w1) w2) fun s hs' => ?_
      exact (spec_ok _).2 ⟨zero.1, ⟨_, (L.smalls hP _ hb1).near _ _ hs', fun _ => rfl⟩, fun n => absurd n (ha.bundle.1 (hpk.1 k)).2.1⟩
    · next k =>
      rw [if_neg (mt hpk.2 k)]
      refine (spec_ok _).2 ⟨htv.1.1, ?_, fun _ => htv.1.2⟩
      have := htv.2
      split at this
      exacts [⟨0, S.near _ _ (near_zero L hP hb this), fun n => absurd ‹_› n⟩, ⟨_, S.near _ _ this, fun _ => rfl⟩]
  refine spec_bind (add_keys_spec h hb ha hx me j hm m hj (t₀ := t) ⟨fun s' es' => ?_, hs, ⟨_, hsum, fun q _ => (add_zero _).symm⟩,
    fun q hq _ _ => by simpa [saidOf, ownTo] using hq⟩) ?_
  · obtain rfl : s' = z := Slice.eq_iff .. |>.2 (bytes_inj.1 (es'.trans eb.symm))
    simpa [itemsTo, itemsOf, ownTo] using h2
  rintro ⟨r3, sum1, t1⟩ ⟨a1, a2, ⟨sw, ⟨b1, ⟨sw', b2, b3⟩, b4⟩, a3⟩, a4⟩
  simp only [ownTo, List.take_length] at a1 a3 a4
  refine spec_bind (message_spec h hl ha me r m er) ?_
  rintro _ ⟨sent, cnt, mv, planes, rfl, em, p1, p2, p3, p4, p5⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
  have rg := (Classical.em _).imp (L.classes _ fr ha.lane.2.2).1 (L.classes _ fr ha.lane.2.2).2
  refine spec_bind (value_of L hP hb rg p1 p2 p3 p4 (ha.place.2.2 ▸ p5)) fun sh hsh => spec_bind (bits_spec' fr h.facts.wires.1) fun n ⟨en, n22⟩ => ?_
  rw [ha.place.2.2] at hsh
  step as ⟨tv', etv'⟩
  obtain rfl : tv = tv' := etv.trans etv'.symm
  refine spec_bind (repeats_spec h hb ha n n22 (own := own.deref) (by simpa using w1) w2 fun k => by
    simpa only [if_neg (ha.bundle.1 k).2.1] using htv.2) fun g1 hg1 => ?_
  refine spec_bind (Pₘ := fun g : Bool => g = true ↔ if IsWhole (step v.P p).ring then C.lane (step v.P p).ring mv e = sw
    else C.Agree (bitsOf (step v.P p).ring) (C.lane (step v.P p).ring mv e) sw) ?_ fun g2 hg2 => ?_
  · unfold walk.pads.equal
    refine spec_bind (ring_whole _) fun wh hw => ?_
    split
    · next k => exact spec_mono (L.same _ _ hsh.1.1 b1) fun g hg => by rw [hg, if_pos (hw.1 k), hsh.1.2, b4 (hw.1 k)]
    · next k =>
      have nw := mt hw.2 k
      refine spec_bind (bits_spec' fr h.facts.wires.1) fun n' ⟨en', n22'⟩ => ?_
      exact spec_mono (agree_spec L hP hb (S.near _ _ (by simpa only [if_neg nw] using hsh.2)) b2 n' n22') fun g hg => by rw [hg, if_neg nw, en', b3 nw]
  refine spec_bind (reader_ends (a1 z eb)) fun g3 hg3 => (spec_ok _).2 ?_
  have lz : z.val.length = y[j.val]!.length := by rw [← eb]; simp [bytes]
  have said : ∀ s ∈ saidAt C v p i c e sets me.val y[j.val]!, ∃ q ∈ readAll y[j.val]! (itemsTo C v p i c e (sets.filter (·.testBit me.val))) (some 0),
      q.2 = y[j.val]!.length ∧ s = saidOf (entries v.P c.load e).length (sets.filter (·.testBit me.val)) q.1 ∧ s.1 = w := fun s hs => by
    obtain ⟨q1, e1, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨q, eq, e1⟩ := Option.bind_eq_some_iff.1 e1
    split at e1 <;> simp only [Option.some.injEq, reduceCtorEq] at e1
    subst e1
    obtain ⟨q', e2, e3⟩ := readAll_prefix (l := List.replicate _ _) eq
    exact ⟨q, eq, ‹_›, rfl, by rw [← w3 q' e2, e3]; simp [saidOf]⟩
  refine ⟨own, _, rfl, ⟨w, w1, w2, fun s hs => (said s hs).choose_spec.2.2.2⟩, ?_, a2, fun q hq s hs => ?_⟩
  · simp only [Bool.and_eq_true, hg1, hg2, hg3, en, Gives', em, Option.mem_def, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨⟨k1, k2⟩, k3⟩
      obtain ⟨q, eq, e2⟩ := Option.map_eq_some_iff.1 k3
      have hs : saidAt C v p i c e sets me.val y[j.val]! = some (saidOf (entries v.P c.load e).length (sets.filter (·.testBit me.val)) q.1) := by
        simp only [saidAt, eq, Option.bind_some, e2, lz, if_true]; rfl
      have e3 := (said _ hs).choose_spec.2.2.2
      exact ⟨_, hs, by rw [e3]; exact k1, by rw [e3, ← a3 q eq]; exact k2⟩
    · rintro ⟨s, hs, k1, k2⟩
      obtain ⟨q, eq, e2, rfl, e3⟩ := said s hs
      rw [e3] at k1 k2
      exact ⟨⟨k1, a3 q eq ▸ k2⟩, by rw [eq, lz, ← e2]; rfl⟩
  · obtain ⟨q', eq, -, rfl, -⟩ := said s hs
    exact a4 q hq q' eq

end Refine.SeedEngineFirm.Dispute
