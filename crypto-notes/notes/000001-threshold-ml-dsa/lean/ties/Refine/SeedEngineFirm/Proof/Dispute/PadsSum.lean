import Refine.SeedEngineFirm.Proof.Dispute.PadsKeys
/-! # The parts and the weighted keys of one answer -/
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

variable {a : walk.pads.Under} {p i e : ℕ} {c : Carrier} {sets : List ℕ} {base : field.Base} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
/-- The value holds z in the form that counts. -/
def Acc (C : Dead R T) (whole : Prop) (s : sums.Value T) (z : R) : Prop :=
  C.good s.whole ∧ (∃ w, Near C s.small w ∧ (¬ whole → w = z)) ∧ (whole → C.el s.whole = z)
/-- The pieces of an answer with the keys of the sets own. ownTo gives those of the first k sets that contain h. -/
def itemsTo (C : Dead R T) (v : View R) (p i : ℕ) (c : Carrier) (e : ℕ) (own : List ℕ) : List (ℕ × (Bytes → Option R)) :=
  itemsOf C (entries v.P c.load e).length (fun B => valueBytes (siteOf v.P v.rid v.views p c i B))
    (fun B => keyValue C (step v.P p).ring (siteOf v.P v.rid v.views p c i B)) own
def ownTo (sets : List ℕ) (h k : ℕ) : List ℕ := (sets.take k).filter (·.testBit h)
theorem value_bytes {s : Site} (h : Bounded s) : valueBytes s ≤ 1472 := by
  have := valueBits_le s
  have c : s.count ≤ 512 := h.2.2.1.trans (by split <;> omega)
  have := Nat.mul_le_mul c this
  unfold valueBytes; omega
theorem small_size {P} (L : Laws C P I) : C.size False ≤ 24 := by
  rw [Dead.size, if_neg id]; exact Nat.mul_le_mul L.shape.2.1 L.shape.2.2.2.1
theorem Reads.good {r z k} (h : Reads r z k) : r.good = true ↔ k.isSome := by cases k <;> simp [show r.good = _ from by first | exact h.2 | exact h.2.1]

theorem smalls_spec {P} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) (n : Usize) (hn : n.val < 2 ^ 36) (W : Words64) {r s}
    (h : Reads r s (some 0)) : walk.pads.smalls base n r s ⦃ own r' => let z := readAll (bytes s.val) (.replicate n.val (C.size False, C.take False)) (some 0)
      Reads r' s (z.map (·.2)) ∧ ∃ l, List.Forall₂ C.IsPt own.val l ∧ l.length = n.val ∧ ∀ q ∈ z, q.1.map (·.2) = l ⦄ := by
  have := umax W
  unfold walk.pads.smalls walk.pads.smalls_loop
  refine index_loop _ (fun k (t : field.Reader × alloc.vec.Vec (Array U64 8#usize)) =>
    let z := readAll (bytes s.val) (.replicate k (C.size False, C.take False)) (some 0)
    Reads t.1 s (z.map (·.2)) ∧ ∃ l, List.Forall₂ C.IsPt t.2.val l ∧ l.length = k ∧ ∀ q ∈ z, q.1.map (·.2) = l) _ _ _ _ (by simp)
    ⟨h, [], .nil, rfl, by simp [readAll]⟩ ?_ ?_
  · rintro k it it' ⟨r, o⟩ hk e ⟨h1, l, h2, h3, h4⟩
    have lo : o.val.length = k.val := h2.length_eq.trans h3
    simp only [walk.pads.smalls_loop.body, e, bind_tc_ok]
    refine spec_bind (reader_small L hP hb h1) ?_
    rintro ⟨w, r'⟩ ⟨⟨z, hz, ez⟩, h5⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.replicate_succ']
    dsimp only
    rw [readAll_next]
    refine ⟨h5, l ++ [z], eo ▸ List.rel_append h2 (.cons hz .nil), by simp [h3], fun q hq => ?_⟩
    rw [readAll_snoc] at hq
    obtain ⟨t, et, hq⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨b, eb, hq⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 hq
    rw [List.map_append, h4 t et, ez u (by simp only [nextValue, et, Option.map_some, eb, Option.bind_some]; exact eu)]; rfl
  · rintro it it' ⟨r, o⟩ e h
    simp only [walk.pads.smalls_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The state after the keys before number k in the answer of rank j, which holder h gave. -/
def Added (C : Dead R T) (v : View R) (p i : ℕ) (c : Carrier) (e : ℕ) (sets : List ℕ) (y : List Bytes) (U h j : ℕ) (z₀ : R) (t₀ : walk.pads.Heard) (k : ℕ)
    (r : field.Reader) (sum : sums.Value T) (t : walk.pads.Heard) : Prop :=
  let own := ownTo sets h k; let n := (entries v.P c.load e).length; let z := readAll y[j]! (itemsTo C v p i c e own) (some 0)
  (∀ s : Slice U8, bytes s.val = y[j]! → Reads r s (z.map (·.2))) ∧ Safe y U sets.length h k t ∧
  (∃ w, Acc C (IsWhole (step v.P p).ring) sum w ∧ ∀ q ∈ z, w = z₀ + ((saidOf n own q.1).2.map fun a => keyWeight C v c.load h a.1 * a.2.2).sum) ∧
  ∀ l, Hears y sets t₀ l → ∀ q ∈ z, Hears y sets t (l ++ (saidOf n own q.1).2.map fun a => (a.1, h, a.2.1))
theorem add_key_spec (h : On C I u v.toSeen) (hb : IsBase C v.P base) (ha : Under C v.toSeen a p i c e sets) (hx : Answered x y) {U} (me j k at' : Usize)
    (hm : me.val < v.P.terms.n.val) (m : me.val ∈ listed U) (hj : j.val < y.length) (hk : k.val < sets.length) {z₀ t₀ r sum t}
    (hs : Added C v p i c e sets y U me.val j.val z₀ t₀ k.val r sum t)
    (e1 : at'.val = ((itemsTo C v p i c e (ownTo sets me.val k.val)).map (·.1)).sum) (e2 : at'.val ≤ 2 ^ 41 + 1472 * k.val) :
    walk.pads.add_key I (v.P, a, base) (me, j) (x, k, at') r sum t ⦃ at1 r' sum' t' => Added C v p i c e sets y U me.val j.val z₀ t₀ (k.val + 1) r' sum' t' ∧
      at1.val = ((itemsTo C v p i c e (ownTo sets me.val (k.val + 1))).map (·.1)).sum ∧ at1.val ≤ 2 ^ 41 + 1472 * (k.val + 1) ⦄ := by
  have L := h.laws
  have hP := h.framed.terms
  have S := L.smalls hP _ hb
  have um := umax h.words
  have n31 := hP.2.2.1
  obtain ⟨ls, l32⟩ := ha.keys
  obtain ⟨s1, s2, ⟨w, ⟨g1, ⟨w', g2, g3⟩, g4⟩, s3⟩, s4⟩ := hs
  unfold walk.pads.add_key
  simp only [uncurry_apply_pair]
  step as ⟨B, eB⟩
  have eB : B.val = sets[k.val] := by simp [eB, ← ha.sets.1, nats]
  refine spec_bind ha.load fun l hl => ?_
  step as ⟨sh, esh⟩
  simp only [lift, bind_tc_ok]
  have bit : (sh &&& 1#u32 = 0#u32) ↔ ¬ sets[k.val].testBit me.val := by
    rw [UScalar.eq_equiv, UScalar.val_and, esh, eB, Nat.testBit]; simp [Nat.and_comm]
  have eo : ownTo sets me.val (k.val + 1) = ownTo sets me.val k.val ++ if sets[k.val].testBit me.val then [sets[k.val]] else [] := by
    rw [ownTo, List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_singleton, cond_eq_ite]; rfl
  split
  · next z =>
    rw [if_neg (bit.1 z), List.append_nil] at eo
    refine (spec_ok _).2 ⟨?_, eo ▸ e1, by omega⟩
    unfold Added; rw [eo]
    exact ⟨s1, s2.mono (.inr ⟨rfl, Nat.le_succ _⟩), ⟨w, ⟨g1, ⟨w', g2, g3⟩, g4⟩, s3⟩, s4⟩
  next z =>
  rw [if_pos (not_not.1 (mt bit.2 z))] at eo
  obtain ⟨-, -, rg, -, -, -, pad⟩ := carrier_facts h.facts ha.lane.1 ha.carrier.1
  have pd := pad i ha.lane.2.1
  have bd := h.facts.sites _ _ sets[k.val] pd c ha.carrier.1
  have vb := value_bytes bd
  refine spec_bind (spot_of h.words h.facts ha.carrier.1 ha.carrier.2 a.lane B (ha.place.2.1 ▸ pd)) fun sp hsp => ?_
  rw [ha.place.2.1, eB] at hsp
  refine spec_bind (hx.at j hj) fun o ho => spec_bind ho fun s ⟨es, _⟩ => ?_
  rw [hl.fields.2.1, rg]
  refine spec_bind (spot_take h hb ha.carrier.1 pd ha.lane.2.2 hsp (s1 s es)) ?_
  rintro ⟨val, r'⟩ ⟨⟨q, ⟨q1, q2⟩, q3⟩, r1⟩
  have nq : ∃ q', Near C val.small q' ∧ (¬ IsWhole (step v.P p).ring → q' = q) := by
    split at q2
    exacts [⟨0, S.near _ _ (near_zero L hP hb q2), fun n => absurd ‹_› n⟩, ⟨q, q2, fun _ => rfl⟩]
  obtain ⟨q', n1, n2⟩ := nq
  refine spec_bind (key_weight_spec h hb hl (fun k => (ha.bundle.1 k).1) me hm B) fun wt hw => spec_bind (S.mul _ _ _ _ hw n1) fun m1 hm1 => ?_
  refine spec_bind (S.add _ _ _ _ g2 (S.near _ _ hm1)) fun m2 hm2 => spec_bind (L.small _ _ _ hb hw.1) fun t2 h2 => ?_
  refine spec_bind (L.whole.times' h2 q1) fun t3 h3 => spec_bind (L.whole.plus' ⟨g1, rfl⟩ h3) fun t4 h4 => ?_
  refine spec_bind (spot_bytes h.words hsp bd) fun n en => ?_
  have ei : itemsTo C v p i c e (ownTo sets me.val (k.val + 1)) = itemsTo C v p i c e (ownTo sets me.val k.val) ++
      [(n.val, keyValue C (step v.P p).ring (siteOf v.P v.rid v.views p c i sets[k.val]))] := by rw [eo, en]; simp [itemsTo, itemsOf]
  rw [es, ← en, ← readAll_next _ _ (n.val, _), ← ei] at r1
  have ls' : s.val.length = y[j.val]!.length := by rw [← es]; simp [bytes]
  have next : ∀ t ∈ readAll y[j.val]! (itemsTo C v p i c e (ownTo sets me.val (k.val + 1))) (some 0),
      ∃ t' ∈ readAll y[j.val]! (itemsTo C v p i c e (ownTo sets me.val k.val)) (some 0), t.2 = at'.val + n.val ∧
        (saidOf (entries v.P c.load e).length (ownTo sets me.val (k.val + 1)) t.1).2 =
          (saidOf (entries v.P c.load e).length (ownTo sets me.val k.val) t'.1).2 ++ [(sets[k.val], (y[j.val]!.drop at'.val).take n.val, q)] := by
    intro t ht
    rw [ei, readAll_snoc] at ht
    obtain ⟨t', et, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨b, eb, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨u, eu, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨f1, f2⟩ := readAll_facts et
    rw [zero_add, ← e1] at f2
    have l1 : t'.1.length = (entries v.P c.load e).length + (ownTo sets me.val k.val).length := by simpa [itemsTo, itemsOf] using f1
    refine ⟨t', et, by rw [f2], ?_⟩
    rw [q3 u (by rw [es, et, ← en]; simp only [Option.map_some, Option.mem_def]; rw [eb]; exact eu)]
    simp only [nextBytes, Option.bind_some, f2] at eb
    split at eb <;> simp only [Option.some.injEq, reduceCtorEq] at eb
    rw [saidOf, saidOf, eo, List.drop_append_of_le_length (by omega), List.zip_append (by simp; omega), ← eb]; rfl
  refine spec_bind (Pₘ := fun d : walk.pads.Said => d.by = me ∧ Inside' y d ∧ (r'.good = true → padSaid y d = (me.val, (y[j.val]!.drop at'.val).take n.val))) ?_ ?_
  · unfold walk.pads.place_of
    simp only [uncurry_apply_pair]
    split
    · next g =>
      obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (r1.good.1 g)
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ef
      obtain ⟨_, -, e3, -⟩ := next t ht
      have := r1.1
      rw [ef] at r1
      have := r1.2.2
      step as ⟨f, ef⟩
      exact ⟨⟨hj, by simp; omega, by simp only; omega⟩, fun _ => by simp [padSaid, ef]⟩
    · next g => exact (spec_ok _).2 ⟨rfl, ⟨hj, le_rfl, Nat.zero_le _⟩, fun k => absurd k g⟩
  rintro d ⟨rfl, d1, d2⟩
  refine spec_bind (note_spec hx ha.sets.2 k hk s2 d1 m) fun t' ⟨u1, u2⟩ => spec_bind (spot_bytes h.words hsp bd) fun n' en' => ?_
  step as ⟨at1, e3⟩
  refine ⟨⟨fun s' es' => ?_, u1, ⟨w + keyWeight C v c.load d.by.val B.val * q, ⟨h4.1, ⟨_, S.near _ _ hm2, fun k => by rw [g3 k, n2 k]⟩,
    fun k => by rw [h4.2, g4 k]⟩, fun t ht => ?_⟩, fun l hl t ht => ?_⟩, by rw [ei, e3, e1, en', en]; simp, by omega⟩
  · obtain rfl : s' = s := Slice.eq_iff .. |>.2 (bytes_inj.1 (es'.trans es.symm))
    exact r1
  · obtain ⟨t', ht', -, e4⟩ := next t ht
    rw [e4, List.map_append, List.sum_append, s3 t' ht', eB, add_assoc]; simp
  · obtain ⟨t', ht', -, e4⟩ := next t ht
    have := u2 _ (s4 l hl t' ht')
    rwa [d2 (r1.good.2 (by rw [ht]; rfl)), getElem!_pos sets _ hk, List.append_assoc, ← List.map_singleton (f := fun a : ℕ × Bytes × R => (a.1, d.by.val, a.2.1))
      (a := (sets[k.val], (y[j.val]!.drop at'.val).take n.val, q)), ← List.map_append, ← e4] at this
theorem add_keys_spec (h : On C I u v.toSeen) (hb : IsBase C v.P base) (ha : Under C v.toSeen a p i c e sets) (hx : Answered x y) {U} (me j : Usize)
    (hm : me.val < v.P.terms.n.val) (m : me.val ∈ listed U) (hj : j.val < y.length) {z₀ t₀ r sum t}
    (hs : Added C v p i c e sets y U me.val j.val z₀ t₀ 0 r sum t) : walk.pads.add_keys I (v.P, a, base) (me, j) x r sum t ⦃ r' sum' t' =>
      Added C v p i c e sets y U me.val j.val z₀ t₀ sets.length r' sum' t' ⦄ := by
  have um := umax h.words
  have sz := small_size h.laws
  have la := ha.all.2.1
  have := Nat.mul_le_mul la.le sz
  unfold walk.pads.add_keys walk.pads.Under.count walk.pads.Under.keys walk.pads.add_keys_loop
  simp only [uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (h.laws.smalls h.framed.terms _ hb).size fun n en => spec_bind (Usize.mul_spec (by simp [en]; omega)) fun at0 e0 => ?_
  refine index_loop _ (fun k (s : field.Reader × sums.Value T × walk.pads.Heard × Usize) => Added C v p i c e sets y U me.val j.val z₀ t₀ k s.1 s.2.1 s.2.2.1 ∧
    s.2.2.2.val = ((itemsTo C v p i c e (ownTo sets me.val k)).map (·.1)).sum ∧ s.2.2.2.val ≤ 2 ^ 41 + 1472 * k) _ _ _ _ (by simp)
    ⟨hs, by simp [e0, en, itemsTo, itemsOf, ownTo, ha.length], by simp [e0, en]; omega⟩ ?_ ?_
  · rintro k it it' ⟨r, s, t, at'⟩ hk e' ⟨h1, h2, h3⟩
    simp only [walk.pads.add_keys_loop.body, e', bind_tc_ok]
    refine spec_bind (add_key_spec h hb ha hx me j k at' hm m hj (by simpa [ha.keys.1] using hk) h1 h2 h3) ?_
    rintro ⟨_, _, _, _⟩ g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro it it' ⟨r, s, t, at'⟩ e' ⟨h1, -⟩
    simp only [walk.pads.add_keys_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ha.keys.1] using h1⟩

end Refine.SeedEngineFirm.Dispute
