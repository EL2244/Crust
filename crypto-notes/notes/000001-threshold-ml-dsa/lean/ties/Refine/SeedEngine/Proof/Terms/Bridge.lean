import Refine.SeedEngine.Proof.Rings.Terms
import Refine.SeedEngine.Proof.Primes.Terms
import Refine.SeedEngine.Proof.Terms.Base
import Refine.SeedEngine.Proof.Plan.Codes
/-! # From the words of the store to its vectors, modulo 2^n and P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Words (words HasWords ringAt polys formAt maskedAt wordAt HasP)
namespace Bridge
section
variable {R S : Type} [CommRing R] [CommRing S] {c : ℕ}
theorem starAt_map (φ : R →+* S) (p : ℕ) (x s : ℕ → R) (g i : ℕ) : φ (starAt p x s g i) = starAt p (φ <| x ·) (φ <| s ·) g i := by
  simp only [starAt, map_sum, map_mul, apply_ite φ, map_one, map_neg]
theorem formAt_map (φ : R →+* S) (x : ℕ → ℕ → R) (p f i) : φ (formAt x p f i) = formAt (fun w i => φ (x w i)) p f i := by
  unfold formAt
  cases f.star <;> cases f.linear <;> simp [starAt_map, map_list_sum, Function.comp_def]
theorem maskedAt_map (φ : R →+* S) (x : ℕ → ℕ → R) (p t i) : φ (maskedAt x p t i) = maskedAt (fun w i => φ (x w i)) p t i := by
  unfold maskedAt
  cases t.form <;> cases t.mask <;> simp [formAt_map]
theorem getD_range (X : ℕ → R) {N k : ℕ} (h : k < N) : ((List.range N).map X).getD k 0 = X k := by simp [List.getD_eq_getElem?_getD, h]
theorem starOf_range (X Y : ℕ → R) {N p : ℕ} (h : ∀ i < c, 256 * (p * (i / 256) + p) ≤ N) :
    starOf c ((List.range N).map X) ((List.range (256 * p)).map Y) = (List.range c).map fun i => starAt p X Y (i / 256) (i % 256) := by
  refine List.map_congr_left fun i hi => ?_
  have := h i (List.mem_range.1 hi)
  rw [List.length_map, List.length_range, Nat.mul_div_cancel_left _ (by norm_num)]
  refine sum_congr rfl fun l hl => sum_congr rfl fun b hb => ?_
  have := mem_range.1 hl
  have := mem_range.1 hb
  beta_reduce
  rw [getD_range X (by omega), getD_range Y (by omega)]
theorem zip_range (f : R → R → R) (y z : ℕ → R) :
    List.zipWith f ((List.range c).map y) ((List.range c).map z) = (List.range c).map fun i => f (y i) (z i) := by
  rw [List.zipWith_map, List.zipWith_self]
/-- A reading of vectors that keeps sums and products reads a form lane by lane. -/
structure Reads (ring : Ring) (c : ℕ) (A : Vec → (ℕ → R) → Prop) : Prop where
  zero : A (.zero ring c) fun _ => 0
  add : ∀ {u v y z}, A u y → A v z → A (u.add v) fun i => y i + z i
  mul : ∀ {u v y z}, A u y → A v z → A (u.mul v) fun i => y i * z i
  neg : ∀ {u y}, A u y → A u.neg fun i => -y i
variable {ring : Ring} {A : Vec → (ℕ → R) → Prop} (r : Reads ring c A) {x : ℕ → Vec} {X : ℕ → ℕ → R} {p : Wire × Wire → ℕ}
include r
theorem Reads.evaluate {f : Form} (hw : ∀ w ∈ formWires f, A (x w) (X w))
    (hs : ∀ a ∈ f.star, A (starred ring c (x a.1.val) (x a.2.val)) fun i => starAt (p a) (X a.1.val) (X a.2.val) (i / 256) (i % 256)) :
    A (evaluate x ring c f) (formAt X p f) := by
  have fold (l : List (Wire × Wire)) (h : ∀ a ∈ l, A (x a.1.val) (X a.1.val) ∧ A (x a.2.val) (X a.2.val)) : ∀ u y, A u y →
      A (l.foldl (fun sum a => sum.add ((x a.1.val).mul (x a.2.val))) u) fun i => y i + (l.map fun a => X a.1.val i * X a.2.val i).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro u y e
      simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using
        ih (fun b hb => h b (by simp [hb])) _ _ (r.add e (r.mul (h a (by simp)).1 (h a (by simp)).2))
  have start : A (f.linear.elim (.zero ring c) fun a => x a.val) fun i => f.linear.elim 0 fun a => X a.val i := by
    cases e : f.linear with
    | none => exact r.zero
    | some a => exact hw _ (Words.Rings.linear_wire e)
  have all := fold f.products.val (fun a ha => ⟨hw _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩)),
    hw _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩))⟩) _ _ start
  have same {v y z} (h : A v y) (e : ∀ i, y i = z i) : A v z := funext e ▸ h
  unfold Batch.evaluate
  cases e : f.star with
  | none => exact same all fun i => by rw [formAt, e, Option.elim_none]; ring
  | some a => exact same (r.add all (hs a e)) fun i => by rw [formAt, e, Option.elim_some]; ring
theorem Reads.masked {t : Step} {f : Form} (hf : t.form = some f) (hd : t.dot = none) (e1 : t.ring = ring) (e2 : t.count.val = c) (handed : Vec)
    (hw : ∀ w ∈ formWires f, A (x w) (X w)) (hm : ∀ a ∈ t.mask, A (x a.val) (X a.val))
    (hs : ∀ a ∈ f.star, A (starred ring c (x a.1.val) (x a.2.val)) fun i => starAt (p a) (X a.1.val) (X a.2.val) (i / 256) (i % 256)) :
    A (masked x t handed) (maskedAt X p t) := by
  have := r.evaluate hw hs
  unfold Batch.masked maskedAt
  simp only [hf, Option.elim_some, pointsAt, hd, Option.elim_none, e1, e2]
  cases e : t.mask with
  | none => simpa using this
  | some a => simpa only [Option.elim, sub_eq_add_neg, Vec.sub] using r.add this (r.neg (hm a e))
end

/-! ## Points modulo 2^n -/
variable {P : Plan} {s s' : store.Store} {x : Mem} {p c w : ℕ} {n : Usize}
/-- v holds c points in at least n bits, which are y in n bits. -/
def AtZ (n c : ℕ) (v : Vec) (y : ℕ → Lam n) : Prop := ∃ h l, v = .two h l ∧ n ≤ h ∧ l.map (readAt (genL n)) = (List.range c).map y
theorem AtZ.ls {n : ℕ} {v y} (h : AtZ n c v y) : v.ls n = (List.range c).map y := by obtain ⟨_, _, rfl, -, e⟩ := h; exact e
theorem atZ_self {n : ℕ} (y : ℕ → Lam n) : AtZ n c (.two n ((List.range c).map y)) y := ⟨_, _, rfl, le_rfl, map_readAt_self _⟩
theorem zip_down {n h k : ℕ} (le : n ≤ h) (f : ∀ {j}, Lam j → Lam j → Lam j) (hf : ∀ a b, down le (f a b) = f (down le a) (down le b))
    (a : List (Lam h)) (b : List (Lam k)) : (List.zipWith f a (b.map (readAt (genL h)))).map (readAt (genL n)) =
      List.zipWith f (a.map (readAt (genL n))) (b.map (readAt (genL n))) := by
  simp only [List.map_zipWith, List.zipWith_map_right, List.zipWith_map_left, ← down_eq le, hf, down_readAt]
theorem readsZ (n : Usize) (c : ℕ) : Reads (.Z n) c (AtZ n.val c) where
  zero := by simpa [Vec.zero] using atZ_self (n := n.val) (c := c) fun _ => 0
  add := by
    rintro _ _ y z ⟨h, a, rfl, le, e⟩ ⟨k, b, rfl, -, e'⟩
    exact ⟨h, _, rfl, le, by rw [zip_down le (· + ·) (map_add _), e, e', zip_range]⟩
  mul := by
    rintro _ _ y z ⟨h, a, rfl, le, e⟩ ⟨k, b, rfl, -, e'⟩
    exact ⟨h, _, rfl, le, by rw [zip_down le (· * ·) (map_mul _), e, e', zip_range]⟩
  neg := by
    rintro _ y ⟨h, a, rfl, le, e⟩
    refine ⟨h, _, rfl, le, ?_⟩
    have := congrArg (List.map (- ·)) e
    simp only [List.map_map, Function.comp_def, ← down_eq le, map_neg] at this ⊢
    exact this
/-- The point in lane i of vector w, in the check ring. -/
def zAt (m n : ℕ) (l : List store.Data) (w i : ℕ) : Lam n := along (zetaL m n) m fun d => (nats (words l w))[d * ((words l w).length / m) + i]!
theorem wire_z (h : Framed P) (hs : Stands P s x) (hw : IsWire P w (.Z n) c) (t : (x.points w).There) :
    HasWords s.points.val w (deg P * c) ∧ AtZ n.val c (x.points w) (zAt (deg P) n.val s.points.val w) := by
  have lt : w < s.points.val.length := hs.points.1 ▸ hw.1
  obtain ⟨a, k, e1, e2, ⟨h1, h2, -⟩, l, -⟩ := (hw.2.1 ▸ hw.2.2 ▸ hs.points.2 w lt).z t
  have ew : words s.points.val w = a.val := by rw [← Words.Rings.words_eq lt, e1]; rfl
  refine ⟨⟨lt, ew ▸ l⟩, k, _, e2, h2, ?_⟩
  rw [map_pointsZ h.degree h1 h2, pointsZ]
  refine List.map_congr_left fun i _ => ?_
  rw [zAt, ew, l, Nat.mul_div_cancel_left _ (by have := h.deg_bounds; omega)]
theorem star_z (h : Framed P) (hs : Stands P s x) {a : Wire × Wire} (ok : StarOk P (.Z n) c a.1.val a.2.val) (t1 : (x.points a.1.val).There)
    (t2 : (x.points a.2.val).There) : (256 ∣ c ∧ ∃ p, 0 < p ∧ p * c < cap ∧ 256 * p < cap ∧
      HasWords s.points.val a.2.val (deg P * (256 * p)) ∧ HasWords s.points.val a.1.val (deg P * (p * c))) ∧
    starred (.Z n) c (x.points a.1.val) (x.points a.2.val) = .two n.val ((List.range c).map fun i => starAt (polys (deg P) s.points.val a)
      (zAt (deg P) n.val s.points.val a.1.val) (zAt (deg P) n.val s.points.val a.2.val) (i / 256) (i % 256)) := by
  obtain ⟨p, w2, ⟨-, ⟨g, rfl⟩, w1⟩ | ⟨e, -⟩⟩ := ok
  swap; · rcases e with e | e <;> cases e
  obtain ⟨a1, b1⟩ := wire_z h hs w1 t1
  obtain ⟨a2, b2⟩ := wire_z h hs w2 t2
  obtain ⟨-, c1, c2, -⟩ := h.nodes _ w2.1
  obtain ⟨-, -, c3, -⟩ := h.nodes _ w1.1
  rw [w2.2.2] at c1 c2
  rw [w1.2.2] at c3
  have ep : polys (deg P) s.points.val a = p := by
    rw [polys, a2.2, Nat.mul_div_cancel_left _ (by have := h.deg_bounds; omega), Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨⟨⟨g, rfl⟩, p, by omega, c3, c2, a2, a1⟩, ?_⟩
  rw [starred, b1.ls, b2.ls, ep, starOf_range _ _ fun i hi => ?_]
  have := Nat.mul_le_mul_left p (show i / 256 + 1 ≤ g by omega)
  rw [Nat.mul_succ] at this
  rw [show p * (256 * g) = 256 * (p * g) by ring]; omega
/-- What a place modulo 2^n reads. -/
theorem place_z (h : Framed P) (hp : p < P.steps.val.length) (hr : (step P p).ring = .Z n) (t : Sendable x.points (step P p) .none) :
    ∃ f, (step P p).form = some f ∧ FormOk P f (.Z n) (step P p).count.val ∧ (∀ a ∈ formWires f, (x.points a).There) ∧
      (∀ a ∈ f.star, (x.points a.1.val).There ∧ (x.points a.2.val).There) ∧
      ∀ a ∈ (step P p).mask, IsWire P a.val (.Z n) (step P p).count.val ∧ (x.points a.val).There := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -, -, hf, -⟩ := h.steps p hp
  have t2 := t.2
  cases e : (step P p).form with
  | none => rw [e] at t2; exact (t2 rfl).elim
  | some f =>
    rw [e] at t2
    replace t2 := fun a ha => t2 a (List.mem_append_left _ ha)
    exact ⟨f, rfl, hr ▸ (hf f e).1, fun a ha => t2 a (List.mem_append_left _ ha), fun a ha =>
      ⟨t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])), t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha]))⟩,
      fun a ha => ⟨hr ▸ (hm a ha).1, t.1 a ha⟩⟩

theorem ringThere (h : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length) (hr : (step P p).ring = .Z n)
    (t : Sendable x.points (step P p) .none) : Words.RingThere (deg P) s.points.val (step P p) := by
  obtain ⟨f, e, ok, t1, t2, t3⟩ := place_z h hp hr t
  refine ⟨fun a ha => (wire_z h hs (t3 a ha).1 (t3 a ha).2).1, fun g hg w hw => ?_, fun a ha => ?_⟩
  · obtain rfl : f = g := Option.some.inj (e.symm.trans hg)
    exact (wire_z h hs (ok.2.2 w hw) (t1 w hw)).1
  · have ha : a ∈ f.star := by simpa [Words.starOf, e] using ha
    exact (star_z h hs (ok.1 a ha) (t2 a ha).1 (t2 a ha).2).1
theorem masked_at (h : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length) (hr : (step P p).ring = .Z n)
    (t : Sendable x.points (step P p) .none) : AtZ n.val (step P p).count.val (masked x.points (step P p) .none)
      (maskedAt (zAt (deg P) n.val s.points.val) (polys (deg P) s.points.val) (step P p)) := by
  obtain ⟨f, e, ok, t1, t2, t3⟩ := place_z h hp hr t
  have hd : (step P p).dot = none := Option.eq_none_iff_forall_ne_some.2 fun d e => by
    obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := h.steps p hp
    rcases (hd d e).1.1 with c | c <;> cases hr.symm.trans c
  exact (readsZ n _).masked e hd hr rfl _ (fun w hw => (wire_z h hs (ok.2.2 w hw) (t1 w hw)).2) (fun a ha => (wire_z h hs (t3 a ha).1 (t3 a ha).2).2)
    fun a ha => (star_z h hs (ok.1 a ha) (t2 a ha).1 (t2 a ha).2).2 ▸ atZ_self _
theorem masked_ls (h : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length) (hr : (step P p).ring = .Z n)
    (t : Sendable x.points (step P p) .none) : (masked x.points (step P p) .none).ls n.val = (List.range (step P p).count.val).map fun i =>
      intoL (deg P) n.val (Words.maskedAt (Words.ringAt (deg P) n.val s.points.val) (Words.polys (deg P) s.points.val) (step P p) i) := by
  have h1 := (RingOk.bits (.inl (hr ▸ (h.sized hp).ring))).1
  rw [(masked_at h hs hp hr t).ls]
  refine List.map_congr_left fun i _ => ?_
  rw [← embedL_eq h.degree h1, maskedAt_map]
  exact congrArg (maskedAt · _ _ _) (funext₂ fun _ _ => (embedL_along h.degree h1 _).symm)
theorem kept_star (h : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length) (hr : (step P p).ring = .Z n)
    (t : Sendable x.points (step P p) .none) {new} (k : List.Forall₂ (fun e (a : ℕ × ℕ × Wire × Wire) =>
      Words.KeptStar (deg P) a.1 s.points.val a.2.1 a.2.2 e) new ((Words.starOf (step P p)).map fun w => (n.val, (step P p).count.val, w)).toList) :
    List.Forall₂ (IsStar (deg P)) new (keptStar x.points (step P p)) := by
  obtain ⟨f, e, ok, -, t2, -⟩ := place_z h hp hr t
  obtain ⟨h1, h2⟩ := RingOk.bits (.inl (hr ▸ (h.sized hp).ring))
  simp only [Words.starOf, keptStar, hr, e, Option.bind_some] at k ⊢
  cases q : f.star with
  | none => simpa [q] using k
  | some a =>
    rw [q] at k
    obtain ⟨d, _, ⟨e1, v, e2, l, -, g⟩, k', rfl⟩ := List.forall₂_cons_right_iff.1 k
    cases k'
    refine .cons ⟨by rw [e1], v, n.val, _, e2, l, ?_⟩ .nil
    have le := Words.Rings.le_wordBits (n := n.val) (by omega)
    have z : (down le).comp (embedL h.degree (h1.trans le)) (genG _ _) = zetaL (deg P) n.val := by
      rw [RingHom.comp_apply, embedL_gen, down_zeta h.degree h1]
    rw [(star_z h hs (ok.1 a q) (t2 a q).1 (t2 a q).2).2, pointsZ]
    refine congrArg (Vec.two n.val) (List.map_congr_left fun i hi => ?_)
    have := congrArg ((down le).comp (embedL h.degree (h1.trans le))) (g i (List.mem_range.1 hi))
    simp only [starAt_map, ringAt, laneG, along_map, z] at this
    exact this.symm
theorem stands_starred (h : Framed P) (hs : Stands P s x) {l : List (ℕ × Step)} (hl : ∀ a ∈ l, ∃ p < P.steps.val.length, ∃ n : Usize,
    a = (n.val, step P p) ∧ (step P p).ring = .Z n ∧ Sendable x.points (step P p) .none) (k : Words.Starred (deg P) s s' l) :
    Stands P s' { x with stars := x.stars ++ l.flatMap fun a => keptStar x.points a.2 } := by
  obtain ⟨new, e1, e2, e3⟩ := k
  have : List.Forall₂ (IsStar (deg P)) new (l.flatMap fun a => keptStar x.points a.2) := by
    clear e2
    induction l generalizing new with
    | nil => simpa using e3
    | cons a l ih =>
      obtain ⟨p, hp, n, rfl, hr, t⟩ := hl _ (List.mem_cons_self ..)
      rw [List.filterMap_eq_flatMap_toList, List.flatMap_cons, ← List.filterMap_eq_flatMap_toList] at e3
      obtain ⟨u, v, rfl, k1, k2⟩ : ∃ u v, new = u ++ v ∧ List.Forall₂ _ u _ ∧ List.Forall₂ _ v _ :=
        ⟨_, _, (List.take_append_drop _ new).symm, List.forall₂_take_append _ _ _ e3, List.forall₂_drop_append _ _ _ e3⟩
      exact List.rel_append (kept_star h hs hp hr t k1) (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) _ k2)
  rw [e1]
  exact ⟨hs.points, hs.values, hs.publics, hs.handed, e2 ▸ List.rel_append hs.stars this, hs.held⟩

/-! ## Residues modulo P -/
def AtP (c : ℕ) (v : Vec) (y : ℕ → Fp) : Prop := v = .big ((List.range c).map y)
theorem readsP (c : ℕ) : Reads .P c (AtP c) where
  zero := by simp [AtP, Vec.zero, List.map_const']
  add := by rintro _ _ y z rfl rfl; exact congrArg Vec.big (zip_range ..)
  mul := by rintro _ _ y z rfl rfl; exact congrArg Vec.big (zip_range ..)
  neg := by rintro _ y rfl; exact congrArg Vec.big (List.map_map ..)
theorem data_p {m planes : ℕ} {l : List store.Data} (lt : w < l.length) {v} (h : IsVec m planes .P c l[w] v) (t : v.There) :
    HasP l w c ∧ AtP c v (wordAt Fp l w) := by
  obtain ⟨a, e1, rfl, rfl, r⟩ := h.p t
  have ew : words l w = a.val := by rw [← Words.Rings.words_eq lt, e1]; rfl
  refine ⟨⟨⟨lt, ew ▸ rfl⟩, ew ▸ r⟩, congrArg Vec.big (List.ext_getElem (by simp) fun i h1 h2 => ?_)⟩
  rw [List.getElem_map, List.getElem_map, List.getElem_range, wordAt, ew, Residue.nats_get, getElem!_pos a.val i (by simpa using h1)]; rfl
theorem wire_p (hs : Stands P s x) (hw : IsWire P w .P c) (t : (x.points w).There) :
    HasP s.points.val w c ∧ AtP c (x.points w) (wordAt Fp s.points.val w) :=
  data_p (hs.points.1 ▸ hw.1) (hw.2.1 ▸ hw.2.2 ▸ hs.points.2 w _) t
theorem star_p (hs : Stands P s x) {a : Wire × Wire} (ok : StarOk P .P c a.1.val a.2.val) (t1 : (x.points a.1.val).There)
    (t2 : (x.points a.2.val).There) : (c ≤ 256 ∧ ∃ p ≤ 32, HasP s.points.val a.1.val (256 * p) ∧ HasP s.points.val a.2.val (256 * p)) ∧
    AtP c (starred .P c (x.points a.1.val) (x.points a.2.val)) fun i => starAt (polys 1 s.points.val a)
      (wordAt Fp s.points.val a.1.val) (wordAt Fp s.points.val a.2.val) (i / 256) (i % 256) := by
  obtain ⟨p, w2, ⟨⟨_, e⟩, -⟩ | ⟨-, hc, hp, w1⟩⟩ := ok
  · cases e
  obtain ⟨a1, b1⟩ := wire_p hs w1 t1
  obtain ⟨a2, b2⟩ := wire_p hs w2 t2
  refine ⟨⟨hc, p, hp, a1, a2⟩, ?_⟩
  rw [b1, b2, polys, a2.1.2, Nat.div_one, Nat.mul_div_cancel_left _ (by norm_num)]
  exact congrArg Vec.big (starOf_range _ _ fun i hi => by rw [Nat.div_eq_of_lt (by omega)]; omega)

end Bridge
end Refine.SeedEngine.Batch.Proof
