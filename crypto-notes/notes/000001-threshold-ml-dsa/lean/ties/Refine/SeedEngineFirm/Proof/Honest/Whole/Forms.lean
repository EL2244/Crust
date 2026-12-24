import Refine.SeedEngineFirm.Proof.Honest.Whole.Later
/-! # Forms of shared wires are shared -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Round (Lens lensK lensQ lensS lensF lensP lensZ)
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {P : Plan} {ring : Batch.Ring}

/-! ## Stars and dots, lane by lane -/
theorem starOf_map (φ : A →+* B) (c : ℕ) (x s : List A) : (starOf c x s).map φ = starOf c (x.map φ) (s.map φ) := by
  simp only [starOf, List.map_map, List.length_map, Function.comp_def, Bridge.starAt_map, getD_map0 φ (map_zero φ)]
theorem dotLanes_map (φ : A →+* B) (d : Dot) (x y : List A) : (dotLanes d x y).map φ = dotLanes d (x.map φ) (y.map φ) := by
  have (x : List A) (v n i b o) : φ (sideLane x v n i b o) = sideLane (x.map φ) v n i b o := by
    unfold sideLane
    rw [List.length_map]
    cases SeedEngine.Batch.entryOf v (x.length / n) i b
    exacts [map_zero φ, (getD_map0 φ (map_zero φ) ..).symm]
  simp only [dotLanes, dotLane, List.map_map, Function.comp_def, map_sum, map_mul, this]
/-- Products of elements of p and q lie in r, which keeps sums. -/
structure Pairs (p q : A → Prop) (r : AddSubgroup A) : Prop where
  zero : p 0 ∧ q 0
  mul : ∀ {a b}, p a → q b → a * b ∈ r
theorem getD_of {p : A → Prop} (z : p 0) {l : List A} (h : ∀ a ∈ l, p a) (i : ℕ) : p (l.getD i 0) := by
  by_cases c : i < l.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rwa [List.getD_eq_default _ _ (not_lt.1 c)]
section
variable {p q : A → Prop} {r : AddSubgroup A} (h : Pairs p q r) {x y : List A} (hx : ∀ a ∈ x, p a) (hy : ∀ a ∈ y, q a)
include h hx hy
theorem Pairs.star (c : ℕ) : ∀ a ∈ starOf c x y, a ∈ r := fun a ha => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  refine sum_mem fun l _ => sum_mem fun b _ => ?_
  have := fun u w => h.mul (getD_of h.zero.1 hx u) (getD_of h.zero.2 hy w)
  split
  exacts [by rw [one_mul]; exact this .., by rw [neg_one_mul, neg_mul]; exact neg_mem (this ..)]
theorem Pairs.dot (d : Dot) : ∀ a ∈ dotLanes d x y, a ∈ r := fun a ha => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  have side {p : A → Prop} (z : p 0) {l : List A} (h : ∀ a ∈ l, p a) (v n i b o) : p (sideLane l v n i b o) := by
    unfold sideLane
    cases SeedEngine.Batch.entryOf v (l.length / n) i b
    exacts [z, getD_of z h _]
  exact sum_mem fun b _ => h.mul (side h.zero.1 hx ..) (side h.zero.2 hy ..)
end

/-! ## One reading for the rings of forms -/
/-- The lens L reads points of the type Ty, and values lie in V. -/
structure Kit (L : Lens P ring R) (V : Subring R) (Ty : Vec → Prop) : Prop where
  wrap : ∀ l, Ty (L.wrap l)
  add : ∀ {a b}, Ty a → Ty b → Ty (a.add b) ∧ L.val (a.add b) = List.zipWith (· + ·) (L.val a) (L.val b)
  mul : ∀ {a b}, Ty a → Ty b → Ty (a.mul b) ∧ L.val (a.mul b) = List.zipWith (· * ·) (L.val a) (L.val b)
  neg : ∀ {a}, Ty a → Ty a.neg ∧ L.val a.neg = (L.val a).map (- ·)
  times : ∀ a b, (L.wrap a).mul (L.wrap b) = L.wrap (List.zipWith (· * ·) a b)
  star : (∃ n, ring = .Z n) → ∀ c x s, starred ring c x s = L.wrap (starOf c (L.val x) (L.val s))
  dot : ring = .Bit ∨ ring = .Short → ∀ d {a b}, Ty a → Ty b → dotOn d a b = L.wrap (dotLanes d (L.val a) (L.val b))
  values : ∀ {c v}, Values ring c v ↔ v.Has ring c ∧ ∀ a ∈ L.val v, a ∈ V
  typed : ∀ {c s U d y v}, 0 < c → Shared P ring c s U d y v → ∀ j ∈ members U, Ty (y j)
  shared : ∀ {c s U d y v}, Values ring c v → (∀ j ∈ members U, Ty (y j) ∧ (L.val (y j)).length = c ∧ ∀ a ∈ L.val (y j), a ∈ L.S) →
    (∀ i < c, Batch.OnCurve L.pt (L.sl s) U d (fun j => L.at' (y j) i) (L.at' v i)) → Shared P ring c s U d y v
theorem kit_of (L : Lens P ring R) {V : Subring R} (nz : ∀ n, ring ≠ .Z n)
    (times : ∀ a b, (L.wrap a).mul (L.wrap b) = L.wrap (List.zipWith (· * ·) a b))
    (dot : ring = .Bit ∨ ring = .Short → ∀ d a b, dotOn d (L.wrap a) (L.wrap b) = L.wrap (dotLanes d a b))
    (values : ∀ {c v}, Values ring c v ↔ v.Has ring c ∧ ∀ a ∈ L.val v, a ∈ V)
    (shared : ∀ {c s U d y v}, Values ring c v → (∀ j ∈ members U, (L.val (y j)).length = c ∧ ∀ a ∈ L.val (y j), a ∈ L.S) →
      (∀ i < c, Batch.OnCurve L.pt (L.sl s) U d (fun j => L.at' (y j) i) (L.at' v i)) → Shared P ring c s U d y v) :
    Kit L V fun v => v = L.wrap (L.val v) :=
  ⟨fun l => by rw [L.back], fun a b => by rw [a, b, L.add]; simp only [L.back, and_self], fun a b => by rw [a, b, times]; simp only [L.back, and_self],
    fun a => by rw [a, L.neg]; simp only [L.back, and_self], times, fun ⟨n, e⟩ => (nz n e).elim, fun e d _ _ a b => by rw [a, b, dot e]; simp only [L.back],
    values, fun hc a _ hj => ((L.has ..).1 (L.points_have nz hc a hj)).1, fun a b => shared a fun j hj => (b j hj).2⟩
theorem values_free (h : Valid P.terms) (f : Pair.Free ring) (L : Lens P ring R) {c v} : Values ring c v ↔ v.Has ring c ∧ ∀ a ∈ L.val v, a ∈ (⊤ : Subring R) :=
  have hm : Degree (deg P) := (degree_of h).1
  ⟨fun a => ⟨(Round.Values.told (m := deg P) a (Round.placed_ok (.inl f))).has hm, fun _ _ => trivial⟩, fun a => Round.values_of hm (Pair.told_of_has f a.1)⟩
/-- Bits, and numbers modulo 2^n. -/
def bitsV : Subring K where
  carrier := {y | ∃ b, y = bitK b}
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a && b, by cases a <;> cases b <;> simp [bitK]⟩
  one_mem' := ⟨true, by simp [bitK]⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ^^ b, (bitK_xor ..).symm⟩
  zero_mem' := ⟨false, by simp [bitK]⟩
  neg_mem' a := by rwa [Set.mem_ofPred, negK]
def natsV (n : ℕ) : Subring (Lam n) where
  carrier := {y | ∃ a : ℕ, y = a}
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨_, (Wide.cast_neg (M := 2 ^ n) (by simpa using two_pow_L le_rfl) (by positivity) a).symm⟩
section
variable (h : Valid P.terms)
theorem kitB : Kit (lensK h (.inr rfl)) bitsV fun v => v = .k v.ks :=
  have hm : Degree (deg P) := (degree_of h).1
  kit_of (lensK h (.inr rfl)) nofun (fun _ _ => rfl) (fun _ _ _ _ => rfl) ⟨fun a =>
    have t := Round.Values.told (m := deg P) a okBit
    ⟨t.has hm, (Round.planeK h).told _ _ t⟩, fun a => Round.values_of hm (.inl ⟨.inl rfl, by
      rw [a.1.1]; exact ⟨a.1.2, .inr ⟨rfl, fun y hy => plane_one.2 (a.2 y hy)⟩⟩⟩)⟩
    fun a b c => ⟨a, fun j hj => (b j hj).2, fun j hj => (b j hj).1, c⟩
theorem kitK : Kit (lensK h (.inl rfl)) ⊤ fun v => v = .k v.ks := kit_of (lensK h (.inl rfl)) nofun (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  (values_free h (.inr (.inl rfl)) _) fun a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).1, c⟩
theorem kitQ : Kit (lensQ h) ⊤ fun v => v = .q v.qs := kit_of (lensQ h) nofun (fun _ _ => rfl) (by simp)
  (values_free h (.inl rfl) _) fun a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).1, c⟩
theorem kitF : Kit (lensF h) ⊤ fun v => v = .f v.fs := kit_of (lensF h) nofun (fun _ _ => rfl) (by simp)
  (values_free h (.inr (.inr (.inl rfl))) _) fun a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).1, c⟩
theorem kitS : Kit (lensS h) ⊤ fun v => v = .ten v.ss := kit_of (lensS h) nofun (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  (values_free h (.inr (.inr (.inr (.inl (.inl rfl))))) _) fun a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).1, c⟩
theorem kitP : Kit (lensP h) ⊤ fun v => v = .p26 v.ts := kit_of (lensP h) nofun (fun _ _ => rfl) (by simp)
  (values_free h (.inr (.inr (.inr (.inl (.inr rfl))))) _) fun a b c => ⟨a, fun _ _ => trivial, fun j hj => (b j hj).1, c⟩
theorem kitZ {n : Usize} (p : 1 ≤ n.val) (le : n.val ≤ 41) : Kit (lensZ h p (.inl rfl)) (natsV n.val) (·.In (.Z n)) := by
  have hm : Degree (deg P) := (degree_of h).1
  have two {v : Vec} (a : v.In (.Z n)) : ∃ k l, v = .two k l ∧ n.val ≤ k := by
    rcases v with _ | _ | _ | _ | ⟨k, l⟩ | _ <;> first | exact False.elim a | exact ⟨k, l, rfl, a⟩
  refine ⟨fun _ => (le_rfl : n.val ≤ n.val), fun a b => ?_, fun a b => ?_, fun a => ?_, fun a b => congrArg (Vec.two _) (by rw [map_readAt_self]),
    fun _ _ _ _ => rfl, by simp, ⟨fun a => ?_, fun a => ?_⟩, fun _ a j hj => (a.2.1 j hj).1,
    fun a b c => ⟨a, fun j hj => ⟨(b j hj).1, fun y hy => (Wide.img_iff hm p).2 ((b j hj).2.2 y hy)⟩, fun j hj => (b j hj).2.1, c⟩⟩
  · obtain ⟨_, _, rfl, a⟩ := two a
    obtain ⟨_, _, rfl, -⟩ := two b
    exact ⟨a, Bridge.zip_down a (· + ·) (map_add _) ..⟩
  · obtain ⟨_, _, rfl, a⟩ := two a
    obtain ⟨_, _, rfl, -⟩ := two b
    exact ⟨a, Bridge.zip_down a (· * ·) (map_mul _) ..⟩
  · obtain ⟨_, l, rfl, a⟩ := two a
    exact ⟨a, show (l.map _).map _ = (l.map _).map _ by simp only [List.map_map, Function.comp_def, ← down_eq a, map_neg]⟩
  · have t := Round.Values.told (m := deg P) a (.inr (.inl (.inl ⟨n, .inl rfl, p, le⟩)))
    refine ⟨t.has hm, fun y hy => ?_⟩
    obtain ⟨l, -, rfl⟩ := Round.told_z t
    rw [Codes.numbersOf_eq] at hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 (Round.mem_two hy)
    exact ⟨a, rfl⟩
  · obtain ⟨⟨e, l⟩, b⟩ := a
    choose f hf using b
    refine Round.values_of hm (e ▸ cast (congrArg _ ?_) (Pair.told_numbers p le (l := (Vec.ls n.val _).attach.map fun y => f y.1 y.2) (by simpa using l)))
    rw [Codes.numbersOf_eq, List.map_map]
    exact congrArg _ ((List.map_congr_left fun y _ => (hf y.1 y.2).symm).trans (by simp))
end
theorem exists_kit (h : FirmOk P) (hr : FirmRing (firmBits P) ring) (nl : ∀ n, ring ≠ .L n) :
    ∃ (R : Type) (_ : CommRing R) (L : Lens P ring R) (V : Subring R) (Ty : Vec → Prop), Kit L V Ty := by
  have := h.rings.1
  rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, p, ⟨rfl, le⟩ | ⟨rfl, -⟩⟩
  exacts [⟨_, _, _, _, _, kitB h.terms⟩, ⟨_, _, _, _, _, kitQ h.terms⟩, ⟨_, _, _, _, _, kitK h.terms⟩, ⟨_, _, _, _, _, kitF h.terms⟩,
    ⟨_, _, _, _, _, kitS h.terms⟩, ⟨_, _, _, _, _, kitP h.terms⟩, ⟨_, _, _, _, _, kitZ h.terms p (by omega)⟩, (nl n rfl).elim]

/-! ## Shared lanes -/
variable {L : Lens P ring R} {V : Subring R} {Ty : Vec → Prop} {c c' s U d d' : ℕ} {y y' : ℕ → Vec} {v v' : Vec}
/-- The points of a lane for all holders, with its value. -/
def curves (L : Lens P ring R) (V : Subring R) (s U d : ℕ) : AddSubgroup ((ℕ → R) × R) where
  carrier := {z | Batch.OnCurve L.pt (L.sl s) U d z.1 z.2 ∧ (∀ j ∈ members U, z.1 j ∈ L.S) ∧ z.2 ∈ V}
  add_mem' a b := ⟨a.1.add b.1, fun j hj => add_mem (a.2.1 j hj) (b.2.1 j hj), add_mem a.2.2 b.2.2⟩
  zero_mem' := ⟨.zero .., fun _ _ => zero_mem _, zero_mem _⟩
  neg_mem' a := ⟨a.1.neg, fun j hj => neg_mem (a.2.1 j hj), neg_mem a.2.2⟩
theorem curves_pairs : Pairs (· ∈ curves L V s U d) (· ∈ curves L V s U d') (curves L V s U (d + d')) :=
  ⟨⟨zero_mem _, zero_mem _⟩, fun a b => ⟨a.1.mul b.1, fun j hj => mul_mem (a.2.1 j hj) (b.2.1 j hj), mul_mem a.2.2 b.2.2⟩⟩
def pointAt (j : ℕ) : ((ℕ → R) × R) →+* R := (Pi.evalRingHom _ j).comp (.fst ..)
/-- The vectors y and v come from one list of lanes. -/
def Laned (L : Lens P ring R) (V : Subring R) (Ty : Vec → Prop) (c s U d : ℕ) (y : ℕ → Vec) (v : Vec) : Prop := ∃ Z : List ((ℕ → R) × R),
  Z.length = c ∧ (∀ z ∈ Z, z ∈ curves L V s U d) ∧ v = L.wrap (Z.map (RingHom.snd ..)) ∧ ∀ j ∈ members U, Ty (y j) ∧ L.val (y j) = Z.map (pointAt j)
variable (k : Kit L V Ty)
include k
theorem Kit.laned (hc : 0 < c) (h : Shared P ring c s U d y v) : Laned L V Ty c s U d y v := by
  obtain ⟨a, b⟩ := L.shared _ _ _ _ _ _ h
  obtain ⟨e, m⟩ := k.values.1 h.1
  obtain ⟨e, l⟩ := (L.has ..).1 e
  refine ⟨(List.range c).map fun i => (fun j => L.at' (y j) i, L.at' v i), by simp, fun z hz => ?_, e.trans (congrArg _ ?_), fun j hj => ⟨k.typed hc h j hj, ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    exact ⟨b i (List.mem_range.1 hi), fun j hj => L.at_in (a j hj).2 i, Pair.getD_in _ m i⟩
  · rw [List.map_map]; exact Wide.own_range l
  · rw [List.map_map]; exact Wide.own_range (a j hj).1
theorem Kit.unlaned (h : Laned L V Ty c s U d y v) : Shared P ring c s U d y v := by
  obtain ⟨Z, rfl, a, rfl, b⟩ := h
  refine k.shared (k.values.2 ⟨L.wrap_has (by simp), fun u hu => ?_⟩) (fun j hj => ⟨(b j hj).1, by simp [(b j hj).2], fun u hu => ?_⟩) fun i hi => ?_
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (L.back _ ▸ hu)
    exact (a z hz).2.2
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((b j hj).2 ▸ hu)
    exact (a z hz).2.1 j hj
  · refine (a _ (List.getElem_mem hi)).1.congr (fun j hj => ?_) ?_
    · simp [Lens.at', (b j hj).2, hi, pointAt]
    · simp [Lens.at', L.back, hi]
theorem Kit.plus (h : Laned L V Ty c s U d y v) (h' : Laned L V Ty c s U d y' v') : Laned L V Ty c s U d (fun j => (y j).add (y' j)) (v.add v') := by
  obtain ⟨Z, l, a, rfl, b⟩ := h
  obtain ⟨Z', l', a', rfl, b'⟩ := h'
  refine ⟨List.zipWith (· + ·) Z Z', by simp [l, l'], fun z hz => ?_, by simp [L.add, List.map_zipWith], fun j hj => ⟨(k.add (b j hj).1 (b' j hj).1).1, by
    simp [(k.add (b j hj).1 (b' j hj).1).2, (b j hj).2, (b' j hj).2, List.map_zipWith]⟩⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_zip hz
  exact add_mem (a u hu) (a' w hw)
theorem Kit.prod (h : Laned L V Ty c s U d y v) (h' : Laned L V Ty c s U d' y' v') : Laned L V Ty c s U (d + d') (fun j => (y j).mul (y' j)) (v.mul v') := by
  obtain ⟨Z, l, a, rfl, b⟩ := h
  obtain ⟨Z', l', a', rfl, b'⟩ := h'
  refine ⟨List.zipWith (· * ·) Z Z', by simp [l, l'], fun z hz => ?_, by simp [k.times, List.map_zipWith], fun j hj => ⟨(k.mul (b j hj).1 (b' j hj).1).1, by
    simp [(k.mul (b j hj).1 (b' j hj).1).2, (b j hj).2, (b' j hj).2, List.map_zipWith]⟩⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_zip hz
  exact curves_pairs.mul (a u hu) (a' w hw)
theorem Kit.minus (h : Laned L V Ty c s U d y v) : Laned L V Ty c s U d (fun j => (y j).neg) v.neg := by
  obtain ⟨Z, l, a, rfl, b⟩ := h
  refine ⟨Z.map (- ·), by simp [l], fun z hz => ?_, by simp [L.neg, Function.comp_def], fun j hj => ⟨(k.neg (b j hj).1).1, by
    simp [(k.neg (b j hj).1).2, (b j hj).2, Function.comp_def]⟩⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  exact neg_mem (a u hu)
theorem Kit.nil : Laned L V Ty c s U d (fun _ => .zero ring c) (.zero ring c) :=
  ⟨.replicate c 0, by simp, fun z hz => List.eq_of_mem_replicate hz ▸ zero_mem _, by simp [L.zero], fun j _ => by
    rw [L.zero]; exact ⟨k.wrap _, by simp [L.back]⟩⟩
theorem Kit.starred (e : ∃ n, ring = .Z n) (n : ℕ) (h : Laned L V Ty c s U d y v) (h' : Laned L V Ty c' s U d' y' v') :
    Laned L V Ty n s U (d + d') (fun j => starred ring n (y j) (y' j)) (starred ring n v v') := by
  obtain ⟨Z, l, a, rfl, b⟩ := h
  obtain ⟨Z', l', a', rfl, b'⟩ := h'
  exact ⟨starOf n Z Z', by simp [starOf], curves_pairs.star a a' n, by rw [k.star e, L.back, L.back, starOf_map], fun j hj => by
    beta_reduce; rw [k.star e]; exact ⟨k.wrap _, by rw [L.back, (b j hj).2, (b' j hj).2, starOf_map]⟩⟩
theorem Kit.dotted (e : ring = .Bit ∨ ring = .Short) (u : Dot) (h : Laned L V Ty c s U d y v) (h' : Laned L V Ty c' s U d' y' v') :
    Laned L V Ty (u.rows.val * u.cols.val * u.outer.val) s U (d + d') (fun j => dotOn u (y j) (y' j)) (dotOn u v v') := by
  obtain ⟨Z, l, a, rfl, b⟩ := h
  obtain ⟨Z', l', a', rfl, b'⟩ := h'
  exact ⟨dotLanes u Z Z', by simp [dotLanes], curves_pairs.dot a a' u, by rw [k.dot e u (k.wrap _) (k.wrap _), L.back, L.back, dotLanes_map], fun j hj => by
    beta_reduce; rw [k.dot e u (b j hj).1 (b' j hj).1]; exact ⟨k.wrap _, by rw [L.back, (b j hj).2, (b' j hj).2, dotLanes_map]⟩⟩
omit k in
theorem Laned.mono (h : Laned L V Ty c s U d y v) (le : d ≤ d') : Laned L V Ty c s U d' y v :=
  h.imp fun _ h => ⟨h.1, fun z hz => ⟨(h.2.1 z hz).1.mono le, (h.2.1 z hz).2⟩, h.2.2⟩
omit k

/-- **A form is shared** if its wires are. -/
theorem form_shared (F : FirmOk P) {T : Table} {p} (hp : p < P.steps.val.length) (B : Backs T P (step P p)) (hf : (step P p).form.isSome) : let s := step P p
    Shared P s.ring s.count.val s.slot.val (preparers P) (decoded P s) (fun j => masked (T.points j) s .none) (masked T.values s .none) := by
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨B, -, deg⟩ := B f ef
  have ⟨r, pos, _, _, _, _, _, _, hd, hi, _, _, hm, _, _, ho, _⟩ := F.steps p hp
  obtain ⟨⟨so, -, wires⟩, -⟩ := ho f ef
  obtain ⟨R, _, L, V, Ty, k⟩ := exists_kit F (step_eq hp ▸ (F.places _ (List.getElem_mem hp)).1 : FirmRing _ (step P p).ring) fun n e => by
    rcases r with r | r | r
    exacts [by simp [e, PlainRing] at r, by simpa [ef] using r.2.2.1.2 (.inl ⟨n, e⟩), by simp [e, ShortRing] at r]
  generalize step P p = s at *
  have one w (m : w ∈ nats s.mask.toList ++ reads f ++ dotWires s) (lt : w < P.nodes.val.length) (e : (node P w).ring = s.ring) :
      Laned L V Ty (node P w).count.val s.slot.val (preparers P) P.terms.f.val (T.points · w) (T.values w) := k.laned (F.nodes w lt).2.1 (e ▸ B w m)
  have lane w (m : w ∈ formWires f) := (wires w m).2.2 ▸ one w (by simp [reads, m]) (wires w m).1 (wires w m).2.1
  have low : P.terms.f.val ≤ decoded P s := le_trans (by split <;> [omega; split <;> omega]) deg
  have two (c : s.dot.isSome ∨ f.products.val ≠ [] ∨ f.star.isSome) : P.terms.f.val + P.terms.f.val ≤ decoded P s :=
    le_trans (by rw [if_pos c]; split <;> omega) deg
  have fold (l : List (Wire × Wire)) (sub : l ⊆ f.products.val) : ∀ y v, Laned L V Ty s.count.val s.slot.val (preparers P) (decoded P s) y v →
      Laned L V Ty s.count.val s.slot.val (preparers P) (decoded P s)
        (fun j => l.foldl (fun sum p => sum.add ((T.points j p.1.val).mul (T.points j p.2.val))) (y j))
        (l.foldl (fun sum p => sum.add ((T.values p.1.val).mul (T.values p.2.val))) v) := by
    induction l with
    | nil => exact fun _ _ h => h
    | cons a l ih =>
      have m w (h : w ∈ [a.1.val, a.2.val]) := lane w (List.mem_append_left _ (List.mem_flatMap.2 ⟨a, sub (by simp), h⟩))
      exact fun y v h => ih (fun _ q => sub (by simp [q])) _ _
        (k.plus h ((k.prod (m _ (by simp)) (m _ (by simp))).mono (two (.inr (.inl (List.ne_nil_of_mem (sub List.mem_cons_self)))))))
  have ev : Laned L V Ty s.count.val s.slot.val (preparers P) (decoded P s) (fun j => evaluate (T.points j) s.ring s.count.val f)
      (evaluate T.values s.ring s.count.val f) := by
    have := fold _ (.refl _) (fun j => f.linear.elim (.zero s.ring s.count.val) fun a => T.points j a.val)
      (f.linear.elim (.zero s.ring s.count.val) fun a => T.values a.val) (by
        cases e : f.linear
        exacts [k.nil, (lane _ (Words.Rings.linear_wire e)).mono low])
    unfold evaluate
    cases e : f.star with
    | none => exact this
    | some a =>
      obtain ⟨q, w2, ⟨z, -, w1⟩ | ⟨z, -⟩⟩ := so a e
      · exact k.plus this ((k.starred z _ (one _ (by simp [reads, starWires, e]) w1.1 w1.2.1) (one _ (by simp [reads, starWires, e]) w2.1 w2.2.1)).mono
          (two (by simp [e])))
      · have : FirmRing _ s.ring := w2.2.1 ▸ node_eq w2.1 ▸ F.rings.2 _ (List.getElem_mem w2.1)
        rcases z with z | z <;> simp [z, FirmRing, PlainRing, ShortRing] at this
  have pts : Laned L V Ty s.count.val s.slot.val (preparers P) (decoded P s) (fun j => pointsAt (T.points j) s f) (pointsAt T.values s f) := by
    unfold pointsAt
    cases e : s.dot with
    | none => exact ev
    | some u =>
      obtain ⟨fits, cnt, -, right⟩ := hd u e
      have left := one _ (by simp [dotWires, e]) fits.2.2.2.2.1 fits.2.2.2.2.2.1
      refine k.plus ev (cnt ▸ ?_)
      cases e' : s.inner with
      | none => exact (k.dotted fits.1 u left (one _ (by simp [dotWires, e, e']) (right e').1 (right e').2.1)).mono (two (by simp [e]))
      | some w =>
        obtain ⟨-, sh, a, b⟩ := hi w e'
        exact (k.dotted fits.1 u left (k.dotted fits.1 w (one _ (by simp [dotWires, e, e']) a.2.2.2.2.1 (a.2.2.2.2.2.1.trans sh.symm))
          (one _ (by simp [dotWires, e, e']) b.1 (b.2.1.trans sh.symm)))).mono (le_trans (by simp [e']; omega) deg)
  refine k.unlaned ?_
  simp only [masked, ef, Option.elim_some]
  cases e : s.mask with
  | none => exact pts
  | some a => exact k.plus pts (k.minus (((hm a e).1.2.2 ▸ one _ (by simp [e, nats]) (hm a e).1.1 (hm a e).1.2.1).mono low))

end Refine.SeedEngineFirm.Honest.Whole
