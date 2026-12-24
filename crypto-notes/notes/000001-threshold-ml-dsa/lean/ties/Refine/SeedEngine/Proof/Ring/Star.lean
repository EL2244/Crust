import Refine.SeedEngine.Proof.Ring.Powers
/-! # The entries of a star -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

theorem wipe_one {T : Type} {d : zeroize.DefaultIsZeroes T} (h : Wipes (zeroize.Zeroize.Blanket d)) (a : T) :
    zeroize.Zeroize.Blanket.zeroize d a ⦃ _ => True ⦄ := by
  obtain ⟨b, e⟩ := h a
  rw [show zeroize.Zeroize.Blanket.zeroize d a = ok b from e]
  exact (spec_ok _).2 trivial
/-- The polynomial F turned by r lanes. -/
def turned (x : R) (F : ℕ → R) (r : ℕ) : R := ∑ a ∈ range 256, x ^ a * ((if r + a < 256 then 1 else -1) * F ((r + a) % 256))
theorem turned_succ (root : modulusK x = 0) (F : ℕ → R) {r : ℕ} (hr : r < 256) :
    x * turned x F (r + 1) = turned x F r + (x ^ 10 + x ^ 5 + x ^ 2) * F r := by
  unfold modulusK at root
  have e : x * ∑ a ∈ range 255, x ^ a * ((if r + 1 + a < 256 then 1 else -1) * F ((r + 1 + a) % 256)) =
      ∑ a ∈ range 255, x ^ (a + 1) * ((if r + (a + 1) < 256 then 1 else -1) * F ((r + (a + 1)) % 256)) := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [show r + 1 + a = r + (a + 1) by omega]; ring
  rw [turned, turned, sum_range_succ _ 255, sum_range_succ' _ 255, mul_add, e, if_neg (by omega), if_pos (by omega),
    show (r + 1 + 255) % 256 = r by omega, show (r + 0) % 256 = r by omega]
  linear_combination (-F r) * root
theorem cancel_root (root : modulusK x = 0) {a b : R} (h : x * a = x * b) : a = b := by
  unfold modulusK at root
  linear_combination (-(x ^ 255 + x ^ 9 + x ^ 4 + x)) * h + (a - b) * root
/-- The turns of polynomial l of all groups, with their weights. -/
def turns (x : R) (ω : ℕ → R) (G p : ℕ) (f : ℕ → R) (l r : ℕ) : R := ∑ g ∈ range G, ω g * turned x (fun a => f (256 * p * g + (256 * l + a))) r
theorem starLeft_eq (ω : ℕ → R) (G p : ℕ) (f : ℕ → R) (l : ℕ) {r : ℕ} (hr : r < 256) : starLeft x ω G p f (256 * l + r) = turns x ω G p f l r := by
  rw [starLeft, show (256 * l + r) % 256 = r by omega, show (256 * l + r) / 256 = l by omega, Nat.mul_comm 256 G,
    sum_grid (by norm_num) G fun g a => ω g * x ^ a * ((if r + a < 256 then 1 else -1) * f (256 * (p * g + l) + (r + a) % 256))]
  refine sum_congr rfl fun g _ => ?_
  rw [turned, mul_sum]
  exact sum_congr rfl fun a _ => by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, mul_assoc]
theorem turns_succ (root : modulusK x = 0) (ω : ℕ → R) (G p : ℕ) (f : ℕ → R) (l : ℕ) {r : ℕ} (hr : r < 256) : x * turns x ω G p f l (r + 1) =
    turns x ω G p f l r + (x ^ 10 + x ^ 5 + x ^ 2) * ∑ g ∈ range G, ω g * f (256 * p * g + (256 * l + r)) := by
  simp only [turns, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by linear_combination ω g * turned_succ root (fun a => f (256 * p * g + (256 * l + a))) hr
theorem lane_lt {G p g t : ℕ} (hg : g < G) (ht : t < 256 * p) : 256 * p * g + t < 256 * (p * G) := by
  have := Nat.mul_le_mul_left (256 * p) (show g + 1 ≤ G from hg)
  rw [Nat.mul_succ, Nat.mul_assoc 256 p G] at this
  omega
theorem place_lt {m G p i t : ℕ} (hm : 0 < m) (hi : i < G * m) (ht : t < 256 * p) :
    i % m * (256 * (p * G)) + 256 * p * (i / m) + t < m * (256 * (p * G)) := by
  have a := lane_lt (p := p) (show i / m < G from Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) ht
  have b := Nat.mul_le_mul_right (256 * (p * G)) (show i % m + 1 ≤ m from Nat.mod_lt _ hm)
  rw [Nat.succ_mul] at b
  omega
/-- A sum over groups and planes is a sum over the points of the groups. -/
theorem sum_groups (z : R) (ω : ℕ → R) {m G p t : ℕ} (hm : 0 < m) (ht : t < 256 * p) (l : List U64) :
    ∑ j ∈ range (G * m), ω (j / m) * z ^ (j % m) * rd (w64 R) l (j % m * (256 * (p * G)) + 256 * p * (j / m) + t) =
      ∑ g ∈ range G, ω g * pt z m (256 * (p * G)) l (256 * p * g + t) := by
  rw [sum_grid hm G fun g c => ω g * z ^ c * rd (w64 R) l (c * (256 * (p * G)) + 256 * p * g + t)]
  refine sum_congr rfl fun g hg => ?_
  rw [pt, if_pos (lane_lt (mem_range.1 hg) ht), sm, mul_sum]
  exact sum_congr rfl fun c _ => by rw [Nat.add_assoc]; ring

variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

section
variable {z : R} {m G p : ℕ} (ω : ℕ → R) (factors : Slice (Poly W)) (xs ss : Slice U64) (hG : 0 < G) (big : G * p < 2 ^ 40)
  (hf : Pushed (ev φ x) (fun j => ω (j / m) * z ^ (j % m)) (G * m) factors.val) (hx : xs.val.length = m * (256 * (p * G)))
  (hs : ss.val.length = m * (256 * p))
include hG big hf hx hs

theorem turn_spec (c : check.ring.Side W) (hp : Powers φ x z m c.e c.powers.val) (b : Usize) (hb : b.val < 256 * p) (turn : Poly W)
    (values : Slice W) (hv : values.val.length = G * m) (lx : c.x.val.length < 2 ^ 60) (ly : c.y.val.length < 2 ^ 60) :
    check.ring.Side.turn I c factors xs ss b turn values ⦃ c' turn' values' => c' = { c with x := c'.x, y := c'.y } ∧
      values'.val.length = G * m ∧ c'.x.val = c.x.val ++ [turn] ∧ (∃ y, c'.y.val = c.y.val ++ [y] ∧ ev φ x y = pt z m (256 * p) ss.val b.val) ∧
      x * ev φ x turn' = ev φ x turn + (x ^ 10 + x ^ 5 + x ^ 2) * ∑ g ∈ range G, ω g * pt z m (256 * (p * G)) xs.val (256 * p * g + b.val) ⦄ := by
  obtain ⟨m2, m8⟩ := degree_le hp.small.1
  have em := hp.small.2.1
  have b1 : m * (256 * (p * G)) ≤ 8 * (256 * 2 ^ 40) := Nat.mul_le_mul m8 (Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; omega))
  have b2 : p ≤ G * p := Nat.le_mul_of_pos_left _ hG
  have b3 : m * (256 * p) ≤ 8 * (256 * 2 ^ 40) := Nat.mul_le_mul m8 (by omega)
  have b4 : m ≤ G * m := Nat.le_mul_of_pos_left _ hG
  have d1 : xs.val.length / m = 256 * (p * G) := by rw [hx, Nat.mul_div_cancel_left _ (by omega)]
  have d2 : ss.val.length / m = 256 * p := by rw [hs, Nat.mul_div_cancel_left _ (by omega)]
  unfold check.ring.Side.turn
  refine spec_bind (div_ok _ c.e.m (by omega)) fun run er => ?_
  rw [len_val, em, d2] at er
  refine spec_bind (lanes_spec w64' L xs c.e.m run b values (by omega) (by omega) fun i hi => by
    rw [em, d1, er, hx]; exact place_lt (by omega) (hv ▸ hi) hb) fun v1 h1 => ?_
  rw [em, d1, er, hv] at h1
  refine spec_bind (combine_spec L factors v1 (by rw [h1.1, hf.1])) fun lane h2 => spec_bind (slice_to_lend v1 c.e.m (by omega)) ?_
  rintro ⟨s1, back⟩ ⟨e1, hb1⟩
  have l1 : s1.val.length = m := by rw [e1, List.length_take]; omega
  have k : ∀ i < m, i % m * (256 * p) + 256 * p * (i / m) + b.val = i * (256 * p) + b.val := fun i hi => by
    rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]; simp
  refine spec_bind (lanes_spec w64' L ss c.e.m run b s1 (by omega) (by omega) fun i hi => by
    rw [l1] at hi
    have := Nat.mul_le_mul_right (256 * p) (show i + 1 ≤ m from hi)
    rw [em, d2, er, hs, k i hi]; rw [Nat.succ_mul] at this; omega) fun s2 h3 => ?_
  rw [em, d2, er, l1] at h3
  have l2 : (back s2).val.length = G * m := by rw [hb1, setSlice_len, h1.1]
  refine spec_bind (slice_to (back s2) c.e.m (by omega)) fun s4 e4 => ?_
  have l4 : s4.val.length = m := by rw [e4, List.length_take]; omega
  refine spec_bind (combine_spec L _ s4 (by rw [deref_val, hp.length, l4])) fun point h4 => ?_
  refine spec_bind (push_ok w64' c.x turn (by omega)) fun v ev1 => spec_bind (push_ok w64' c.y point (by omega)) fun v' ev2 => ?_
  refine spec_bind (next_spec w64' L root turn lane) fun t ht => (spec_ok _).2 ⟨rfl, l2, ev1, ⟨point, ev2, ?_⟩, ?_⟩
  · rw [ev_combine h4, l4, deref_val, pt, if_pos hb]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [hp.each i hi, e4, em, rd_take, if_pos hi, hb1, rd_setSlice _ _ _ _ (by omega), if_pos (by omega), Nat.sub_zero, h3.2 i hi, k i hi]
  · rw [ht, ev_combine h2, h1.1, ← sum_groups z ω (by omega) hb]
    congr 2
    exact sum_congr rfl fun i hi => by rw [h1.2 i (mem_range.1 hi), hf.2 i (mem_range.1 hi), mul_comm]

omit hs in
theorem first_spec (hm : Degree m) (spread : Slice (lam.Spread W)) (ls : spread.val.length = G * m)
    (hs : ∀ i s, At spread.val i s → IsSpread φ x s (rd (ev φ x) factors.val i)) (M run l : Usize) (eM : M.val = m) (er : run.val = 256 * p)
    (hl : l.val < p) (sum : lam.Sum W) (plane : lam.Spread W) (hp : Padded φ plane) :
    check.ring.first_turn I spread xs (M, run, l) sum plane ⦃ r _ plane' => Padded φ plane' ∧
      ev φ x r = turns x ω G p (pt z m (256 * (p * G)) xs.val) l.val 0 ⦄ := by
  obtain ⟨m2, m8⟩ := degree_le hm
  have b1 : m * (256 * (p * G)) ≤ 8 * (256 * 2 ^ 40) := Nat.mul_le_mul m8 (Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; omega))
  have d1 : xs.val.length / m = 256 * (p * G) := by rw [hx, Nat.mul_div_cancel_left _ (by omega)]
  refine spec_mono (first_turn_spec w64' L root spread _ hs xs M run l (by omega) (by omega) (fun i hi => by
    rw [eM, d1, er, hx]; exact (place_lt (by omega) (ls ▸ hi) (by omega)).le) sum plane hp) ?_
  rintro ⟨r, _, plane'⟩ ⟨h1, h2⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [eM, d1, er, ls, sum_congr rfl fun i hi => by rw [hf.2 i (mem_range.1 hi), ← sm_mul], sum_congr rfl fun i _ => sm.eq_1 ..]
  rw [sum_comm, turns]
  simp only [turned, mul_sum]
  rw [sum_comm (s := range G)]
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.1 ha
  rw [← sum_mul]
  simp only [Nat.add_assoc _ (256 * l.val) a]
  rw [sum_groups z ω (by omega) (by omega), sum_mul]
  exact sum_congr rfl fun g _ => by rw [if_pos (by omega), Nat.zero_add, Nat.mod_eq_of_lt ha]; ring
end

/-- c' is c with k more entries of the star. -/
def Starred (φ : W → R) (x : R) (c : check.ring.Side W) (f g : ℕ → R) (k : ℕ) (c' : check.ring.Side W) : Prop :=
  c' = { c with x := c'.x, y := c'.y } ∧ ∃ u v, c'.x.val = c.x.val ++ u ∧ c'.y.val = c.y.val ++ v ∧ Pushed (ev φ x) f k u ∧ Pushed (ev φ x) g k v

theorem star_spec {z : R} {m : ℕ} (c : check.ring.Side W) (hp : Powers φ x z m c.e c.powers.val) (s : store.Store) (a b : Wire) (first : Usize)
    {G p : ℕ} (hG : 0 < G) (h0 : 0 < p) (big : G * p < 2 ^ 40) (ha : Wired s m (256 * (p * G)) a.val) (hb : Wired s m (256 * p) b.val)
    (hw : first.val + G ≤ c.weights.val.length) (lx : c.x.val.length < 2 ^ 56) (ly : c.y.val.length < 2 ^ 56) :
    check.ring.Side.star I c s (a, b) first ⦃ c' => c' = { c with x := c'.x, y := c'.y } ∧ ∃ u v,
      c'.x.val = c.x.val ++ u ∧ c'.y.val = c.y.val ++ v ∧ u.length = 256 * p ∧ v.length = 256 * p ∧ ∀ k < 256 * p,
        rd (ev φ x) u k = starLeft x (fun g => rd (ev φ x) c.weights.val (first.val + g)) G p (pt z m (256 * (p * G)) (words s a.val)) k ∧
        rd (ev φ x) v k = pt z m (256 * p) (words s b.val) k ⦄ := by
  obtain ⟨m2, m8⟩ := degree_le hp.small.1
  have em := hp.small.2.1
  have b2 : p ≤ G * p := Nat.le_mul_of_pos_left _ hG
  have b3 : G ≤ G * p := Nat.le_mul_of_pos_right _ h0
  have b4 : G * m ≤ 2 ^ 40 * 8 := Nat.mul_le_mul (by omega) m8
  unfold check.ring.Side.star
  refine fetch s a ha.1 fun xs ex => fetch s b hb.1 fun ss es => ?_
  have hx : xs.val.length = m * (256 * (p * G)) := ex ▸ ha.2
  have hs : ss.val.length = m * (256 * p) := es ▸ hb.2
  rw [← ex, ← es]
  refine spec_bind (div_ok _ c.e.m (by omega)) fun run er => spec_bind (vec_from c.weights first (by omega)) fun ws ew => ?_
  rw [len_val, em, hs, Nat.mul_div_cancel_left _ (by omega)] at er
  refine spec_bind (div_ok _ c.e.m (by omega)) fun i2 e2 => spec_bind (div_ok i2 run (by omega)) fun i3 e3 => ?_
  rw [len_val, em, hx, Nat.mul_div_cancel_left _ (by omega)] at e2
  rw [e2, er, ← Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)] at e3
  refine spec_bind (by_powers_spec w64' L root ws _ i3 (by rw [deref_val, hp.length]; omega) (by rw [deref_val, hp.length]; omega)
    (by rw [ew, List.length_drop]; omega) (by omega)) fun factors hf => ?_
  rw [deref_val, hp.length, e3] at hf
  set ω := fun g => rd (ev φ x) c.weights.val (first.val + g)
  have hf : Pushed (ev φ x) (fun j => ω (j / m) * z ^ (j % m)) (G * m) factors.deref.val := ⟨by simpa using hf.1, fun j hj => by
    rw [deref_val, hf.2 j hj, ew, rd_drop, hp.each _ (Nat.mod_lt _ (by omega))]⟩
  refine spec_bind (cut_all_spec w64' L x _ (by rw [hf.1]; omega)) fun spread hsp => spec_bind (sum_default L x) fun sum _ => ?_
  refine spec_bind (spread_default L) fun plane hpl => spec_bind (zero_spec L) fun turn _ => spec_bind L.zero fun t _ => ?_
  refine spec_bind (copies_ok _ t (L.clone t) _) fun values ev0 => spec_bind (div_ok run 256#usize (by simp)) fun i5 e5 => ?_
  have e5 : i5.val = p := by simp at e5; omega
  have lv : values.val.length = G * m := by simpa [ev0] using hf.1
  set f := starLeft x ω G p (pt z m (256 * (p * G)) xs.val)
  set g := pt z m (256 * p) ss.val
  refine spec_bind (Pₘ := fun r => Starred φ x c f g (256 * p) r.1) ?_ ?_
  · unfold check.ring.Side.star_loop0
    refine index_loop _ (fun k (r : check.ring.Side W × lam.Sum W × lam.Spread W × Poly W × alloc.vec.Vec W) =>
      Starred φ x c f g (256 * k) r.1 ∧ Padded φ r.2.2.1 ∧ r.2.2.2.2.val.length = G * m) _ _ _ _ (by simp)
      ⟨⟨rfl, [], [], by simp, by simp, pushed_nil .., pushed_nil ..⟩, hpl, lv⟩ ?_ ?_
    · rintro l it it' ⟨c1, sum, plane, turn, values⟩ hl e ⟨g1, g2, g3⟩
      simp only [check.ring.Side.star_loop0.body, e, bind_tc_ok]
      refine spec_bind (first_spec w64' L root ω factors.deref xs hG big hf hx hp.small.1 spread.deref (by rw [deref_val, hsp.1, hf.1])
        (by simpa using hsp.2) c.e.m run l em er (by omega) sum plane g2) ?_
      rintro ⟨turn1, sum1, plane1⟩ ⟨p1, t1⟩
      refine spec_bind (mul_ok w64' 256#usize l (by simp; omega)) fun i ei => spec_bind (add_ok w64' l 1#usize (by simp; omega)) fun i1 e1 => ?_
      have ei : i.val = 256 * l.val := by simpa using ei
      have e1 : i1.val = l.val + 1 := by simpa using e1
      refine spec_bind (mul_ok w64' 256#usize i1 (by simp; omega)) fun j ej => ?_
      have ej : j.val = 256 * (l.val + 1) := by simpa [e1] using ej
      refine spec_bind (Pₘ := fun r => Starred φ x c f g (256 * (l.val + 1)) r.1 ∧ r.2.2.val.length = G * m) ?_ ?_
      · unfold check.ring.Side.star_loop0_loop0
        refine index_loop _ (fun k (r : check.ring.Side W × Poly W × alloc.vec.Vec W) => 256 * l.val ≤ k ∧ Starred φ x c f g k r.1 ∧
          r.2.2.val.length = G * m ∧ ev φ x r.2.1 = turns x ω G p (pt z m (256 * (p * G)) xs.val) l.val (k - 256 * l.val)) _ _ _ _ (by omega)
          ⟨by omega, ei ▸ g1, g3, by rw [ei, Nat.sub_self]; exact t1⟩ ?_ ?_
        · rintro k it it' ⟨c2, turn2, values2⟩ hk e ⟨k0, ⟨k1, u, v, k2, k3, k4, k5⟩, k6, k7⟩
          simp only [check.ring.Side.star_loop0_loop0.body, e, bind_tc_ok]
          dsimp only at k1 k2 k3 k6 k7
          have := k4.1
          have := k5.1
          refine spec_bind (lend_vec values2) ?_
          rintro ⟨s2, back⟩ ⟨e2', hb2⟩
          refine spec_bind (turn_spec w64' L root ω factors.deref xs ss hG big hf hx hs c2 (by rw [k1]; exact hp) k (by omega) turn2 s2
            (by rw [e2', k6]) (by rw [k2, List.length_append]; omega) (by rw [k3, List.length_append]; omega)) ?_
          rintro ⟨c3, turn3, s3⟩ ⟨n1, n2, n3, ⟨y, n4, n5⟩, n6⟩
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le k0
          rw [hr, Nat.add_sub_cancel_left] at k7
          refine (spec_ok _).2 ⟨_, rfl, by omega, ⟨by rw [n1, k1], u ++ [turn2], v ++ [y], by rw [n3, k2, List.append_assoc],
            by rw [n4, k3, List.append_assoc], k4.push ?_, k5.push n5⟩, by simp [hb2, n2], cancel_root root ?_⟩
          · rw [k7, hr]; exact (starLeft_eq _ _ _ _ _ (by omega)).symm
          · dsimp only
            rw [n6, k7, hr, show 256 * l.val + r + 1 - 256 * l.val = r + 1 by omega, turns_succ root _ _ _ _ _ (by omega)]
        · rintro it it' ⟨c2, turn2, values2⟩ e ⟨_, k1, k2, _⟩
          simp only [check.ring.Side.star_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, ej ▸ k1, k2⟩
      · rintro ⟨c2, turn2, values2⟩ ⟨k1, k2⟩
        exact (spec_ok _).2 ⟨_, rfl, k1, p1, k2⟩
    · rintro it it' ⟨c1, sum, plane, turn, values⟩ e ⟨g1, _, _⟩
      simp only [check.ring.Side.star_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, e5 ▸ g1⟩
  · rintro ⟨c1, sum1, plane1, turn1, values1⟩ ⟨k1, u, v, k2, k3, k4, k5⟩
    exact spec_bind (wipe_one (wipes_sum L) sum1) fun _ _ => spec_bind (wipe_one (wipes_spread L) plane1) fun _ _ =>
      spec_bind (L.wipes.array _) fun _ _ => spec_bind (L.wipes.vec _) fun _ _ =>
      (spec_ok _).2 ⟨k1, u, v, k2, k3, k4.1, k5.1, fun k hk => ⟨k4.2 k hk, k5.2 k hk⟩⟩

end Refine.SeedEngine.Polys.Ring
