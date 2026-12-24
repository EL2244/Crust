import Refine.SeedEngineFirm.Proof.Honest.Rows.Bits
/-! # The rows of bundles modulo 2^17 -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range)
open Prove (Star)
open Vectors (IsBundle)
variable {R : Type} [CommRing R] {P : Plan} {X G H : ℕ → Vec} {l : Load} {j : ℕ}

theorem zip_flat' {α β : Type} (φ : β → β → β) (l : List α) {f g : α → List β} (h : ∀ a ∈ l, (f a).length = (g a).length) :
    List.zipWith φ (l.flatMap f) (l.flatMap g) = l.flatMap fun a => List.zipWith φ (f a) (g a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.zipWith_append (h a (by simp)), ih fun b hb => h b (by simp [hb])]
theorem sum_flat {α : Type} (l : List α) (f : α → List R) : (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]; rfl
theorem sum_blocks (N B : ℕ) (f : ℕ → R) : ∑ k ∈ range (B * N), f k = ∑ n ∈ range N, ∑ i ∈ range B, f (B * n + i) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
/-- The lanes that stand in point p, by lane and by plane. -/
theorem sum_planes {m c a n p : ℕ} (hp : p < c) (h : a + n ≤ m * c) (z : R) (φ : ℕ → R) : ∑ k ∈ range n with (a + k) % c = p, z ^ ((a + k) / c) * φ k =
    ∑ b ∈ range m, z ^ b * if a ≤ b * c + p ∧ b * c + p - a < n then φ (b * c + p - a) else 0 := by
  simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  have back {b} : (b * c + p) / c = b ∧ (b * c + p) % c = p :=
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]⟩
  have forth {k} (e : (a + k) % c = p) : (a + k) / c * c + p = a + k := e ▸ Nat.div_add_mod' ..
  refine Finset.sum_bij' (fun k _ => (a + k) / c) (fun b _ => b * c + p - a) (fun k hk => ?_) (fun b hb => ?_) (fun k hk => ?_) (fun b hb => ?_) fun k hk => ?_ <;>
    simp only [Finset.mem_filter, Finset.mem_range] at *
  · exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega), by rw [forth hk.2]; omega⟩
  · exact ⟨hb.2.2, by rw [Nat.add_sub_cancel' hb.2.1, back.2]⟩
  · rw [forth hk.2]; omega
  · rw [Nat.add_sub_cancel' hb.2.1, back.1]
  · rw [forth hk.2, Nat.add_sub_cancel_left]
theorem star_run {c N n i : ℕ} (f : R) (x : List R) {s : List R} (hs : s.length = 256 * c) (hn : n < N) (hi : i < 256) :
    (starOf 256 (((x.drop (n * (256 * c))).take (256 * c)).map (f * ·)) s).getD i 0 = f * (starOf (256 * N) x s).getD (256 * n + i) 0 := by
  have lt : 256 * n + i < 256 * N := by omega
  simp only [starOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range lt, Option.map_some, Option.getD_some, starAt, hs,
    Nat.mul_div_cancel_left _ (show 0 < 256 by omega), Finset.mul_sum, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.mul_add_mod,
    show (256 * n + i) / 256 = n by omega]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
  have : 256 * (c * 0 + a) + (b + i) % 256 < 256 * c := by have := Finset.mem_range.1 ha; omega
  rw [List.getElem?_take_of_lt this, List.getElem?_drop, show n * (256 * c) + (256 * (c * 0 + a) + (b + i) % 256) = 256 * (c * n + a) + (b + i) % 256 by ring_nf]
  cases x[256 * (c * n + a) + (b + i) % 256]? <;> simp [mul_left_comm, mul_assoc]
/-- Points modulo 2^17. -/
def flat17 (m : ℕ) : Flat m (.Z 17#usize) (Lam 17) := flatZ m 17#usize
/-- The star of a bundle on the points X. -/
def starOn (P : Plan) (X : ℕ → Vec) (j : ℕ) (l : Load) (lin : List (Lam 17)) : Star :=
  let m := deg P; let places := l.places P; let f (a : ℕ × ℕ × ℕ) := (factorOf P l j a.2.1).l 17; let pts (w : Wire) := (X w.val).ls 17
  let stars := places.filterMap fun a => ((step P a.1).form.bind (·.star)).map (a, ·)
  let rights := (stars.map (·.2.2)).eraseDups
  ⟨m, (List.range l.count).map fun i => lin.getD i 0 + (places.map fun a => ((step P a.1).form.bind (·.linear)).elim 0 fun w =>
      ∑ k ∈ Finset.range (step P a.1).count.val with (a.2.2 + k) % l.count = i, zetaL m 17 ^ ((a.2.2 + k) / l.count) * (f a * (pts w).getD k 0)).sum,
    stars.flatMap fun y => let len := (node P y.2.2.val).count.val
      (List.range ((node P y.2.1.val).count.val / len)).map fun n =>
        (y.1.2.2 + 256 * n, rights.idxOf y.2.2, (((pts y.2.1).drop (n * len)).take len).map (f y.1 * ·)),
    rights.map pts⟩
/-- The places fit the bundle, and the wires of their stars have whole polynomials. -/
def Starred (P : Plan) (X : ℕ → Vec) (l : Load) : Prop := ∀ a ∈ l.places P, a.2.2 + cnt P a.1 ≤ deg P * l.count ∧
  ∀ u ∈ (step P a.1).form.bind (·.star), ∃ c N, 0 < c ∧ cnt P a.1 = 256 * N ∧ (node P u.2.val).count.val = 256 * c ∧ (node P u.1.val).count.val = N * (256 * c) ∧
    ((X u.2.val).ls 17).length = 256 * c ∧ ((X u.1.val).ls 17).length = N * (256 * c)
theorem mem_stars {y : (ℕ × ℕ × ℕ) × Wire × Wire} (h : y ∈ (l.places P).filterMap fun a => ((step P a.1).form.bind (·.star)).map (a, ·)) :
    y.1 ∈ l.places P ∧ y.2 ∈ (step P y.1.1).form.bind (·.star) := by
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨ha, hu⟩
omit [CommRing R] in
theorem right_at {L : List Wire} {w} (h : w ∈ L) (f : Wire → List R) : L.eraseDups.idxOf w < L.eraseDups.length ∧ (L.eraseDups.map f).getD (L.eraseDups.idxOf w) [] = f w := by
  have := List.idxOf_lt_length_of_mem (List.mem_eraseDups.2 h)
  exact ⟨this, by simp [this]⟩
theorem star_fine (hm : Degree (deg P)) (pos : 0 < l.count) (S : Starred P X l) (lin) : StarFine (starOn P X j l lin) ∧
    (starOn P X j l lin).lefts.map (fun a => (a.1, a.2.1, a.2.2.length)) = (starOn P (fun w => .two 17 (.replicate (node P w).count.val 0)) j l []).lefts.map
      (fun a => (a.1, a.2.1, a.2.2.length)) ∧ (starOn P X j l lin).rights.map (·.length) =
      (starOn P (fun w => .two 17 (.replicate (node P w).count.val 0)) j l []).rights.map (·.length) := by
  refine ⟨⟨hm, by simpa [starOn] using pos, fun r hr => ?_, fun a ha => ?_⟩, ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hw)
    obtain ⟨c, N, a1, -, -, -, a2, -⟩ := (S _ (mem_stars hy).1).2 _ (mem_stars hy).2
    rw [a2]; omega
  · obtain ⟨y, hy, ha⟩ := List.mem_flatMap.1 ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
    obtain ⟨a0, S⟩ := S _ (mem_stars hy).1
    obtain ⟨c, N, a1, a2, a3, a4, a5, a6⟩ := S _ (mem_stars hy).2
    obtain ⟨b1, b2⟩ := right_at (List.mem_map_of_mem (f := (·.2.2)) hy) fun w => (X w.val).ls 17
    rw [List.mem_range, a3, a4, Nat.mul_div_cancel _ (by omega)] at hn
    have := Nat.mul_le_mul_right (256 * c) (show n + 1 ≤ N from hn)
    refine ⟨by simp [starOn]; omega, by simpa [starOn] using b1, Eq.trans ?_ (congrArg _ b2).symm⟩
    simp only [List.length_map, List.length_take, List.length_drop, a3, a5, a6]
    rw [Nat.succ_mul] at this; omega
  · simp only [starOn, List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun y hy => List.map_congr_left fun n _ => ?_
    obtain ⟨c, N, -, -, -, a4, -, a6⟩ := (S _ (mem_stars hy).1).2 _ (mem_stars hy).2
    simp [a4, a6]
  · simp only [starOn, List.map_map]
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hw)
    obtain ⟨c, N, -, -, a3, -, a5, -⟩ := (S _ (mem_stars hy).1).2 _ (mem_stars hy).2
    simp [a3, a5]
theorem star_add {a b : List (Lam 17)} (e : a.length = b.length) (h : ∀ u ∈ l.places P, ∀ f ∈ (step P u.1).form, ∀ w ∈ reads f,
    (X w).ls 17 = List.zipWith (· + ·) ((G w).ls 17) ((H w).ls 17) ∧ ((G w).ls 17).length = ((H w).ls 17).length) :
    (starOn P G j l a).add (starOn P H j l b) = starOn P X j l (List.zipWith (· + ·) a b) := by
  have st {y} (hy : y ∈ (l.places P).filterMap fun a => ((step P a.1).form.bind (·.star)).map (a, ·)) {w} (hw : w = y.2.1 ∨ w = y.2.2) :
      (X w.val).ls 17 = List.zipWith (· + ·) ((G w.val).ls 17) ((H w.val).ls 17) := by
    obtain ⟨f, q, z⟩ := Option.bind_eq_some_iff.1 (mem_stars hy).2
    exact (h _ (mem_stars hy).1 f q w.val (by rcases hw with rfl | rfl <;> simp [reads, starWires, z])).1
  simp only [Star.add, starOn, zip_map, zip_getD e]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    rw [add_add_add_comm, ← List.sum_map_add]
    refine congrArg _ (congrArg _ (List.map_congr_left fun u hu => ?_))
    cases q : (step P u.1).form.bind (·.linear) with
    | none => simp
    | some w =>
      obtain ⟨f, q, z⟩ := Option.bind_eq_some_iff.1 q
      obtain ⟨h1, h2⟩ := h u hu f q w.val (by simp [reads, formWires, z])
      simp only [Option.elim, ← Finset.sum_add_distrib, ← mul_add, h1, zip_getD h2]
  · rw [zip_flat' _ _ fun y _ => by simp]
    refine List.flatMap_congr fun y hy => ?_
    simp only [List.zipWith_map, List.zipWith_self, st hy (.inl rfl), List.take_zipWith, List.drop_zipWith, List.map_zipWith, mul_add]
  · rw [List.zipWith_map, List.zipWith_self]
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hw)
    exact (st hy (.inr rfl)).symm
theorem star_value (S : Starred P X l) (nm : ∀ a ∈ l.places P, (step P a.1).mask = none) (lin) {p} (hp : p < l.count) : (starOn P X j l lin).value p = lin.getD p 0 +
    spread (flat17 (deg P)) l.count (cnt P) (factorOf P l j) (l.places P) (fun p => flatAt (flat17 (deg P)) X (step P p)) p := by
  have len : (starOn P X j l lin).lin.length = l.count := by simp [starOn]
  rw [Star.value, len]
  simp only [starOn, List.getD_eq_getElem?_getD (l := List.map _ (List.range _)), List.getElem?_map, List.getElem?_range hp, Option.map_some, Option.getD_some,
    List.map_flatMap, List.map_map, add_assoc]
  generalize hR : List.eraseDups (α := Wire) _ = rights
  rw [List.filterMap_eq_flatMap_toList, List.flatMap_assoc, sum_flat, ← List.sum_map_add, spread]
  refine congrArg _ (congrArg _ (List.map_congr_left fun a ha => ?_))
  obtain ⟨a0, S⟩ := S a ha
  refine Eq.trans ?_ ((congrArg _ (sum_planes hp a0 (zetaL (deg P) 17) (flatAt (flat17 (deg P)) X (step P a.1)))).trans rfl)
  simp only [flatAt, nm a ha, Option.elim_none, sub_zero, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · cases (step P a.1).form.bind (·.linear)
    · simp
    · exact Finset.sum_congr rfl fun k _ => mul_left_comm ..
  cases q : (step P a.1).form.bind (·.star) with
  | none => simp
  | some u =>
    obtain ⟨c, N, a1, a2, a3, a4, a5, a6⟩ := S u q
    obtain ⟨-, b2⟩ := right_at (L := ((l.places P).filterMap fun a => ((step P a.1).form.bind (·.star)).map (a, ·)).map (·.2.2))
      (List.mem_map_of_mem (f := (·.2.2)) (a := (a, u)) (List.mem_filterMap.2 ⟨a, ha, by simp [q]⟩)) fun w => (X w.val).ls 17
    simp only [Option.map_some, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.elim, a3, a4,
      Nat.mul_div_cancel _ (show 0 < 256 * c by omega), ← Finset.sum_range_list, Function.comp, hR ▸ b2, Finset.sum_filter,
      show (step P a.1).count.val = 256 * N from a2, a2, sum_blocks]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i hi => ?_
    rw [star_run _ _ a5 (Finset.mem_range.1 hn) (Finset.mem_range.1 hi), Nat.add_assoc]
    split
    exacts [mul_left_comm .., rfl]
theorem star_rows {x : Member} {G H : Mem} {r} (F : FirmOk x.plan) (run : x.plan.run = true) (h1 : 1 ≤ r) (h2 : r ≤ rounds x.plan) (hl : l ∈ loads x.plan r)
    (e : l.ring = .Z 17#usize) (T : Thrice x G H l) {y z : List (Lam 17)} (ly : y.length = z.length)
    (h : ∀ i < l.count, y.getD i 0 + z.getD i 0 + sumAt (flat17 (deg x.plan)) x.plan x.mem.points l j (fun p i => flatAt (flat17 (deg x.plan)) x.mem.points
      (step x.plan p) i + (dotOf (flat17 (deg x.plan)) x.mem.points (step x.plan p)).getD i 0) i = 0) :
    Stars (starOn x.plan G.points j l y) (starOn x.plan H.points j l z) := by
  obtain ⟨s, most, B⟩ := Vectors.packed_is (Vectors.spaced F.laid) h1 h2 hl ((pointed_run F run h1 h2 hl (by simp [e, IsWholeRing])).2 _ e).2
  have hm := F.toFramed.degree
  have room := (B.room (degree_pos hm)).2
  rw [if_pos (.inr ⟨_, e⟩)] at room
  have pl : l.places x.plan = s := by rw [Load.places, B.carry]
  have S {Y : ℕ → Vec} (hY : ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (Y u).Has l.ring (node x.plan u).count.val) : Starred x.plan Y l := by
    intro a ha
    obtain ⟨lt, -, -, -, -, fit⟩ := B.places a (pl ▸ ha)
    refine ⟨fit.trans room, fun u hu => ?_⟩
    obtain ⟨f, q, z⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨c, b1, ⟨-, ⟨N, b2⟩, b3⟩ | b2⟩ := ((F.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 f q).1.1 u z
    swap
    · simp [(B.places a (pl ▸ ha)).2.1, e] at b2
    have c1 := e ▸ hY a ha u.1.val (by simp [wiresOf, q, reads, starWires, z])
    have c2 := e ▸ hY a ha u.2.val (by simp [wiresOf, q, reads, starWires, z])
    have e1 : (node x.plan u.1.val).count.val = N * (256 * c) := by rw [b3.2.2, b2]; ring
    exact ⟨c, N, by have := (F.nodes _ b1.1).2.1; rw [b1.2.2] at this; omega, b2, b1.2.2, e1, c2.2.trans b1.2.2, c1.2.trans e1⟩
  have pos : 0 < l.count := Nat.pos_of_ne_zero fun c => by have := B.full.1; rw [c] at room; omega
  obtain ⟨g1, g2, g3⟩ := star_fine (j := j) hm pos (S fun a ha u hu => ((T a ha).2.2.2 u hu).2.2.1) y
  obtain ⟨k1, k2, k3⟩ := star_fine (j := j) hm pos (S fun a ha u hu => ((T a ha).2.2.2 u hu).2.2.2) z
  refine ⟨⟨g1, k1⟩, ⟨rfl, by simp [starOn], g2.trans k2.symm, g3.trans k3.symm⟩, fun p hp => ?_⟩
  replace hp : p < l.count := by simpa [starOn] using hp
  have op (a) (ha : a ∈ l.places x.plan) : (step x.plan a.1).mask = none ∧ (step x.plan a.1).dot = none := by
    obtain ⟨lt, r, -⟩ := B.places a (pl ▸ ha)
    have k := ((F.places _ (Batch.Proof.Safe.step_mem lt)).2.2.2.1 _ (r.trans e)).1
    have := (F.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [k] at this
    exact ⟨this.1.1, Option.eq_none_iff_forall_not_mem.2 fun d hd => by simpa [e] using ((T a ha).1.dot d hd).1⟩
  rw [star_add (X := x.mem.points) ly fun a ha f q w hw => ?_, star_value (S fun a ha u hu => ((T a ha).2.2.2 u hu).2.1) (fun a ha => (op a ha).1) _ hp,
    zip_getD ly]
  · refine Eq.trans (congrArg _ ?_) (h p hp)
    rw [sumAt, B.carry]
    refine spread_congr (fun a ha n _ => ?_) p
    simp [dotOf, (op a ha).2]
  · obtain ⟨c1, -, c2, c3⟩ := e ▸ (T a ha).2.2.2 w (by simp [wiresOf, show _ = some f from q, hw])
    exact ⟨c1 ▸ Lane.un_add (A := (flat17 (deg x.plan)).toLane) c2 c3, c2.2.trans c3.2.symm⟩

end Refine.SeedEngineFirm.Honest.Rows
