import Refine.SeedEngineFirm.Proof.Honest.Rows.Sent
/-! # Vectors as lists of lanes, and terms lane by lane -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
variable {ring : Ring} {R : Type} [CommRing R]

/-- A ring of vectors, read as lists over R. -/
structure Lane (ring : Ring) (R : Type) [CommRing R] where
  wrap : List R → Vec
  un : Vec → List R
  ρ : Weights → R
  back : ∀ l, un (wrap l) = l
  add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)
  neg : ∀ a, (wrap a).neg = wrap (a.map (- ·))
  scale : ∀ w a, (wrap a).scale w = wrap (a.map (ρ w * ·))
  zero : ∀ c, Vec.zero ring c = wrap (List.replicate c 0)
  has : ∀ c v, v.Has ring c ↔ v = wrap (un v) ∧ (un v).length = c
  combine : ∀ c (I : Finset ℕ) w y, combine ring c I w y = wrap ((List.range c).map fun l => ∑ i ∈ I, ρ (w i) * (un (y i)).getD l 0)
def laneK (h : ring = .Bit ∨ ring = .K) : Lane ring K := ⟨.k, Vec.ks, (·.k), fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
  fun _ => by rcases h with rfl | rfl <;> rfl, fun _ _ => by rcases h with rfl | rfl <;> rfl, fun _ _ _ _ => by rcases h with rfl | rfl <;> rfl⟩
def laneQ : Lane .Residue Fq := ⟨.q, Vec.qs, (·.q), fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => .rfl,
  fun _ _ _ _ => rfl⟩
def laneF : Lane .F F := ⟨.f, Vec.fs, (inF ·.q), fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => .rfl,
  fun _ _ _ _ => rfl⟩
def laneS : Lane .Short Fs := ⟨.ten, Vec.ss, (·.s), fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => .rfl,
  fun _ _ _ _ => rfl⟩
def laneP : Lane .P26 P26 := ⟨.p26, Vec.ts, (inP ·.s), fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => .rfl,
  fun _ _ _ _ => rfl⟩
def laneL (n : Usize) (h : ring = .Z n ∨ ring = .L n) : Lane ring (Lam n.val) := ⟨.two n.val, Vec.ls n.val, (·.l n.val), Vec.ls_two,
  fun _ _ => by simp [Vec.add, map_readAt_self], fun _ => rfl, fun _ _ => rfl, fun _ => by rcases h with rfl | rfl <;> rfl,
  fun _ _ => by rcases h with rfl | rfl <;> rfl, fun _ _ _ _ => by rcases h with rfl | rfl <;> rfl⟩

namespace Lane
variable (A : Lane ring R) {c : ℕ} {u v : Vec} {f g : ℕ → R}
/-- Lane i of a vector, and a vector with the c lanes f. -/
def get (v : Vec) (i : ℕ) : R := (A.un v).getD i 0
def At (c : ℕ) (v : Vec) (f : ℕ → R) : Prop := v = A.wrap ((List.range c).map f)
variable {A}
theorem At.un (h : A.At c v f) : A.un v = (List.range c).map f := by rw [h, A.back]
theorem At.get (h : A.At c v f) (i : ℕ) : A.get v i = if i < c then f i else 0 := by
  rw [Lane.get, h.un]; split <;> simp [*]
theorem At.has (h : A.At c v f) : v.Has ring c := (A.has c v).2 ⟨by rw [h.un, h], by simp [h.un]⟩
theorem at_has (h : v.Has ring c) : A.At c v (A.get v) := by
  obtain ⟨a, b⟩ := (A.has c v).1 h
  exact a.trans (congrArg _ (List.ext_getElem (by simp [b]) fun i h _ => by simp [Lane.get, h]))
theorem At.congr (h : A.At c v f) (e : ∀ i < c, f i = g i) : A.At c v g :=
  h.trans (congrArg _ (List.map_congr_left fun i hi => e i (List.mem_range.1 hi)))
theorem At.add (h : A.At c u f) (h' : A.At c v g) : A.At c (u.add v) fun i => f i + g i := by rw [h, h', A.add, zip_map]; rfl
theorem At.neg (h : A.At c v f) : A.At c v.neg fun i => - f i := by rw [h, A.neg, List.map_map]; rfl
theorem At.scale (h : A.At c v f) (w : Weights) : A.At c (v.scale w) fun i => A.ρ w * f i := by rw [h, A.scale, List.map_map]; rfl
theorem at_zero : A.At c (.zero ring c) fun _ => 0 := by rw [At, A.zero]; simp
theorem at_wrap {l : List R} (h : l.length = c) : A.At c (A.wrap l) (l.getD · 0) :=
  congrArg _ (List.ext_getElem (by simp [h]) fun i h _ => by simp [h])
theorem At.inj (h : A.At c v f) (h' : A.At c v g) {i} (hi : i < c) : f i = g i := by simpa [hi, h'.get] using (h.get i).symm
theorem get_add (h : u.Has ring c) (h' : v.Has ring c) (i : ℕ) : A.get (u.add v) i = A.get u i + A.get v i := by
  rw [((at_has h).add (at_has h')).get, (at_has (A := A) h).get i, (at_has (A := A) h').get i]; split <;> simp
theorem un_add (h : u.Has ring c) (h' : v.Has ring c) : A.un (u.add v) = List.zipWith (· + ·) (A.un u) (A.un v) := by
  rw [((A.has ..).1 h).1, ((A.has ..).1 h').1, A.add, A.back, A.back, A.back]
end Lane

/-- A ring of places with forms: its points take so many lanes each, along the powers of z. -/
structure Flat (m : ℕ) (ring : Ring) (R : Type) [CommRing R] extends Lane ring R where
  z : R
  planes : ℕ
  laid : ∀ c v, ∀ i < c, toLane.get (laid m ring c v) i = ∑ b ∈ range planes, z ^ b * toLane.get v (b * c + i)
  fits : ∀ c n v, v.Has ring n → c = wordCount m ring n → (SeedEngineFirm.laid m ring c v).Has ring c
  joined : ∀ l, un (joined ring l) = l.flatMap un
  star : (∃ n, ring = .Z n) → ∀ c x s, starred ring c x s = wrap (starOf c (un x) (un s))
  dot : ring = .Bit ∨ ring = .Short → ∀ d a b, dotOn d (wrap a) (wrap b) = wrap (dotLanes d a b)
def flatK (m : ℕ) : Flat m .Bit K := ⟨laneK (.inl rfl), zeta m, m, fun c v i h => by simp [Lane.get, laneK, laid, Vec.ks, h],
  fun _ _ _ _ _ => ⟨rfl, by simp [laid, Vec.ks]⟩, fun _ => rfl, nofun, fun _ _ _ _ => rfl⟩
def flatQ (m : ℕ) : Flat m .Residue Fq := ⟨laneQ, 1, 1, fun c v i h => by simp [laid], fun _ _ _ h e => e ▸ h, fun _ => rfl, nofun, nofun⟩
def flatS (m : ℕ) : Flat m .Short Fs := ⟨laneS, 1, 1, fun c v i h => by simp [laid], fun _ _ _ h e => e ▸ h, fun _ => rfl, nofun, fun _ _ _ _ => rfl⟩
def flatZ (m : ℕ) (n : Usize) : Flat m (.Z n) (Lam n.val) := ⟨laneL n (.inl rfl), zetaL m n.val, m, fun c v i h => by simp [Lane.get, laneL, laid, h],
  fun _ _ _ _ _ => two_has _ (by simp), fun _ => Vec.ls_two _, fun _ _ _ _ => rfl, nofun⟩

section
variable {m : ℕ} (A : Flat m ring R) (X : ℕ → Vec) (s : Step)
/-- Lane i of the form of a place less its mask, but for the dot, and lane i of the dot. -/
def flatAt (i : ℕ) : R := (s.form.bind (·.linear)).elim 0 (fun a => A.get (X a.val) i) +
  (s.form.bind (·.star)).elim 0 (fun a => (starOf s.count.val (A.un (X a.1.val)) (A.un (X a.2.val))).getD i 0) - s.mask.elim 0 (fun a => A.get (X a.val) i)
def dotOf : List R := s.dot.elim [] fun d => dotLanes d (A.un (X d.left.wire.val))
  (s.inner.elim (A.un (X d.right.wire.val)) fun e => dotLanes e (A.un (X e.left.wire.val)) (A.un (X e.right.wire.val)))
/-- All that the place reads has its ring and count. -/
structure Feeds : Prop where
  form : s.ring = ring ∧ ∃ f ∈ s.form, f.products.val = [] ∧ (∀ a ∈ f.linear, (X a.val).Has ring s.count.val) ∧ (f.star.isSome → ∃ n, ring = .Z n)
  mask : ∀ a ∈ s.mask, (X a.val).Has ring s.count.val
  parts : ∀ a ∈ s.parts.val, (X a.val).Has ring s.count.val
  dot : ∀ d ∈ s.dot, (ring = .Bit ∨ ring = .Short) ∧ s.count.val = d.rows.val * d.cols.val * d.outer.val ∧ ∀ a ∈ dotWires s, ∃ c, (X a).Has ring c
variable {A X s}
theorem masked_at (h : Feeds (ring := ring) X s) : A.At s.count.val (masked X s .none) fun i => flatAt A X s i + (dotOf A X s).getD i 0 := by
  obtain ⟨r, f, hf, e, lin, st⟩ := h.form
  have e1 : A.At s.count.val (evaluate X s.ring s.count.val f) fun i => f.linear.elim 0 (fun a => A.get (X a.val) i) +
      f.star.elim 0 fun a => (starOf s.count.val (A.un (X a.1.val)) (A.un (X a.2.val))).getD i 0 := by
    have l : A.At s.count.val (f.linear.elim (.zero ring s.count.val) fun a => X a.val) fun i => f.linear.elim 0 (fun a => A.get (X a.val) i) := by
      cases q : f.linear
      exacts [Lane.at_zero, Lane.at_has (lin _ q)]
    simp only [evaluate, e, List.foldl_nil, r]
    cases q : f.star
    · simpa using l
    · exact l.add (A.star (st (by simp [q])) .. ▸ Lane.at_wrap (by simp [starOf]))
  have e2 : A.At s.count.val (pointsAt X s f) fun i => f.linear.elim 0 (fun a => A.get (X a.val) i) +
      (f.star.elim 0 fun a => (starOf s.count.val (A.un (X a.1.val)) (A.un (X a.2.val))).getD i 0) + (dotOf A X s).getD i 0 := by
    unfold pointsAt dotOf
    cases q : s.dot with
    | none => simpa using e1
    | some d =>
      obtain ⟨a, b, c⟩ := h.dot d q
      have w {u} (hu : u ∈ dotWires s) : X u = A.wrap (A.un (X u)) := let ⟨_, c⟩ := c u hu; ((A.has ..).1 c).1
      refine e1.add ?_
      simp only [dotWires, q, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at w
      cases z : s.inner <;> simp only [z, Option.elim] at w ⊢
      · rw [w (u := d.left.wire.val) (by simp), w (u := d.right.wire.val) (by simp), A.dot a, A.back, A.back]
        exact Lane.at_wrap (by simp [dotLanes, b])
      · rename_i e
        rw [w (u := d.left.wire.val) (by simp), w (u := e.left.wire.val) (by simp), w (u := e.right.wire.val) (by simp), A.dot a, A.dot a, A.back, A.back, A.back]
        exact Lane.at_wrap (by simp [dotLanes, b])
  simp only [masked, flatAt, show s.form = some f from hf, Option.elim_some, Option.bind_some]
  cases q : s.mask
  · simpa using e2
  · exact (e2.add (Lane.at_has (h.mask _ q)).neg).congr fun i _ => by simp only [Option.elim]; ring
/-- Lane n of a slot, if the place e holds it. -/
def inRange (cnt : ℕ → ℕ) (M : ℕ → ℕ → R) (e : ℕ × ℕ × ℕ) (n : ℕ) : R := if e.2.2 ≤ n ∧ n - e.2.2 < cnt e.1 then M e.1 (n - e.2.2) else 0
theorem slot_at (cnt : ℕ → ℕ) (M : ℕ → ℕ → R) (l : List (ℕ × ℕ × ℕ))
    (h : ∀ k (h : k < l.length), l[k].2.2 = (((l.take k).filter (·.2.1 = l[k].2.1)).map (cnt ·.1)).sum) (a n : ℕ) :
    ((l.filter (·.2.1 = a)).flatMap fun e => (List.range (cnt e.1)).map (M e.1)).getD n 0 =
      ((l.filter (·.2.1 = a)).map fun e => if e.2.2 ≤ n ∧ n - e.2.2 < cnt e.1 then M e.1 (n - e.2.2) else 0).sum := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    replace ih := ih fun k hk => by
      have := h k (by simp; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    have q := h l.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, List.take_left'] at q
    by_cases c : e.2.1 = a
    swap
    · simpa [List.filter_append, c] using ih
    have len : ((l.filter (·.2.1 = a)).flatMap fun e => (List.range (cnt e.1)).map (M e.1)).length = e.2.2 := by
      rw [q, c, List.length_flatMap]; simp
    simp only [List.filter_append, List.filter_cons, c, decide_true, if_true, List.filter_nil, List.flatMap_append, List.map_append, List.sum_append, ← ih,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases lt : n < e.2.2
    · rw [List.getD_append _ _ _ _ (len ▸ lt), if_neg (by omega), add_zero]
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default (n := n) _ _ (by omega), zero_add, len]
      split <;> rename_i z
      · simp [z.2]
      · exact List.getD_eq_default _ _ (by simp; omega)
theorem sum_slots (l : List (ℕ × ℕ × ℕ)) (I : Finset ℕ) (h : ∀ e ∈ l, e.2.1 ∈ I) (w : ℕ → R) (φ : ℕ × ℕ × ℕ → R) :
    ∑ a ∈ I, w a * ((l.filter (·.2.1 = a)).map φ).sum = (l.map fun e => w e.2.1 * φ e).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun b hb => h b (by simp [hb]), ← Finset.sum_ite_eq_of_mem I e.2.1 (fun a => w a * φ e) (h e (by simp)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases c : e.2.1 = a <;> simp [c, mul_add]
theorem sum_swap {α : Type} (l : List α) (I : Finset ℕ) (f : α → ℕ → R) : (l.map fun a => ∑ i ∈ I, f a i).sum = ∑ i ∈ I, (l.map (f · i)).sum := by
  induction l <;> simp [Finset.sum_add_distrib, *]
/-- Point i of the lanes M of the places e, each under the weight w of its slot. -/
def spread (A : Flat m ring R) (c : ℕ) (cnt : ℕ → ℕ) (w : ℕ → Weights) (l : List (ℕ × ℕ × ℕ)) (M : ℕ → ℕ → R) (i : ℕ) : R :=
  (l.map fun e => A.ρ (w e.2.1) * ∑ b ∈ range A.planes, A.z ^ b * inRange cnt M e (b * c + i)).sum
theorem spread_add {c cnt w l} (M N : ℕ → ℕ → R) (i) : spread A c cnt w l (fun p n => M p n + N p n) i = spread A c cnt w l M i + spread A c cnt w l N i := by
  simp only [spread, ← List.sum_map_add, ← mul_add, ← Finset.sum_add_distrib, inRange]
  refine congrArg _ (List.map_congr_left fun e _ => congrArg _ (Finset.sum_congr rfl fun b _ => ?_))
  split <;> simp
theorem spread_congr {c cnt w l} {M N : ℕ → ℕ → R} (h : ∀ e ∈ l, ∀ n < cnt e.1, M e.1 n = N e.1 n) (i) : spread A c cnt w l M i = spread A c cnt w l N i := by
  refine congrArg _ (List.map_congr_left fun e he => congrArg _ (Finset.sum_congr rfl fun b _ => ?_))
  unfold inRange
  split
  exacts [by rw [h e he _ ‹_ ∧ _›.2], rfl]
end
variable {Q : Plan} {X : ℕ → Vec} {l : Load} {j : ℕ} {A : Flat (deg Q) l.ring R} {M : ℕ → ℕ → R} {cnt : ℕ → ℕ}
theorem term_packed {s} (e : l.carry = .packed s) (h1 : ∀ a ∈ s, l.slots.1 ≤ a.2.1 ∧ a.2.1 < l.slots.1 + l.slots.2)
    (h2 : ∀ k (h : k < s.length), s[k].2.2 = (((s.take k).filter (·.2.1 = s[k].2.1)).map (cnt ·.1)).sum)
    (h : ∀ a ∈ s, A.At (cnt a.1) (masked X (step Q a.1) .none) (M a.1)) :
    A.At l.count (termOf Q X l j) (spread A l.count cnt (indicatorAt Q.terms l.slots j) s M) := by
  simp only [termOf, e, Lane.At, A.combine]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  rw [spread, ← sum_slots s _ (fun a ha => Finset.mem_Ico.2 (h1 a ha)) (fun a => A.ρ (indicatorAt Q.terms l.slots j a))]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ((A.laid _ _ i (List.mem_range.1 hi)).trans ?_)
  simp only [sum_swap, List.sum_map_mul_left, inRange, Lane.get, A.joined, List.flatMap_map]
  rw [List.flatMap_congr fun a ha => (h a (List.mem_of_mem_filter ha)).un]
  exact Finset.sum_congr rfl fun b _ => congrArg _ (slot_at cnt M s h2 ..)
/-- Point i of the further parts of a place. -/
def partsAt {m ring} (A : Flat m ring R) (Q : Plan) (X : ℕ → Vec) (c j p i : ℕ) : R := ((step Q p).parts.val.map fun a =>
  A.ρ (weightsAt Q.terms (step Q p).senders.val j (node Q a.val).slot.val) * ∑ b ∈ range A.planes, A.z ^ b * A.get (X a.val) (b * c + i)).sum
theorem term_plain {p} (e : l.carry = .plain p) (c : l.count = wordCount (deg Q) l.ring (cnt p)) (h : A.At (cnt p) (masked X (step Q p) .none) (M p))
    (h' : ∀ a ∈ (step Q p).parts.val, (X a.val).Has l.ring (cnt p)) : A.At l.count (termOf Q X l j) fun i =>
      spread A l.count cnt (weightsAt Q.terms (step Q p).senders.val j) [(p, (step Q p).slot.val, 0)] M i + partsAt A Q X l.count j p i := by
  have one {v} (hv : v.Has l.ring (cnt p)) (w) : A.At l.count ((laid (deg Q) l.ring l.count v).scale w) fun i =>
      A.ρ w * ∑ b ∈ range A.planes, A.z ^ b * A.get v (b * l.count + i) := ((Lane.at_has (A.fits _ _ _ hv c)).congr (A.laid _ _)).scale w
  simp only [termOf, e, partsAt]
  have start := (one h.has (weightsAt Q.terms (step Q p).senders.val j (step Q p).slot.val)).congr
    (g := spread A l.count cnt (weightsAt Q.terms (step Q p).senders.val j) [(p, (step Q p).slot.val, 0)] M) fun i _ => by simp [spread, inRange, h.get]
  generalize spread A _ _ _ _ _ = f at start ⊢
  generalize Vec.scale _ (laid _ _ _ (masked ..)) = v at start ⊢
  generalize (step Q p).parts.val = L at h'
  induction L generalizing v f with
  | nil => simpa using start
  | cons a L ih => exact (ih _ _ (start.add (one (h' a (by simp)) _)) fun b hb => h' b (by simp [hb])).congr fun i _ => by simp [add_assoc]

end Refine.SeedEngineFirm.Honest.Rows
