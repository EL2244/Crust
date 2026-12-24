import Refine.SeedEngineFirm.Proof.Honest.Whole.Forms
import Refine.SeedEngineFirm.Proof.Honest.Whole.Moves
/-! # The row of a place on values -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Refine.SeedEngine.Batch.Check (Checks entry row plain dotAt)
open Round (Lens)
variable {R R' T : Type} [CommRing R] [CommRing R'] {P : Plan} {ring : Batch.Ring} {L : Lens P ring R} {V : Subring R} {Ty : Vec → Prop}

/-! ## The lanes of a line in the ring of its check -/
/-- The check reads each value as an element over it, and c clears the elements over zero. -/
structure Lifts (L : Lens P ring R) (V : Subring R) (rd : Vec → List R') (c : R') (G : Subring (R × R')) : Prop where
  lanes : ∀ l, (∀ a ∈ l, a ∈ V) → (rd (L.wrap l)).length = l.length ∧ ∀ i, (l.getD i 0, (rd (L.wrap l)).getD i 0) ∈ G
  kill : ∀ y, (0, y) ∈ G → c * y = 0
def Lifted (C : Field R' T) (P : Plan) (ring : Batch.Ring) : Prop := ∃ (R : Type) (_ : CommRing R) (L : Lens P ring R) (V : Subring R) (Ty : Vec → Prop)
  (G : Subring (R × R')), Kit L V Ty ∧ Lifts L V (fun v => if ring = C.whole then C.values v else C.lanes v) (C.shift ring) G
theorem lifts_map (φ : R →+* R') {rd : Vec → List R'} (h : ∀ l, rd (L.wrap l) = l.map φ) :
    Lifts L V rd 1 (RingHom.eqLocus (φ.comp (.fst ..)) (.snd ..)) :=
  ⟨fun l _ => by rw [h]; exact ⟨by simp, fun i => (getD_map0 φ (map_zero φ) ..).symm⟩, fun y e => by simpa [eq_comm] using e⟩
theorem lifted (F : FirmOk P) {c} (hc : c ∈ tallies P) {t} (ht : t ∈ c.tests.val) :
    InRing P t fun C _ _ => ∀ ring, C.narrow ring ∨ ring = C.whole → (∀ n, ring ≠ .L n) → Lifted C P ring := by
  have h := F.terms
  have r := Track.rules F ((F.tallies.2 c hc).tests t ht)
  have p26 : ∀ ring, fieldP.narrow ring ∨ ring = fieldP.whole → (∀ n, ring ≠ .L n) → Lifted fieldP P ring := by
    rintro _ (rfl | rfl) _
    exacts [⟨_, _, _, _, _, _, kitS h, lifts_map Later.toT fun _ => if_neg nofun⟩,
      ⟨_, _, _, _, _, _, kitP h, lifts_map (.id _) fun l => (if_pos rfl).trans (List.map_id l).symm⟩]
  unfold InRing
  split
  · rintro _ (rfl | rfl) _
    exacts [⟨_, _, _, _, _, _, kitB h, lifts_map (.id _) fun l => (if_neg nofun).trans (List.map_id l).symm⟩,
      ⟨_, _, _, _, _, _, kitK h, lifts_map (.id _) fun l => (if_pos rfl).trans (List.map_id l).symm⟩]
  · rintro _ (rfl | rfl) _
    exacts [⟨_, _, _, _, _, _, kitQ h, lifts_map toF fun _ => if_neg nofun⟩,
      ⟨_, _, _, _, _, _, kitF h, lifts_map (.id _) fun l => (if_pos rfl).trans (List.map_id l).symm⟩]
  · rename_i n e
    simp only [e] at r
    have := F.rings.1
    have hm : Degree (deg P) := (degree_of h).1
    rintro _ (⟨k, rfl, p, le⟩ | rfl) nl
    swap
    · exact (nl _ rfl).elim
    refine ⟨_, _, _, _, _, RingHom.eqLocus (.fst ..) ((down le).comp (.snd ..)), kitZ h p (by omega), fun l hl => ?_, fun y e => ?_⟩
    · rw [if_neg nofun]
      refine ⟨List.length_map _, fun i => ?_⟩
      show l.getD i 0 = down le ((l.map fun y => along (zetaL (deg P) n.val) (deg P) ((coordsZ (deg P) k.val y)[·]!)).getD i 0)
      by_cases c : i < l.length
      swap
      · rw [List.getD_eq_default _ _ (not_lt.1 c), List.getD_eq_default _ _ (by rw [List.length_map]; exact not_lt.1 c), map_zero]
      obtain ⟨b, e⟩ := hl _ (List.getElem_mem c)
      rw [List.getD_eq_getElem _ _ c, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, e, along_map, down_zeta hm p,
        (Wide.coords_facts hm p ((Wide.img_iff hm p).2 (natCast_mem _ _))).2]
    · obtain ⟨z, rfl⟩ := ker_down le (show down le y = 0 from e.symm)
      show 2 ^ (n.val - k.val) * _ = _
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel le, two_pow_L le_rfl, zero_mul]
  · exact p26

/-! ## A row in two rings -/
/-- Lane r of a line with a slot, and its further parts. -/
def rowOf (D : Checks R) (x : Mem) (K : Line) (r : ℕ) : R := K.dot.elim (row D x K r) (fun d => dotAt D x d r + plain D x K r) +
  (K.parts.val.map fun a => entry D K (x.points a.val) r).sum
theorem rows_over {D : Checks R} {D' : Checks R'} {G : Subring (R × R')} {x : Mem} {K : Line}
    (h : ∀ w ∈ rowWires K, ∀ i, (entry D K (x.points w) i, entry D' K (x.points w) i) ∈ G)
    (h' : ∀ u ∈ K.public, ∀ i, (entry D K (x.publics u.val) i, entry D' K (x.publics u.val) i) ∈ G)
    (lanes : K.dot.isSome ∨ K.form.star.isSome → ∀ w ∈ rowWires K, (D.lanes (x.points w)).length = (D'.lanes (x.points w)).length ∧
      ∀ i, ((D.lanes (x.points w)).getD i 0, (D'.lanes (x.points w)).getD i 0) ∈ G) (r : ℕ) : (rowOf D x K r, rowOf D' x K r) ∈ G := by
  have sum {α : Type} {l : List α} {f : α → R} {g : α → R'} (q : ∀ a ∈ l, (f a, g a) ∈ G) : ((l.map f).sum, (l.map g).sum) ∈ G := by
    induction l with
    | nil => exact zero_mem G
    | cons a l ih => exact add_mem (q a (by simp)) (ih fun b hb => q b (by simp [hb]))
  have opt {α : Type} {o : Option α} {f : α → R} {g : α → R'} (q : ∀ a ∈ o, (f a, g a) ∈ G) : (o.elim 0 f, o.elim 0 g) ∈ G := by
    cases o
    exacts [zero_mem G, q _ rfl]
  have zip {a : List R} {b : List R'} (q : a.length = b.length ∧ ∀ i, (a.getD i 0, b.getD i 0) ∈ G) :
      ∃ z : List (R × R'), a = z.map (RingHom.fst ..) ∧ b = z.map (RingHom.snd ..) ∧ ∀ y ∈ z, y ∈ G :=
    ⟨a.zip b, (List.map_fst_zip q.1.le).symm, (List.map_snd_zip q.1.ge).symm, fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_zip] at hi
      simpa [show i < a.length by omega, show i < b.length by omega] using q.2 i⟩
  have pairs : Pairs (· ∈ G) (· ∈ G) G.toAddSubgroup := ⟨⟨zero_mem _, zero_mem _⟩, mul_mem⟩
  have both {z : List (R × R')} (q : ∀ y ∈ z, y ∈ G) : ((z.map (RingHom.fst ..)).getD r 0, (z.map (RingHom.snd ..)).getD r 0) ∈ G := by
    rw [getD_map0 _ (map_zero _), getD_map0 _ (map_zero _)]
    exact getD_of (zero_mem G) q r
  have pl : (plain D x K r, plain D' x K r) ∈ G := sub_mem (sub_mem (opt fun a ha => h _ (Rows.row_linear ha) r)
    (opt fun a ha => h _ (by simp [rowWires, nats, show _ = some a from ha]) r)) (opt fun u hu => h' u hu r)
  refine add_mem (a := (_, _)) (b := (_, _)) ?_ (sum fun a ha => h _ (Rows.row_part ha) r)
  cases e : K.dot with
  | none =>
    refine add_mem (a := (_, _)) (b := (_, _)) (add_mem (a := (_, _)) (sum fun p hp => ?_) pl) (opt fun a ha => ?_)
    · have m w (q : w ∈ [p.1.val, p.2.val]) := h w (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, q⟩)))) r
      exact mul_mem (m _ (by simp)) (m _ (by simp))
    · have ha : K.form.star = some a := ha
      obtain ⟨z, a1, a2, a3⟩ := zip (lanes (by simp [ha]) a.1.val (by simp [rowWires, reads, starWires, ha]))
      obtain ⟨y, b1, b2, b3⟩ := zip (lanes (by simp [ha]) a.2.val (by simp [rowWires, reads, starWires, ha]))
      rw [a1, a2, b1, b2, ← starOf_map, ← starOf_map]
      exact both (pairs.star a3 b3 _)
  | some d =>
    refine add_mem (a := (dotAt D x d r, dotAt D' x d r)) ?_ pl
    obtain ⟨z, a1, a2, a3⟩ := zip (lanes (by simp [e]) d.left.wire.val (by simp [rowWires, nats, e]))
    obtain ⟨y, b1, b2, b3⟩ := zip (lanes (by simp [e]) d.right.wire.val (by simp [rowWires, nats, e]))
    unfold Check.dotAt
    rw [a1, a2, b1, b2, ← dotLanes_map, ← dotLanes_map]
    exact both (pairs.dot a3 b3 _)

/-! ## The row in the ring of the place -/
/-- The lens as a line reads it. -/
def own (L : Lens P ring R) : Checks R := ⟨ring, ring, 1, 1, fun _ => 0, L.val, L.val, L.wrap, fun _ _ _ => none⟩
theorem entry_own (K : Line) (v : Vec) (i : ℕ) : entry (own L) K v i = L.at' v i := by unfold entry; split <;> rfl
theorem points_at (k : Kit L V Ty) {s : Step} {f : Form} {x : ℕ → Vec} (er : s.ring = ring) (inner : s.inner = none)
    (hw : ∀ w ∈ formWires f, (x w).Has ring s.count.val) (hs : f.star.isSome → ∃ n, ring = .Z n)
    (hd : ∀ d ∈ s.dot, (ring = .Bit ∨ ring = .Short) ∧ s.count.val = d.rows.val * d.cols.val * d.outer.val ∧ Ty (x d.left.wire.val) ∧ Ty (x d.right.wire.val)) :
    (pointsAt x s f).Has ring s.count.val ∧ ∀ r < s.count.val, L.at' (pointsAt x s f) r =
      (f.products.val.map fun p => L.at' (x p.1.val) r * L.at' (x p.2.val) r).sum + (f.linear.elim 0 fun a => L.at' (x a.val) r) +
      (f.star.elim 0 fun a => (starOf s.count.val (L.val (x a.1.val)) (L.val (x a.2.val))).getD r 0) +
      s.dot.elim 0 fun d => (dotLanes d (L.val (x d.left.wire.val)) (L.val (x d.right.wire.val))).getD r 0 := by
  have rd : Bridge.Reads ring s.count.val fun v X => v = L.wrap ((List.range s.count.val).map X) :=
    ⟨by simp [L.zero, List.map_const'], fun a b => by rw [a, b, L.add, Bridge.zip_range], fun a b => by rw [a, b, k.times, Bridge.zip_range],
      fun a => by rw [a, L.neg, List.map_map]; rfl⟩
  have ev := rd.evaluate (x := x) (X := fun w => L.at' (x w)) (p := fun a => (L.val (x a.2.val)).length / 256) (f := f)
    (fun w m => ((L.has ..).1 (hw w m)).1.trans (congrArg _ (Wide.own_range ((L.has ..).1 (hw w m)).2))) fun a ha => k.star (hs (by rw [ha]; rfl)) ..
  have has : (evaluate x ring s.count.val f).Has ring s.count.val := ev ▸ L.wrap_has (by simp)
  have at' r (hr : r < s.count.val) : L.at' (evaluate x ring s.count.val f) r =
      (f.products.val.map fun p => L.at' (x p.1.val) r * L.at' (x p.2.val) r).sum + (f.linear.elim 0 fun a => L.at' (x a.val) r) +
      (f.star.elim 0 fun a => (starOf s.count.val (L.val (x a.1.val)) (L.val (x a.2.val))).getD r 0) := by
    rw [ev, Lens.at', L.back, Bridge.getD_range _ hr, Words.formAt]
    cases f.star
    · simp only [Option.elim_none]; ring
    · simp only [Option.elim_some, starOf, Bridge.getD_range _ hr]; ring
  unfold pointsAt
  rw [er, inner]
  cases e : s.dot with
  | none => exact ⟨has, fun r hr => (at' r hr).trans (add_zero _).symm⟩
  | some d =>
    obtain ⟨a, b, c1, c2⟩ := hd d e
    have dot : (dotOn d (x d.left.wire.val) (x d.right.wire.val)).Has ring s.count.val := by rw [k.dot a d c1 c2]; exact L.wrap_has (by simp [dotLanes, b])
    exact ⟨has.add dot, fun r hr => by simp only [Option.elim_some, Option.elim_none]; rw [L.at_add has dot, at' r hr, k.dot a d c1 c2, Lens.at', L.back]⟩

end Refine.SeedEngineFirm.Honest.Whole
