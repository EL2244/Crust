import Refine.SeedEngineFirm.Proof.Honest.Rows.Other
/-! # The rows of vectors on bits and on residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Finset (range)
open Prove (Rows Book)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of IsRing)
variable {R : Type} [CommRing R] {aes : Cipher} {k : keys.Keys} {x : Member} {G H : Mem} {vs : Slice (Array U8 64#usize)} {d r i : ℕ} {l : Load}
  {mg : ℕ → Bytes} {check : Option ℕ} {w w' v v' : Making}

/-- Two lists of products of one length, whose sum has the value y. -/
def Prods (a b : List (R × R)) (y : R) : Prop := a.length = b.length ∧ ((List.zipWith (fun a b => (a.1 + b.1, a.2 + b.2)) a b).map fun p => p.1 * p.2).sum = y
theorem prods_nil : Prods ([] : List (R × R)) [] 0 := ⟨rfl, rfl⟩
theorem prods_one (a b : R × R) : Prods [a] [b] ((a.1 + b.1) * (a.2 + b.2)) := ⟨rfl, by simp⟩
theorem Prods.append {a b c e : List (R × R)} {y z} (h : Prods a b y) (h' : Prods c e z) : Prods (a ++ c) (b ++ e) (y + z) :=
  ⟨by simp [h.1, h'.1], by rw [List.zipWith_append h.1, List.map_append, List.sum_append, h.2, h'.2]⟩
theorem prods_flat {α : Type} (l : List α) {f g : α → List (R × R)} {φ : α → R} (h : ∀ a ∈ l, Prods (f a) (g a) (φ a)) :
    Prods (l.flatMap f) (l.flatMap g) (l.map φ).sum := by
  induction l with
  | nil => exact prods_nil
  | cons a l ih => exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))
theorem Prods.congr {a b : List (R × R)} {y z} (h : Prods a b y) (e : y = z) : Prods a b z := e ▸ h
theorem good_map {α : Type} {a b : Rows R} {sp} (g : Good a b sp) (l : List α) {f f' : α → List (R × R) × R} {φ : α → R}
    (h : ∀ u ∈ l, Prods (f u).1 (f' u).1 (φ u) ∧ φ u + ((f u).2 + (f' u).2) = 0) : Good ((l.map f).foldl Rows.append a) ((l.map f').foldl Rows.append b) sp :=
  g.rows (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun u hu => ⟨(h u hu).1.1, (congrArg (· + _) (h u hu).1.2).trans (h u hu).2⟩)))
theorem good_loop {α : Type} {a b : Rows R} {sp} (g : Good a b sp) (l : List α) {f f' : α → List (R × R) × R} {φ : α → R}
    (h : ∀ u ∈ l, Prods (f u).1 (f' u).1 (φ u) ∧ φ u + ((f u).2 + (f' u).2) = 0) :
    Good (l.foldl (fun r u => r.append (f u)) a) (l.foldl (fun r u => r.append (f' u)) b) sp := by
  simpa only [List.foldl_map] using good_map g l h
theorem rowsOn_eq (a : Rows R) (l : List R) : rowsOn a l = (l.map fun y => (([] : List (R × R)), y)).foldl Rows.append a := by
  rw [List.foldl_map]; rfl

section
variable (C : Ctx aes k x G H vs d) (h1 : 1 ≤ r) (h2 : r ≤ rounds x.plan) (hd : r ≤ d) (hi : i < (loads x.plan r).length) (el : (loads x.plan r)[i]! = l)
  (sd : l.senders.testBit x.me) (tg : ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (G.points u).There)
include C h1 h2 hd hi el sd tg
/-- What the places of a vector read, in the run and in both mirrors. -/
def Thrice (x : Member) (G H : Mem) (l : Load) : Prop := ∀ a ∈ l.places x.plan, let s := step x.plan a.1
  Feeds (ring := l.ring) x.mem.points s ∧ Feeds (ring := l.ring) G.points s ∧ Feeds (ring := l.ring) H.points s ∧
    ∀ u ∈ wiresOf s, (G.points u).add (H.points u) = x.mem.points u ∧ (x.mem.points u).Has l.ring (node x.plan u).count.val ∧
      (G.points u).Has l.ring (node x.plan u).count.val ∧ (H.points u).Has l.ring (node x.plan u).count.val
omit hd sd in
theorem Ctx.thrice (n : ¬ IsWholeRing l.ring) (t : ∀ a ∈ l.places x.plan, ∀ u ∈ wiresOf (step x.plan a.1), (x.mem.points u).There) : Thrice x G H l := by
  have hl : l ∈ loads x.plan r := el ▸ bang_mem hi
  have th a ha u hu := C.three (t a ha u hu) (tg a ha u hu)
  intro a ha
  obtain ⟨-, b, -, c⟩ := load_places C.L.firm C.L.run h1 h2 hl ha
  refine ⟨(C.feeds h1 h2 hl C.typed.1 n t a ha).2, (C.feeds h1 h2 hl C.typed.2.1 n tg a ha).2,
    (C.feeds h1 h2 hl C.typed.2.2 n (fun a ha u hu => (th a ha u hu).1) a ha).2, fun u hu => ?_⟩
  have W : IsWire x.plan u l.ring _ := ⟨wires_lt C.L.firm.toFramed b hu, (wire_ring C.L.firm.toFramed b hu).trans c, rfl⟩
  have z n (e : l.ring = .Z n) := (((online_of C.L.firm C.L.run).places _ b).2 n (c.trans e)).2
  exact ⟨(th a ha u hu).2, C.typed.1.has C.L.firm W (t a ha u hu) z, C.typed.2.1.has C.L.firm W (tg a ha u hu) z, C.typed.2.2.has C.L.firm W (th a ha u hu).1 z⟩
/-- The linear parts of both mirrors add up to minus the dots. -/
theorem Ctx.lin (A : Point (deg x.plan) l.ring R) (n : ¬ IsWholeRing l.ring) (nz : ∀ n, l.ring ≠ .Z n) {a b}
    (e : Gets ((hold aes k x G vs mg check).other r i) w a w') (e' : Gets ((shade x H vs check).other r i) v b v') : w' = w ∧ v' = v ∧ Thrice x G H l ∧
      ∃ f g, A.At l.count (a.add ((hold aes k x G vs mg check).linear l)) f ∧ A.At l.count (b.add ((shade x H vs check).linear l)) g ∧ ∀ i, f i + g i +
        spread A.toFlat l.count (cnt x.plan) (factorOf x.plan l x.me) (l.places x.plan) (fun p n => (dotOf A.toFlat x.mem.points (step x.plan p)).getD n 0) i = 0 := by
  obtain ⟨a1, a2, t, V, v1, v2⟩ := C.flat_other h1 h2 hd hi el sd A n e e'
  have hl : l ∈ loads x.plan r := el ▸ bang_mem hi
  have T := C.thrice h1 h2 hi el tg n t
  refine ⟨a1, a2, T, _, _, v1.add (terms_at (j := x.me) C.L.firm C.L.run h1 h2 hl A.toFlat fun a ha => (T a ha).2.1).1,
    v2.add (terms_at (j := x.me) C.L.firm C.L.run h1 h2 hl A.toFlat fun a ha => (T a ha).2.2.1).1, fun i => ?_⟩
  rw [sumAt_dot, sumAt_add A.toFlat fun a ha => ⟨(T a ha).2.1, (T a ha).2.2.1, fun u hu => ((T a ha).2.2.2 u hu).1, ?_⟩]
  · ring
  · obtain ⟨-, f, hf, -, -, st⟩ := (T a ha).1.form
    rw [show _ = some f from hf, Option.bind_some]
    exact Option.not_isSome_iff_eq_none.1 fun c => let ⟨n, e⟩ := st c; nz n e
  · intro p c i
    rcases load_run C.L.firm C.L.run h1 h2 hl with ⟨_, _, B, -⟩ | ⟨q, -, -, -, -, -, -, ⟨b, e, -⟩ | ⟨-, e, -⟩⟩
    · cases c.symm.trans B.carry
    · obtain rfl := Carry.bare.inj (c.symm.trans e)
      simp [dotOf, ((online_of C.L.firm C.L.run).bare p b).2.2.2.2.1]
    · cases c.symm.trans e
end
theorem dot_at {d : Dot} {a b : List R} {n} (h : n < d.rows.val * d.cols.val * d.outer.val) : (dotLanes d a b).getD n 0 =
    ∑ t ∈ range d.inner.val, sideLane a d.left d.outer.val (n / d.outer.val / d.cols.val) t (n % d.outer.val) *
      sideLane b d.right d.outer.val (n / d.outer.val % d.cols.val) t (n % d.outer.val) := by simp [dotLanes, h, dotLane]
/-- The rows of a vector on bits. -/
theorem bit_rows (F : FirmOk x.plan) (e : l.ring = .Bit) (T : Thrice x G H l) (lt : ∀ a ∈ l.places x.plan, a.1 < x.plan.steps.val.length) {a b : Rows K} (g : Good a b [])
    {y z : List K} (h : ∀ i < l.count, y.getD i 0 + z.getD i 0 + spread (flatK (deg x.plan)) l.count (cnt x.plan) (factorOf x.plan l x.me) (l.places x.plan)
      (fun p n => (dotOf (flatK (deg x.plan)) x.mem.points (step x.plan p)).getD n 0) i = 0) :
    Good ((hold aes k x G vs mg check).bitRows l y a) ((shade x H vs check).bitRows l z b) [] := by
  unfold Scene.bitRows
  refine good_loop g _ (φ := spread (flatK (deg x.plan)) l.count (cnt x.plan) (factorOf x.plan l x.me) (l.places x.plan)
    fun p n => (dotOf (flatK (deg x.plan)) x.mem.points (step x.plan p)).getD n 0) fun i hi => ⟨?_, ?_⟩
  swap
  · exact (add_comm _ _).trans (h i (List.mem_range.1 hi))
  refine prods_flat _ fun u hu => ?_
  obtain ⟨fx, -, -, T⟩ := T u hu
  cases q : (step x.plan u.1).dot with
  | none => simp only [hold, shade, q]; exact prods_nil.congr (by simp [inRange, dotOf, q])
  | some d =>
    have inner : (step x.plan u.1).inner = none := Option.eq_none_iff_forall_not_mem.2 fun c hc => by
      simpa [fx.form.1, e] using ((F.steps _ (lt u hu)).2.2.2.2.2.2.2.2.2.1 c hc).2.1
    have side (s : View) (hs : s.wire.val ∈ wiresOf (step x.plan u.1)) := e ▸ T _ hs
    obtain ⟨l1, l2, l3, l4⟩ := side d.left (by simp [wiresOf, dotWires, q])
    obtain ⟨r1, r2, r3, r4⟩ := side d.right (by simp [wiresOf, dotWires, q, inner])
    simp only [hold, shade, dotOf, inRange, cnt, q, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil, inner, Option.elim]
    rw [Finset.mul_sum, Finset.sum_range_list]
    refine prods_flat _ fun b _ => ?_
    by_cases c : u.2.2 ≤ b * l.count + i ∧ b * l.count + i - u.2.2 < (step x.plan u.1).count.val
    swap
    · simp only [c, if_false]; exact prods_nil.congr (by simp)
    simp only [c, and_self, if_true]
    rw [dot_at ((fx.dot d q).2.1 ▸ c.2), List.filterMap_eq_flatMap_toList, List.filterMap_eq_flatMap_toList, ← mul_assoc, Finset.mul_sum,
      Finset.sum_range_list]
    refine prods_flat _ fun t _ => ?_
    simp only [sideLane, show ((flatK (deg x.plan)).un (x.mem.points d.left.wire.val)).length = _ from l2.2,
      show ((flatK (deg x.plan)).un (x.mem.points d.right.wire.val)).length = _ from r2.2]
    cases Batch.entryOf d.left _ _ t
    · exact prods_nil.congr (by simp)
    cases Batch.entryOf d.right _ _ t
    · exact prods_nil.congr (by simp)
    refine (prods_one _ _).congr ?_
    have a1 := Lane.get_add (A := laneK (.inl rfl)) l3 l4
    have a2 := Lane.get_add (A := laneK (.inl rfl)) r3 r4
    simp only [l1, r1, Lane.get, laneK] at a1 a2
    simp only [Option.elim, flatK, laneK, a1, a2, Scene.factor, factorOf]
    ring
/-- The rows of a vector on residues. -/
theorem residue_rows {a b : Rows F} (g : Good a b []) {c} {f f' : ℕ → Fq} (h : ∀ i, f i + f' i = 0) :
    Good (rowsOn a (((List.range c).map f).map inF)) (rowsOn b (((List.range c).map f').map inF)) [] := by
  simp only [rowsOn_eq, List.map_map]
  exact good_map g _ (φ := fun _ => 0) fun i _ => ⟨prods_nil, by
    rw [zero_add]; exact (map_add (AdjoinRoot.of _) _ _).symm.trans ((congrArg _ (h i)).trans (map_zero _))⟩

end Refine.SeedEngineFirm.Honest.Rows
