import Refine.SeedEngine.Proof.Later.Base
import Refine.SeedEngine.Proof.Honest.WideForms
import Refine.SeedEngine.Proof.Honest.WideTerms
import Refine.SeedEngine.Proof.Check.Base
/-! # Forms with dots, and terms with parts -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Later
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Wide Bridge Words
variable {R : Type} [CommRing R] {pt : ℕ → R} {a : R} {S f g : ℕ}

/-- The lists y j share the list v, lane by lane. -/
def Along (pt : ℕ → R) (a : R) (S f : ℕ) (y : ℕ → List R) (v : List R) : Prop :=
  (∀ j ∈ members S, (y j).length = v.length) ∧ ∀ i, OnCurve pt a S f (fun j => (y j).getD i 0) (v.getD i 0)
theorem side_curve {y : ℕ → List R} {v : List R} (h : Along pt a S f y v) (w : View) (n i b o : ℕ) :
    OnCurve pt a S f (fun j => sideLane (y j) w n i b o) (sideLane v w n i b o) := by
  refine OnCurve.congr (y := fun j => (entryOf w (v.length / n) i b).elim 0 fun e => (y j).getD (e * n + o) 0) ?_
    (fun j hj => by rw [sideLane, h.1 j hj]) rfl
  unfold sideLane
  cases entryOf w (v.length / n) i b
  exacts [.zero .., h.2 _]
theorem dot_along {x y : ℕ → List R} {u v : List R} (hx : Along pt a S f x u) (hy : Along pt a S g y v) (d : Dot) :
    Along pt a S (f + g) (fun j => dotLanes d (x j) (y j)) (dotLanes d u v) :=
  ⟨fun _ _ => by simp [dotLanes], HonestDraw.lanes_curve fun _ => OnCurve.sum _ fun _ _ => (side_curve hx ..).mul (side_curve hy ..)⟩

/-- The laws of a constructor of vectors. -/
structure Wraps (A : Reading R) (wrap : List R → Vec) (ring : Ring) : Prop where
  back : ∀ l, A.lanes (wrap l) = l
  zero : ∀ c, Vec.zero ring c = wrap (List.replicate c 0)
  add : ∀ a b, (wrap a).add (wrap b) = wrap (List.zipWith (· + ·) a b)
  mul : ∀ a b, (wrap a).mul (wrap b) = wrap (List.zipWith (· * ·) a b)
  neg : ∀ a, (wrap a).neg = wrap (a.map (- ·))
theorem Wraps.reads {A : Reading R} {wrap ring} (h : Wraps A wrap ring) (c : ℕ) :
    Bridge.Reads ring c fun v y => v = wrap ((List.range c).map y) where
  zero := by rw [h.zero, List.map_const', List.length_range]
  add := by rintro _ _ y z rfl rfl; rw [h.add, zip_range]
  mul := by rintro _ _ y z rfl rfl; rw [h.mul, zip_range]
  neg := by rintro _ y rfl; rw [h.neg, List.map_map]; rfl
theorem wrapsE (P : Plan) : Wraps (readE P) .k .Bit := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem wrapsQ : Wraps readQ .q .Residue := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem wrapsS : Wraps readS .ten .Short := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem wrapsT : Wraps readT .p26 .P26 := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem keeps {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {u : Form} (hu : u ∈ (step P p).form) {A : Reading R} {wrap}
    (W : Wraps A wrap (step P p).ring) (narrow : (∀ n, (step P p).ring ≠ .Z n) ∧ (step P p).ring ≠ .P ∧ (step P p).ring ≠ .Large)
    (on : (step P p).dot.isSome → ∀ d a b, dotOn d (wrap a) (wrap b) = wrap (dotLanes d a b)) (x : ℕ → Mem) (slot S : ℕ) (V : ℕ → List R)
    (hw : ∀ w ∈ (step P p).mask.toList.map (·.val) ++ formWires u ++ dotWires (step P p), (V w).length = (node P w).count.val ∧
      A.Holds wrap (V w).length slot S P.terms.f.val (fun j => (x j).points w) ((V w).getD · 0)) :
    A.Holds wrap (step P p).count.val slot S ((if (step P p).inner.isSome then 3 else 2) * P.terms.f.val)
      (fun j => masked (x j).points (step P p) .none)
      fun i => maskedAt (fun w i => (V w).getD i 0) (fun _ => 0) (step P p) i + dotValue V (step P p) i := by
  obtain ⟨-, -, -, -, -, -, -, -, hd, -, -, -, hm, -, -, hf, -⟩ := h.steps p hp
  obtain ⟨ok, -⟩ := hf u hu
  have star := Check.Proof.no_star ok narrow.1 narrow.2.1 narrow.2.2
  generalize step P p = s at *
  have cnt : ∀ w ∈ s.mask.toList.map (·.val) ++ formWires u, (V w).length = s.count.val := fun w m => by
    rw [(hw w (List.mem_append_left _ m)).1]
    rcases List.mem_append.1 m with m | m
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 m
      exact (hm b (by simpa using hb)).1.2.2
    · exact (ok.2.2 w m).2.2
  let L (j w : ℕ) := A.lanes ((x j).points w)
  have along (w) (m : w ∈ s.mask.toList.map (·.val) ++ formWires u ++ dotWires s) :
      Along A.point (A.slot slot) S P.terms.f.val (L · w) (V w) := ⟨(hw w m).2.2.1, each_lane (hw w m).2.2⟩
  have r := W.reads s.count.val
  refine holds_of A W.back (Y := fun j i => maskedAt (fun w i => (L j w).getD i 0) (fun _ => 0) s i + dotValue (L j) s i)
    (fun j hj => ?_) fun i _ => OnCurve.add ?_ ?_
  · have one (w) (m : w ∈ s.mask.toList.map (·.val) ++ formWires u) : (x j).points w = wrap ((List.range s.count.val).map ((L j w).getD · 0)) :=
      cnt w m ▸ held (hw w (List.mem_append_left _ m)).2 hj
    have ev := r.evaluate (x := (x j).points) (X := fun w i => (L j w).getD i 0) (p := fun _ => 0) (f := u)
      (fun w m => one w (List.mem_append_right _ m)) (by simp [star])
    have pts : pointsAt (x j).points s u = wrap ((List.range s.count.val).map fun i =>
        formAt (fun w i => (L j w).getD i 0) (fun _ => 0) u i + dotValue (L j) s i) := by
      unfold pointsAt dotValue
      cases e : s.dot with
      | none => simpa using ev
      | some d =>
        have own (w) (m : w ∈ dotWires s) : (x j).points w = wrap (L j w) := (hw w (List.mem_append_right _ m)).2.1 j hj
        have o := on (by simp [e])
        refine r.add ev ?_
        simp only [dotWires, e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at own
        rw [own _ (by simp), show s.inner.elim ((x j).points d.right.wire.val) (fun e => dotOn e ((x j).points e.left.wire.val)
          ((x j).points e.right.wire.val)) = wrap (s.inner.elim (L j d.right.wire.val) fun e => dotLanes e (L j e.left.wire.val)
          (L j e.right.wire.val)) from ?_, o]
        · exact congrArg wrap (own_range (by rw [(hd d e).2.1]; simp [dotLanes]))
        · revert own
          cases s.inner <;> intro own
          · exact own _ (by simp)
          · simp only [Option.elim_some]
            rw [own _ (by simp), own _ (by simp), o]
    unfold masked maskedAt
    simp only [Option.mem_def.1 hu, Option.elim_some, pts]
    cases e : s.mask with
    | none => simp
    | some b =>
      refine (r.add rfl (r.neg (one b.val (by simp [e])))).trans (congrArg wrap (List.map_congr_left fun i _ => ?_))
      simp only [Option.elim_some]; ring
  · exact (form_curve (x := fun j w i => (L j w).getD i 0) hu (fun w m => (along w (List.mem_append_left _ m)).2 i) (by simp [star])).mono
      (Nat.mul_le_mul_right _ (by split_ifs <;> omega))
  · unfold dotValue
    cases e : s.dot with
    | none => exact .zero ..
    | some d =>
      have side (w) (m : w ∈ dotWires s) := along w (List.mem_append_right _ m)
      simp only [dotWires, e, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at side
      revert side
      cases s.inner <;> intro side
      · exact ((dot_along (side _ (by simp)) (side _ (by simp)) d).2 i).mono (by simp; omega)
      · exact ((dot_along (side _ (by simp)) (dot_along (side _ (by simp)) (side _ (by simp)) _) d).2 i).mono (by simp; omega)
theorem formShort_holds : FormShort := by
  intro P x slot S h p hp s u hu Keeps
  refine ⟨fun e V => keeps h hp hu (e ▸ wrapsE P) (by simp [s, e]) (fun _ _ _ _ => rfl) x slot S V,
    fun e V => keeps h hp hu (e ▸ wrapsS) (by simp [s, e]) (fun _ _ _ _ => rfl) x slot S V,
    fun e V => keeps h hp hu (e ▸ wrapsT) (by simp [s, e]) (fun c => ?_) x slot S V⟩
  obtain ⟨d, c⟩ := Option.isSome_iff_exists.1 c
  have := ((h.steps p hp).2.2.2.2.2.2.2.2.1 d c).1.1
  simp [show (step P p).ring = _ from e] at this

theorem adds {P : Plan} (h : Framed P) {p : ℕ} (hp : p < P.steps.val.length) {x : ℕ → Party} {d : ℕ} {A : Reading R} {wrap}
    (W : Wraps A wrap (step P p).ring) (k : (step P p).kind = .Kept ∨ (step P p).kind = .Open)
    (hx : ∀ j ∈ members (step P p).senders.val, (x j).plan = P ∧ (x j).me = j) (hd : d < (members (step P p).senders.val).card)
    (apart : ∀ i < P.terms.n.val, ∀ j < P.terms.n.val, i ≠ j → IsUnit (A.point i - A.point j)) {point value : R → Prop} (π : R → R)
    (out : ∀ j s l, (if (step P p).ring = .Bit then ((wrap l).scale (weightsAt P.terms (step P p).senders.val j s)).low (deg P)
      else (wrap l).scale (weightsAt P.terms (step P p).senders.val j s)) =
        wrap (l.map fun y => π (weight A.point (A.slot s) (step P p).senders.val j * y)))
    (first : ∀ v : Vec, v.first (deg P) (step P p).ring = v)
    (lin : ∀ s (y : ℕ → R), (∀ j ∈ members (step P p).senders.val, point (y j)) →
      ∑ j ∈ members (step P p).senders.val, π (weight A.point (A.slot s) (step P p).senders.val j * y j) =
        π (∑ j ∈ members (step P p).senders.val, weight A.point (A.slot s) (step P p).senders.val j * y j))
    (fix : ∀ y, value y → π y = y) (v : ℕ → R) (V : ℕ → ℕ → R) : let s := step P p
    let On (slot : ℕ) (z : ℕ → Vec) (u : ℕ → R) := A.Holds wrap s.count.val slot s.senders.val d z u ∧ (∀ i, value (u i)) ∧
      ∀ j ∈ members s.senders.val, ∀ a ∈ A.lanes (z j), point a
    On s.slot.val (fun j => masked (x j).mem.points s ((x j).mem.handed p)) v →
    (∀ a ∈ s.parts.val, On (node P a.val).slot.val (fun j => (x j).mem.points a.val) (V a.val)) →
    partSum P x p = wrap ((List.range s.count.val).map fun i => v i + (s.parts.val.map fun a => V a.val i).sum) := by
  intro s On hy hV
  have lt : ∀ j ∈ members s.senders.val, j < P.terms.n.val := fun j hj => lt_of_member h.preparers_lt
    (mem_members.2 ⟨(mem_members.1 hj).1, h.sender_prepares hp (mem_members.1 hj).2⟩)
  let T (slot : ℕ) (z : ℕ → Vec) (j i : ℕ) := π (weight A.point (A.slot slot) s.senders.val j * (A.lanes (z j)).getD i 0)
  have each {slot z u} (o : On slot z u) : (∀ j ∈ members s.senders.val, (if s.ring = .Bit then
      ((z j).scale (weightsAt P.terms s.senders.val j slot)).low (deg P) else (z j).scale (weightsAt P.terms s.senders.val j slot)) =
        wrap ((List.range s.count.val).map (T slot z j))) ∧ ∀ i < s.count.val, ∑ j ∈ members s.senders.val, T slot z j i = u i := by
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · conv_lhs => rw [held o.1 hj]
      rw [out, List.map_map]; rfl
    · rw [lin, (o.1.2.2 i hi).interp (fun a ha b hb => apart a (lt a ha) b (lt b hb)) hd, fix _ (o.2.1 i)]
      intro j hj
      rw [List.getD_eq_getElem _ _ (by rw [o.1.2.1 j hj]; exact hi)]
      exact o.2.2 j hj _ (List.getElem_mem _)
  refine parts_sum wrap W.add (W.zero _) (y := fun j i => T s.slot.val (fun j => masked (x j).mem.points s ((x j).mem.handed p)) j i +
    (s.parts.val.map fun a => T (node P a.val).slot.val (fun j => (x j).mem.points a.val) j i).sum) (fun j hj => ?_) fun i hi => ?_
  · have e : (x j).part p = (nats s.parts.val).foldl (fun v a => v.add (further P (x j).mem.points s j a))
        (term P (x j).mem.points s ((x j).mem.handed p) j) := by
      unfold Party.part
      rw [(hx j hj).1, (hx j hj).2, nats, List.foldl_map]
      rcases k with k | k <;> simp only [k, s]
    rw [e, term, first, (each hy).1 j hj, fold_lanes wrap W.add _ (y := fun a => T (node P a).slot.val (fun j => (x j).mem.points a) j)]
    · simp only [nats, List.map_map]; rfl
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (each (hV b hb)).1 j hj
  · rw [sum_add_distrib, (each hy).2 i hi, sum_lists, List.map_congr_left fun a ha => (each (hV a ha)).2 i hi]
theorem termsParts_holds : TermsParts := by
  intro P x d h p hp s k hx hd y Adds
  have hm := h.degree
  refine ⟨fun e => adds (point := Lies (deg P)) (value := fun a => ∃ b, a = bitK b) h hp (e ▸ wrapsE P) k hx hd (fun _ a _ b => apartE h.terms a b) (fun a => bitK (pr (deg P) a)) (fun j s l => ?_)
      (fun v => by rw [show (step P p).ring = _ from e]; rfl) (fun s y hy => ?_) ?_,
    fun e => adds (point := fun _ => True) (value := fun _ => True) h hp (e ▸ wrapsQ) k hx hd (fun _ a _ b => apartQ h.terms a b) id (fun j s l => ?_)
      (fun v => by rw [show (step P p).ring = _ from e]; rfl) (fun _ _ _ => rfl) fun _ _ => rfl,
    fun e => adds (point := fun _ => True) (value := fun _ => True) h hp (e ▸ wrapsS) k hx hd (fun _ a _ b => apartS h.terms a b) id (fun j s l => ?_)
      (fun v => by rw [show (step P p).ring = _ from e]; rfl) (fun _ _ _ => rfl) fun _ _ => rfl,
    fun e => adds (point := fun _ => True) (value := fun _ => True) h hp (e ▸ wrapsT) k hx hd (fun _ a _ b ne => unit_T (apartS h.terms a b ne)) id (fun j s l => ?_)
      (fun v => by rw [show (step P p).ring = _ from e]; rfl) (fun _ _ _ => rfl) fun _ _ => rfl⟩
  · rw [if_pos e]
    simp only [Vec.scale, Vec.low, Vec.ks, List.map_map]; rfl
  · exact (pr_sum hm fun j hj => Lies.mul hm (Terms.lies_weight (t := P.terms) hm _ j s) (hy j hj)).symm
  · rintro _ ⟨b, rfl⟩; rw [pr_bit hm]
  · rw [show (step P p).ring = _ from e, if_neg nofun]; rfl
  · rw [show (step P p).ring = _ from e, if_neg nofun]; rfl
  · rw [show (step P p).ring = _ from e, if_neg nofun]
    simp only [Vec.scale, weightsAt, inP_weight]; rfl

end Refine.SeedEngine.Batch.Proof.Later
