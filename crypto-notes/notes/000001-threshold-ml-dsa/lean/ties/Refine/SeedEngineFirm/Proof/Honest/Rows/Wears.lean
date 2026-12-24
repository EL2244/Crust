import Refine.SeedEngineFirm.Proof.Honest.Rows.Told
import Refine.SeedEngineFirm.Proof.Honest.Rows.Opened
/-! # The four check rings of a run -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Rows
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check (Checks inSlot asRead starRights dotLefts dotRights plain linearIn partsIn smallIn row rowWeight lefts rights keptAt shownAt entry overLanes upto)
open seed_engine.program.firm (Test)
open Slots (Claims order claim first fold next weights before takesAt ringAt smalls wholes starLefts smallAt head blocks lastsIn)
open Account (Each Adds Tri PartsIn linAdds)
open Track (Sited small_facts whole_facts entry_eq ring_small ring_whole lanes_small)
open Slots (TestOk LineOk)
open Refine.SeedEngine.Batch.Check.Proof (dot_getD dot_append error_eq dotPlain)
variable {R T : Type} [CommRing R] {P : Plan} {t : Test} {ring : Ring}

/-- The field C, the lanes A and the claims mk are those of the ring of the test. -/
structure Wears (P : Plan) (t : Test) (C : Field R T) (A : Lane ring R) (mk : Claims R → Spread) : Prop where
  is : t.ring = ring ∧ C.whole = ring ∧ A.un = C.values ∧ ∀ U j s, A.ρ (weightsAt P.terms U j s) = C.weight P.terms U j s
  aft : ∀ x τ l, Aft P t x τ l = (afterOf C P t x false τ l).map (mk <| still ·)
  hands : ∀ σ x, (∀ l j, (mk σ).values P t x l j = A.wrap (Slots.values C P t σ x l j)) ∧ (∀ s, (mk σ).left P x s = A.wrap [Slots.left C σ x s]) ∧
    ∀ j g w, (mk σ).total P t x j g w = A.wrap [Spread.totalIn P t x C σ j g w]
  narrow : ∀ c v, A.un (narrowed ring (wholeOf (deg P) ring c v)) = C.values (wholeOf (deg P) ring c v)
  lanes : ∀ r, C.narrow r → (∀ n, r = .Z n → n.val = 17) → (∀ n, r = .Z n → ring = .L 17#usize) ∧ (∀ c n, (C.lanes (.zero r c)).getD n 0 = 0) ∧
    ∀ (v : Tri → Vec) c, (∀ l, (v l).Has r c ∧ ∃ d, IsVec (deg P) (deg P) r c d (v l)) → (v .one).add (v .two) = v .sum →
      (Each Adds fun l => C.lanes (v l)) ∧ (C.lanes (v .sum)).length = c
theorem each_un (A : Lane ring R) {v : Tri → Vec} {c} (h : ∀ l, (v l).Has ring c) (e : (v .one).add (v .two) = v .sum) : Each Adds fun l => A.un (v l) :=
  Each.adds (((A.has ..).1 (h _)).2.trans ((A.has ..).1 (h _)).2.symm) (e ▸ Lane.un_add (h _) (h _))
theorem each_up {S : Type} [CommRing S] (φ : R →+* S) {y : Tri → List R} (h : Each Adds y) : Each Adds fun l => (y l).map φ :=
  h.map (f := fun _ => φ) fun a c => by rw [Adds, show a .sum = _ from c, map_add]
theorem getD_zero (c n : ℕ) : (List.replicate c (0 : R)).getD n 0 = 0 := by by_cases h : n < c <;> simp [h]
theorem wearsK (e : t.ring = .K) : Wears P t fieldK (laneK (.inr rfl)) .k := ⟨⟨e, rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ _ => by rw [Aft, e],
  fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl, by
    rintro _ rfl -
    exact ⟨nofun, getD_zero, fun v c h e => ⟨each_un (laneK (.inl rfl)) (fun l => (h l).1) e, (h _).1.2⟩⟩⟩
theorem wearsF (e : t.ring = .F) : Wears P t fieldF laneF .f := ⟨⟨e, rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ _ => by rw [Aft, e],
  fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl, by
    rintro _ rfl -
    exact ⟨nofun, fun c n => by simp [fieldF, Check.checkF, Vec.zero, Vec.qs, inF], fun v c h e =>
      ⟨each_up (AdjoinRoot.of _) (each_un laneQ (fun l => (h l).1) e), (List.length_map _).trans (h _).1.2⟩⟩⟩
theorem wearsP (e : t.ring = .P26) : Wears P t fieldP laneP .p := ⟨⟨e, rfl, rfl, fun _ _ _ => rfl⟩, fun _ _ _ => by rw [Aft, e],
  fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl, by
    rintro _ rfl -
    exact ⟨nofun, fun c n => by simp [fieldP, Check.checkP, Vec.zero, Vec.ss, inP], fun v c h e =>
      ⟨each_up (AdjoinRoot.of _) (each_un laneS (fun l => (h l).1) e), (List.length_map _).trans (h _).1.2⟩⟩⟩
/-- Whole values modulo 2^17. -/
def lane17 : Lane (.L 17#usize) (Lam 17) := laneL 17#usize (.inr rfl)
theorem lifted_eq {m} (hm : Degree m) {l : List (Lam 17)} (h : ∀ y ∈ l, y ∈ (embedL hm (show 1 ≤ 17 by omega)).range) : lifted m 17 (.two 17 l) = l :=
  (List.map_congr_left fun y hy => (Wide.coords_facts hm (by omega) ((Wide.img_iff hm _).2 (h y hy))).2).trans (List.map_id _)
theorem wearsL (hm : Degree (deg P)) (e : t.ring = .L 17#usize) : Wears P t (fieldL (deg P) 17) lane17 (.l 17) :=
  ⟨⟨e, congrArg program.Ring.L (UScalar.eq_of_val_eq (usize_mk_val _ (by scalar_tac))), rfl, fun _ _ _ => rfl⟩, fun _ _ _ => by rw [Aft, e]; rfl,
  fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => Vec.ls_two _, by
    rintro _ ⟨n, rfl, -⟩ z
    obtain rfl : n = 17#usize := UScalar.eq_of_val_eq (z n rfl)
    refine ⟨fun _ _ => rfl, fun c n => ?_, fun v c h e => ?_⟩
    · exact (congrArg (·.getD n 0) (lifted_eq hm (l := .replicate c 0) fun y hy => List.eq_of_mem_replicate hy ▸ zero_mem _)).trans (getD_zero c n)
    have q (l) : (fieldL (deg P) 17).lanes (v l) = (v l).ls 17 := by
      obtain ⟨a, d, b⟩ := h l
      exact (congrArg _ a.1).trans (lifted_eq hm ((onZ hm 17#usize (by decide) (by decide)).typed _ _ _ b a))
    simp only [q]
    exact ⟨each_un (flat17 (deg P)).toLane (fun l => (h l).1) e, (h _).1.2⟩⟩
theorem row_wire_is {L : Line} (ok : LineOk P L) (p : L.form.products.val = []) {w} (hw : w ∈ rowWires L) :
    w < P.nodes.val.length ∧ (node P w).ring = L.ring := by
  obtain ⟨a, b⟩ := Hold.line_wires ok
  simp only [rowWires, reads, formWires, starWires, p, nats, List.mem_append, List.mem_map, List.mem_flatMap, Option.mem_toList, List.flatMap_nil, List.nil_append] at hw
  rcases hw with (⟨u, hu, rfl⟩ | ⟨u, hu, hw⟩) | ⟨u, (hu | hu) | ⟨d, hd, hu⟩, rfl⟩
  · exact let ⟨_, c⟩ := a u (by simp [hu]); ⟨c.1, c.2.1⟩
  · obtain ⟨⟨_, c⟩, _, c'⟩ := b u hu
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [⟨c.1, c.2.1⟩, List.mem_singleton.1 hw ▸ ⟨c'.1, c'.2.1⟩]
  · exact let ⟨_, c⟩ := a u (by simp [hu]); ⟨c.1, c.2.1⟩
  · exact let c := (ok.2.2.1 u hu).1; ⟨c.1, c.2.1⟩
  · obtain ⟨c, c', -⟩ := ok.2.1 d hd
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [⟨c.2.2.2.2.1, c.2.2.2.2.2.1⟩, List.mem_singleton.1 hu ▸ ⟨c'.1, c'.2.1⟩]
variable {C : Field R T} {x : Mem}
theorem after_xs (p : ∀ i ∈ order t, (line P i).form.products.val = []) {st τ k cs} (e : afterOf C P t x st τ k = some cs) : ∀ u ∈ cs, u.xs = [] := by
  induction k generalizing cs with
  | zero =>
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 e
    intro u hu
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hu
    refine List.flatMap_eq_nil_iff.2 fun l hl => ?_
    split at hl
    · cases hl
    obtain ⟨k, hk, rfl⟩ := Slots.mem_smalls.1 (List.mem_of_mem_filter hl)
    simp only [lefts, Slots.weighed, p _ (Batch.Proof.Safe.bang_mem (show k < (order t).length by simp [order]; omega)), List.flatMap_nil]
  | succ k ih =>
    simp only [afterOf, foldOf, Option.bind_eq_some_iff, Option.join_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_left_eq_some, Option.some.injEq] at e
    obtain ⟨σ, e1, z, -, -, rfl⟩ := e
    intro u hu
    obtain ⟨s, hs, rfl⟩ := List.mem_mapIdx.1 hu
    rw [next_apart (ih e1 _ (List.getElem_mem hs))]; rfl
theorem first_entry {cs : List (Check.Parts R)} (h : ∀ u ∈ cs, u.xs = []) (s : ℕ) :
    Slots.left C (still cs) x s = firstIn cs (·.xw) s ∧ Slots.right C (still cs) x s = firstIn cs (·.yw) s := by
  simp only [Slots.left, Slots.right, still_at, firstIn]
  constructor <;> refine elim_congr fun u hu => ?_ <;>
    simp [Check.Parts.laid, Check.lay, Check.Parts.near, h u (List.mem_of_getElem? hu), upto]

end Refine.SeedEngineFirm.Honest.Rows
