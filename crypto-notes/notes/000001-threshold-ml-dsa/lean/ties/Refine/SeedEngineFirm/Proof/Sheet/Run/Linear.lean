import Refine.SeedEngineFirm.Proof.Sheet.Run.Kinds
import Refine.SeedEngineFirm.Proof.Vectors.Term
/-! # The linear parts of terms -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.course (Course Left Round)
open Vectors
variable {c : Scene} {p : Page} {st : store.Store} {lines : List ℕ} {last r i : ℕ} {s : Sheet} {w w' : Making}

/-! ## The plan with no dots -/
theorem flat_steps : c.flat.steps.val = c.P.steps.val.map fun s => { s with dot := none, inner := none } :=
  Mirror.vec_val (by simp)
theorem flat_length : c.flat.steps.val.length = c.P.steps.val.length := by rw [flat_steps, List.length_map]
theorem flat_step : step c.flat = fun q => { step c.P q with dot := none, inner := none } := funext fun q => by
  by_cases h : q < c.P.steps.val.length
  · rw [← step_eq h, ← step_eq (flat_length ▸ h)]; simp only [flat_steps, List.getElem_map]
  · rw [step, step, getElem!_neg c.P.steps.val q h, getElem!_neg c.flat.steps.val q (flat_length ▸ h)]; rfl
theorem flat_loads : loads c.flat r = loads c.P r := by
  unfold loads bundles bundleOn single
  rw [flat_step]
  rfl
theorem flat_places (l : Load) : l.places c.flat = l.places c.P := by
  unfold Load.places
  rw [flat_step]
theorem flat_stands {x} (h : Stands c.P st x) : Stands c.flat st x :=
  ⟨h.points, h.values, h.publics, ⟨h.handed.1.trans flat_length.symm, fun q k => by rw [flat_step]; exact h.handed.2 q k⟩, h.stars, h.held⟩
theorem flat_spaced (h : Spaced c.P) : Spaced c.flat := by
  refine ⟨h.terms, ⟨flat_length ▸ h.sizes.1, ?_⟩, fun t ht => ?_, fun r h1 h2 => flat_length ▸ h.rounds r h1 h2⟩
  · rw [flat_steps, List.map_map]; exact h.sizes.2
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (flat_steps ▸ ht)
    exact h.steps u hu
/-- The part of a place on bits or residues whose form and mask are there. -/
theorem flat_part (W : Words64) (h : Online c.P) (hs : Stands c.P st c.x) {q} (hq : q < c.P.steps.val.length) (hr : LaneRing (step c.P q).ring)
    (there : ∀ a ∈ (step c.P q).form.toList.flatMap reads ++ nats (step c.P q).mask.toList, (c.x.points a).There) :
    Parted c.flat st c.x (step c.P q).ring q := by
  have R := Terms.rules h.laid.toFramed hq
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 ((h.place hq).formed.resolve_left (by rcases hr with e | e | e <;> simp [IsWholeRing, e]))
  have := part_spec (P := c.flat) (t := step c.flat q) W h.laid.terms (flat_stands hs) (by
    rw [flat_step]
    refine .flat R.count (fun g e => ⟨R.form g e, Option.eq_none_iff_forall_ne_some.2 fun a k => ?_⟩) R.mask rfl rfl
    obtain ⟨_, -, ⟨⟨_, a⟩, -⟩ | ⟨a | a, -⟩⟩ := (R.form g e).1 a k <;> rcases hr with e | e | e <;> cases a.symm.trans e) (.inl (by rw [flat_step]; exact hr)) (by
    rw [flat_step]
    refine ⟨fun a k => there _ (List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.2 k))), ?_⟩
    simp only [hf, Option.elim_some]
    exact fun a k => there _ (List.mem_append_left _ (by simpa [hf, dotWires] using k)))
  rw [Parted]
  rwa [show (step c.flat q).ring = (step c.P q).ring by rw [flat_step]] at this

/-! ## Sums of points -/
theorem scale_one {m ring count d v} (hr : LaneRing ring) (h : IsPoints m ring count d v) : v.scale 1 = v := by
  rcases hr with rfl | rfl | rfl
  · obtain ⟨_, -, e, -⟩ := IsVec.bit h.1 h.2
    rw [e]; exact congrArg Vec.k (List.map_id'' one_mul _)
  · obtain ⟨_, -, rfl, -⟩ := IsVec.residue h.1 h.2
    exact congrArg Vec.q (List.map_id'' one_mul _)
  · obtain ⟨_, -, rfl, -⟩ := IsVec.ten h.1 h.2
    exact congrArg Vec.ten (List.map_id'' one_mul _)
theorem zip_assoc {R : Type} [CommRing R] (a b d : List R) :
    List.zipWith (· + ·) (List.zipWith (· + ·) a b) d = List.zipWith (· + ·) a (List.zipWith (· + ·) b d) :=
  List.ext_getElem (by simp [min_assoc]) fun _ _ _ => by simp [add_assoc]
theorem residues_assoc {m ring count d v} (hr : ring = .Residue ∨ ring = .Short) (h : IsPoints m ring count d v) (a b : Vec) :
    (v.add a).add b = v.add (a.add b) := by
  rcases hr with rfl | rfl
  · obtain ⟨_, -, rfl, -⟩ := IsVec.residue h.1 h.2
    cases a <;> cases b <;> first | rfl | exact congrArg Vec.q (zip_assoc ..)
  · obtain ⟨_, -, rfl, -⟩ := IsVec.ten h.1 h.2
    cases a <;> cases b <;> first | rfl | exact congrArg Vec.ten (zip_assoc ..)

/-- linear_plain adds the weighted part of a place on residues, and then its further parts. -/
theorem linear_plain_spec (W : Words64) {F : Plan} {x : Mem} (ht : Valid F.terms) (hs : Stands F st x) {q ring} (hr : ring = .Residue ∨ ring = .Short)
    (hp : Parted F st x ring q) (j : Usize) (hj : j.val < F.terms.n.val) (small : (step F q).count.val < cap)
    (hU : (step F q).senders.val < 2 ^ F.terms.n.val) (slot : (step F q).slot.val < F.terms.slots.val)
    (more : ∀ a ∈ (step F q).parts.val, IsWire F a.val ring (step F q).count.val ∧ (node F a.val).slot.val < F.terms.slots.val ∧ (x.points a.val).There)
    {d v} (hd : IsPoints (deg F) ring (step F q).count.val d v) :
    firm.account.sides.linear_plain F st (step F q) (classAt ring) j d ⦃ y => IsPoints (deg F) ring (step F q).count.val y
      (v.add ((step F q).parts.val.foldl (fun u a => u.add ((x.points a.val).scale (weightsAt F.terms (step F q).senders.val j.val (node F a.val).slot.val)))
        ((masked x.points (step F q) .none).scale (weightsAt F.terms (step F q).senders.val j.val (step F q).slot.val)))) ⦄ := by
  have lane : LaneRing ring := .inr hr
  have weight := fun (a : Usize) (ha : a.val < F.terms.slots.val) =>
    ((factors F.terms j 0#usize 0#usize (step F q).senders ht hj (by simp) hU).2.2 a ha).2.2 (classAt ring) (by rcases hr with rfl | rfl <;> decide)
  have add := fun a u v w y z => scales W F.terms ring _ a u v w y z ht lane small
  unfold firm.account.sides.linear_plain firm.account.sides.linear_parts firm.account.sides.linear_parts_loop
  refine spec_bind (weight _ slot) fun f hf => spec_bind hp fun y hy => spec_bind (add _ _ _ _ _ _ hd hy hf) fun z hz => ?_
  rw [show narrowed ring (masked x.points (step F q) .none) = masked x.points (step F q) .none by rcases hr with rfl | rfl <;> rfl] at hz
  refine index_loop _ (fun k y => IsPoints (deg F) ring (step F q).count.val y (v.add (((step F q).parts.val.take k).foldl
    (fun u a => u.add ((x.points a.val).scale (weightsAt F.terms (step F q).senders.val j.val (node F a.val).slot.val)))
      ((masked x.points (step F q) .none).scale (weightsAt F.terms (step F q).senders.val j.val (step F q).slot.val))))) _ _ _ _ (by simp) hz ?_ ?_
  · intro k it it' o hk nx g
    have hk : k.val < (step F q).parts.val.length := by simpa using hk
    obtain ⟨m1, m2, m3⟩ := more _ (List.getElem_mem hk)
    simp only [firm.account.sides.linear_parts_loop.body, nx, bind_tc_ok]
    step as ⟨a, ea⟩
    rw [← ea] at m1 m2 m3
    refine spec_bind (node_at (P := F) a m1.1) ?_
    rintro _ rfl
    refine spec_bind (weight _ m2) fun f hf => spec_bind (point_is hs a m1.1) fun u hu => ?_
    rw [m1.2.1, m1.2.2] at hu
    refine spec_bind (add _ _ _ _ _ _ g (show IsPoints _ _ _ _ _ by rcases hr with rfl | rfl <;> exact ⟨hu, m3⟩) hf) fun o' ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem hk, List.foldl_append, ← ea, List.foldl_cons, List.foldl_nil, ← residues_assoc hr hd]
  · intro it it' o nx g
    simp only [firm.account.sides.linear_parts_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g⟩

/-- The same for all vectors on bits or residues whose places have their wires. -/
theorem linear_on (W : Words64) (h : Online c.P) (hs : Stands c.P st c.x) (h1 : 1 ≤ r) (h2 : r ≤ rounds c.P) {l} (mem : l ∈ loads c.P r)
    (there : ∀ e ∈ l.places c.P, ∀ u ∈ (step c.P e.1).form.toList.flatMap reads ++ nats (step c.P e.1).mask.toList ++ nats (step c.P e.1).parts.val,
      (c.x.points u).There) {a} (ha : IsLoad a l) (hr : LaneRing l.ring) (j : Usize) (hj : j.val = c.j) (hn : j.val < c.P.terms.n.val) {d v}
    (hd : IsPoints (deg c.P) l.ring l.count d v) :
    firm.account.sides.linear c.flat st a j d ⦃ x => IsPoints (deg c.P) l.ring l.count x (v.add (c.linear l)) ⦄ := by
  have L := h.laid
  have K := h.kind h1 h2 mem
  have part : ∀ e ∈ l.places c.P, Parted c.flat st c.x l.ring e.1 := fun e he => by
    obtain ⟨a1, a2⟩ := K.places.2 e he
    rw [← a2] at hr ⊢
    exact flat_part W h hs a1 hr fun u hu => there e he u (List.mem_append_left _ hu)
  have more : ∀ q, IsSingle c.P l q → (step c.flat q).slot.val < c.P.terms.slots.val ∧ ∀ a ∈ (step c.flat q).parts.val,
      IsWire c.flat a.val l.ring (step c.flat q).count.val ∧ (node c.flat a.val).slot.val < c.P.terms.slots.val ∧ (c.x.points a.val).There := fun q k => by
    obtain ⟨-, -, -, -, -, -, -, slot, -, -, parts, -⟩ := L.steps _ k.place.1
    rw [flat_step, k.ring]
    exact ⟨slot, fun u hu => ⟨(parts.2 u hu).2.2.2.2.1, (L.nodes _ (parts.2 u hu).2.2.2.2.1.1).2.2.2.1,
      there _ (by rw [k.places]; exact List.mem_singleton_self _) _ (List.mem_append_right _ (List.mem_map_of_mem hu))⟩⟩
  have less : ∀ n, wordCount (deg c.P) l.ring n ≤ n := fun n => by
    have := (degree_of L.terms).1.bounds.1
    rcases hr with e | e | e <;> rw [e]
    exacts [(upto_room (m := deg c.P) (by unfold deg; omega)).2, le_rfl, le_rfl]
  have once : l.count < cap → ∀ y u, IsPoints (deg c.P) l.ring l.count y u → bundle.firm.add_scaled c.flat.terms a.ask.class d y 1#u32 ⦃ x =>
      IsPoints (deg c.P) l.ring l.count x (v.add u) ⦄ := fun small y u hy => by
    have := scales W c.P.terms l.ring l.count d y 1#u32 v u 1 L.terms hr small hd hy (factor_one (degree_of L.terms).1)
    rwa [scale_one hr hy, ← class_at ha.1] at this
  have term := fun hU kind more => term_spec (P := c.flat) (l := l) W (flat_spaced (spaced L)) (flat_stands hs) h1 h2 (by rwa [flat_loads]) ha j hn hU kind
    (by rwa [flat_places]) more
  have e1 : l.carry = carryOf a.carry := congrArg Load.carry ha.2
  unfold firm.account.sides.linear Scene.linear
  rw [← hj]
  rcases K with ⟨S, most, k, -⟩ | ⟨q, k, car, -, e2, e3, -⟩ | ⟨q, k, car, -, e2, e3, -⟩
  · have car := k.carry
    have term := term (by rw [k.senders]; exact L.toFramed.preparers_lt) (.inl ⟨_, car⟩) fun q e => by rw [car] at e; cases e
    rw [car] at e1 ⊢
    cases e : a.carry <;> rw [e] at e1 <;> cases e1
    exact spec_bind term fun y => once (by rw [k.count]; exact (less _).trans_lt k.full.2) y _
  · have small := (L.toFramed.sized k.place.1).count
    have hU : l.senders < 2 ^ c.P.terms.n.val := by rw [e2]; exact L.toFramed.preparers_lt
    obtain ⟨m1, m2⟩ := more q k
    have hp := part _ (by rw [k.places]; exact List.mem_singleton_self _)
    rw [car] at e1
    cases e : a.carry <;> rw [e] at e1 <;> cases e1
    rename_i q
    simp only [car, ne_of_eq firm.pads.Class.Insts.CoreCmpPartialEqClass (Vectors.class_eq ..), bind_tc_ok]
    rcases hr with b | b
    · rw [decide_eq_true (show a.ask.class = .Bits by rw [class_at ha.1, b]; rfl), if_neg (by decide)]
      refine spec_bind (term hU (.inr ⟨⟨_, car⟩, h.facts.1, b⟩) fun q' e => ?_) fun y => once (by rw [e3]; exact (less _).trans_lt small) y _
      cases car.symm.trans e
      rw [← b]; exact ⟨m1, m2⟩
    have cnt : l.count = (step c.flat q.val).count.val := by rw [e3, flat_step]; rcases b with b | b <;> rw [b] <;> rfl
    rw [decide_eq_false (by rw [class_at ha.1]; rcases b with b | b <;> rw [b] <;> nofun), if_pos (by decide)]
    refine spec_bind (step_at (P := c.flat) q (by rw [flat_length]; exact k.place.1)) ?_
    rintro _ rfl
    rw [cnt] at hd
    have := linear_plain_spec (F := c.flat) W L.terms (flat_stands hs) b hp j hn
      (by rw [flat_step]; exact small) (by rw [k.senders] at hU; rw [flat_step]; exact hU) m1 m2 hd
    rw [← cnt, ← class_at ha.1] at this
    refine spec_mono this fun y hy => ?_
    simp only [termOf, car]
    rcases b with b | b <;> rw [b] at hy ⊢ <;> exact hy
  · have hp := part _ (by rw [k.places]; exact List.mem_singleton_self _)
    have cnt : l.count = (step c.flat q).count.val := by rw [e3, flat_step]
    rw [car] at e1 ⊢
    cases e : a.carry <;> rw [e] at e1 <;> cases e1
    rename_i q
    refine spec_bind (step_at (P := c.flat) q (by rw [flat_length]; exact k.place.1)) ?_
    rintro _ rfl
    refine spec_bind hp fun y hy => once (by rw [e3]; exact (L.toFramed.sized k.place.1).count) y _ ?_
    rw [← cnt, e2] at hy
    rw [e2]; exact hy

/-- linear adds the term of j on the plan with no dots. -/
theorem linear_spec (W : Words64) (h : Staged c p st lines last) (h1 : 1 ≤ r) (h2 : r ≤ last) (hi : i ∈ c.taken lines r) {a} (ha : IsLoad a (loads c.P r)[i]!)
    (hr : LaneRing (loads c.P r)[i]!.ring) (j : Usize) (hj : j.val = c.j) {d v} (hd : IsPoints (deg c.P) (loads c.P r)[i]!.ring (loads c.P r)[i]!.count d v) :
    firm.account.sides.linear c.flat st a j d ⦃ x =>
      IsPoints (deg c.P) (loads c.P r)[i]!.ring (loads c.P r)[i]!.count x (v.add (c.linear (loads c.P r)[i]!)) ⦄ := by
  have lt : i < (loads c.P r).length := List.mem_range.1 (List.mem_filter.1 hi).1
  refine linear_on W h.plan h.store h1 (h2.trans h.check.2.2.1) (by rw [getElem!_pos (loads c.P r) i lt]; exact List.getElem_mem lt)
    (fun e he u hu => h.there u ?_) ha hr j hj (by rw [hj]; exact Finset.mem_range.1 (members_subset h.plan.laid.toFramed.preparers_lt h.sheet.2.2.1)) hd
  rw [Scene.wanted]
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨r, by simp; omega, List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩⟩)
  simp only [List.mem_append] at hu ⊢
  tauto

end Refine.SeedEngineFirm.Proof.Sheet.Run
