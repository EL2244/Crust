import Refine.SeedEngineFirm.Proof.HonestSearch.Forms
/-! # The message at the place of a line -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}
open Refine.SeedEngineFirm.Honest.Rows (Lane Flat Point)
open Honest.Rows (spread inRange sum_slots slot_at)
open SeedEngineFirm.Proof.Vectors (IsBundle)
variable {v : View R} {o : Own R} {log : ℕ → ℕ → Bytes} {len k p i : ℕ} {y : Member} {ring : Ring} {S : Type} [CommRing S]

theorem both_add (G : Subring (S × R)) {a b x y} (h : (a, x) ∈ G) (h' : (b, y) ∈ G) : (a + b, x + y) ∈ G := add_mem h h'
theorem both_mul (G : Subring (S × R)) {a b x y} (h : (a, x) ∈ G) (h' : (b, y) ∈ G) : (a * b, x * y) ∈ G := mul_mem h h'
theorem fold_parts (V : Sight C v.P ring S) {n} (l : List Wire) {U : Wire → Vec} {s : Wire → ℕ → S} {r : Wire → ℕ → R}
    (h : ∀ a ∈ l, V.A.At n (U a) (fun i => V.flat (s a i)) ∧ ∀ i < n, (s a i, r a i) ∈ V.G) {u} {g : ℕ → S} {x : ℕ → R} (hu : V.A.At n u fun i => V.flat (g i))
    (hx : ∀ i < n, (g i, x i) ∈ V.G) : ∃ g' : ℕ → S, V.A.At n (l.foldl (fun v a => v.add (U a)) u) (fun i => V.flat (g' i)) ∧
      ∀ i < n, (g' i, x i + (l.map (r · i)).sum) ∈ V.G := by
  induction l generalizing u g x with
  | nil => exact ⟨g, hu, by simpa using hx⟩
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := h a (.head _)
    simpa only [List.map_cons, List.sum_cons, add_assoc, List.foldl_cons] using ih (fun b m => h b (.tail _ m)) (g := fun i => g i + s a i) (x := fun i => x i + r a i)
      ((hu.add a1).congr fun i hi => (V.add (hx i hi) (a2 i hi)).symm) fun i hi => add_mem (hx i hi) (a2 i hi)
theorem padded_of (F : Final C v len) (lt : k < v.P.lines.val.length) (hp : placeOf v.P k = some p) (hi : i < (line v.P k).count.val) : Padded v.P p i :=
  let ⟨_, _, _, ⟨_, r2, _, r4⟩, _⟩ := F.lines.same k lt p hp
  ⟨placeOf_lt hp, r2 ▸ hi, r4.imp (·.1) fun c => .inl c.1⟩
/-- A place that is not packed. -/
theorem plain_row (V : Sight C v.P ring S) (F : Final C v len) (h : Posted v.toSeen o log y) (me : o.me < v.P.terms.n.val) (hk : k ∈ Slots.order v.t)
    (lt : k < v.P.lines.val.length) (hp : placeOf v.P k = some p) (hr : (step v.P p).round.val = y.done + 1) (e : (step v.P p).ring = ring)
    (pk : (step v.P p).packed = none) (hi : i < (line v.P k).count.val) (s) : Sent C v o log p i (sent C v p o.me s (formOn C v k i)) := by
  have G := F.facts.plan.2.2.2.2.2
  have pd := padded_of F lt hp hi
  refine plain_sent V F.facts hr pd pk e fun sd => ⟨h, ?_⟩
  obtain ⟨l1, l2, l3, ⟨r1, r2, r3, r4⟩, -⟩ := F.lines.same k lt p hp
  obtain ⟨-, -, -, -, -, -, -, sl, -, -, ⟨-, pa⟩, -⟩ := G.steps p pd.1
  obtain ⟨M, m1, m2⟩ := masked_form V F h hk lt hp hr sd e (y.mem.handed p)
  have w (k) := V.weight _ o.me k (Gather.senders_lt G.toFramed pd.1) me
  obtain ⟨g, g1, g2⟩ := fold_parts V (step v.P p).parts.val (U := fun a : Wire => further v.P y.mem.points (step v.P p) o.me a.val)
    (s := fun (a : Wire) i => V.A.ρ (weightsAt v.P.terms (step v.P p).senders.val o.me (node v.P a.val).slot.val) * V.A.get (y.mem.points a.val) i)
    (r := fun (a : Wire) i => C.weight v.P.terms (step v.P p).senders.val o.me (node v.P a.val).slot.val * point C v.toSeen a.val i) (fun a m => by
      obtain ⟨-, -, -, lane, wire, -⟩ := pa a m
      obtain ⟨a1, a2⟩ := read_stays V F h lt hp hr sd (w := a.val) (List.mem_append_right _ (List.mem_map_of_mem m))
        (by simp only [rowWires, nats, ← l3, List.mem_append, List.mem_map]; exact .inr ⟨a, .inl (.inr m), rfl⟩) (e ▸ wire)
      refine ⟨?_, fun i _ => mul_mem (w _).1 (a2 i)⟩
      convert V.first ((w (node v.P a.val).slot.val).2 a1) using 1
      rw [further, e]
      rcases e ▸ lane with c | c | c <;> rw [c] <;> rfl)
    (V.first ((w (step v.P p).slot.val).2 m1)) fun i hi => mul_mem (w _).1 (m2 i hi)
  have ep : V.A.At (step v.P p).count.val (y.part p) fun i => V.flat (g i) := by
    convert g1 using 1
    rcases r4 with c | c <;> simp only [Party.part, h.same.1, h.same.2.1, c.1, Batch.term, e]
  refine ⟨?_, fun j hj => ⟨_, by rw [ep.get, if_pos hj]; exact V.cut (g2 j hj)⟩⟩
  rw [ep.get, if_pos pd.2.1]
  convert V.cut (g2 i pd.2.1) using 2
  simp only [sent, pk, Option.isSome_none, Bool.false_eq_true, if_false, e]
  refine congrArg (flatOf C ring) ?_
  simp only [form_split r3, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_range, sl, if_true, ← List.sum_map_mul_left, ← Honest.Rows.sum_swap, l3]
  refine congrArg _ (congrArg _ (List.map_congr_left fun a m => if_pos ((F.facts.lines k lt).1.2.2.1 a m).2.1))
theorem term_bundle {Q : Plan} {X} {l : Load} {j} (A : Flat (deg Q) l.ring S) {M : ℕ → ℕ → S} {cnt : ℕ → ℕ} {s} (e : l.carry = .packed s)
    (h1 : ∀ a ∈ s, l.slots.1 ≤ a.2.1 ∧ a.2.1 < l.slots.1 + l.slots.2)
    (h2 : ∀ k (h : k < s.length), s[k].2.2 = (((s.take k).filter (·.2.1 = s[k].2.1)).map (cnt ·.1)).sum)
    (h : ∀ a ∈ s, A.un (Batch.masked X (step Q a.1) .none) = (List.range (cnt a.1)).map (M a.1)) :
    A.At l.count (SeedEngineFirm.termOf Q X l j) (spread A l.count cnt (indicatorAt Q.terms l.slots j) s M) := by
  simp only [SeedEngineFirm.termOf, e, Lane.At, A.combine]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  rw [spread, ← sum_slots s _ (fun a ha => Finset.mem_Ico.2 (h1 a ha)) (fun a => A.ρ (indicatorAt Q.terms l.slots j a))]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ((A.laid _ _ i (List.mem_range.1 hi)).trans ?_)
  simp only [Honest.Rows.sum_swap, List.sum_map_mul_left, inRange, Lane.get, A.joined, List.flatMap_map]
  rw [List.flatMap_congr fun a ha => h a (List.mem_of_mem_filter ha)]
  exact Finset.sum_congr rfl fun b _ => congrArg _ (slot_at cnt M s h2 ..)
theorem zip_total {α β : Type} [Inhabited α] [Inhabited β] (a : List α) (b : List β) (h : b.length = a.length) (f : α × β → R) :
    ((a.zip b).map f).sum = ∑ i ∈ range a.length, f (a[i]!, b[i]!) := by
  refine Eq.trans ?_ (show ((List.range a.length).map fun i => f (a[i]!, b[i]!)).sum = _ from rfl)
  exact congrArg _ (List.ext_getElem (by simp [h]) fun i h1 _ => by
    have : i < a.length ∧ i < b.length := by simpa using h1
    simp [this])
theorem bundle_facts (F : Facts v.toSeen len) {r l} (h : l ∈ loads v.P r) (pk : l.Packed) :
    l.word = none ∧ ∀ a ∈ l.places v.P, a.1 ∈ places v.P r := by
  obtain ⟨U, e, f⟩ := SeedEngineFirm.Proof.Desk.loads_split (P := v.P) (r := r)
  rcases List.mem_append.1 (e ▸ h) with m | m
  · refine ⟨?_, fun a ha => ?_⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 m; simp [F.plan.2.1]
    · obtain ⟨u, hu, c⟩ := List.mem_map.1 (SeedEngineFirm.Proof.Desk.bundles_keys ▸ List.mem_map_of_mem (f := SeedEngineFirm.Proof.Desk.keys v.P) m)
      exact ((SeedEngineFirm.Proof.Desk.raw_packed hu).2 _ (c ▸ List.mem_map_of_mem ha)).2
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    obtain ⟨w, c⟩ := (List.forall₂_iff_get.1 f).2 i hi (f.length_eq ▸ hi)
    obtain ⟨s, c'⟩ := pk
    rw [show U[i] = _ from c] at c'
    generalize List.get _ _ = q at c'
    unfold single at c'
    dsimp only at c'
    split_ifs at c'
theorem line_at {q k} (h : lineOf v.P q = some k) : k < v.P.lines.val.length ∧ placeOf v.P k = some q := by simpa using List.mem_of_getLast? h
/-- A place in a bundle. -/
theorem packed_row (V : Bundled C v.P ring S) (F : Final C v len) (h : Posted v.toSeen o log y) (hc : classOf ring = classOf v.t.ring)
    (ht : v.t ∈ (tallies v.P)[0]!.tests.val) (nw : ¬ IsWhole ring) (lt : k < v.P.lines.val.length) (hp : placeOf v.P k = some p)
    (hr : (step v.P p).round.val = y.done + 1) (e : (step v.P p).ring = ring) (pk : (step v.P p).packed.isSome) (hi : i < (line v.P k).count.val) :
    Sent C v o log p i (sent C v p o.me ((line v.P k).slot.elim 0 (·.val)) (formOn C v k i)) := by
  have G := F.facts.plan.2.2.2.2.2
  have hm := G.toFramed.degree
  have pd := padded_of F lt hp hi
  obtain ⟨c, ec⟩ := carrier_there F.facts pd
  obtain ⟨e1, e2, e3, -, c0, e6, -⟩ := carrier_facts F.facts pd.1 ec
  have cp := e6.2 pk
  obtain ⟨-, ci, kd⟩ := carrier_kinds F.facts pd.1 ec
  obtain ⟨s, most, ks, B, ps⟩ := kd.resolve_right fun ⟨_, a, _⟩ => by obtain ⟨_, b⟩ := cp; rw [a] at b; cases b
  refine ⟨pd, c, ec, fun sd => ?_⟩
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.same
  obtain ⟨K, hK, k1, -, k3, k4⟩ := h.crew
  obtain ⟨w, hw⟩ := h.cut
  rw [hr] at e1
  replace e3 := e3.trans e
  obtain ⟨wd, rd⟩ := bundle_facts F.facts (e1 ▸ e2) cp
  rw [Load.places, B.carry] at rd
  let M (q j : ℕ) := V.A.get (Batch.masked y.mem.points (step v.P q) .none) j
  have each : ∀ a ∈ s, ∃ k, lineOf v.P a.1 = some k ∧ k ∈ Slots.order v.t ∧ (line v.P k).slot.elim 0 (·.val) = a.2.1 ∧
      V.A.un (Batch.masked y.mem.points (step v.P a.1) .none) = (List.range (step v.P a.1).count.val).map (M a.1) ∧
      ∀ j < (step v.P a.1).count.val, (M a.1 j, formOn C v k j a.2.1) ∈ V.G := fun a m => by
    obtain ⟨b1, b2, b3, -⟩ := B.places a m
    obtain ⟨z, ez, z'⟩ := Option.map_eq_some_iff.1 b3
    obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (F.lines.packed _ b1 (by simp [ez]))
    obtain ⟨lt, hp⟩ := line_at ek
    obtain ⟨-, -, l3, ⟨r1, -, r3, -⟩, -⟩ := F.lines.same k lt _ hp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨-, pa⟩, -, -, -, -, -, pz, -⟩ := G.steps _ b1
    have hk := F.lines.tested _ ht k lt (by rw [r1, b2, e3, hc])
    have sl : (step v.P a.1).slot.val = a.2.1 := (pz z ez).1 ▸ z'
    obtain ⟨N, m1, m2⟩ := masked_form V.toSight F h hk lt hp ((G.toFramed.mem_places (by omega) s5).1 (rd a m)).2
      (by rw [Sends, (pz z ez).2.2.1, ← B.senders]; exact sd) (b2.trans e3) .none
    have np : (line v.P k).parts.val = [] := l3 ▸ List.eq_nil_iff_forall_not_mem.2 fun u m => by simpa [ez] using (pa u m).2.1
    have mn : ∀ j < (step v.P a.1).count.val, M a.1 j = N j := fun j hj => by simp only [M, Lane.get, V.un m1, range_get _ hj]
    exact ⟨k, ek, hk, by simp [r3, sl], (V.un m1).trans (List.map_congr_left fun j hj => (mn j (List.mem_range.1 hj)).symm),
      fun j hj => by simpa [form_split r3, sl, np, mn j hj] using m2 j hj⟩
  have ent (u) : ∀ a ∈ entries v.P c.load u, ∃ b ∈ s, a.1 = b.2.1 ∧ a.2.2.1 = b.1 ∧ a.2.2.2 < (step v.P b.1).count.val := fun a m => by
    simp only [entries, B.carry, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at m
    obtain ⟨b, hb, _, -, t, rfl⟩ := m
    exact ⟨b, hb, rfl, rfl, by dsimp only; omega⟩
  let x (B' : ℕ × Bytes) := coverRow v.P c.load (coverAt (deg v.P) c.loads c.i)
    (padValue B'.2 (padInput o.setup (y.done + 1) (v.views y.done) (classAt ring) B'.1) (classAt ring))
  let weight (B' : ℕ) := zerosAt v.P.terms c.load.slots none ((preparers v.P).ldiff B') (holderAt (deg v.P) o.me)
  let key (i : ℕ) : ℕ × Bytes := ((nats K.sets.val)[i]!, (keyList K.covers)[i]!)
  let f (u : ℕ) := (s.map fun a => V.A.ρ (indicatorAt v.P.terms c.load.slots o.me a.2.1) * ∑ b ∈ range V.F.planes, V.F.z ^ b *
    inRange (fun q => (step v.P q).count.val) M a (b * c.load.count + u)).sum + ∑ i ∈ range K.sets.val.length, V.A.ρ (weight (key i).1) * V.A.get (x (key i)) u
  have aM : V.A.At c.load.count (y.hidden w c.loads c.i) f := by
    subst e3
    have t := term_bundle (X := y.mem.points) (j := o.me) (M := M) (cnt := fun q => (step v.P q).count.val) V.F.toFlat B.carry (fun a m => ⟨(B.places a m).2.2.2.1, (B.places a m).2.2.2.2.1⟩) B.lanes
      fun a m => by rw [V.lanes]; exact (each a m).choose_spec.2.2.2.1
    rw [V.lanes] at t
    simp only [Member.hidden, show c.loads[c.i]! = c.load from rfl, wd, Option.mem_def.1 hK, Option.elim_none, Option.elim_some, s1, s2, s3, s4]
    refine (t.add (show V.A.At _ _ _ from V.A.combine ..)).congr fun u _ => ?_
    simp only [f, spread, V.lanes, k1, weight, key, x, Lane.get]
  have pair (c' : Carrier) (j) (e' : c'.loads = c.loads ∧ c'.i = c.i) (hj : V.F.planes = 1 → c'.first + j < c.load.count) :
      (f ((c'.first + j) % c.load.count), ((entries v.P c.load ((c'.first + j) % c.load.count)).map fun a => C.pick (indicatorAt v.P.terms c.load.slots o.me a.1) *
        C.z ^ a.2.1 * (lineOf v.P a.2.2.1).elim 0 (formOn C v · a.2.2.2 a.1)).sum + ((padKeys o c).map fun a => keyWeight C v c.load o.me a.1 *
          valueAt' C ring o.setup a.2 (spotAt v.P v.rid (v.views y.done) (y.done + 1) c' j a.1)).sum) ∈ V.G := by
    have el : c'.load = c.load := by rw [Carrier.load, e'.1, e'.2]; rfl
    refine both_add V.G ?_ ?_
    · simp only [entries, B.carry, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, sum_filterMap, e3, ← V.planes]
      refine pair_sum V.G fun a m => ?_
      obtain ⟨k, b1, -, -, -, b5⟩ := each a m
      obtain ⟨-, -, -, -, b6, -⟩ := B.places a m
      rw [mul_sum]
      refine pair_total V.G fun b hb => ?_
      rw [inRange, ← mul_assoc]
      split
      · next t =>
        rw [if_pos ⟨t.1, by omega⟩, Option.elim_some, b1]
        exact mul_mem (mul_mem (V.indicator _ _ _ B.slots (b6.trans_le B.slots)) (V.root b (mem_range.1 hb))) (b5 _ t.2)
      · rw [if_neg (by omega), mul_zero]; exact zero_mem _
    · rw [padKeys, if_pos cp, k3, zip_total _ _ (by simpa [keyList, nats] using k4), show (nats K.sets.val).length = _ from List.length_map _]
      refine pair_total V.G fun i _ => both_mul V.G (by rw [keyWeight, if_pos cp]; exact V.zeros ..) ?_
      have := V.cover o.setup (key i).2 v.rid (v.views y.done) (y.done + 1) (key i).1 c' j (el ▸ e3) (el ▸ cp) (el ▸ c0) (el ▸ hj)
      rwa [el, e'.1, e'.2] at this
  have all : ∀ u < c.load.count, ∃ z, (f u, z) ∈ V.G := fun u hu =>
    ⟨_, by simpa only [add_zero, Nat.mod_eq_of_lt hu] using pair { c with first := u } 0 ⟨rfl, rfl⟩ fun _ => hu⟩
  refine ⟨y.hidden w c.loads c.i, ?_, ?_⟩
  · have := hw c.i (e1 ▸ ci) (e1 ▸ sd)
    rw [← e1] at this
    simp only [vectorOf, if_pos cp, hr]
    rw [show c.load.bytes = c.loads[c.i]!.bytes from rfl, this, Member.vector]
    simp only [show c.loads[c.i]! = c.load from rfl, s2, sd, if_true, B.carry, s1, e3]
    exact (V.F.round _ (B.pointed (degree_pos hm)) e3 _ f (V.lanes ▸ aM) fun u hu => V.within (all u hu).choose_spec).1
  obtain ⟨-, -, -, ⟨-, r2, r3, -⟩, l5, -⟩ := F.lines.same k lt p hp
  simp only [if_pos cp, e]
  refine ⟨fun a m => ?_, ?_⟩
  · obtain ⟨b, hb, a1, a2, a3⟩ := ent _ a m
    obtain ⟨k', b1, b2, b3, -, b5⟩ := each b hb
    have g := b5 _ a3
    rw [a1, a2, b1]
    refine ⟨⟨k', rfl, b2, b3⟩, V.small nw g, fun t => ?_⟩
    obtain rfl : k' = k := Option.some.inj (b1.symm.trans (by rw [← a2, t]; exact l5))
    have := V.same g g
    rw [if_neg nw] at this
    rw [sent, if_pos pk, b3, ← show a.2.2.2 = i from congrArg (·.2) t]
    exact this
  · have room := (B.room (degree_pos hm)).2
    have m := V.same (V.inside aM all _ (Nat.mod_lt _ c0)) (pair c i ⟨rfl, rfl⟩ fun t => by
      have a1 : c.first + (step v.P p).count.val ≤ most := (B.places _ ps).2.2.2.2.2
      have a2 := pd.2.1
      have a3 := hm.bounds.1
      rw [V.planes, ← e3] at t
      split at room <;> rename_i z
      · rw [if_pos z] at t; omega
      · omega)
    rw [add_comm (List.sum _)] at m
    simp only [siteOf, hr, Nat.add_sub_cancel]
    exact m
/-- Each line of the test with a place has been sent. -/
theorem rows_sent (L : Laws C v.P I) (F : Final C v len) (ok : Slots.TestOk C.toField v.P v.t) (ht : v.t ∈ (tallies v.P)[0]!.tests.val) (me : o.me < v.P.terms.n.val)
    (post : ∀ p < v.P.steps.val.length, ∃ y : Member, (step v.P p).round.val = y.done + 1 ∧ Posted v.toSeen o log y) :
    ∀ k ∈ Slots.order v.t, ∀ p ∈ placeOf v.P k, ∀ i < (line v.P k).count.val,
      Sent C v o log p i (sent C v p o.me ((line v.P k).slot.elim 0 (·.val)) (formOn C v k i)) := fun k hk p hp i hi => by
  have kind : k < v.P.lines.val.length ∧ classOf (line v.P k).ring = C.cls := (List.mem_append.1 hk).elim
    (fun m => ⟨(ok.small k m).1, (L.narrow _ (ok.small k m).2.1).2⟩) fun m => ⟨(ok.whole k m).1, congrArg _ (ok.whole k m).2.1⟩
  obtain ⟨y, hr, h⟩ := post p (placeOf_lt hp)
  obtain ⟨-, -, -, ⟨r1, -⟩, -⟩ := F.lines.same k kind.1 p hp
  refine seen_at L F.facts (F.facts.rings p (placeOf_lt hp)) (r1 ▸ kind.2) fun S _ V b => ?_
  cases pk : (step v.P p).packed with
  | none => exact plain_row V F h me hk kind.1 hp hr rfl pk hi _
  | some z =>
    have r := ((F.facts.plan.2.2.2.2.2.steps p (placeOf_lt hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z pk).2.2.2.2.1
    obtain ⟨B, -⟩ := b (by unfold LaneRing; tauto)
    exact packed_row B F h (by rw [ok.ring, ← r1]; exact kind.2) ht (by rcases r with c | c | ⟨_, c⟩ | c <;> rw [c] <;> exact id)
      kind.1 hp hr rfl (by simp [pk]) hi

end Refine.SeedEngineFirm.Dispute
