import Refine.SeedEngineFirm.Proof.HonestSearch.Plain
import Refine.SeedEngineFirm.Proof.Dispute.RowMath
import Refine.SeedEngineFirm.Proof.Dispute.Facts
/-! # The form that a place has sent is that of its line -/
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
open SeedEngineFirm.Proof.Safe (moves mem_moves free_form)
variable {v : View R} {o : Own R} {log : ℕ → ℕ → Bytes} {len k p : ℕ} {y : Member} {ring : Ring} {S : Type} [CommRing S]

/-- The form less the mask in the slot of a line, without further parts. -/
def mainOn (C : Dead R T) (v : View R) (k i : ℕ) : R := let L := line v.P k
  ((pairs v.P L i).map fun p => point C v.toSeen p.1.1 p.1.2 * point C v.toSeen p.2.1 p.2.2).sum +
    L.form.linear.elim 0 (point C v.toSeen ·.val i) - L.wire.elim 0 (point C v.toSeen ·.val i) +
    (L.wire.bind fun a => shownOf v.P a.val).elim 0 fun a => C.lane L.ring (v.x.publics a.2) i
theorem form_split {s} (e : (line v.P k).slot = some s) (i a : ℕ) : formOn C v k i a = (if s.val = a then mainOn C v k i else 0) +
    ((line v.P k).parts.val.map fun w => if (node v.P w.val).slot.val = a then point C v.toSeen w.val i else 0).sum := by
  rw [formOn, formOf, lanesOn, partOf_reads (fun a => point C v.toSeen a.1 a.2), mainOn]
  simp only [linear, e, Option.elim_some, reduceCtorEq, if_false, List.range_one, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  cases (line v.P k).form.linear <;> cases (line v.P k).wire <;> split <;> simp [*] <;> ring
theorem point_stands {w : ℕ} (h : (v.x.points w).There) (i : ℕ) : point C v.toSeen w i = C.lane (node v.P w).ring (v.x.points w) i := by
  unfold point; split <;> simp [h]
/-- What the rows need of the state at the end. -/
structure Final (C : Dead R T) (v : View R) (len : ℕ) : Prop where
  facts : Facts v.toSeen len
  lines : LinesAt v.P
  own : OwnWires v.P
  store : ∃ s, Stands v.P s v.x
  there : Slots.RowsThere v.P v.t v.x
variable (V : Sight C v.P ring S) (F : Final C v len) (h : Posted v.toSeen o log y) (hk : k ∈ Slots.order v.t) (lt : k < v.P.lines.val.length)
  (hp : placeOf v.P k = some p) (hr : (step v.P p).round.val = y.done + 1) (sd : Sends (step v.P p) o.me) (e : (step v.P p).ring = ring)
include F h lt hp hr sd
/-- A wire that the place reads has stayed. -/
theorem read_stays {w c : ℕ} (m : w ∈ Batch.reads (line v.P k).form ++ dotWires (step v.P p) ++ nats (step v.P p).parts.val) (r : w ∈ rowWires (line v.P k))
    (hw : IsWire v.P w ring c) : V.At c (y.mem.points w) (V.A.get (y.mem.points w)) ∧ ∀ i, (V.A.get (y.mem.points w) i, point C v.toSeen w i) ∈ V.G := by
  have G := F.facts.plan.2.2.2.2.2
  obtain ⟨l1, -, -, -, -, l6⟩ := F.lines.same k lt p hp
  obtain ⟨d, -, z⟩ := h.frozen
  obtain ⟨s, hs⟩ := h.store
  obtain ⟨f1, f2, -⟩ := free_form G (placeOf_lt hp) l1 m
  have t := (h.there p ((G.toFramed.mem_places (by omega) h.same.2.2.2.2).2 ⟨placeOf_lt hp, hr⟩) sd).1 _ l1 w m
  have same := z.points w f1 (hr ▸ f2) fun ⟨d, hd, c⟩ => absurd (by simpa [nats] using c) (l6 d hd w r)
  obtain ⟨a, b⟩ := V.point (hw.2.1 ▸ hw.2.2 ▸ hs.point hw.1) t
  exact ⟨a, fun i => by rw [point_stands (same ▸ t), same, hw.2.1]; exact b i⟩
include hk e in
/-- The points of the form less the mask. -/
theorem masked_form (hd : Vec) : ∃ M, V.At (step v.P p).count.val (Batch.masked y.mem.points (step v.P p) hd) M ∧
    ∀ i < (step v.P p).count.val, (M i, mainOn C v k i) ∈ V.G := by
  have G := F.facts.plan.2.2.2.2.2
  have pl := placeOf_lt hp
  obtain ⟨l1, l2, l3, ⟨r1, r2, r3, r4⟩, -⟩ := F.lines.same k lt p hp
  obtain ⟨ok, -, st, -⟩ := F.facts.lines k lt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ma, ou, pu, fo, -, -, kd⟩ := G.steps p pl
  obtain ⟨-, -, -, -, -, -, n⟩ := (SeedEngineFirm.Proof.Safe.batch_of G F.facts.plan.2.1).flow.forms _ (step_mem pl) _ l1
  have wires := (fo _ l1).1.2.2
  rw [e] at wires
  have fw {w} (m : w ∈ formWires (line v.P k).form) := read_stays V F h lt hp hr sd (w := w) (by simp [Batch.reads, m]) (by simp [rowWires, Batch.reads, m]) (wires w m)
  let X (w i : ℕ) := V.A.get (y.mem.points w) i
  have e1 := (V.reads _).evaluate (x := y.mem.points) (X := X) (p := fun _ => 0) (f := (line v.P k).form) (fun w m => (fw m).1) (by simp [st])
  have e2 : V.At (step v.P p).count.val (pointsAt y.mem.points (step v.P p) (line v.P k).form) (fun i =>
      ((pairs v.P (line v.P k) i).map fun p => X p.1.1 p.1.2 * X p.2.1 p.2.2).sum + (line v.P k).form.linear.elim 0 (X ·.val i)) ∧
      ∀ i, ∀ a ∈ pairs v.P (line v.P k) i, (X a.1.1 a.1.2 * X a.2.1 a.2.2, point C v.toSeen a.1.1 a.1.2 * point C v.toSeen a.2.1 a.2.2) ∈ V.G := by
    have prod (i) (a : Wire × Wire) (m : a ∈ (line v.P k).form.products.val) : (X a.1.val i * X a.2.val i,
        point C v.toSeen a.1.val i * point C v.toSeen a.2.val i) ∈ V.G :=
      mul_mem ((fw (Slots.pair_mem m).1).2 i) ((fw (Slots.pair_mem m).2).2 i)
    simp only [pointsAt, l2, n, e, pairs_eq, Option.elim_none]
    cases ed : (line v.P k).dot with
    | none =>
      refine ⟨V.congr e1 fun i _ => by simp [Words.formAt, st, Function.comp_def, add_comm], fun i a m => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (by simpa only [Option.toList_none, List.flatMap_nil, List.append_nil] using m)
      exact prod i b hb
    | some d =>
      obtain ⟨⟨dr, -, -, -, d1, d2, -⟩, ⟨d3, d4, -⟩, dc, np, -⟩ := ok.2.1 d ed
      rw [r1, e] at dr d2 d4
      have nz : ∀ n, ring ≠ .Z n := by rcases dr with c | c <;> simp [c]
      have side {u : Wire} (m : u = d.left.wire ∨ u = d.right.wire) (hu : IsWire v.P u.val ring (node v.P u.val).count.val) :=
        read_stays V F h lt hp hr sd (w := u.val) (by rcases m with rfl | rfl <;> simp [dotWires, l2, ed, n])
          (by rcases m with rfl | rfl <;> simp [rowWires, nats, ed]) hu
      have a1 := side (.inl rfl) ⟨d1, d2, rfl⟩
      have a2 := side (.inr rfl) ⟨d3, d4, rfl⟩
      have w {c u} (a : V.At c u (V.A.get u)) : u = V.A.wrap (V.A.un u) ∧ (V.A.un u).length = c := (V.A.has ..).1 (V.exact nz a).has
      refine ⟨V.congr ((V.reads _).add e1 (z := fun i => (dotLanes d (V.A.un (y.mem.points d.left.wire.val)) (V.A.un (y.mem.points d.right.wire.val))).getD i 0) ?_)
        fun i hi => ?_, fun i a m => ?_⟩
      · rw [(w a1.1).1, (w a2.1).1, V.dot dr, V.A.back, V.A.back]
        have := Lane.at_wrap (A := V.A) (l := dotLanes d (V.A.un (y.mem.points d.left.wire.val)) (V.A.un (y.mem.points d.right.wire.val)))
          (c := (step v.P p).count.val) (by simp [dotLanes, ← r2, dc])
        exact V.congr (V.has this.has) fun i hi => by rw [this.get, if_pos hi]
      · rw [← dot_pairs (P := v.P) (fun w => V.A.un (y.mem.points w)) d (by rwa [← dc, r2]) (w a1.1).2 (w a2.1).2]
        simp [Words.formAt, st, np, add_comm, X, Lane.get]
      · simp only [np, List.map_nil, Option.toList_some, List.flatMap_singleton, List.nil_append, List.mem_filterMap, dotPair, Option.bind_eq_some_iff,
          Option.map_eq_some_iff] at m
        obtain ⟨_, -, _, ⟨_, -, rfl⟩, _, ⟨_, -, rfl⟩, rfl⟩ := m
        exact mul_mem (a1.2 _) (a2.2 _)
  have sum (i) : (((pairs v.P (line v.P k) i).map fun p => X p.1.1 p.1.2 * X p.2.1 p.2.2).sum + (line v.P k).form.linear.elim 0 (X ·.val i),
      ((pairs v.P (line v.P k) i).map fun p => point C v.toSeen p.1.1 p.1.2 * point C v.toSeen p.2.1 p.2.2).sum +
        (line v.P k).form.linear.elim 0 (point C v.toSeen ·.val i)) ∈ V.G := by
    refine add_mem (a := (_, _)) (b := (_, _)) (pair_sum V.G (e2.2 i)) ?_
    cases el : (line v.P k).form.linear
    exacts [zero_mem _, (fw (by simp [formWires, el])).2 i]
  simp only [Batch.masked, l1, Option.elim_some, mainOn]
  rcases r4 with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩ <;> rw [k1] at kd
  swap
  · exact ⟨_, by rw [kd.1.1]; exact e2.1, fun i _ => by simpa [k2] using sum i⟩
  obtain ⟨⟨a, b, u, ea, eb, eu, -⟩, -⟩ := kd
  obtain ⟨d, hd, z⟩ := h.frozen
  obtain ⟨s, hs⟩ := h.store
  obtain ⟨s', hs'⟩ := F.store
  have mv : (a, b) ∈ moves (step v.P p) := mem_moves.2 (.inl ⟨ea, eb⟩)
  have eo := z.masks p pl hr _ mv u eu
  rw [if_pos (Nat.succ_le_of_lt hd)] at eo
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := ma a ea
  obtain ⟨b1, b2, b3⟩ := ou b eb
  obtain ⟨⟨u1, u2, u3, u4⟩, -⟩ := pu u eu
  have pa := V.point (e ▸ a2 ▸ a3 ▸ hs.point a1) ((h.there p ((G.toFramed.mem_places (by omega) h.same.2.2.2.2).2 ⟨pl, hr⟩) sd).2 a ea)
  have tb := ((F.there.2 k hk).2.1 b (k2 ▸ eb))
  have pb := V.point (e ▸ b2 ▸ b3 ▸ hs'.point b1) tb
  have pu := V.shown (e ▸ u2 ▸ u3 ▸ hs'.publics.at u1 u4) (F.facts.shown _ u1)
  have es : shownOf v.P b.val = some (a.val, u.val) := by
    have m : (a.val, b.val, u.val) ∈ given v.P := SeedEngineFirm.Proof.Bridge.mem_given.2 ⟨p, pl, _, mv, u, eu, rfl⟩
    cases c : shownOf v.P b.val with
    | none => simpa using (by simpa [shownOf] using c : ∀ x y z, (x, y, z) ∈ given v.P → ¬ y = b.val) _ _ _ m
    | some x =>
      have := List.inj_on_of_nodup_map F.own (shownOf_mem c) m rfl
      exact congrArg some (Prod.ext (congrArg (·.1) this) (congrArg (·.2.2) this))
  refine ⟨_, by rw [ea]; exact (V.reads _).add e2.1 ((V.reads _).neg pa.1), fun i hi => ?_⟩
  have sm := congrArg (·.getD i 0) ((V.un pb.1).symm.trans (eo ▸ V.un ((V.reads _).add pa.1 pu.1)))
  simp only [range_get _ hi] at sm
  have := add_mem (sub_mem (sum i) (pb.2 i)) (pu.2 i)
  simp only [k2, eb, Option.elim_some, Option.bind_some, es, point_stands tb, b2, r1, e]
  convert this using 1
  exact Prod.ext (by simp only [Prod.fst_add, Prod.fst_sub, sm]; ring) rfl

end Refine.SeedEngineFirm.Dispute
