import Refine.SeedEngineFirm.Proof.Honest.Whole.Takes
import Refine.SeedEngineFirm.Proof.Honest.Round
/-! # Later plans, and the wires that are drawn at the start -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Whole
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngineFirm.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last)
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe (step_mem exists_step bang bang_mem line_mem)
open Refine.SeedEngineFirm.Proof.Safe (online_of batch_of IsRing now_eq Good At key levelAt)
open Rows (wholeIn masksOn)
open Refine.SeedEngineFirm.Proof.Safe (moves mem_moves flows)
variable {aes : Cipher} {k : ℕ → keys.Keys} {P Q S : Plan} {T : Table}

/-- P is Q, or a later plan of the same run. -/
structure Later (Q P : Plan) : Prop where
  same : Q.run = false → P = Q
  fixed : P.terms = Q.terms ∧ P.parties = Q.parties ∧ P.run = Q.run
  node : ∀ w < Q.nodes.val.length, w < P.nodes.val.length ∧ node P w = node Q w
  step : ∀ p < Q.steps.val.length, p < P.steps.val.length ∧ step P p = step Q p
  region : ∀ r < Q.regions.val.length, region P r = region Q r
  line : ∀ i < Q.lines.val.length, ∃ u, line P i = { line Q i with rule := u }
  tally : ∀ c < (tallies Q).length, c < (tallies P).length ∧ (tallies P)[c]!.tests = (tallies Q)[c]!.tests ∧
    (tallies P)[c]!.commit = (tallies Q)[c]!.commit
  lengths : Q.lines.val.length ≤ P.lines.val.length ∧ Q.regions.val.length ≤ P.regions.val.length
namespace Later
theorem refl : Later P P := ⟨fun _ => rfl, ⟨rfl, rfl, rfl⟩, fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩, fun _ _ => rfl, fun _ _ => ⟨_, rfl⟩,
  fun _ h => ⟨h, rfl, rfl⟩, le_rfl, le_rfl⟩
theorem grow (F : FirmOk Q) (F' : FirmOk S) {d} (E : Extends S Q d) (hd : d ≤ rounds Q) (h : Later S P) : Later Q P := by
  have l1 : Q.lines.val.length ≤ S.lines.val.length := by simpa [bareLines] using E.earlier.2.2.2.2.1.length_le
  have l2 := E.earlier.2.2.2.1.length_le
  refine ⟨fun r => by simp [E.runs.2.1] at r, ⟨h.fixed.1.trans E.runs.2.2.1, h.fixed.2.1.trans E.runs.2.2.2.1,
    h.fixed.2.2.trans (E.runs.1.trans E.runs.2.1.symm)⟩, fun w a => ?_, fun p a => ?_,
    fun r a => (h.region r (a.trans_le l2)).trans (Safe.region_old E a), fun i a => ?_, fun c a => ?_, l1.trans h.lengths.1, l2.trans h.lengths.2⟩
  · exact (h.node w (a.trans_le E.earlier.1.length_le)).imp_right (·.trans (Safe.node_old E a))
  · exact (h.step p (a.trans_le E.earlier.2.1.length_le)).imp_right (·.trans (Safe.step_old E a))
  · obtain ⟨u, e⟩ := h.line i (a.trans_le l1)
    obtain ⟨v, e'⟩ := (Rows.older_grow F F' E hd).line i a
    exact ⟨u, by rw [e, e']⟩
  · obtain ⟨a1, a2, a3⟩ := Safe.tally_old E a
    obtain ⟨b1, b2, b3⟩ := h.tally c a1
    exact ⟨b1, b2.trans a2, b3.trans a3⟩
variable (h : Later Q P)
include h
theorem deg_eq : deg P = deg Q := by rw [deg, h.fixed.1, deg]
theorem prep : preparers P = preparers Q := by rw [preparers, h.fixed.2.1, preparers]
theorem test {c} (hc : c < (tallies Q).length) (i) : testAt P c i = testAt Q c i := by rw [testAt, (h.tally c hc).2.1, testAt]
theorem rings {c} (hc : c < (tallies Q).length) : ringsOf P c = ringsOf Q c := by rw [ringsOf, (h.tally c hc).2.1, ringsOf]
theorem ring {z} (r : IsRing Q z) : IsRing P z := ⟨(h.tally _ r.1).1, h.rings r.1 ▸ r.2⟩
theorem level {z} (r : IsRing Q z) (d) : levelAt P d z = levelAt Q d z := by rw [levelAt, h.test r.1, levelAt]
end Later

/-! ## Places that serve once -/
theorem flat_apart {α β : Type} [Inhabited α] {l : List α} {f : α → List β} (h : (l.flatMap f).Nodup) {i} (hi : i < l.length) :
    (f l[i]!).Nodup ∧ ∀ j < l.length, i ≠ j → (f l[i]!).Disjoint (f l[j]!) := by
  obtain ⟨a, b⟩ := List.nodup_flatMap.1 h
  refine ⟨a _ (bang_mem hi), fun j hj n => ?_⟩
  rw [bang hi, bang hj]
  rcases Nat.lt_or_gt_of_ne n with c | c
  exacts [List.pairwise_iff_getElem.1 b i j hi hj c, (List.pairwise_iff_getElem.1 b j i hj hi c).symm]
theorem apart_of (h : Sited P) (L : Later Q P) : Apart Q := fun z r => by
  have len {z} (r : IsRing P z) : z.2 < (tallies P)[z.1]!.tests.val.length := by simpa [ringsOf] using r.2
  have r' := L.ring r
  obtain ⟨a, b⟩ := flat_apart h.checks r'.1
  rw [← L.test r.1]
  refine ⟨(flat_apart a (len r')).1, fun y s n => ?_⟩
  have s' := L.ring s
  rw [← L.test s.1]
  by_cases c : z.1 = y.1
  · have := (flat_apart a (len r')).2 y.2 (c ▸ len s') fun e => n (Prod.ext c e)
    rwa [testAt, testAt, ← c]
  · exact fun p u v => b _ s'.1 c (List.mem_flatMap.2 ⟨_, bang_mem (len r'), u⟩) (List.mem_flatMap.2 ⟨_, bang_mem (len s'), v⟩)
theorem oneOut_of (h : Sited P) (L : Later Q P) : OneOut Q := fun p hp o ho => by
  obtain ⟨a, e⟩ := L.step p hp
  obtain ⟨n, b⟩ := flat_apart h.wires a
  rw [show P.steps.val[p]! = _ from e, show _ = some o from ho] at n b
  refine ⟨fun u hu c => (List.nodup_cons.1 n).1 (c ▸ List.mem_map_of_mem hu), fun q hq ne u hu c => ?_⟩
  obtain ⟨a', e'⟩ := L.step q hq
  refine b q a' ne.symm (List.mem_cons_self ..) ?_
  rw [show P.steps.val[q]! = _ from e', ← c]
  exact List.mem_append.2 ((mem_moves.1 hu).imp (fun t => by simp [t.2]) fun t => List.mem_map_of_mem t.2.2)

/-! ## Shared vectors -/
section
variable {ring : Batch.Ring} {c s U U' d d' : ℕ} {y y' : ℕ → Vec} {v : Vec}
theorem shared_terms (e : P.terms = Q.terms) : Shared P ring c s U d y v ↔ Shared Q ring c s U d y v := by
  simp only [Shared, readE, readZ, deg, e]
theorem shared_more (h : Shared P ring c s U d y v) (sub : members U' ⊆ members U) (le : d ≤ d') (e : ∀ j ∈ members U', y j = y' j) :
    Shared P ring c s U' d' y' v := by
  have one {R : Type} [CommRing R] (A : Batch.Reading R) (h : A.Shares c s U d y ((A.lanes v).getD · 0)) : A.Shares c s U' d' y' ((A.lanes v).getD · 0) :=
    ⟨fun j hj => e j hj ▸ h.1 j (sub hj), fun i hi => (((h.2 i hi).subset sub).mono le).congr (fun j hj => by rw [e j hj]) rfl⟩
  refine ⟨h.1, fun j hj => e j hj ▸ h.2.1 j (sub hj), ?_⟩
  have := h.2.2
  cases ring <;> exact one _ this
end

/-! ## Draws -/
/-- The points of a drawn wire. -/
def drawnFor (aes : Cipher) (k : keys.Keys) (rid : Bytes) (P : Plan) (w : ℕ) : Vec := (drawnOn aes P k rid (fun _ => True) ⟨noVecs, noVecs, noVecs, noVecs, []⟩).points w
theorem drawn_eq {k rid D m w G i} (e : (node P w).op = .Drawn G i) (h : D G.val) : (drawnOn aes P k rid D m).points w = drawnFor aes k rid P w := by
  simp only [drawnFor, drawnOn, e, h, if_true]
theorem drawn_there {k rid w G i} (e : (node P w).op = .Drawn G i) : (drawnFor aes k rid P w).There := Safe.drawn_at _ _ _ (.inl e) trivial
/-- The keys of all preparers. -/
def Keys (k : ℕ → keys.Keys) (P : Plan) : Prop := (∃ setup seed, OneSetup P.terms setup seed (preparers P) k) ∧ ∀ j ∈ members (preparers P), Either (k j)
theorem drawn_shared (h : FirmOk P) {setup seed} (O : OneSetup P.terms setup seed (preparers P) k) {w G i rid} (hw : w < P.nodes.val.length)
    (e : (node P w).op = .Drawn G i) {y : ℕ → Vec} (hy : ∀ j ∈ members (preparers P), y j = drawnFor aes (k j) rid P w) :
    Shared P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val y
      (allPieces aes P.terms setup seed rid (region P G.val) (node P w).ring (node P w).count.val i.val) := by
  have N := (h.nodes w hw).2.2.2.2
  rw [e] at N
  rw [N.2.2.2.1.resolve_right fun c => by
    simpa [c, FirmRing, PlainRing, ShortRing] using (node_eq hw ▸ h.rings.2 _ (List.getElem_mem hw) : FirmRing _ (node P w).ring)]
  exact shared_more (drawsShare aes P setup seed _ k rid (fun _ => True) (fun _ => ⟨noVecs, noVecs, noVecs, noVecs, []⟩) h O w hw G i e trivial).1 (fun _ => id) le_rfl
    fun j hj => (hy j hj).symm
theorem masks_at {k : keys.Keys} {names a m w G i} (e : (node P w).op = .Drawn G i) (lt : (region P G.val).«name».1.val < names.length)
    (D : Batch.Among P .RunMask (region P G.val).«name».1.val a P.regions.val.length G.val) :
    (masksOn aes k names P a m).points w = drawnFor aes k names[(region P G.val).«name».1.val]! P w := by
  obtain ⟨u, v, c⟩ := List.append_of_mem (List.mem_range.2 lt)
  have nd := c ▸ List.nodup_range (n := names.length)
  rw [masksOn, c, List.foldl_append, List.foldl_cons]
  refine (fold_at _ (·.points w) (fun b hb m => drawn_other fun G' i' q d => ?_) _).trans (drawn_eq e D)
  rcases q with q | q <;> rw [e] at q <;> cases q
  exact (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1 (d.2.2.2 ▸ hb)
/-- The table shares the wires that are drawn when a party starts or takes a plan. -/
def EarlyOn (T : Table) (P : Plan) : Prop := ∀ w < P.nodes.val.length, Safe.Early P w →
  ∃ v, Shared P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) v
theorem early_drawn (h : FirmOk P) {w} (hw : w < P.nodes.val.length) {u} (d : DrawnFrom P w u) :
    ∃ G i, (node P w).op = .Drawn G i ∧ (region P G.val).stream = u ∧ G.val < P.regions.val.length := by
  obtain ⟨G, i, e | e, s⟩ := d
  swap
  · exact absurd e (Safe.no_second h hw G i)
  have := (h.nodes w hw).2.2.2.2
  rw [e] at this
  exact ⟨G, i, e, s, this.1⟩
/-- A wire of an old region is old. -/
theorem old_region (F : FirmOk Q) (h : FirmOk P) {d} (E : Extends P Q d) {w G i} (hw : w < P.nodes.val.length) (e : (node P w).op = .Drawn G i)
    (c : G.val < Q.regions.val.length) : w < Q.nodes.val.length := by
  by_contra n
  obtain ⟨u, hu, G', j, eu, eg, full⟩ := (online_of F E.runs.2.1).filled _ c
  obtain rfl : G' = G := UScalar.eq_of_val_eq eg
  have := h.draw.1.order u w G' j i (by omega) hw (Safe.node_old E hu ▸ eu) e
  obtain ⟨-, pos, -, -, fit⟩ := h.nodes w hw
  simp only [e] at fit
  have := Safe.pieces_pos pos
  rw [Safe.node_old E hu] at *
  rw [Safe.region_old E c] at fit
  omega
/-- The masks of the regions from a on, if those of earlier regions are shared. -/
theorem early_run (h : FirmOk P) (r : P.run = true) (K : Keys k P) {names a} {m : ℕ → Mem} (N : ∀ r < P.regions.val.length, (region P r).«name».1.val < names.length)
    (cover : ∀ j ∈ members (preparers P), Within (masksOn aes (k j) names P a (m j)) (pointsOf T j))
    (old : ∀ w < P.nodes.val.length, ∀ G i, (node P w).op = .Drawn G i → G.val < a → Safe.Early P w →
      ∃ v, Shared P (node P w).ring (node P w).count.val (node P w).slot.val (preparers P) P.terms.f.val (T.points · w) v) : EarlyOn T P := by
  intro w hw d
  obtain ⟨G, i, e, s, lt⟩ := early_drawn h hw (u := .RunMask) (by simpa [Safe.Early, r] using d)
  by_cases c : G.val < a
  · exact old w hw G i e c d
  obtain ⟨⟨setup, seed, O⟩, -⟩ := K
  refine ⟨_, drawn_shared (aes := aes) (rid := names[(region P G.val).«name».1.val]!) h O hw e fun j hj => ?_⟩
  have q := masks_at (aes := aes) (k := k j) (m := m j) e (N _ lt) ⟨not_lt.1 c, lt, s, rfl⟩
  exact ((cover j hj).1 w (q ▸ drawn_there e)).trans q
theorem early_batch (h : FirmOk P) (r : P.run = false) (K : Keys k P) {rid} {m y : ℕ → Mem} (cover : ∀ j ∈ members (preparers P), Within (y j) (pointsOf T j) ∧
    (y j).points = (Batch.drawn aes P (k j) .Mask rid (Batch.drawn aes P (k j) .Source rid (m j))).points) : EarlyOn T P := by
  intro w hw d
  obtain ⟨⟨setup, seed, O⟩, -⟩ := K
  obtain ⟨G, i, e, q⟩ : ∃ G i, (node P w).op = .Drawn G i ∧ ∀ j ∈ members (preparers P), (y j).points w = drawnFor aes (k j) rid P w := by
    simp only [Safe.Early, r, Bool.false_eq_true, if_false] at d
    rcases d with d | d <;> obtain ⟨G, i, e, s, -⟩ := early_drawn h hw d <;> refine ⟨G, i, e, fun j hj => (cover j hj).2 ▸ ?_⟩
    · refine (drawn_other fun G' i' q c => ?_).trans (drawn_eq e s)
      rcases q with q | q <;> rw [e] at q <;> cases q
      cases s.symm.trans c
    · exact drawn_eq e s
  exact ⟨_, drawn_shared (aes := aes) h O hw e fun j hj => ((cover j hj).1.1 w (q j hj ▸ drawn_there e)).trans (q j hj)⟩

end Refine.SeedEngineFirm.Honest.Whole
