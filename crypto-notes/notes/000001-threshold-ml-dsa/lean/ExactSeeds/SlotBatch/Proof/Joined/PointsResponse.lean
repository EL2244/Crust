import ExactSeeds.SlotBatch.Proof.Joined.PointsRoom
import ExactSeeds.SlotBatch.Proof.Joined.PointsHeld
/-! # The points of the honest online parties fix the response -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine Rg Wire)
open SlotRuns.Engine (wires Seen)
open SeedEngine (Points)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {C : Finset G.H} {a : Rho × Mat}
  {t : Vec 6 Fq} {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H}
  {p : (J a.2).Party}

/-- A request of a run has one name in both games. -/
theorem naming_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {r : RunReq Γ.N}
    (h1 : ∀ z ∈ r.attempts, Whole p.books z) (h2 : ∀ z ∈ r.gates, HasGate p.books z) (l : G.Plan) :
    x.1.naming (onRun (k.number i) r) l = p.mem.naming r l := by
  simp only [Engine.Mem.naming, onRun, List.map_map]
  congr 1 <;> refine List.map_congr_left fun z hz => ?_
  · obtain ⟨⟨B, hB, o, ho, -⟩, -⟩ := h1 z hz
    exact tag_true tidy desks b hB (by simp [show B.out = some o from ho]) z.2
  · obtain ⟨B, hB, ho, -⟩ := h2 z hz
    exact tag_true tidy desks b hB ho z.2

/-- The ideal game binds the same parts to an attempt as the party does. -/
theorem parts_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {z : Name} {B : (J a.2).Book}
    (hB : p.books[z.1]? = some B) (ho : B.out ≠ none) {q : Name × Name} (hq : B.req.attempts[z.2]? = some q) :
    x.2.values.parts (onName (k.number i) z) = (onName (k.number i) q.1, onName (k.number i) q.2) := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨R, T, y, e⟩ := behind tidy b hB
  obtain ⟨R', held, pts, hR, hv, -⟩ := (b.record _ B hB).2.2.2.2.1 o ho
  obtain rfl : R' = R := Option.some.inj (hR.symm.trans e.record.1)
  have := ((desks.values _ _ _ _ _ hR e.batch.1 hv).1 z.2).2.2.2.2.1
  rw [onName, e.number, this, e.batch.2]
  simp only [onBatch, List.getD_eq_getElem?_getD, List.getElem?_map, hq, Option.map_some, Option.getD_some]

/-- The first views of a run stand side by side. -/
theorem first_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {r : RunReq Γ.N}
    (h1 : ∀ z ∈ r.attempts, Whole p.books z) (l : G.Plan) (d : G.Dg) :
    Sights (k.number i) t p.mem (p.mem.first r l d) (x.1.first (onRun (k.number i) r) l d) := by
  refine sights_first l d fun z hz => ?_
  obtain ⟨⟨B, e, o, ho, -⟩, B', e', y, f, -⟩ := h1 z hz
  replace e : p.books[z.1]? = some B := e
  obtain rfl : B = B' := Option.some.inj (e.symm.trans e')
  obtain ⟨T, c, c'⟩ := (b.record z.1 B e).2.2.1
  replace f : B.req.attempts[z.2]? = some y := f
  refine ⟨tag_true tidy desks b e (by simp [show B.out = some o from ho]) z.2, y, by simp [Party.mem, e, f], ?_⟩
  rw [desks.names.2.2.1, List.getElem?_map, show x.2.batches[_]? = _ from c]
  simp [c', onBatch, f]

/-- Two parties that have started one request hold the same sharings of its wires. -/
theorem admits_other (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {j : G.H} {p' : (J a.2).Party}
    (b' : Beside C t w.desk k x j p') {r r' : RunReq Γ.N} (h1 : ∀ z ∈ r.attempts, Whole p.books z)
    (h2 : ∀ z ∈ r.gates, HasGate p.books z) (h1' : ∀ z ∈ r'.attempts, Whole p'.books z) (h2' : ∀ z ∈ r'.gates, HasGate p'.books z)
    (e : onRun (k.number i) r = onRun (k.number j) r') {l : G.Plan} (ok : Admits p.books r l) : Admits p'.books r' l := by
  intro c v n need
  have d : G.Dg := Classical.arbitrary _
  replace need : (p'.mem.first r' l d).Needs c v n := needs_first (by rfl) need
  have up := ((first_true tidy desks b' h1' l d).needs c _ n).2 ⟨v, rfl, need⟩
  rw [← e] at up
  obtain ⟨v', same, need'⟩ := ((first_true tidy desks b h1 l d).needs c _ n).1 up
  rw [holds_iff tidy desks b' fun _ => passed_of_sure (sure_of_needs h1' h2' need), ← same,
    ← holds_iff tidy desks b fun _ => passed_of_sure (sure_of_needs h1 h2 need')]
  exact ok c v' n (needs_first (by rfl) need')

/-- The parts of the response in all slots, on points that share values in each slot, fix its value. -/
theorem response_sum (A : Mat) (s : G.Seen) (val : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires) {P : Finset G.H}
    (size : Γ.f < #P) (l : Fin (5 * 256)) :
    ∑ n, ∑ j ∈ P, G.ptsQ.weight (G.slotsQ.a n) P j *
        s.part A (fun m => ⟨(wires val named (some j) · · m), 0⟩) .long (.release l) n =
      val .long (s.nonceWire l) + scale s.c (fun i => val .long (.key₁ i)) l := by
  let v : G.Hand := ⟨fun c w => G.up c (val c w), 0⟩
  have shared (n) (z : Wire .long) : G.ptsQ.Shares (G.slotsQ.a n) Set.univ Γ.f
      (fun j => if s.slot .long (.release l) .long z = n then wires val named (some j) .long z n else 0)
      (if s.slot .long (.release l) .long z = n then v.wire .long z else 0) :=
    .ite _ (G.plus.2 ▸ Points.shares_fill (G.slotsQ.slot n) _ G.plus.1 _ _) (.zero ..)
  have each (n) : ∑ j ∈ P, G.ptsQ.weight (G.slotsQ.a n) P j *
      s.part A (fun m => ⟨(wires val named (some j) · · m), 0⟩) .long (.release l) n = s.part A (fun _ => v) .long (.release l) n := by
    have form (p : G.Hands) : s.part A p .long (.release l) n = (s.only p .long (.release l) n).wire .long (s.nonceWire l) +
        scale s.c (fun i => (s.only p .long (.release l) n).wire .long (.key₁ i)) l := by
      simp only [Seen.part, Seen.crossAt, Seen.less, Seen.cross, Seen.line, Seen.nonce, Seen.known, Engine.Hand.masked, sub_zero,
        ite_self, zero_add, add_zero]
    simp only [form]
    refine Points.Shares.interpolate (S := Set.univ) (d := Γ.f) ((shared n _).add ?_) (Set.subset_univ _) size
    unfold scale ringMul
    exact Points.Shares.sum _ fun _ _ => (shared n _).const_mul _
  rw [sum_congr rfl fun n _ => each n, SlotRuns.Proof.sum_part]
  exact (sub_zero _).trans ((add_zero _).trans (zero_add _))

theorem responseTrue : ResponseTrue := by
  intro Γ G J h H E C cap a s hid k' set u v r
  refine ⟨room set.batches r.tidy r.party, fun i l b c y₀ hy₀ ok => ?_⟩
  intro q hb started
  obtain ⟨g1, g2, -, -, -, hO⟩ := (r.party i).usable.runs _ hy₀
  have own : ∀ j, j ∈ q.O \ C → ∃ y ∈ (u.1.party j).mind.runs, q = onRun (v.1.number j) y.req := fun j hj => by
    obtain ⟨y', hy', e⟩ := started j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2
    rw [(r.party j).minds.runs] at hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    exact ⟨y, hy, e.symm⟩
  have : Inhabited (Protocol.Run Γ.N) := ⟨⟨q, false, [], false⟩⟩
  choose! y hy hq using own
  have admits (j) (hj : j ∈ q.O \ C) : Admits (u.1.party j).books (y j).req l :=
    let ⟨h1, h2, _⟩ := (r.party j).usable.runs _ (hy j hj)
    admits_other r.tidy r.desks (r.party i) (r.party j) g1 g2 h1 h2 (hq j hj) ok
  refine ⟨fun j => (y j).req, fun j hj => ⟨⟨⟨_, hy j hj, rfl⟩, ?_⟩, admits j hj⟩, fun n => ?_⟩
  · obtain ⟨h1, h2, -⟩ := (r.party j).usable.runs _ (hy j hj)
    show (u.1.party j).mem.naming (y j).req l = _
    rw [← naming_true r.tidy r.desks (r.party j) h1 h2, ← hq j hj]
  let vals := v.2.1.2.values
  let d : G.Dg := Classical.arbitrary _
  let z : G.Seen := { (v.2.1.1.first q l d).seen b with c := c }
  have each : ∀ m, ∀ j ∈ q.O \ C, (u.1.party j).response a.2 (u.1.points a s j) (y j).req l b c n m =
      z.part a.2 (fun m => ⟨(wires (Wire.value a.2 s vals) v.2.1.1.named (some j) · · m), 0⟩) .long (.release n) m := by
    intro m j hj
    obtain ⟨h1, h2, -⟩ := (r.party j).usable.runs _ (hy j hj)
    have points := (pointsTrue Γ G J h H E C cap a s hid k' set u v r j).1
    have hb' : b < (y j).req.attempts.length := by simpa [hq j hj, onRun] using hb
    have side := first_true r.tidy r.desks (r.party j) h1 l d
    rw [← hq j hj] at side
    let z' : G.Seen := { ((u.1.party j).mem.first (y j).req l d).seen b with c := c }
    have e : z = renamed (v.1.number j) z' z.gate := congrArg (fun y : G.Seen => { y with c := c }) (side.renamed hb')
    rw [e, Renaming.part _ .long (.release n) nofun]
    unfold Party.response
    refine SlotRuns.Proof.Setup.Congr.At.part (s := z') (c := .long) (x := .release n) ?_ m
    refine ⟨fun _ => rfl, fun w touch => ?_⟩
    have need : ((u.1.party j).mem.first (y j).req l d).Needs .long w (z'.slot .long (.release n) .long w) := by
      obtain ⟨r', e⟩ := SlotRuns.Proof.touches_gate z' ((y j).req.gates.getD 0 default) (l.gates.getD 0 fun _ => G.base) .long
        (.release n) w nofun touch
      have k := touches_same (s := { z' with gate := (y j).req.gates.getD 0 default, gateAt := l.gates.getD 0 fun _ => G.base })
        (s' := { ((u.1.party j).mem.first (y j).req l d).seen b with
          gate := (y j).req.gates.getD 0 default, gateAt := l.gates.getD 0 fun _ => G.base }) rfl rfl rfl rfl rfl rfl .long (.release n) w
      exact ⟨b, hb', 0, List.length_pos_iff.2 ((r.party j).usable.gated _ (hy j hj)), _, k.1 r', k.2.trans e⟩
    exact points .long w _ (sure_of_needs h1 h2 need) (admits j hj .long w _ (needs_first (by rfl) need))
  have size : Γ.f < #(q.O \ C) := by
    have h1 := set.runs.profile.online.1
    have h2 : #C ≤ Γ.f := G.plus.2 ▸ card_le_card set.runs.corrupt
    have h3 := le_card_sdiff C q.O
    have h4 : #q.O = Γ.T := hO
    omega
  rw [sum_congr rfl fun m _ => sum_congr rfl fun j hj => by rw [each m j hj], response_sum a.2 z _ _ size]
  have hb' : b < y₀.req.attempts.length := by simpa [q, onRun] using hb
  have hz := List.getElem?_eq_getElem hb'
  obtain ⟨⟨B', hB', o, ho, -⟩, B, hB, m, hm, -⟩ := g1 _ (List.getElem_mem hb')
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  obtain ⟨-, -, ps, -, kp, fr⟩ := (first_true (t := image a.2 s) r.tidy r.desks (r.party i) g1 l d).names b _ hz
  simp only [Party.mem, List.getElem?_map, show (u.1.party i).books[_]? = some B' from hB, Option.map_some, Option.bind_some,
    show B'.req.attempts[_]? = some m from hm, Option.some.injEq] at ps
  have parts : vals.parts (q.attempts.getD b default) = (z.kept, z.fresh) := by
    have := parts_true r.tidy r.desks (r.party i) hB (by simp [show B'.out = some o from ho]) hm
    simp only [q, onRun, List.getD_eq_getElem?_getD, List.getElem?_map, hz, Option.map_some, Option.getD_some, vals, this, ps]
    exact Prod.ext kp.symm fr.symm
  refine congrArg₂ (fun y z : Fq => y + z) ?_ rfl
  simp only [Seen.nonceWire, modq, Held.nonce, join, parts, vals]
  split_ifs <;> rfl
end ExactSeeds.SlotBatch.Joined.Proof
