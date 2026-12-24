import ExactSeeds.Joined.Proof.PointsRoom
import ExactSeeds.Shares.Proof.SumsShares
/-! # The points of the honest online parties fix the response -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open Shares (Engine Rg Wire)
open Shares.Engine (wires Seen)
open SeedEngine (Points)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {C : Finset G.H} {a : Rho × Mat}
  {t : Vec 6 Fq} {w : (J a.2).Inner (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H}
  {p : (J a.2).Party}

/-- A request of a run has one name in both games. -/
theorem naming_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside C t w.desk k x i p) {r : RunReq Γ.N}
    (h1 : ∀ z ∈ r.attempts, Whole p.books z) (h2 : ∀ z ∈ r.gates, HasGate p.books z) :
    x.1.naming (onRun (k.number i) r) = p.mem.naming r := by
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

theorem responseTrue : ResponseTrue := by
  intro Γ G J h H E C cap a s hid k' set u v r
  refine ⟨room set.batches r.tidy r.party, fun q b c hb hO started => ?_⟩
  have own : ∀ j, j ∈ q.O \ C → ∃ y ∈ (u.1.party j).mind.runs, q = onRun (v.1.number j) y.req := fun j hj => by
    obtain ⟨y', hy', e⟩ := started j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2
    rw [(r.party j).minds.runs] at hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    exact ⟨y, hy, e.symm⟩
  have : Inhabited (Protocol.Run Γ.N) := ⟨⟨q, false, [], false⟩⟩
  choose! y hy hq using own
  refine ⟨fun j => (y j).req, fun j hj => ⟨⟨_, hy j hj, rfl⟩, ?_⟩, fun l => ?_⟩
  · obtain ⟨h1, h2, -⟩ := (r.party j).usable.runs _ (hy j hj)
    rw [← naming_true r.tidy r.desks (r.party j) h1 h2, ← hq j hj]
  let vals := v.2.1.2.values
  let at' := vals.parts (q.attempts.getD b default)
  let point (z : Wire .long) (j : G.H) : Fq := wires (Wire.value a.2 s vals) v.2.1.1.named (some j) .long z
  have shared (z : Wire .long) : G.ptsQ.Shares 0 Set.univ Γ.f (point z) (Wire.value a.2 s vals .long z) :=
    G.plus.2 ▸ Points.shares_fill (set.runs.engine.zero .long) _ G.plus.1 _ _
  let wire : Wire .long := if e : l.val < 768 then .kept at'.1 ⟨l, e⟩ else .fresh at'.2 ⟨l - 768, by have := l.2; omega⟩
  have value : Wire.value a.2 s vals .long wire = modq (vals.nonce (q.attempts.getD b default)) l := by
    simp only [wire, modq, Held.nonce, join]
    split_ifs <;> rfl
  have each : ∀ j ∈ q.O \ C, u.1.response a s j (y j).req b c l = point wire j + scale c (fun i => point (.key₁ i) j) l := by
    intro j hj
    have points := (pointsTrue Γ G J h H E C cap a s hid k' set u v r j).1
    have hb' : b < (y j).req.attempts.length := by simpa [hq j hj, onRun] using hb
    obtain ⟨z, hz⟩ : ∃ z, (y j).req.attempts[b]? = some z := ⟨_, List.getElem?_eq_getElem hb'⟩
    obtain ⟨⟨B', hB', o, ho, -⟩, B, hB, m, hm, g1, g2⟩ := ((r.party j).usable.runs _ (hy j hj)).1 z (List.mem_of_getElem? hz)
    obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
    have parts : at' = (onName (v.1.number j) m.1, onName (v.1.number j) m.2) := by
      rw [← parts_true r.tidy r.desks (r.party j) hB (by simp [show B'.out = some o from ho]) hm]
      simp only [at', hq j hj, onRun, List.getD_eq_getElem?_getD, List.getElem?_map, hz, Option.map_some, Option.getD_some, vals]
    have hB₀ : (u.1.party j).books[z.1]? = some B' := hB
    have hm₀ : B'.req.attempts[z.2]? = some m := hm
    simp only [State.response, Seen.line, Seen.nonce, Engine.Mem.first, hz, Option.bind_some, Party.mem, List.getElem?_map, hB₀,
      Option.map_some, hm₀, Option.getD_some, wire, parts]
    refine congrArg₂ (fun y z : Fq => y + z) ?_ (congrArg (scale c · l) (funext fun i => points .long (.key₁ i) trivial))
    split_ifs
    exacts [points .long (.kept ..) g1, points .long (.fresh ..) g2]
  have size : Γ.f < #(q.O \ C) := by
    have h1 := set.runs.profile.online.1
    have h2 : #C ≤ Γ.f := G.plus.2 ▸ card_le_card set.runs.corrupt
    have h3 := le_card_sdiff C q.O
    omega
  rw [sum_congr rfl fun j hj => by rw [each j hj]]
  rw [((shared wire).add (Shares.Proof.shares_scale (fun i => shared (.key₁ i)) c l)).interpolate (Set.subset_univ _) size, value]
  rfl
end ExactSeeds.Joined.Proof
