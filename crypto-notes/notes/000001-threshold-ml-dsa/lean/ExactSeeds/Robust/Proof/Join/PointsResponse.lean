import ExactSeeds.Robust.Proof.Join.PointsRoom
import ExactSeeds.Robust.Proof.Join.PointsTrue
/-! # The points of the honest online parties fix the response -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.TruePoints
open Classical Finset Function Common Setup
open Shares (Rg Wire)
open Engine (wires Seen)
open SeedEngine (Points)

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {a : Rho × Mat}
  {w : (J a.2).Inner' (h a.2)} {φ : Flags (J a.2)} {k : Clerk J h a.2} {x : Ideal J h} {i : G.H} {p : (J a.2).Party}

/-- A request of a run has one name in both games. -/
theorem naming_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside w.desk k x i p) {ρ : Rule} (m : Notes (G := G)) {r : Request Γ}
    (h1 : ∀ z ∈ r.attempts, Whole p.books z) (h2 : ∀ z ∈ r.gates, HasGate p.books z) (l : List G.Lay) :
    x.1.naming (onRun (k.number i) r) l = (mem (ρ := ρ) p.books m).naming r l := by
  simp only [Engine.Mem.naming, onRun, List.map_map]
  congr 1 <;> refine List.map_congr_left fun z hz => ?_
  · obtain ⟨⟨B, hB, o, ho, -⟩, -⟩ := h1 z hz
    exact tag_true tidy desks b m hB (by simp [show B.out = some o from ho]) z.2
  · obtain ⟨B, hB, ho, -⟩ := h2 z hz
    exact tag_true tidy desks b m hB ho z.2

/-- The ideal game binds the same parts to an attempt as the party does. -/
theorem parts_true (tidy : Tidy w φ) (desks : Desks w k x) (b : Beside w.desk k x i p) {z : Name} {B : (J a.2).Book}
    (hB : p.books[z.1]? = some B) (ho : B.out ≠ none) {q : Name × Name} (hq : B.req.attempts[z.2]? = some q) :
    x.2.1.values.parts (onName (k.number i) z) = (onName (k.number i) q.1, onName (k.number i) q.2) := by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 ho
  obtain ⟨R, T, y, e⟩ := behind tidy b hB
  obtain ⟨R', held, pts, hR, hv, -⟩ := (b.record _ B hB).2.2.2.2.1 o ho
  obtain rfl : R' = R := Option.some.inj (hR.symm.trans e.record.1)
  have := ((desks.values _ _ _ _ _ hR e.batch.1 hv).1 z.2).2.2.2.2.1
  rw [onName, e.number, this, e.batch.2]
  simp only [onBatch, List.getD_eq_getElem?_getD, List.getElem?_map, hq, Option.map_some, Option.getD_some]

/-- The form of Release on the parts `y`, in one hand. -/
def released (y : Name × Name) (c : Chal) (u : Wire .long → Fq) (l : Fin (5 * 256)) : Fq :=
  (if h : l.val < 768 then u (.kept y.1 ⟨l, h⟩) else u (.fresh y.2 ⟨l - 768, by have := l.2; omega⟩)) + scale c (fun i => u (.key₁ i)) l
/-- Points that share values in a slot fix the value of this form. -/
theorem released_sum (y : Name × Name) (c : Chal) (val : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires) {P : Finset G.H}
    (size : Γ.f < #P) (n : G.Sl) (l : Fin (5 * 256)) :
    G.slotsQ.decode P (fun j => released y c (wires val named j .long · n) l) n = released y c (val .long) l := by
  have shared (z : Wire .long) : G.ptsQ.Shares (G.slotsQ.a n) Set.univ Γ.f (fun j => wires val named j .long z n) (val .long z) :=
    (Points.shares_fill (G.slotsQ.slot n) _ G.plus.1 _ _).mono G.plus.2.le
  refine Points.Shares.interpolate (S := Set.univ) (d := Γ.f) (Points.Shares.add ?_ ?_) (Set.subset_univ _) size
  · split_ifs <;> exact shared _
  · unfold scale ringMul
    exact Points.Shares.sum _ fun _ _ => (shared _).const_mul _

/-- The point of a party on the response is this form on true points. -/
theorem response_point {H : Bytes → Out} {s : Pair} {u : Left J h a} {v : Right J h a} (F : (J a.2).Fits a.2) (F' : G.Fits) (r : Rel H s u v)
    {j : G.H} {y : Run Γ} (hy : y ∈ (u.1.st.party j).mind.runs) {b : ℕ} (hb : b < y.req.attempts.length) (c : Chal) (l : Fin (5 * 256)) :
    response (u.1.st.party j).books a.2 (points (u.1.st.party j).books (u.1.st.key a s j)) y.req b c l =
      released (v.2.1.2.1.values.parts ((onRun (v.1.number j) y.req).name b)) c
        (wires (Shares.Wire.value a.2 s v.2.1.2.1.values) v.2.1.1.named j .long · (y.req.slot b)) l := by
  have true := (points_true Γ G J h H (fun _ => a.2) 0 a s (Classical.arbitrary _) F F' u v r j).1
  obtain ⟨h1, -⟩ := (r.party j).usable.runs _ hy
  obtain ⟨lay, ok⟩ := (r.party j).usable.planned _ hy
  have hz := List.getElem?_eq_getElem hb
  obtain ⟨⟨B', hB', o, ho, -⟩, B, hB, m, hm, kept, fresh⟩ := h1 _ (List.getElem_mem hb)
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  replace hB : (u.1.st.party j).books[y.req.attempts[b].1]? = some B' := hB
  replace hm : B'.req.attempts[y.req.attempts[b].2]? = some m := hm
  have parts : v.2.1.2.1.values.parts ((onRun (v.1.number j) y.req).name b) = (onName (v.1.number j) m.1, onName (v.1.number j) m.2) := by
    rw [← parts_true r.tidy r.desks (r.party j) hB (by simp [show B'.out = some o from ho]) hm]
    simp only [Request.name, onRun, List.getD_eq_getElem?_getD, List.getElem?_map, hz, Option.map_some, Option.getD_some]
  have seen (l : List G.Lay) : let z := ((mem (ρ := noRule) (u.1.st.party j).books Notes.start).first y.req l (Classical.arbitrary _)).seen b
      z.kept = m.1 ∧ z.fresh = m.2 := by
    simp only [Engine.Mem.first, mem, hz, Option.bind_some, List.getElem?_map, hB, Option.map_some, hm, Option.getD_some, and_self]
  have holds (z : Wire .long) (hz : (∃ i, z = .kept m.1 i) ∨ ∃ i, z = .fresh m.2 i) : Holds (u.1.st.party j).books .long z (y.req.slot b) := by
    intro n hn
    obtain ⟨n', hn', e⟩ := ok .long z (y.req.slot b) ⟨b, hb, .release l, .inr ⟨0, List.length_pos_iff.2 ((r.party j).usable.gated _ hy), rfl, rfl,
      by simpa only [Touches, (seen lay).1, (seen lay).2] using hz, by rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact fun ⟨_, e⟩ => nomatch e⟩⟩
    obtain rfl : n' = n := Option.some.inj (hn'.symm.trans hn)
    exact e
  rw [parts]
  simp only [response, Seen.line, Seen.nonce, (seen []).1, (seen []).2, released]
  refine congrArg₂ (fun y z : Fq => y + z) ?_ ?_
  · split_ifs
    · exact true .long (.kept m.1 _) _ kept (holds _ (.inl ⟨_, rfl⟩))
    · exact true .long (.fresh m.2 _) _ fresh (holds _ (.inr ⟨_, rfl⟩))
  · exact congrArg (scale c · l) (funext fun n => true .long (.key₁ n) _ trivial nofun)

theorem response_true : ResponseTrue := by
  intro Γ G J h H E cap a s hid F F' u v r
  refine ⟨room F r.tidy r.party, fun i l y₀ hy₀ => ?_⟩
  intro q named
  obtain ⟨g1, g2, -, hO⟩ := (r.party i).usable.runs _ hy₀
  have own (j) (e : ∃ z ∈ (v.2.1.2.1.party j).runs, z.req = q) : ∃ y ∈ (u.1.st.party j).mind.runs, q = onRun (v.1.number j) y.req := by
    obtain ⟨y', hy', e⟩ := e
    rw [(r.party j).minds.runs] at hy'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hy'
    exact ⟨y, hy, e.symm⟩
  have ran (j) (y) (hy : y ∈ (u.1.st.party j).mind.runs) (e : q = onRun (v.1.number j) y.req) : u.1.st.Ran j named y.req := by
    obtain ⟨h1, h2, -⟩ := (r.party j).usable.runs _ hy
    refine ⟨⟨_, hy, rfl⟩, ?_⟩
    rw [← naming_true r.tidy r.desks (r.party j) _ h1 h2, ← e]
    exact naming_true r.tidy r.desks (r.party i) _ g1 g2 l
  refine ⟨fun j _ e => let ⟨y, hy, e⟩ := own j e; ⟨_, ran j y hy e⟩, fun b c hb sent => ?_⟩
  have all (j) (hj : j ∈ q.O \ G.corrupt) : ∃ y ∈ (u.1.st.party j).mind.runs, q = onRun (v.1.number j) y.req :=
    let ⟨z, hz, e, _⟩ := sent j (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2; own j ⟨z, hz, e⟩
  have : Inhabited (Run Γ) := ⟨y₀⟩
  choose! y hy hq using all
  refine ⟨fun j => (y j).req, fun j hj => ran j _ (hy j hj) (hq j hj), fun n => ?_⟩
  have size : Γ.f < #(q.O \ G.corrupt) := by
    have h2 : #G.corrupt ≤ Γ.f := G.plus.2 ▸ card_le_card F'.corrupt
    have h3 := le_card_sdiff G.corrupt q.O
    have h4 : 2 * Γ.f + 1 ≤ #q.O := hO
    omega
  refine Eq.trans (sum_congr rfl fun j hj => ?_) ((released_sum (v.2.1.2.1.values.parts (q.name b)) c
    (Shares.Wire.value a.2 s v.2.1.2.1.values) v.2.1.1.named size (q.slot b) n).trans ?_)
  · have slot : (y j).req.slot = q.slot := by rw [hq j hj]; rfl
    dsimp only
    rw [response_point F F' r (hy j hj) (by simpa [hq j hj, onRun] using hb), ← hq j hj, slot]
  · refine congrArg₂ (fun y z : Fq => y + z) ?_ rfl
    simp only [modq, Held.nonce, join]
    split_ifs <;> rfl
end ExactSeeds.Robust.Join.Proof.TruePoints
