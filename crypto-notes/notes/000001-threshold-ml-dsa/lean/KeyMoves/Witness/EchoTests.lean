import KeyMoves.Witness.EchoDeal

/-! # Disclosure after the echo of round 6: the coin, the row test, the opened share and the disclosure -/
namespace KeyMoves.Witness.Echo
open Finset Function Common
variable {y : Cast} {t : Pos T₀ → Val T₀} {j l : Role} {r : Run T₀} {st : State T₀} {ts bs}

/-- The adversary knows the tag keys toward its lines, and the run keys of its dealer. -/
def Cast.Known (y : Cast) : Prop := ∀ j ∈ four, (∀ l ∈ [old 4, new 4], knows D₂ [] (y.leaf j l).tagKey = true) ∧ knows D₂ [] (runKey y.leaf y.rid j (old 4)) = true
theorem heard {s x} (kn : y.Known) (f : y.Fresh j r) (hj : j ∈ four) (hl : l ∈ peers j) (log : Logged st ts bs)
    (h : l ∈ four → ∃ xs, (j, x) ∈ xs ∧ y.tags s l r.th xs ⊆ ts) : r.Hears D₂ st s l x := by
  refine f.hears hl ?_
  rcases (by decide : ∀ j ∈ four, ∀ l ∈ peers j, l ∈ four ∨ l ∈ [old 4, new 4]) j hj l hl with a | a
  · obtain ⟨xs, m, sub⟩ := h a
    exact .inr (log.tags _ (sub (List.mem_map_of_mem m)))
  · exact .inl (by rw [State.Knows, log.shown]; exact (kn j hj).1 l a)

def Cast.th₃ (y : Cast) : ℕ := D₂.H (.seals y.th₂ (listed S₃ y.mine))
theorem go_openCoin (kn : y.Known) (hj : j ∈ four) (live : st.Live D₂ (pl j) 0 r) (f : y.Fresh j r) (step : r.step = 4) (th : r.th = y.th₂)
    (seals : j.new → r.seals = [(j.index, y.mine j.index)]) (log : Logged st (four.flatMap y.tags₃) (four.flatMap y.salts)) :
    val t (openCoin D₂ st (pl j) 0 (hashes y.rid)) =
      some (if j.new then [] else [ofCheck r.share], st.putRun (pl j) 0 (some { r with step := 5, seals := listed S₃ y.mine, th := y.th₃ })) := by
  simp only [openCoin, val_bind, f.rows live, step, if_true, Option.bind_some, val_guard, f.sets, val_pure]
  rw [if_pos, Option.bind_some, if_pos, Option.bind_some, f.2.1, th]; · rfl
  · rw [f.2.1]
    cases e : j.new
    · refine (if_neg (by simp)).mpr ⟨fun l hl => ?_, fun z hz => ?_⟩
      · rw [f.others_eq] at hl
        obtain ⟨a, b, c⟩ := (by decide : ∀ j ∈ four, j.new = false → ∀ l ∈ others j, l ∈ peers j ∧ l.new = false ∧ j ∈ others l) j hj e l hl
        refine heard kn f hj a log fun d => ⟨_, List.mem_map_of_mem (f := (·, Entry.empty)) c, fun _ m => List.mem_flatMap.2 ⟨l, d, ?_⟩⟩
        simpa only [Cast.tags₃, b, th, Bool.false_eq_true, if_false] using m
      · obtain ⟨a, b⟩ := mem_listed.1 hz
        obtain ⟨c, d⟩ := (by decide : ∀ j ∈ four, j.new = false → ∀ u ∈ S₃, new u ∈ peers j ∧ j ∈ others (new u)) j hj e _ a
        refine heard kn f hj c log fun g => ⟨_, List.mem_map_of_mem (f := (·, Entry.seals z.2)) d, fun _ m => List.mem_flatMap.2 ⟨_, g, ?_⟩⟩
        rw [th, b] at m; exact m
    · refine (if_pos rfl).mpr ?_
      rw [seals e]
      simpa using mem_listed.2 ⟨(by decide : ∀ j ∈ four, j.index ∈ S₃) j hj, rfl⟩
  · intro z hz w hw s hs
    obtain ⟨a, b⟩ := mem_listed.1 hz
    obtain ⟨c, d⟩ := mem_listed.1 (b ▸ hw)
    by_cases e : z.1 = 4
    · simp [d, hashes, e] at hs
    · simp only [d, hashes, if_neg e, Option.mem_def, Option.some.injEq] at hs
      exact log.salts (List.mem_flatMap.2 ⟨new z.1, (by decide : ∀ u ∈ S₃, u ≠ 4 → new u ∈ four) _ a e, hs ▸ List.mem_map_of_mem (mem_rising.2 c)⟩)

theorem go_combine {c : List F} (live : st.Live D₂ (pl j) 0 r) (f : y.Fresh j r) (step : r.step = 5) (len : c.length = 2)
    (fit : j.new = false → poly c (rings.pt j.index) = r.share) :
    val t (combine D₂ st (pl j) 0 c) = some (((if j.new then r.row else [r.mask]).map (rings.Comb (c.headD 0))).map ofCheck,
      st.putRun (pl j) 0 (some { r with step := 6, coin := c.headD 0, th := D₂.H (.coins r.th c) })) := by
  simp only [combine, val_bind, f.rows live, step, if_true, Option.bind_some, val_guard, val_pure]
  rw [if_pos ⟨len, f.2.1 ▸ fit⟩, f.2.1]; rfl

theorem go_commit {c : List F} {row : ℕ → List F} (hj : j ∈ four) (live : st.Live D₂ (pl j) 0 r) (f : y.Fresh j r) (step : r.step = 6)
    (all : c.length = 2 ∧ (∀ j ∈ S₃, (row j).length = 2) ∧ (∀ j ∈ S₃, ∀ u ∈ S₃, poly (row j) (rings.pt u) = poly (row u) (rings.pt j)) ∧
      rings.through (least 2 S₃) (fun j => (row j).headD 0) 0 = c.headD 0)
    (own : if j.new then row j.index = r.row.map (rings.Comb r.coin) else poly c (rings.pt j.index) = rings.Comb r.coin r.mask) :
    ∃ st' r', val t (commit D₂ st (pl j) 0 c row) = some ([], st') ∧
      Moved st j r' (y.tags 6 j (D₂.H (.combs r.th c (listed S₃ row))) ((others j).map (·, .empty))) [] st' ∧
      y.Fresh j r' ∧ r'.step = 7 ∧ r'.th = D₂.H (.combs r.th c (listed S₃ row)) ∧ r'.mask = r.mask := by
  simp only [commit, val_bind, f.rows live, step, if_true, Option.bind_some, val_guard, val_pure, f.sets]
  rw [if_pos (by exact all), Option.bind_some, if_pos (by rw [f.2.1]; exact own), Option.bind_some]
  exact ⟨_, _, rfl, ⟨rfl, congrArg (st.logs.tags ++ List.map _ ·) (Cast.Fresh.tags_others (y := y) (by exact f) hj 6 _), by simp, rfl⟩, f, rfl, rfl, rfl⟩

theorem go_openShare {th} (kn : y.Known) (live : st.Live D₂ 1 0 r) (f : y.Fresh (old 1) r) (step : r.step = 7) (e : r.th = th)
    (log : Logged st (four.flatMap fun j => y.tags 6 j th ((others j).map (·, .empty))) bs) :
    ∃ st' r' ts', val t (openShare D₂ st 1 0) = some ([ofVec (y.point (old 1) - r.mask.1)], st') ∧ Moved st (old 1) r' ts' [] st' := by
  simp only [openShare, val_bind, f.rows live, step, if_true, Option.bind_some, val_guard, val_pure, f.sets]
  rw [if_pos, Option.bind_some, f.2.2.2.2.1]
  · exact ⟨_, _, _, rfl, rfl, rfl, by simp, rfl⟩
  refine ⟨by rw [f.2.1]; rfl, fun l hl => ?_⟩
  rw [f.others_eq] at hl
  obtain ⟨a, b⟩ := (by decide : ∀ l ∈ others (old 1) ++ roles ∅ S₃, l ∈ peers (old 1) ∧ old 1 ∈ others l) l hl
  exact heard kn f (by decide) a log fun d => ⟨_, List.mem_map_of_mem (f := (·, Entry.empty)) b, fun _ m => List.mem_flatMap.2 ⟨l, d, e ▸ m⟩⟩

theorem go_disclose (live : st.Live D₂ 2 0 r) (f : y.Fresh (old 2) r) (step : r.step = 7) :
    ∃ st', val t (lateDisclose D₂ st 2 0) = some ([], st') ∧ st'.Knows D₂ (.seed 2 0) := by
  obtain ⟨⟨K, u, a⟩, b⟩ := live
  simp [lateDisclose, State.seat, a.named, a.gone, a.seat, b, step, f.1, f.2.1, plan, old, State.Knows, knows]

end KeyMoves.Witness.Echo
