import LargeTables.Proof.Engine.Swap.Values
import LargeTables.Proof.Engine.Swap.Fixed
import LargeTables.Proof.Engine.Move.Nudge

/-! StepSwap. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting Program Tests
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {z : Pub G} {τ : Log G}

theorem built (P : G.Program) (j : G.H) (d a sl) : Built P j (P.points j d a sl) := fun ρ x => by
  simp only [points]
  split <;> simp_all
namespace Ctx
variable (c : Ctx C C' X η z τ) (r : G.Dg → G.Vals) {ω : Omega G} (sound : Sound C C' false ω τ) (ans : Move.Answered C C' false ω τ)
include c
theorem last_eq {rid j p} (hp : z.past rid j = some p) : z.snap p = z.last rid p.L.prog := by
  obtain ⟨_, _, -, -, -, e⟩ := past_ok c.F hp; simp only [Pub.snap, Pub.last, e]
theorem table_last {S : Snap G} {rid j p} (hp : z.past rid j = some p) (B : S.Before z rid) {l q} (hq : S.runs l = some q) (t : G.Table) :
    S.table C C' t = (z.last rid p.L.prog).table C C' t := by
  obtain ⟨p', hp', -, -, k⟩ := B l q hq
  simp only [Snap.table, k, Pub.snap, Pub.last, c.F.one rid l j p' p hp' hp]
include sound ans in
/-- On a snapshot in which all hold their slices and fit, the last state fits on both sides. -/
theorem settled {S : Snap G} {rid j p} (hp : z.past rid j = some p) (B : S.Before z rid) (fl : Full C S p.L.prog.depth) (fit : S.Fits C C' false ω p.L.prog) :
    (∀ l ∉ C, (z.past rid l).isSome) ∧
    Fit p.L.prog.Checked Cᶜ ((z.last rid p.L.prog).points C C' false ω.1) ((z.last rid p.L.prog).values C C' false ω.1) ∧
    S.Fits C C' true (c.map r ω) p.L.prog := by
  have all (l) (hl : l ∉ C) : (z.past rid l).isSome := by
    obtain ⟨q, hq, -⟩ := fl l hl; obtain ⟨q', h, -⟩ := B l q hq; rw [Option.mem_def.1 h]; rfl
  have fit' : (z.last rid p.L.prog).Fits C C' false ω p.L.prog := fun ρ x a b => by
    obtain ⟨f, hf, e⟩ := fit ρ x a b
    exact ⟨f, hf, fun l hl => (e l hl).trans (by simp only [points_eq c.g c.F hp B fl false ω.1 (mem_compl.1 hl), c.last_eq hp])⟩
  refine ⟨all, Move.checked_fit c.hF c.g c.reach c.good sound ans hp all fit', fits_of c.g c.F hp B fl true _ fun ρ x a b => ?_⟩
  rw [c.last_eq hp]
  have sh := c.shifted r ω.1 hp
  obtain ⟨m, hm⟩ := Ring.fits_iff.1 (fit' ρ x a b)
  have word : (G.kind ρ).Fits univ ((p.L.prog.held x).deg G.f) fun l => p.L.prog.moved (full C C' z rid p.L.prog ((z.last rid p.L.prog).points C C' false ω.1)
      (baseAt C C' z r ω.1 rid p.L.prog) (gap C' z p.L.prog) l) (gap C' z p.L.prog l) ρ x := by
    have w := fun h => ((sh.words.2 ρ).1 x h).1
    cases x with
    | root l | iota l => exact (Ring.Has.zero ..).fits
    | prog x =>
      have := w ⟨a, nofun, nofun⟩
      simp only [Program.slice] at a
      simp only [moved]; split <;> first | exact this | simp_all
    | _ => exact w ⟨a, nofun, nofun⟩
  obtain ⟨m', hm'⟩ := Ring.fits_iff.1 word
  refine ((hm.add (hm'.subset (subset_univ _))).congr (fun l hl => ?_) fun _ => rfl).fits
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (all l (mem_compl.1 hl))
  exact (c.points r ω.1 hp hq ρ x (used_of_slice a)).symm
theorem full_of {j p S m} (h : ⟨.send j p S, m⟩ ∈ τ) (cp : S.Completes C j p) : Full C S p.L.prog.depth := fun l hl => by
  have lv : p.L.levels = p.L.prog.depth + 1 + p.L.prog.height := rfl
  by_cases e : l = j
  · exact ⟨p, e ▸ (c.F.peeks _ h j p S rfl).1, by have := cp.1; omega⟩
  · obtain ⟨q, a, k, -⟩ := cp.2 l hl e; exact ⟨q, a, by omega⟩
include sound ans
theorem send_eq {j p S m} (h : ⟨.send j p S, m⟩ ∈ τ) : wideMessage C C' true (c.map r ω) j p S = wideMessage C C' false ω j p S := by
  obtain ⟨own, B, -⟩ := c.F.peeks _ h j p S rfl
  obtain ⟨p', hp', le, e, -⟩ := B j p own
  replace hp' : z.past p.L.rid j = some p' := hp'
  have lv : p.L.levels = p'.L.levels := by rw [e]; rfl
  have pr : p.L.prog = p'.L.prog := by rw [e]; rfl
  have sh := c.shifted r ω.1 hp'
  by_cases cp : S.Completes C j p
  · have cl := closer_eq c.g c.F c.prior ⟨p, S, m, h, rfl, cp⟩
    have fl := full_of_completes c.F h cp
    rw [lv, pr] at fl
    have fs := pr ▸ c.full_of h cp
    obtain ⟨all, fits, -⟩ := c.settled r sound ans hp' B fs (pr ▸ sound _ h cp)
    have tk : p.L.taken = p'.L.levels + 2 := lv ▸ cp.1
    rw [cl] at sh
    obtain ⟨a, e₁, e₂⟩ := sh.closing hp' fl
    rw [← tk, ← e] at e₁ e₂
    simp only [wideMessage, cp, if_true, c.table_last hp' B own, map, e₁, e₂]
    congr 1; funext ρ
    rw [pr]; split_ifs with hρ
    swap; · rfl
    have g := good_of c.g c.F hp'
    have off (w) : p'.L.prog.widened w p.L.seen p.L.opened (ω.2 p.L.rid) ρ = p'.L.prog.widened w p'.L.seen p'.L.opened (ω.2 p.L.rid) ρ := by
      have sn : p.L.seen = p'.L.seen.take (p'.L.prog.height + 2) := by rw [e, tk]; exact congrArg (List.take · _) (pubs_two _)
      have op : p.L.opened = p'.L.opened := by simp only [Live.opened, sn, pr, List.getElem?_take, Nat.lt_succ_self, if_true]
      have vw := reach_views (P := p'.L.prog) (ρ := ρ) (v := p.L.seen) (v' := p'.L.seen)
        (fun m hm => by rw [sn]; exact List.getElem?_take_of_lt (by have := length_le_height hρ; omega)) w
      simp only [widened, op, vw.1, vw.2.2]
    rw [off, off, values_eq c.g c.F hp' B fs, values_eq c.g c.F hp' B fs, c.last_eq hp', offset_same g (sh.values all) hρ, add_assoc]
    have := c.offset_eq r ω.1 hp' fits fl (tk ▸ le) (ω.2 p.L.rid) hρ
    simp only [] at this
    rw [this]
  · have := sh.message hp' le (fun k ρ hρ => c.open_stays r ω.1 hp' (k ▸ le) hρ j _) (fun k y => ?_) fun _ ρ => (base_rest j ρ).2.2
    · rw [← e] at this
      simp only [wideMessage, cp, if_false, c.table_last hp' B own, map, this]
    · rw [k] at y
      obtain ⟨q, S', m', h', rq, cq⟩ := closer_closes c.g (exists_closer c.hF c.g c.reach c.good hp' y.1)
      rw [← y.2] at h' cq
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem h
      obtain ⟨i', hi', ei'⟩ := List.getElem_of_mem h'
      obtain ⟨own', B', -⟩ := c.F.peeks _ h' j q S' rfl
      obtain ⟨q', hq', -, eq', -⟩ := B' j q own'
      cases hp'.symm.trans (show z.past p.L.rid j = some q' from rq ▸ hq')
      have lq : q.L.levels = p'.L.levels := by rw [eq']; rfl
      have := c.F.once ⟨i, hi⟩ ⟨i', hi'⟩ j p S q S' rq.symm (by rw [k, cq.1, lq]) (.inl ⟨congrArg (·.1) ei, congrArg (·.1) ei'⟩)
      cases this
      cases (congrArg (·.1) ei).symm.trans (congrArg (·.1) ei')
      exact cp cq
omit sound ans in
theorem test_eq {j p S e b} (h : ⟨.test j p S e, b⟩ ∈ τ) :
    Tests (p.as C' true j) (S.table C C' (c.map r ω).1) j e ↔ Tests (p.as C' false j) (S.table C C' ω.1) j e := by
  obtain ⟨own, B, -⟩ := c.F.peeks _ h j p S rfl
  obtain ⟨p', hp', le, e', -⟩ := B j p own
  have := (c.shifted r ω.1 hp').tests hp' le (e' ▸ Move.due_of_test c.reach j p S e b h) fun _ ρ => (base_rest j ρ).2.2
  rw [← e'] at this
  simpa only [c.table_last hp' B own, map] using this
end Ctx
end LargeTables.Engine.Swap
