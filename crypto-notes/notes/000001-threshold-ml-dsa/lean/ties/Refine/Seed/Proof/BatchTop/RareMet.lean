import Refine.Seed.Proof.BatchTop.RareCode
import Refine.Seed.Proof.BatchTop.Twins

/-! # A meeting needs two cells with one digest, a cell with the digest zero, or twin parts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Refine.Seed.BatchTop.Proof.Machine (Good Setting good_after fine_of)

instance : Fintype (Cell G) := .ofFinite _

theorem not_meets {T : Posts} {Nm : Names st} {L : List (Cell G)} {vk : Holder → Vk} {y : Y G} {g : Ghost G} {j : F}
    (ok : Ok G) (hit : ¬ Hit 0 (valOf y.2.2.1 T Nm) L) (k : Known y.2.2.1 T Nm L g)
    (gd : Good T Nm y j (g.σ.mem j) (g.trail j)) (live : ¬ Closed vk j g.σ) {c : Slice U8}
    (hc : ∀ a ∈ cells T Nm vk y g (.round j c), a ∈ L)
    (ht : ¬ ∃ p ∈ fresh T Nm vk j (Rust.nats c.val) y g, ∃ p' ∈ fresh T Nm vk j (Rust.nats c.val) y g, p ≠ p' ∧
      cutPart (committee st \ (g.σ.mem j).out).card p = cutPart (committee st \ (g.σ.mem j).out).card p') :
    ¬ Meets T Nm vk j (Rust.nats c.val) y g := by
  obtain ⟨ca, f, -⟩ := fine_of ok gd live c 0
  have ap := apart hit ok hc ht 0 ca
  rintro (a | a | a | ⟨hl, a⟩ | ⟨z, a, b⟩ | a | ⟨-, x, hx, k', u, a, b⟩ | ⟨hl, l, ⟨x, hx, a⟩ | ⟨x, hx, a⟩⟩ | ⟨l, he, ⟨s, a⟩, b⟩)
  · exact a ap.marks
  · exact no_clash f hit rfl hc (clashes_keys f.keys.symm a)
  · exact no_repeat f hit k rfl hc (repeats_keys f.keys.symm a)
  · exact no_mimic f hit k rfl hc hl ap (mimics_keys f.keys.symm a)
  · rcases b with ⟨s, l, x, hx, b⟩ | ⟨m', o, l, b1, b2⟩ | ⟨hl, l, r, b⟩
    · exact ap.came s l x hx z b a
    · exact ap.made m' o l z b1 b2 a
    · exact ap.again hl l r z b a
  · exact ht a
  · exact own_slices hit ok k hc hx a b
  · exact special_slices hit ok k hc gd hl hx a
  · exact junk_held hit ok k hc gd hl hx a
  · exact a.elim (absurd (kept_posts hit ok k hc he b s).1) (absurd (kept_posts hit ok k hc he b s).2)

/-- The cells that the calls cs name on the draw z. -/
def seenOn (z : CDraws G) : List (CCall G) → List (Cell G)
  | [] => []
  | c :: cs => cells z.2.2.1 z.2.2.2 (keysOf G z.2.1) z.1 (gOn z cs) c ++ seenOn z cs

theorem inv_after (hs : SetupOk st) (z : CDraws G) (cs) : Inv (gOn z cs) := by
  induction cs with
  | nil => exact inv_start
  | cons c cs ih => exact inv_moved hs _ c ih

theorem met_known (ok : Ok G) (z : CDraws G) (cs) (h : ¬ Hit 0 (valOf z.1.2.2.1 z.2.2.1 z.2.2.2) (seenOn z cs))
    (ht : ¬ Twinned z cs) : ¬ (gOn z cs).met ∧
      (¬ (gOn z cs).forged → Known z.1.2.2.1 z.2.2.1 z.2.2.2 (seenOn z cs) (gOn z cs)) := by
  induction cs with
  | nil => exact ⟨id, fun _ => ⟨⟨fun _ _ _ => none, nofun, nofun⟩, nofun, nofun⟩⟩
  | cons c cs ih =>
    obtain ⟨m, k⟩ := ih (fun a => h (a.mono fun _ => List.mem_append_right _))
      fun ⟨c', ys, a, b⟩ => ht ⟨c', ys, a.trans (List.suffix_cons ..), b⟩
    have m' : ¬ (gOn z (c :: cs)).met := by
      intro a
      have lift (f : ¬ (gOn z cs).forged) : Known z.1.2.2.1 z.2.2.1 z.2.2.2 (seenOn z (c :: cs)) (gOn z cs) :=
        (k f).same (fun _ => List.mem_append_right _) rfl rfl rfl subset_rfl (fun _ => id) fun _ => .inl
      rw [gOn, gAfter_cons, mNext] at a
      cases c with
      | game d => simp only [moved] at a; split_ifs at a <;> exact m a
      | round j b =>
        have key (live : ¬ Closed (keysOf G z.2.1) j (gOn z cs).σ) : ¬ ((gOn z cs).met ∨ ¬ (gOn z cs).forged ∧
            Meets z.2.2.1 z.2.2.2 (keysOf G z.2.1) j (Rust.nats b.val) z.1 (gOn z cs)) := by
          rintro (a | ⟨f, a⟩)
          · exact m a
          · exact not_meets ok h (lift f) (good_after ok cs m f j) live (fun _ => List.mem_append_left _)
              (fun t => ht ⟨_, cs, List.suffix_rfl, m, f, live, t⟩) a
        by_cases live : Closed (keysOf G z.2.1) j (gOn z cs).σ
        · simp only [moved, outcome, if_pos live] at a
          exact m a
        · simp only [moved] at a
          split at a <;> first | exact m a | exact key live a
      | fix d b =>
        rcases a with a | ⟨f, l, hl, a, b⟩
        · exact m a
        · exact a (fix_signed h ok (lift f) (fun _ => List.mem_append_left _) hl b)
      | _ => exact m a
    refine ⟨m', fun f => ?_⟩
    have f₀ : ¬ (gOn z cs).forged := fun a => f (moved_forged a)
    exact kept_moved ok (k f₀) (inv_after ok.2.1 z cs) (good_after ok cs m f₀) m' f

theorem met_hit (ok : Ok G) (z : CDraws G) (cs) (h : ¬ Hit 0 (valOf z.1.2.2.1 z.2.2.1 z.2.2.2) (seenOn z cs))
    (ht : ¬ Twinned z cs) : ¬ (gOn z cs).met := (met_known ok z cs h ht).1

end Refine.Seed.BatchTop.Proof.Cells
