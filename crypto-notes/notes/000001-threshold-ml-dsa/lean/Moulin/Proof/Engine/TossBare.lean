import Moulin.Proof.Engine.TossBareCalm
import Moulin.Proof.Engine.TossBareClean
import Moulin.Proof.Engine.TossTidyLot
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G} {x : Move F}
  {e : Echo} {d : Digest G}

theorem World.coin_fix_self (v : Val G) : (w.fix e d v).coin e d =
    ((honest d.1.old).head?.bind (w.tag e d)).elim (0, 0, 1, 0) fun _ => v.1 := by
  unfold World.coin
  cases hh : (honest d.1.old).head? with
  | none => rfl
  | some h =>
    simp only [Option.bind_some, World.tag_fix (mem_sdiff.1 (mem_of_head_honest hh)).1]; cases w.tag e d h <;> simp
theorem World.coin_fix_calm (he : ¬ e.Tossed) (v : Val G) : (w.fix e d (e.part v)).coin e d = (0, 0, 1, 0) := by
  rw [World.coin_fix_self]
  have : (e.part v).1 = (0, 0, 1, 0) := by
    cases e <;> first | rfl | exact absurd (by simp [Echo.Tossed]) he
  cases (honest d.1.old).head?.bind (w.tag e d) <;> simp [this]
theorem World.held_of_shows (hs : w.Shows e d) (he : e ≠ .final) : w.Held e d := ⟨he, hs.1, hs.2.1⟩
theorem lot_of_near {d' : Digest G} (h : d.near = d'.near) : lot ρ e d = lot ρ e d' := by
  simp only [lot, nonced, Digest.fst_of_near h, Digest.nonce_of_near h]
theorem lot_under {e' : Echo} : lot ρ e (d.under e') = lot ρ e d := lot_of_near (d.under_near e')
theorem Echo.Tossed.ne_four (he : e.Tossed) : e ≠ .four := by rcases he with rfl | rfl | rfl <;> nofun
theorem World.Held.tagged_four (hh : w.Held .four d) : w.Tagged .four d := hh.2.2
theorem World.Held.nearTagged_four (hh : w.Held .four d) : w.NearTagged .four d := hh.tagged_four.near
theorem World.Sane.held_four (hs : w.Sane ρ) {d' : Digest G} (hh : w.Held .four d) (h : d.near = d'.near) :
    w.Held .four d' := by
  have h1 := Digest.fst_of_near h
  obtain ⟨i, hi⟩ := hh.2.1
  obtain ⟨τ, hτ, -, -, e1⟩ := World.tag_isSome.1 (hh.2.2 i hi)
  obtain ⟨a, ha, -, e2, -⟩ := hs.tags τ hτ
  have ok : d.1.Ok := Digest.fst_of_near (Digest.near_of_held e1) ▸ e2 ▸ (hs.seat a ha).1
  exact ⟨hh.1, h1 ▸ hh.2.1, (World.tagged_four (h1 ▸ ok)).2 (hh.nearTagged_four.of_near h)⟩
theorem parts_lot (T : Lots ρ) : parts T (lot ρ e d) = e.part (T (lot ρ e d)) := rfl
theorem Echo.Tossed.part {e : Echo} (he : e.Tossed) (v : Val G) : e.part v = (v.1, 0) := by
  rcases he with rfl | rfl | rfl <;> rfl
theorem Ignores.run {k : Got G → Steps G (Kept G)} (h : Ignores fun got => (k got).run) : Ignores k := h
theorem bare_aimed (T : Lots ρ) (x : Move F) :
    ((w.aim x).elim w.bare fun y => w.bare.fix y.1 y.2 (T (lot ρ y.1 y.2))).bare = w.bare := by
  cases w.aim x <;> simp
theorem World.aim_waiting {c : ℕ} {a : Run G} {k} (ha : w.runs[c]? = some a) (hw : a.wait = some (some e, k)) (r held off) :
    w.aim (F := F) (.reply c r held off) = if e = .four ∨ a.party ∈ a.dg.1.old then some (e, a.dg) else none := by
  simp [World.aim, ha, hw]

theorem ideal_eq_clean (hG : G.Ok) (ht : w.Tidy ρ) (T : Lots ρ)
    (h : ∀ y ∈ w.aim x, w.Held y.1 y.2 → (y.1 = .four → w.fours.lookup y.2.near = some (T (lot ρ y.1 y.2)).2) ∧
      (y.1.Tossed → w.coin y.1 y.2 = (T (lot ρ y.1 y.2)).1))
    (h' : ∀ e d, x = .coin e d → ¬ e.Tossed → w.coin e d = (0, 0, 1, 0)) :
    ideal ρ s (parts T) x w.bare = clean ρ s x w := by
  unfold ideal
  rw [World.aim_bare]
  refine clean_congr (bare_aimed _ x) ?_
  cases x with
  | reply c r held off =>
    intro a ha e' k hw hA
    have hb := bare_aimed (w := w) (F := F) (parts T) (.reply c r held off)
    have hc : w.runs[c]? = some a := World.runs_eq hb ▸ ha
    have hA' : w.Admits c a e' r := (World.admits_congr hb).1 hA
    have hmem := List.mem_of_getElem? hc
    obtain ⟨left, -, hW, -, -, -⟩ := ht.waits a hmem e' k hw
    rcases e' with _ | e
    · exact ⟨by simp, .inl (hW.ignores (by simp)).run⟩
    rw [World.aim_waiting hc hw] at h ⊢
    by_cases hu : e = .four ∨ a.party ∈ a.dg.1.old
    · rw [if_pos hu] at h ⊢
      have hh := ht.held hG hmem hw hu (hA'.2 e rfl)
      obtain ⟨h4, h1⟩ := h (e, a.dg) rfl hh
      refine ⟨fun he => ⟨_, ?_, h4 (Option.some.inj he)⟩, ?_⟩
      · cases Option.some.inj he; simp only [Option.elim]; rw [World.lookup_fix]; rfl
      · by_cases hs : e.Tossed
        · refine .inr ?_
          simp only [Option.elim, Option.getD_some]
          rw [(World.held_bare.2 hh).coin_fix hs, parts_lot, hs.part, h1 hs]
        · exact .inl (hW.ignores fun ⟨_, e'', he'', h''⟩ => hs (by cases he''; exact h'')).run
    · rw [if_neg hu]
      refine ⟨fun he => absurd (.inl (Option.some.inj he)) hu, .inl (hW.ignores fun ⟨ho, _⟩ => hu (.inr ho)).run⟩
  | coin e d =>
    intro hS
    have hS' : w.Shows e d := World.shows_bare.1 (World.shows_fix.1 hS)
    simp only [World.aim, Option.elim]
    by_cases hg : e = .final
    · subst hg
      refine ⟨?_, fun h4 => absurd h4 (by simp)⟩
      rw [parts_lot, World.coin_fix_calm (by simp [Echo.Tossed]), h' _ _ rfl (by simp [Echo.Tossed])]
    have hh := World.held_of_shows hS' hg
    obtain ⟨h4, h1⟩ := h (e, d) rfl hh
    refine ⟨?_, fun he => ⟨_, by subst he; rw [World.lookup_fix]; rfl, h4 he⟩⟩
    by_cases hs : e.Tossed
    · rw [(World.held_bare.2 hh).coin_fix hs, parts_lot, hs.part, h1 hs]
    · rw [parts_lot, World.coin_fix_calm hs, h' _ _ rfl hs]
  | base => trivial
  | start => trivial
  | audit => trivial
  | pass => trivial
  | look => trivial
theorem clean_coin (hs : w.Shows e d) {g : Coin} (hg : e = .four → w.fours.lookup d.near = some g) :
    clean (F := F) ρ s (.coin e d) w = pure (some (w.coin e d, if e = .four then g else 0), w.bare) := by
  refine congrArg (_ <$> ·) (if_pos hs) |>.trans ?_
  by_cases he : e = .four
  · rw [if_pos he, if_pos he, World.four_some (hg he)]; rfl
  · rw [if_neg he, if_neg he]; rfl
theorem ideal_coin (ht : w.Tidy ρ) (hh : w.Held e d) (T : Lots ρ) :
    ideal (F := F) ρ s (parts T) (.coin e d) w.bare = pure (some (e.part (T (lot ρ e d))), w.bare) := by
  have hs : (w.bare.fix e d (e.part (T (lot ρ e d)))).Shows e d := by simpa using ht.shows hh
  refine (clean_coin hs (g := (T (lot ρ e d)).2) fun he => by subst he; exact World.lookup_fix).trans ?_
  rw [World.bare_fix, World.bare_bare]
  by_cases he : e = .four
  · subst he
    rw [if_pos rfl, World.coin_fix_calm (by simp [Echo.Tossed])]; rfl
  · have hs' : e.Tossed := by
      cases e <;> first | exact absurd rfl he | exact absurd rfl hh.1 | simp [Echo.Tossed]
    rw [if_neg he, (World.held_bare.2 hh).coin_fix hs', hs'.part]
theorem ideal_look (T : Lots ρ) : ideal (F := F) ρ s T .look w.bare =
    pure (w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), w.bare) := by
  simp only [ideal, clean, World.aim, Option.elim, answer, map_pure, World.bare_bare, World.runs_bare]
theorem calm_ideal (T : Lots ρ) : Calm (ideal ρ s T x w) := by
  unfold ideal clean
  refine Calm.map _ (calm_answer _ fun e d h he => ?_)
  have hy : w.aim x = some (e, d) := by
    rcases hy : w.aim x with _ | y
    · rw [hy, Option.elim_none, hy] at h; exact h
    · rw [hy, Option.elim_some, World.aim_fix, hy] at h; exact h
  subst he
  rw [hy, Option.elim_some, World.lookup_fix]; rfl
end Moulin.Engine
