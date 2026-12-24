import Ml87.Glaze.Moulin.Proof.Engine.RedrawKeepAgree
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawLog
-- A copy of `MoulinUnaided.Proof.Shared.RedrawKeepAgree`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw.Keep
open Classical Finset Moulin.Engine.Redraw Moulin.Engine.Redraw.Keep
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}

variable {w : World G} (h : Reach ρ S (mode (F := F) ρ S π i u false) w)
include h
theorem kept_coin {b : Run G} (hb : b ∈ w.runs) {κ : Kept G} (hκ : b.kept = some κ) (ht : b.dg.1.to.isSome) :
    w.fours.lookup (upto b.dg (before b.dg.1)).near = some κ.h.g := by
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
  obtain ⟨hs, L⟩ := logged h hc
  obtain ⟨y₄, h4, -, -, he, hg, -⟩ := (L.kept κ hκ).2.1 ht
  rw [hg]; exact (L.past _ y₄.1 y₄.2 h4).2.2.2.2 he
theorem kept_ne_nil {a : Run G} (ha : a ∈ w.runs) (hk : a.kept.isSome) : a.dg.2 ≠ [] :=
  List.ne_nil_of_length_pos (by have := h.kept_late (opening_mode false) ha hk; omega)
theorem agreed_of_keeps {a : Run G} (hg : AtGate w i a) (k0 : (past ρ (S a.dg.1) w a).Agrees u u) (k1 : (past ρ (S a.dg.1) w a).Agrees u u') :
    Agreed ρ i u u' w := by
  have ha : a ∈ w.runs := List.mem_of_getElem? hg.1
  obtain ⟨κa, hκa⟩ := Option.isSome_iff_exists.1 hg.2.2.1
  have hh : a.party ∈ a.dg.1.old := by
    have := List.mem_of_mem_head? hg.2.1
    rw [honest, Finset.mem_sort] at this
    exact (mem_sdiff.1 this).1
  have e1 : (past ρ (S a.dg.1) w a).last = κa.h := by rw [past, hκa]; rfl
  have e2 : (past ρ (S a.dg.1) w a).seen = κa.seen := by rw [past, hκa]; rfl
  refine ⟨a, hg.1, hg.2.1, fun j hj => ?_⟩
  obtain ⟨b, hbr, hbs, hbd, hbk⟩ := gate_seat h (hg.2.2.2 j hj)
  have hn := Digest.near_of_held hbd
  have ht := Digest.fst_of_near hn
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hbk
  refine ⟨b, hbr, hbs, hbd, κ, hκ, fun hj' => ?_, fun hl => ?_⟩
  · obtain ⟨r, hr, -⟩ := some_to hj'
    have eg := kept_coin h hbr hκ (by rw [ht, hr]; rfl)
    rw [upto_near hn, ht, kept_coin h ha hκa (by rw [hr]; rfl)] at eg
    rw [← Option.some.inj eg, ← e1]
    exact said_shift (p := past ρ (S a.dg.1) w a) rfl k0 k1 hh hj' (mem_sdiff.1 hj).2
  · have e : b = a := h.sane.eq_of_near hbr ha (hbs.trans (Option.some.inj (hl.symm.trans hg.2.1)))
      (kept_ne_nil h hbr hbk) (Digest.rid_of_near hn)
    subst e
    cases hκ.symm.trans hκa
    exact ⟨static_of_keeps (p := past ρ (S b.dg.1) w b) rfl k0 k1, fun y hy =>
      seen_of_keeps (p := past ρ (S b.dg.1) w b) rfl k0 k1 y (e2 ▸ hy)⟩
theorem not_lost_of_agreed (ha : Agreed ρ i u u' w) : ¬ Lost ρ i u u' w := by
  rintro ⟨c, a₁, hc, hM, hF, -⟩
  obtain ⟨a, hai, -, hall⟩ := ha
  have h1 : a₁ ∈ w.runs := List.mem_of_getElem? hc
  have key (hr : a.dg.rid.near = a₁.dg.rid.near) : False := by
    have ht : a.dg.1 = a₁.dg.1 := Digest.fst_of_near (d := a.dg.rid) (d' := a₁.dg.rid) hr
    obtain ⟨b, hb, hbs, hbd, κ, hκ, hA⟩ := hall a₁.party (by rw [ht]; exact (h.sane.seat a₁ h1).2)
    have e : b = a₁ := h.sane.eq_of_near hb h1 hbs (kept_ne_nil h hb (by rw [hκ]; rfl))
      ((Digest.rid_of_near (Digest.near_of_held hbd)).trans hr)
    subst e
    exact hF κ hκ (ht ▸ hA)
  rcases hM with ⟨rfl, -⟩ | ⟨hu, h2⟩
  · cases Option.some.inj (hc.symm.trans hai)
    exact key rfl
  · obtain ⟨a₂, ha₂, -, hr, -⟩ := under_rid h h1 hu h2
    cases Option.some.inj (ha₂.symm.trans hai)
    exact key hr
theorem agreed_moves {μ : Mode F} {x : Move F} {w' : World G} (hm : Moves ρ S μ x w w') (hp : i ∈ w.passed)
    (ha : Agreed ρ i u u' w) : Agreed ρ i u u' w' := by
  obtain ⟨a, hai, hl, hall⟩ := ha
  have stay {c : ℕ} {b : Run G} (hc : w.runs[c]? = some b) (hk : b.kept.isSome) : w'.runs[c]? = some b := by
    obtain ⟨b', hb', l⟩ := hm.base.grows.runs c b hc
    rw [hb', l.done (h.sane.kept b (List.mem_of_getElem? hc) hk)]
  obtain ⟨a', ha', -, hk⟩ := h.sane.passed i hp
  cases Option.some.inj (ha'.symm.trans hai)
  refine ⟨a, stay hai hk, hl, fun j hj => ?_⟩
  obtain ⟨b, hb, hbs, hbd, κ, hκ, hA⟩ := hall j hj
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hb
  exact ⟨b, List.mem_of_getElem? (stay hc (by rw [hκ]; rfl)), hbs, hbd, κ, hκ, hA⟩
end MoulinUnaided.Engine.Shared.Redraw.Keep
