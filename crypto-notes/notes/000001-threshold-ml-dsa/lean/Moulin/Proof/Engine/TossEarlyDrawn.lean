import Moulin.Proof.Engine.TossBare
import Moulin.Proof.Engine.TossGain
import Moulin.Proof.Engine.TossTidy
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset Function
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {w w' : World G} {e : Echo} {d : Digest G}
  {cs : List (ℕ × Points G × Coin)} {o : Lot ρ → Option (Val G)}

variable (F ρ s) in
structure Drawn (w : World G) (cs : List (ℕ × Points G × Coin)) (o : Lot ρ → Option (Val G)) : Prop where
  reach : Reach ρ s (real (F := F) ρ s) w
  count : cs.length = w.fours.length
  quiet : ∀ τ ∈ w.tags, ¬ τ.echo.Tossed → τ.coin = none
  tags : ∀ τ ∈ w.tags, τ.Leads → τ.echo.Tossed → ∃ v, o (lot ρ τ.echo τ.dg) = some v ∧ τ.coin = some v.1
  fours : ∀ (d : Digest G) g, w.fours.lookup d.near = some g → w.Held .four d ∧ ∃ v, o (lot ρ .four d) = some v ∧ v.2 = g
  born : ∀ k, (o k).isSome → (∃ τ ∈ w.tags, τ.Leads ∧ τ.echo.Tossed ∧ lot ρ τ.echo τ.dg = k) ∨
    ∃ d : Digest G, (w.fours.lookup d.near).isSome ∧ lot ρ .four d = k
theorem drawn_empty (h : ρ.Ok) : Drawn F ρ s .empty [] fun _ => none :=
  ⟨.empty h, rfl, nofun, nofun, nofun, nofun⟩

theorem Drawn.coin (h : Drawn F ρ s w cs o) (hh : w.Held e d) (he : e.Tossed) :
    ∃ v, o (lot ρ e d) = some v ∧ w.coin e d = v.1 := by
  obtain ⟨j, hj⟩ := exists_head_honest (he.pieces d.1 ▸ hh.2.1)
  have hm := mem_of_head_honest hj
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hh.2.2 j (he.pieces d.1 ▸ hm))
  obtain ⟨h1, rfl, rfl, rfl⟩ := World.tag_some_old (mem_sdiff.1 hm).1 hτ
  obtain ⟨v, hv, hc⟩ := h.tags τ h1 hj he
  exact ⟨v, hv, by rw [World.coin, hj, Option.bind_some, hτ, Option.bind_some, hc, Option.getD_some]⟩
theorem Drawn.coin_quiet (h : Drawn F ρ s w cs o) (he : ¬ e.Tossed) : w.coin e d = (0, 0, 1, 0) := by
  rw [World.coin]
  cases (honest d.1.old).head? with
  | none => rfl
  | some j =>
    rw [Option.bind_some]
    cases ht : w.tag e d j with
    | none => rfl
    | some τ =>
      obtain ⟨h1, -, rfl, -⟩ := World.tag_some ht
      rw [Option.bind_some, h.quiet τ h1 he]; rfl
theorem Early.lot_ne_four {e' : Echo} {d' : Digest G} (he : e'.Tossed) : lot ρ e' d' ≠ lot ρ .four d :=
  fun h => by have h' : e' = .four := congrArg Prod.snd h; rcases he with rfl | rfl | rfl <;> cases h'
theorem Early.mean_onto (o : Lot ρ → Option (Val G)) {k : Lot ρ} (hk : o k = none) (Γ : Lots ρ → ℝ≥0∞) :
    mean (unif (Lots ρ)) (fun T => Γ (onto o T)) =
      mean (unif (Val G)) fun v => mean (unif (Lots ρ)) fun T => Γ (onto (update o k (some v)) T) :=
  (mean_lots_update k _).trans (congrArg _ (funext fun v => congrArg _ (funext fun T => by rw [onto_update hk])))

theorem Early.held_of_tags (hg : ∀ τ ∈ w.tags, τ ∈ w'.tags) (h : w.Held e d) : w'.Held e d :=
  ⟨h.1, h.2.1, fun j hj => let ⟨τ, h1, h2⟩ := World.isSome_tag.1 (h.2.2 j hj); World.isSome_tag.2 ⟨τ, hg τ h1, h2⟩⟩
theorem Drawn.keep (h : Drawn F ρ s w cs o) (hR : Reach ρ s (real (F := F) ρ s) w') (hf : w'.fours = w.fours)
    (hg : ∀ τ ∈ w.tags, τ ∈ w'.tags)
    (ht : ∀ τ ∈ w'.tags, τ ∈ w.tags ∨ (¬ τ.echo.Tossed → τ.coin = none) ∧ ¬ (τ.Leads ∧ τ.echo.Tossed)) :
    Drawn F ρ s w' cs o where
  reach := hR
  count := hf ▸ h.count
  quiet τ hτ := (ht τ hτ).elim (h.quiet τ) (·.1)
  tags τ hτ hl he := (ht τ hτ).elim (fun h' => h.tags τ h' hl he) fun h' => absurd ⟨hl, he⟩ h'.2
  fours d g hd := let ⟨h1, h2⟩ := h.fours d g (hf ▸ hd); ⟨Early.held_of_tags hg h1, h2⟩
  born k hk := (h.born k hk).imp (fun ⟨τ, h1, h2⟩ => ⟨τ, hg τ h1, h2⟩) fun h' => hf ▸ h'
theorem Drawn.birth (h : Drawn F ρ s w cs o) (hR : Reach ρ s (real (F := F) ρ s) w') (hf : w'.fours = w.fours)
    {τ₀ : Tag G} (ht : w'.tags = τ₀ :: w.tags) (hl : τ₀.Leads) (he : τ₀.echo.Tossed) {v : Val G} (hv : τ₀.coin = some v.1)
    (hk : ∀ τ ∈ w.tags, τ.Leads → τ.echo.Tossed → lot ρ τ.echo τ.dg ≠ lot ρ τ₀.echo τ₀.dg) :
    Drawn F ρ s w' cs (update o (lot ρ τ₀.echo τ₀.dg) (some v)) := by
  have hg : ∀ τ ∈ w.tags, τ ∈ w'.tags := fun τ hτ => ht ▸ List.mem_cons_of_mem _ hτ
  refine ⟨hR, hf ▸ h.count, fun τ hτ hn => ?_, fun τ hτ h1 h2 => ?_, fun d g hd => ?_, fun k hs => ?_⟩
  · rcases List.mem_cons.1 (ht ▸ hτ) with rfl | hτ
    exacts [absurd he hn, h.quiet τ hτ hn]
  · rcases List.mem_cons.1 (ht ▸ hτ) with rfl | hτ
    · exact ⟨v, update_self .., hv⟩
    · rw [update_of_ne (hk τ hτ h1 h2)]; exact h.tags τ hτ h1 h2
  · obtain ⟨h1, h2⟩ := h.fours d g (hf ▸ hd)
    exact ⟨Early.held_of_tags hg h1, by rw [update_of_ne (Early.lot_ne_four he).symm]; exact h2⟩
  · by_cases hk' : k = lot ρ τ₀.echo τ₀.dg
    · exact .inl ⟨τ₀, ht ▸ List.mem_cons_self, hl, he, hk'.symm⟩
    · rw [update_of_ne hk'] at hs
      exact (h.born k hs).imp (fun ⟨τ, h1, h2⟩ => ⟨τ, hg τ h1, h2⟩) fun h' => hf ▸ h'
theorem Drawn.unborn (h : Drawn F ρ s w cs o) (he : e.Tossed)
    (hk : ∀ τ ∈ w.tags, τ.Leads → τ.echo.Tossed → lot ρ τ.echo τ.dg ≠ lot ρ e d) : o (lot ρ e d) = none := by
  refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
  rcases h.born _ hs with ⟨τ, h1, h2, h3, h4⟩ | ⟨d', -, h2⟩
  exacts [hk τ h1 h2 h3 h4, Early.lot_ne_four he h2.symm]
theorem Drawn.unborn_four (hG : G.Ok) (h : Drawn F ρ s w cs o) (hh : w.Held .four d) (hn : w.fours.lookup d.near = none) :
    o (lot ρ .four d) = none := by
  refine Option.not_isSome_iff_eq_none.1 fun hs => ?_
  rcases h.born _ hs with ⟨τ, -, -, h3, h4⟩ | ⟨d', h1, h2⟩
  · exact Early.lot_ne_four h3 h4
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h1
    have e : d'.near = d.near := by simpa using (h.reach.tidy.lot_inj hG (h.fours d' g hg).1 hh h2).2
    rw [e, hn] at hg; cases hg
def World.withFour (w : World G) (d : Digest G) (g : Coin) : World G := { w with fours := (d.near, g) :: w.fours }
theorem Early.lookup_withFour (d' : Digest G) (g : Coin) :
    (w.withFour d g).fours.lookup d'.near = if d'.near = d.near then some g else w.fours.lookup d'.near := by
  by_cases h : d'.near = d.near
  · simp [World.withFour, h]
  · rw [if_neg h, World.withFour, List.lookup_cons, beq_false_of_ne h]
theorem Drawn.four (hG : G.Ok) (h : Drawn F ρ s w cs o) (hh : w.Held .four d) (hn : w.fours.lookup d.near = none)
    (v : Val G) (x : ℕ × Points G × Coin) :
    Drawn F ρ s (w.withFour d v.2) (x :: cs) (update o (lot ρ .four d) (some v)) := by
  have hT := h.reach.tidy
  refine ⟨h.reach.step (.four hh.2.1 hh.2.2 ((hT.shows hh).2.2 rfl) (.inr ⟨hn, rfl⟩)), congrArg (· + 1) h.count, h.quiet,
    fun τ hτ h1 h2 => ?_, fun d' g hd => ?_, fun k hs => ?_⟩
  · rw [update_of_ne (Early.lot_ne_four h2)]; exact h.tags τ hτ h1 h2
  · rw [Early.lookup_withFour] at hd
    split at hd
    · next hd' => cases hd; rw [lot_of_near hd']; exact ⟨hT.sane.held_four hh hd'.symm, v, update_self .., rfl⟩
    · next hd' =>
      obtain ⟨h1, h2⟩ := h.fours d' g hd
      exact ⟨h1, by rw [update_of_ne fun hl => hd' (by simpa using (hT.lot_inj hG h1 hh hl).2)]; exact h2⟩
  · by_cases hk : k = lot ρ .four d
    · exact .inr ⟨d, by rw [Early.lookup_withFour, if_pos rfl]; rfl, hk.symm⟩
    · rw [update_of_ne hk] at hs
      refine (h.born k hs).imp id fun ⟨d', h1, h2⟩ => ⟨d', ?_, h2⟩
      rw [Early.lookup_withFour]; split
      exacts [rfl, h1]
end Moulin.Engine
