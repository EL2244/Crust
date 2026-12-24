import Pingo.Game.Inner.Replies.Lift

/-! # Pingo: one allowed call in stages 3 and 4, for plain calls, commitments, gates and padded cells -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {T pick} {x : Inner Γ}
  {s : St Γ} {t : Fips}

/-- Stage 3 on a lifted state moves as stage 4 does, up to `δ`. -/
def Moves (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ) (s : St Γ) (t : Fips) (x : Inner Γ)
    (δ : ℝ≥0∞) : Prop := ∀ G : x.Ans → St Γ → Fips → ℝ≥0∞, (∀ a s t, G a s t ≤ 1) →
  both (fun U V => mean (lawWith fipsRo (stage C key part 3 l x (lift C key l s U V)) t) fun r => G r.1.1 r.1.2 r.2) ≤
    mean (lawWith fipsRo (stage C key part 4 l x s) t) (fun r => both fun U V => G r.1.1 (lift C key (⟨x, r.1.1⟩ :: l) r.1.2 U V) r.2) + δ
theorem both_comm {α : Type} (p : PMF α) (g : Sds Γ → Covers Γ → α → ℝ≥0∞) :
    both (fun U V => mean p (g U V)) = mean p fun a => both fun U V => g U V a := by
  simp only [both]
  rw [mean_comm p]
  exact congrArg _ (funext fun U => mean_comm _ _ _)
theorem moves_of_fill (g : Good C l) (h : l.Allows C T pick x) (hr : ∀ {c j v}, x ≠ .reply c j v) (hg : ∀ {c p j}, .gate c p j ≠ x)
    (hm : ∀ {p b j}, .commit p b j ≠ x) (hc : ∀ {p b k j w}, x ≠ .cells p b k j w)
    (hn : Ends (fun r => Holds x s.toTruth r.2.toTruth) (stage C key part 4 l x s))
    (e : ∀ U V, stage C key part 3 l x (lift C key l s U V) =
      (fun r => (r.1, fill r.2 (sdOf l U (coverOf C l V)) (padOf key l s) (coverOf C l V))) <$> stage C key part 4 l x s) :
    Moves C key part l s t x 0 := fun G _ => by
  simp only [e, mean_lawWith_map, add_zero]
  rw [both_comm]
  refine mean_mono _ fun r hr' => ?_
  simp only [lift_skip g h hr hg hm hc (hn.law t r hr'), le_refl]
theorem moves_plain (g : Good C l) (h : l.Allows C T pick x) (hx : Plain x) : Moves C key part l s t x 0 :=
  moves_of_fill g h (by rintro _ _ _ rfl; exact hx) (by rintro _ _ _ rfl; exact hx) (by rintro _ _ _ rfl; exact hx)
    (by rintro _ _ _ _ _ rfl; exact hx) (stage_holds hx s) fun _ _ => stage_fill _ _ _ hx s

theorem moves_commit (g : Good C l) {pid b j} (h : l.Allows C T pick (.commit pid b j)) :
    Moves C key part l s t (.commit pid b j) 0 := fun G _ => by
  simp only [stage, Nat.reduceLT, if_true, if_false, base, truth, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure, add_zero, both]
  refine le_of_eq ?_
  symm
  rw [mean_cell (pid, b, j)]
  refine congrArg _ (funext fun U => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun V => congrArg _ (funext fun u => ?_))
  have : coverOf C (⟨.commit pid b j, ()⟩ :: l) V = coverOf C l V := by funext ct p j; exact coverOf_other g h nofun nofun
  rw [lift, this, sdOf_commit g h, padOf_skip g (by simp) h (holds_refl (by simp) _)]
  simp only [fill, lift]

theorem moves_gate (g : Good C l) {ct p j} (h : l.Allows C T pick (.gate ct p j)) :
    Moves C key part l s t (.gate ct p j) 0 := fun G _ => by
  have hh : Hides C l ct p j := by
    obtain ⟨y, hy, r⟩ := (g.cons (a := Classical.arbitrary _) h).gate ct p j (has_cons.2 (.inl rfl))
    exact ⟨y, by rwa [Option.mem_def, place_skip _ (by simp) (by simp)] at hy, r⟩
  obtain ⟨⟨pid, b, L⟩, hy, -⟩ := id hh
  have lifted : ∀ a U V, lift C key (⟨.gate ct p j, a⟩ :: l) s U V =
      fill s (sdOf l U fun c p' j' => if (c, p', j') = (ct, p, j) then some a.2 else coverOf C l V c p' j') (padOf key l s)
        fun c p' j' => if (c, p', j') = (ct, p, j) then some a.2 else coverOf C l V c p' j' := fun a U V => by
    rw [lift, coverOf_gate g h, sdOf_skip g h nofun nofun, padOf_skip g (by simp) h (holds_refl (by simp) _)]
  simp only [stage, Nat.reduceLT, if_true, if_false, base, truth, Option.mem_def.1 hy, Option.elim, mean_lawWith_map,
    mean_lawWith_sample_seq, mean_lawWith_sample, add_zero, lifted]
  rw [mean_unif_prod, both_comm]
  refine mean_mono _ fun z _ => le_of_eq ?_
  rw [← both_comm]; simp only [both]
  refine congrArg _ (funext fun U => ?_)
  by_cases r : l.replied ct j = none
  · refine congrArg _ (funext fun V => ?_)
    have : coverOf C l V ct p j = none := by simp [coverOf, got_eq_none.2 h.1, r]
    simp only [covering, lift, fill, this, Option.elim, mean_lawWith_map, mean_lawWith_sample]
    refine congrArg _ (funext fun u => ?_)
    have : sdOf l U (fun c p' j' => if (c, p', j') = (ct, p, j) then some u else coverOf C l V c p' j') = sdOf l U (coverOf C l V) := by
      funext pid b j'
      exact sdOf_congr rfl fun c m p' => if_neg fun e => by cases e; exact m r
    rw [this]
  · have : ∀ V, coverOf C l V ct p j = some (V (ct, j) p) := fun V => by simp [coverOf, got_eq_none.2 h.1, r, hh]
    simp only [covering, lift, fill, this, Option.elim, mean_lawWith_pure]
    rw [mean_cell₂ (ct, j) p]
    simp only [coverOf_update h.1 r hh, update_self]
end Pingo.Game.Replies
