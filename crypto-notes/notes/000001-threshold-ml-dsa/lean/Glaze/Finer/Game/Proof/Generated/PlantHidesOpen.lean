import Glaze.Finer.Game.Proof.Generated.PlantHidesTie
-- A copy of `Glaze.Game.Proof.Generated.PlantHidesOpen` for cells of 11 bits and more signers.
/-! # Hidden seeds and keys: the calls that open a coin or a commitment -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {R : ℕ}
namespace Opening
section Core
variable {C : Finset (Party ρ)} {R₀ : ℕ} {c : Core ρ} {p : Side ρ} {ω : Names ρ} {A : Set (Entries ρ × Slot ρ)} {K : Set (Slot ρ × B32)}
  {v : Entries ρ} {i : Party ρ}
/-- A party that agrees with the others opens its coin. -/
theorem tie_opened (h : Tie C R₀ ω A K c p) (a : Agreed C c v i) {x x' : B32 × SeedList ρ} (e : x'.1 = x.1) :
    Tie C R₀ ω A K { c with opened := update c.opened v (update (c.opened v) i (some x)) }
      { p with opened := update p.opened v (update (p.opened v) i (some x')) } := by
  have g := h.good
  refine ⟨h.tabs.frame rfl (fun _ z b => by cases z <;> exact b) fun z _ o => by cases z <;> exact o,
    ⟨h.holds.mail, h.holds.got, fun w l => ?_, h.holds.seeds⟩,
    ⟨g.tosses, g.owner, g.got, g.mail, fun w l o => ?_, fun w o l hl => ?_, g.hidden, g.pieces, g.noises, g.pairs⟩, h.act, h.asked⟩
  · show (update p.opened v (update (p.opened v) i (some x')) w l).map _ = (update c.opened v (update (c.opened v) i (some x)) w l).map _
    by_cases b : w = v
    · subst b
      by_cases b : l = i
      · subst b; simp only [update_self, Option.map_some, e]
      · simp only [update_self, update_of_ne b, h.holds.opened]
    · simp only [update_of_ne b, h.holds.opened]
  · change update c.opened v (update (c.opened v) i (some x)) w l ≠ none at o
    by_cases b : w = v
    · subst b
      by_cases b : l = i
      · exact b ▸ a
      · exact g.opened w l (by simpa only [update_self, update_of_ne b] using o)
    · exact g.opened w l (by simpa only [update_of_ne b] using o)
  · show update c.opened v (update (c.opened v) i (some x)) w l ≠ none
    have := g.numbered w o l hl
    by_cases b : w = v
    · subst b
      by_cases b : l = i
      · subst b; simp
      · simpa only [update_self, update_of_ne b] using this
    · simpa only [update_of_ne b] using this
/-- The view gets its number. -/
theorem tie_numbered (h : Tie C R₀ ω A K c p) (new : ¬ c.numbered v) (all : ∀ l ∉ C, c.opened v l ≠ none) {N : Entries ρ → Prop}
    (a : ∀ w, N w → w = v ∨ c.numbered w) (b : ∀ w, c.numbered w → N w) (x) :
    Tie C R₀ ω A K { c with coins := update c.coins v x, numbered := N } p := by
  have g := h.good
  have same {w} (r : c.numbered w) : update c.coins v x w = c.coins w := update_of_ne (by rintro rfl; exact new r) ..
  have ripe {w} (r : Ripe c w) : Ripe { c with coins := update c.coins v x, numbered := N } w :=
    let ⟨r, salt, rho, e⟩ := r; ⟨b w r, salt, rho, show c.table (.salt w (update c.coins v x w)) = _ from (same r).symm ▸ e⟩
  refine ⟨h.tabs.frame rfl (fun _ z b => by cases z <;> exact b) fun z _ o => ?_, ⟨h.holds.mail, h.holds.got, h.holds.opened, h.holds.seeds⟩,
    ⟨g.tosses, g.owner, g.got, g.mail, g.opened, fun w o => (a w o).elim (fun e => e ▸ all) (g.numbered w), g.hidden,
      fun w U e => ⟨ripe (g.pieces w U e).1, (g.pieces w U e).2⟩, fun w G e => ⟨ripe (g.noises w G e).1, (g.noises w G e).2⟩,
      fun w l l' e => ripe (g.pairs w l l' e)⟩, h.act, h.asked⟩
  exact Owes.salted (T := c.table) (coins := update c.coins v x) g
    (fun w salt r ⟨rho, e⟩ => ⟨rho, same r.1 ▸ show c.table (.salt w (update c.coins v x w)) = _ from e⟩) (by cases z <;> exact o)
end Core
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {ω : Names Γ.ρ} {A : Set (Entries Γ.ρ × Slot Γ.ρ)}
  {K : Set (Slot Γ.ρ × B32)} {u : Mach Γ R} {p : Side Γ.ρ}
theorem numbering_close (h : Tie C R₀ ω A K (core u) p) (X X' v) :
    Tracks (Close C R₀ ω A K) (numbering C 2 X v (lower u p)) (numbering C 3 X' v u) := by
  have o (l) : (lower u p).opened v l ≠ none ↔ u.opened v l ≠ none := by
    have := congrArg (· = none) (h.holds.opened v l)
    simp only [Option.map_eq_none_iff, eq_iff_iff] at this
    exact not_congr this
  have due : Writing.Due C (lower u p) v ↔ Writing.Due C u v := and_congr_left' (forall₂_congr fun l _ => o l)
  by_cases d : Writing.Due C u v
  · have coins : Writing.coinsOf (lower u p) v = Writing.coinsOf u v := funext fun l => by
      have e := h.holds.opened v l
      have t : (fun c => (lower u p).table (.coin l c) = some (v l).digest) = fun c => u.table (.coin l c) = some (v l).digest :=
        funext fun c => congrArg (· = _) (h.tabs.pub (.coin l c) (not_named rfl))
      change (p.opened v l).map _ = (u.opened v l).map _ at e
      simp only [Writing.coinsOf, t, show (lower u p).opened = p.opened from rfl]
      rcases a : p.opened v l with _ | x <;> rcases b : u.opened v l with _ | y <;> simp_all
    rw [Writing.numbering_three C d, show numbering C 2 X v (lower u p) =
      pure (Writing.counted (lower u p) v ⟨u.count, d.2.2⟩) from dif_pos (due.2 d)]
    refine .pure ⟨p, ?_, tie_numbered h (not_not.2 d.2.1) d.1 (fun w e => ?_) (fun w e => ?_) _⟩
    · simp only [Writing.counted, coins]; rfl
    · by_cases b : w = v
      · exact .inl b
      · exact .inr (show u.number w ≠ none by simpa only [Writing.counted, update_of_ne b] using e)
    · by_cases b : w = v
      · subst b; simp [Writing.counted]
      · simpa only [Writing.counted, update_of_ne b] using show u.number w ≠ none from e
  · rw [Writing.numbering_not C d, Writing.numbering_not C (mt due.1 d)]
    exact .pure ⟨p, rfl, h⟩
theorem before_lower (h : Tie C R₀ ω A K (core u) p) (y) : (lower u p).before C y = lower (u.before C y) p := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> try rfl
  have t (l t x s) : (lower u p).table (.commit l t x s) = u.table (.commit l t x s) := h.tabs.pub _ (not_named rfl)
  simp only [Mach.before, t]; rfl
end Opening
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
open Opening
theorem follows_coin (i run v) : Follows test C n Qr R₀ (.act i run (.coin v)) := by
  rintro R X ω A K _ u ⟨hi, -, -, got, same, -⟩ ⟨p, rfl, h⟩
  have a : Agreed C (core u) v i := by
    obtain ⟨s, e⟩ := Option.ne_none_iff_exists'.1 (got i hi)
    exact ⟨s, e, fun l hl U x y => (same l hl U x y).trans (by rw [e]; rfl)⟩
  simp only [go, show ∀ m : Mach Γ R, m.before C (.act i run (.coin v)) = m from fun _ => rfl,
    Writing.answer_coin test C (show 2 ≤ 2 by norm_num), Writing.answer_coin test C (show 2 ≤ 3 by norm_num)]
  refine Tracks.map (L := Both (Close C R₀ ω A K)) (.seq _ fun c => ?_) fun _ _ e => e
  refine Tracks.map (L := Close C R₀ ω A K) ?_ fun _ _ e => And.intro rfl e
  exact numbering_close (u := Writing.tossed u i run v c) (tie_opened (x := (c, (u.secrets (i, run)).seeds)) (x' := (c, p.seeds (i, run)))
    (h.set (z := .coin i c) (not_named rfl) (.inr trivial) nofun (v i).digest) a rfl) X X v
theorem follows_open (i run t) : Follows test C n Qr R₀ (.act i run (.open t)) := by
  rintro R X ω A K _ u - ⟨p, rfl, h⟩
  simp only [go, before_lower h]
  exact Tracks.seq (sample (Common.unif B32)) fun fresh => .pure ⟨rfl, _, rfl,
    h.set (z := .commit i (t.take 4) (u.secrets (i, run)).part fresh) (not_named rfl) (.inr trivial) nofun (t.step 5 i).digest⟩

end Glaze.Game.Generated.Plant.Hiding
