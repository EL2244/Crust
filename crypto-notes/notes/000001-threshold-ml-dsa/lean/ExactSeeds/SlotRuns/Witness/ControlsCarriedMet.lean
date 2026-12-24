import ExactSeeds.SlotRuns.Witness.ControlsCarriedShift
import ExactSeeds.SlotRuns.Witness.ControlsOpenMet
/-! # The control on the slot of a carried wire at the sizes of the design -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {κ : ℕ} {C : Finset (Fin Γ.N)}

/-- A run of two attempts with no mark on the low part sends Shift on the parts of the nonce. -/
theorem shift_exists {G : Engine Γ} (t₀ : Vec 6 Fq) (u : G.Sight) (two : u.req.attempts.length = 2) (w s) {x : Seat Γ.σ} (hx : x.1 = .kept) :
    Sight.Holds t₀ { u with view := [.tops w, .shifts s, .marks 0], sub := 1 } 0 (.plain .short (.shift x)) := by
  have m : unmarked u.req [0] = [0, 1] := by simp [unmarked, two, List.range_succ]
  refine ⟨⟨by simp [two], fun φ e => ?_⟩, .inr rfl, true, by simp only [Sight.step, step, m]; rfl, by simp [OnSide, hx]⟩
  obtain rfl : (0 : ℕ → PerSlot (ZMod 2)) = φ := by simpa using e
  rfl
/-- With no mark at all it sends the Verdict of check 1 on the first attempt. -/
theorem several_exists {G : Engine Γ} (t₀ : Vec 6 Fq) (u : G.Sight) (two : u.req.attempts.length = 2) (gate : u.req.gates ≠ []) (w s s') :
    Sight.check t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .tick] } = some (.first, 0) := by
  have m : unmarked u.req [0, 0] = [0, 1] := by simp [unmarked, two, List.range_succ]
  have e : Sight.step t₀ { u with view := [.tops w, .shifts s, .marks 0, .shifts s', .marks 0, .tick] } = .verdict .first 0 0 := by
    simp only [Sight.step, step, m, Profile.short, two]
    exact (if_neg (by simpa using gate)).trans (by simp)
  simp only [Sight.check, e]

/-- **A false Shift opens and passes at the sizes of the design.** Take a valid profile whose checks do not fold, with `f ≥ 1`, and an engine at
the sizes of the design that meets all premises. Let the parties take their points of another slot for the mask `ζ` of a test slot of the kept
part. For all values, streams and errors `δ` there is a named point of a member of `C⁺` under which the messages at Shift on one view sum to the
true reply plus `δ`, and on a view at check 1 whose row of this Shift has the value `-δ` the sums of the parties pass at each online party. -/
theorem misread_met (h : TwoSlots Γ κ C) (fast : Γ.fast = true) (f : 1 ≤ Γ.f) : ∃ (G : Engine Γ) (x : Seat Γ.σ) (s : G.Sl) (a : Fin G.most)
    (l : G.H) (y : G.Seen), Unpacked G κ C ∧ x.1 = .kept ∧ l ∈ G.plus.1 ∧ ∀ A t₀ (d₀ : Dealt G) t (δ : Fp), ∃ p,
    let d := d₀.rename .short (zeta y x) s l p
    (∃ u : G.Sight, #u.req.O = Γ.T ∧ u.Holds t₀ a (.plain .short (.shift x)) ∧
      ∑ j ∈ u.senders t₀ a (.plain .short (.shift x)), (misspoken A t₀ d t u a x s j).1 a (.plain .short (.shift x)) =
        heard A t₀ d t u a (.plain .short (.shift x)) + δ) ∧
    ∃ u : G.Sight, #u.req.O = Γ.T ∧ u.check t₀ = some (.first, a.val) ∧ u.Tests t₀ .short ∧ rowAt A d t (u.seen a) .short (.shift x) = -δ ∧
      ∀ v ∈ u.req.O, ∀ c, u.Tests t₀ c → (∑ j ∈ u.req.O.erase v, (misspoken A t₀ d t u a x s j).2.1 v) c +
        toward A t₀ (misread (zeta (u.seen a) x) s (d.at (some v))) t u v v c = 0 := by
  obtain ⟨G, e⟩ := h.engine
  obtain ⟨n, s, ne⟩ := e.slots h
  obtain ⟨O, hO⟩ := h.online
  obtain ⟨l, hl⟩ := card_pos.1 (f.trans_eq G.plus.2.symm)
  let x : Seat Γ.σ := ⟨.kept, 0, (h.count _).le⟩
  let y : G.Seen := seenOn ⟨shortOn fun _ _ => n, e.admits _⟩ (Classical.arbitrary _)
  have big : 3 * Γ.f < #O := hO ▸ h.valid.fast fast
  refine ⟨G, x, s, ⟨0, e.most ▸ Nat.two_pow_pos 16⟩, l, y, e, rfl, hl, fun A t₀ d₀ t δ => ?_⟩
  obtain ⟨p, hp⟩ := (readAt_any d₀ .short (zeta y x) ne hl).2 (d₀.val .short (zeta y x) + δ : Fp)
  refine ⟨p, ?_⟩
  intro d
  have drifts : drift d y x s = δ := (congrArg (· - _) hp).trans (add_sub_cancel_left ..)
  constructor
  · have q := shift_exists t₀ (sightOn O 2 y) rfl 0 0 (x := x) rfl
    exact ⟨_, hO, q, (misread_shift (a := ⟨0, _⟩) e.fits.engine (fun _ _ => rfl) q (by rw [if_pos fast]; exact big)).trans (congrArg _ drifts)⟩
  · obtain ⟨g, hg⟩ := rows_exist A d t (shiftAt x (-δ)) y e.fits.engine.bits
    have q := several_exists t₀ (sightOn O 2 { y with got := g }) rfl nofun 0 0 0
    refine ⟨_, hO, q, ⟨_, _, q, .shift x, trivial⟩, (hg ..).trans (by rw [shiftAt, Pi.single_eq_same, Pi.single_eq_same]; rfl), fun v hv =>
      misread_passes (a := ⟨0, _⟩) e.fits.engine (fun _ _ => rfl) q (fun _ k => by simpa [fast] using k.1) big (fun c => ?_) hv⟩
    change Rows A d t { y with got := g } _ .first c (shiftAt x (-drift d y x s) c)
    rw [drifts]
    refine ⟨fun z _ => hg c z, fun z k => ?_⟩
    cases c
    exacts [(k trivial).elim, (k trivial).elim, by rw [shiftAt, Pi.single_eq_of_ne (by decide), Pi.zero_apply]]
end ExactSeeds.SlotRuns.Witness
