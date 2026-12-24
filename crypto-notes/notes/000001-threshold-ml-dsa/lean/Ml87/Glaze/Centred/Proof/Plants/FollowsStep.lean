import Ml87.Glaze.Centred.Proof.Plants.FollowsRounds
-- A copy of `Glaze.Centred.Proof.Plants.FollowsStep` at the constants of ML-DSA-87.
/-! # One step of a party on both sides -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Serves (Starts)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ}
variable {c : Scene π D R R₀} {O : Openings Γ} {l : Left π D} {T₅ : Tab (Hashes₅ Γ π)} {m : Mach π D R} {t : Safe π Γ R₀ × Outer D R}

/-- The openings after a step. -/
def added (i : Party Γ.ρ) (O : Openings Γ) : Command (types₅ Γ) ⊕ In₅ π Γ → Said₅ π Γ → Openings Γ
  | .inr (.two cms _), .two .. => (i, cms) :: O | _, _ => O
/-- The run as the party keeps it. -/
def Scene.Keeps (c : Scene π D R R₀) (r : Option (Run π Γ.ρ)) : Fact π D R₀ := fun l v t => ∀ r' ∈ r, blank r' = r' ∧ c.Cur r'.cm (stageOf r') (sidOf r') l v t
theorem stable_keeps (r) : Stable (c.Keeps r) := fun _ _ _ _ _ _ h a b d e f g r' k => ⟨(h r' k).1, stable_cur _ _ _ _ _ _ _ _ _ (h r' k).2 a b d e f g⟩
/-- The end of a step. -/
def Scene.Done (c : Scene π D R R₀) (O : Openings Γ) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (k : ℕ) (y : Said₅ π Γ × Option (Run π Γ.ρ) × Folder) : Post π D R R₀ :=
  fun l T₅ v t => c.At (added c.i O x y.1) (c.Keeps y.2.1) l T₅ v t ∧ y.2.2.count ≤ k
theorem quiet_leads {P x f k} (h : c.At O P l T₅ (seen m) t) (le : f.count ≤ k) {Z} : c.Leads (pure (.quiet, none, f)) l T₅ m t (c.Done O x k) Z :=
  .pure ⟨by rw [show added c.i O x .quiet = O by unfold added; split <;> simp_all]; exact h.with nofun, le⟩
theorem forward_leads {r : Run π Γ.ρ} (h : c.At O (c.Keeps (some r)) l T₅ (seen m) t) (f : Folder) (y : In₅ π Γ) :
    c.Leads (forward c.i r f y) l T₅ m t (c.Done O (.inr y) f.count) fun a => R < #(full c.C (added c.i O (.inr y) a.1)) := by
  obtain ⟨r, rfl⟩ : ∃ r₀, blank r₀ = r := ⟨r, (h.fact r rfl).1⟩
  replace h := h.with (h.fact _ rfl).2
  have cur := @stable_cur _ _ D R _ c (blank r).cm
  cases y with
  | two cms parcels =>
    refine .ite (fun e => ?_) fun _ => quiet_leads h le_rfl
    rw [stageOf, sidOf, if_pos e.1, if_pos e.1] at h
    refine (take_leads h e.2 parcels).bind fun ok _ _ _ _ h => .ite (fun a => (ora_leads stable_took (h.with (h.fact a)) _).bind fun sid _ _ _ _ h =>
      (greet_leads h.1 h.2).bind fun same _ _ _ _ h => ?_) fun _ => quiet_leads h le_rfl
    rw [bind_pure_comp]
    exact (coin_leads (r := { blank r with round := 3, cms, sid }) h).map (fun _ _ _ _ _ h => ⟨h.with fun _ e => Option.some.inj e ▸ ⟨rfl, h.fact⟩, le_rfl⟩) fun _ e => e
  | three coins same =>
    refine .ite (fun e => ?_) fun _ => quiet_leads h le_rfl
    rw [show stageOf (blank r) = 3 by simp [stageOf, e], show sidOf (blank r) = some (blank r).sid by simp [sidOf, e]] at h
    refine (Scene.Leads.each (fun j _ _ _ _ h => ora_leads' (cur _ _) h (.coin j (coins j))) h).bind fun d _ _ _ _ h => (meet_leads h same).bind fun ok _ _ _ _ h =>
      .ite (fun a => (ora_leads' (cur _ _) (h.with (h.fact a.2)) _).bind fun ⟨rho, salt⟩ _ _ _ _ h => (ora_leads' (cur _ _) h _).bind fun A _ _ _ _ h =>
      (draw_leads (r := { blank r with round := 4, salt, a := (rho, A) }) h coins).bind fun ok _ _ _ _ h => .ite (fun _ =>
      (commit_leads (r := { blank r with round := 4, salt, a := (rho, A) }) h).bind fun com _ _ _ _ h => (Scene.Leads.each (fun j _ _ _ _ h => .ite
      (fun _ => agree_leads (r := { blank r with round := 4, salt, a := (rho, A) }) h j) fun _ => .pure h) h).bind fun agree _ _ _ _ h =>
      .pure ⟨h.with fun _ e => Option.some.inj e ▸ ⟨rfl, h.fact⟩, le_rfl⟩) fun _ => quiet_leads h le_rfl) fun _ => quiet_leads h le_rfl
  | four coms agree =>
    refine .ite (fun e => ?_) fun _ => quiet_leads h le_rfl
    rw [show stageOf (blank r) = 4 by simp [stageOf, e], show sidOf (blank r) = some (blank r).sid by simp [sidOf, e]] at h
    exact (check_leads h agree).bind fun ok _ _ _ _ h => .ite (fun _ => (open_leads (r := { blank r with round := 5, coms }) h).bind fun op _ _ _ _ h =>
      .pure ⟨h.with fun _ e => Option.some.inj e ▸ ⟨rfl, h.fact⟩, le_rfl⟩) fun _ => quiet_leads h le_rfl
  | five ops =>
    refine .ite (fun e => ?_) fun _ => quiet_leads h le_rfl
    rw [show stageOf (blank r) = 4 by simp [stageOf, e], show sidOf (blank r) = some (blank r).sid by simp [sidOf, e]] at h
    refine (Scene.Leads.each (fun j _ _ _ _ h => ora_leads' (cur _ _) h (.commit (blank r).sid j (ops j))) h).bind fun d _ _ _ _ h => ?_
    split
    · exact (ora_leads' (cur _ _) h _).bind fun lst _ _ _ _ h => (ora_leads' (cur _ _) h _).bind fun kid _ _ _ _ h => (store_leads h _ _ _ _).bind fun _ _ _ _ _ h =>
        (sign_leads (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) h _).bind fun σ _ _ _ _ h => .pure ⟨h.with nofun, le_rfl⟩
    · exact quiet_leads h le_rfl
  | _ => exact quiet_leads h le_rfl
theorem lead_leads {r : Option (Run π Γ.ρ)} (h : c.At O (c.Keeps r) l T₅ (seen m) t) (f : Folder) (x : Command (types₅ Γ) ⊕ In₅ π Γ) (lt : Starts x → f.count < R₀) :
    c.Leads (lead c.i x r f) l T₅ m t (c.Done O x (f.count + if Starts x then 1 else 0)) fun a => R < #(full c.C (added c.i O x a.1)) := by
  refine (describe_leads (stable_keeps r) h).bind fun keys l T₅ m t h => ?_
  have inner (kid y) {x k Z} (e : ∀ o, added c.i O x o = O) : c.Leads (if kid ∈ f.loaded then (fun o => (.inner o, r, f)) <$> act (.session kid y) else pure (.quiet, r, f))
      l T₅ m t (c.Done O x (f.count + k)) Z := .ite (fun _ => (session_leads (stable_keeps r) h kid y).map fun _ _ _ _ _ h => ⟨(e _).symm ▸ h, Nat.le_add_right ..⟩)
    fun _ => .pure ⟨(e _).symm ▸ h, Nat.le_add_right ..⟩
  have next (y k) : c.Leads (r.elim (pure (.quiet, none, f)) (forward c.i · f y)) l T₅ m t (c.Done O (.inr y) (f.count + k))
      fun a => R < #(full c.C (added c.i O (.inr y) a.1)) := by
    cases r
    · exact quiet_leads h (Nat.le_add_right ..)
    · exact Pairs.mono (forward_leads h f y) (fun _ _ e => ⟨e.1, e.2.1, e.2.2.trans (Nat.le_add_right ..)⟩) fun _ e => e
  rcases x with (_ | _ | _ | _ | _) | (_ | _ | _ | _ | ⟨kid, sigs⟩ | _)
  · exact .ite (fun _ => (toss_leads h).bind fun cm _ _ _ _ h => (deal_leads h (lt trivial) keys).map fun _ _ _ _ _ h =>
      ⟨h.with fun _ e => Option.some.inj e ▸ ⟨rfl, h.fact⟩, by simp [Starts]⟩) fun _ => quiet_leads h (Nat.le_add_right ..)
  · exact .pure ⟨h, Nat.le_add_right ..⟩
  · exact inner _ _ fun _ => rfl
  · exact .pure ⟨h, Nat.le_add_right ..⟩
  · exact .pure ⟨h, Nat.le_add_right ..⟩
  iterate 4 exact next _ _
  · show c.Leads ((f.stored kid).elim _ _) _ _ _ _ _ _
    cases f.stored kid
    · exact .pure ⟨h, Nat.le_add_right ..⟩
    · exact (Scene.Leads.each (fun j _ _ _ _ h => verify_leads h j (keys j).1 (text kid j) (sigs j)) h).bind fun ok _ _ _ _ h => .ite
        (fun _ => (load_leads h kid).bind fun _ _ _ _ _ h => .pure ⟨h, Nat.le_add_right ..⟩) fun _ => .pure ⟨h, Nat.le_add_right ..⟩
  · exact inner _ _ fun _ => rfl

end Glaze.Game.Generated.Plants.Follow
