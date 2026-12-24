import Moulin.Proof.Majority.Roster.FlatPlanWorld
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Sides
open Moulin.Engine.Maj.Sides (renum)
open Classical Finset
variable {G : Setup} {β : Type} {n : ℕ}

@[simp] theorem renum_old (t : Moulin.Engine.Task G) : (renum t n).old = t.old := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem renum_to (t : Moulin.Engine.Task G) : (renum t n).to = t.to := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem renum_new (t : Moulin.Engine.Task G) : (renum t n).new = t.new := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem renum_ok (t : Moulin.Engine.Task G) : (renum t n).Ok ↔ t.Ok := by obtain ⟨_ | _ | _⟩ := t <;> rfl
@[simp] theorem renum_senders (t : Moulin.Engine.Task G) (e : Echo) : e.senders (renum t n) = e.senders t := by cases e <;> simp [Echo.senders]
variable (n) in
def mark (D : Scene G) : Scene G := { D with t := renum D.t n }
variable (D : Scene G) (j : Party G)
theorem old_mark : (mark n D).t.old = D.t.old := renum_old _
theorem new_mark : (mark n D).t.new = D.t.new := renum_new _
theorem to_mark : (mark n D).t.to = D.t.to := renum_to _
theorem count_mark : (mark n D).T = D.T := congrArg card (renum_old _)
theorem has_mark : (mark n D).Has = D.Has := by
  funext i s
  cases s <;> simp only [Scene.Has, old_mark] <;> rfl
theorem entry_mark : (mark n D).entry = D.entry := by
  funext r s i
  simp only [Scene.entry, old_mark]; rfl
theorem proj_mark : (mark n D).proj = D.proj := by
  funext v i r
  simp only [Scene.proj, has_mark, entry_mark]
theorem xi_mark : (mark n D).Ξ = D.Ξ := by
  funext c ym v sk lk
  simp only [Scene.Ξ, has_mark, entry_mark]; rfl
theorem plain_mark : (mark n D).plain = D.plain := by
  funext w l
  cases l <;> simp only [Scene.plain, old_mark] <;> rfl
theorem secret_mark : (mark n D).secret = D.secret := by
  funext w s
  cases s <;> first | rfl | simp only [Scene.secret, plain_mark]
theorem map_mark : (mark n D).map = D.map := by
  funext w l
  cases l <;> simp only [Scene.map, plain_mark, secret_mark, xi_mark] <;> rfl
theorem b_mark : (mark n D).b = D.b := by
  funext w l
  cases l <;> simp only [Scene.b, xi_mark]
theorem err_mark : (mark n D).err = D.err := by
  funext γ B z l
  simp only [Scene.err, map_mark, b_mark]
theorem answer_mark : (mark n D).answer = D.answer := by
  funext γ
  simp only [Scene.answer, err_mark]; rfl
theorem binds_mark : (mark n D).Binds = D.Binds := by
  funext P T γ B z
  simp only [Scene.Binds, err_mark]
theorem t14_mark : (mark n D).E1 = D.E1 := by
  simp only [Scene.E1, count_mark]; rfl
theorem t18_mark : (mark n D).E5 = D.E5 := by
  funext γ
  simp only [Scene.E5, binds_mark, err_mark, answer_mark, count_mark, old_mark]; rfl
theorem t20_mark : (mark n D).E7 = D.E7 := by
  simp only [Scene.E7, count_mark]; rfl
theorem share_mark : (mark n D).share = D.share := by
  funext j σ f
  simp only [Scene.share, old_mark]
theorem seals_mark : (mark n D).dealing = D.dealing := by
  funext j σ lo i
  simp only [Scene.dealing, share_mark, to_mark]; rfl
theorem third_mark : (mark n D).third = D.third := by
  funext j y p
  simp only [Scene.third, count_mark, old_mark]; rfl
theorem held_mark : (mark n D).back = D.back := by
  funext j r x
  simp only [Scene.back, count_mark, old_mark]; rfl
theorem first_mark (x : FirstDraws G) : (mark n D).first x = D.first x := by
  funext f
  unfold Scene.first
  rw [plain_mark]; rfl
theorem fly_mark (k m) : (mark n D).exchange j k m = (fun r => (r.1, mark n r.2)) <$> D.exchange j k m := by
  simp only [Scene.exchange, map_bind, map_pure]; rfl
theorem products_mark (y pr) : (mark n D).products j y pr = (fun r => (r.1, mark n r.2)) <$> D.products j y pr := by
  simp only [Scene.products, fly_mark, map_bind, map_pure, bind_map_left, third_mark, to_mark, count_mark]
theorem shows_mark (σ given) (p : Rounds G β) (h seen) : (mark n D).shows j σ given p h seen = D.shows j σ given p h seen := by
  induction p generalizing h seen with
  | done b => rfl
  | step toss say v k ih => rw [Scene.shows, Scene.shows, share_mark, new_mark]; simp only [ih]
theorem middle_mark (σ given lo r) :
    (mark n D).middle j σ given lo r = (fun r => (r.1, mark n r.2)) <$> D.middle j σ given lo r := by
  simp only [Scene.middle, shows_mark, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨_ | out, h, seen⟩ := y
  · rfl
  · simp only [map_bind, map_pure]; rfl
theorem finish_mark (γ B z pr) : (mark n D).finish j γ B z pr = D.finish j γ B z pr := by
  simp only [Scene.finish, binds_mark, fly_mark, bind_map_left, t18_mark, t20_mark]; rfl
theorem front_mark (x m) : (mark n D).front j x m = (fun F => { F with D := mark n F.D }) <$> D.front j x m := by
  simp only [Scene.front, fly_mark, bind_map_left, map_bind, map_pure, plain_mark, seals_mark, t14_mark]
  refine bind_congr fun r₁ => bind_congr fun ga => bind_congr fun c => bind_congr fun r₂ => bind_congr fun _ =>
    bind_congr fun u => bind_congr fun pm => ?_
  refine (congrArg (· >>= _) (products_mark { r₂.2 with c1 := r₂.1.coin.1 } j _ _)).trans ((bind_map_left ..).trans ?_)
  refine congr (congrArg _ (congrArg (Scene.products _ j _) (congrArg (x.ym + ·)
    (congrFun (proj_mark { r₂.2 with c1 := r₂.1.coin.1 }) _)))) (funext fun r₃ => ?_)
  simp only [held_mark]
  exact (congrArg (· >>= _) (middle_mark r₃.2 j _ _ _ _)).trans (bind_map_left ..)
theorem back_mark (F : Front G) (x m mw me c) : Front.back j { F with D := mark n F.D } x m mw me c = F.back j x m mw me c := by
  simp only [Front.back, map_mark, fly_mark, bind_map_left, finish_mark, xi_mark]; rfl
theorem member_mark : (mark n D).party j = D.party j := by
  funext x
  simp only [Scene.party, first_mark, front_mark, bind_map_left, back_mark]
theorem scene_renum (ρ : Rules G) (hρ : ∀ y n, ρ.lay (renum y n) = ρ.lay y) (S : Crs G) (t : Moulin.Engine.Task G) :
    scene ρ S (renum t n) = mark n (scene ρ S t) := by simp only [scene, mark, hρ]
end MoulinUnaided.Engine.Shared.Sides
