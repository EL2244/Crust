import MoulinUnaided.Proof.Whole.Crs.Plan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
variable {G : Setup} {β : Type}

def trim (D : Scene G) : Scene G := { D with s := { D.s with W := fun i => if i ∈ D.t.old then D.s.W i else 0 } }
variable (D : Scene G) (j : Party G)
theorem plain_trim : (trim D).plain = D.plain := by
  funext w l
  cases l with
  | ub g =>
    have e : ∑ i ∈ D.t.old, ∑ e, (trim D).s.W i g e * w (.rk i e) = ∑ i ∈ D.t.old, ∑ e, D.s.W i g e * w (.rk i e) :=
      sum_congr rfl fun i hi => by simp only [trim, if_pos hi]
    simp only [Scene.plain, show (trim D).t = D.t from rfl, e]
  | _ => rfl
theorem secret_trim : (trim D).secret = D.secret := by
  funext w s
  cases s <;> first | rfl | simp only [Scene.secret, plain_trim]
theorem map_trim : (trim D).map = D.map := by
  funext w l
  cases l <;> simp only [Scene.map, plain_trim, secret_trim] <;> rfl
theorem err_trim : (trim D).err = D.err := by
  funext γ B z l
  simp only [Scene.err, map_trim]; rfl
theorem answer_trim : (trim D).answer = D.answer := by
  funext γ
  simp only [Scene.answer, err_trim]; rfl
theorem binds_trim : (trim D).Binds = D.Binds := by
  funext P T γ B z
  simp only [Scene.Binds, err_trim]
theorem t18_trim : (trim D).E5 = D.E5 := by
  funext γ
  simp only [Scene.E5, binds_trim, err_trim, answer_trim]; rfl
theorem first_trim (x : FirstDraws G) : (trim D).first x = D.first x := by
  funext f
  unfold Scene.first
  rw [plain_trim]; rfl
theorem fly_trim (n m) : (trim D).exchange j n m = (fun r => (r.1, trim r.2)) <$> D.exchange j n m := by
  simp only [Scene.exchange, map_bind, map_pure]; rfl
theorem products_trim (y pr) : (trim D).products j y pr = (fun r => (r.1, trim r.2)) <$> D.products j y pr := by
  simp only [Scene.products, fly_trim, map_bind, map_pure, bind_map_left]; rfl
theorem shows_trim (σ given) (p : Rounds G β) (h seen) : (trim D).shows j σ given p h seen = D.shows j σ given p h seen := by
  induction p generalizing h seen with
  | done b => rfl
  | step toss say v k ih => simp only [Scene.shows, ih]; rfl
theorem middle_trim (σ given lo r) : (trim D).middle j σ given lo r = (fun r => (r.1, trim r.2)) <$> D.middle j σ given lo r := by
  simp only [Scene.middle, shows_trim, map_bind]
  refine bind_congr fun y => ?_
  obtain ⟨_ | out, h, seen⟩ := y
  · rfl
  · simp only [map_bind, map_pure]; rfl
theorem finish_trim (γ B z pr) : (trim D).finish j γ B z pr = D.finish j γ B z pr := by
  simp only [Scene.finish, binds_trim, fly_trim, bind_map_left, t18_trim]; rfl
theorem front_trim (x m) : (trim D).front j x m = (fun F => { F with D := trim F.D }) <$> D.front j x m := by
  simp only [Scene.front, fly_trim, bind_map_left, map_bind, map_pure, plain_trim]
  refine bind_congr fun r₁ => bind_congr fun ga => bind_congr fun c => bind_congr fun r₂ => bind_congr fun _ =>
    bind_congr fun u => bind_congr fun pm => ?_
  refine (congrArg (· >>= _) (products_trim { r₂.2 with c1 := r₂.1.coin.1 } j _ _)).trans ((bind_map_left ..).trans (bind_congr fun r₃ => ?_))
  exact (congrArg (· >>= _) (middle_trim r₃.2 j _ _ _ _)).trans (bind_map_left ..)
theorem back_trim (F : Front G) (x m mw me c) : Front.back j { F with D := trim F.D } x m mw me c = F.back j x m mw me c := by
  simp only [Front.back, map_trim, fly_trim, bind_map_left, finish_trim]; rfl
theorem member_trim : (trim D).party j = D.party j := by
  funext x
  simp only [Scene.party, first_trim, front_trim, bind_map_left, back_trim]
theorem reads : Reads := fun G F ρ s W j t w h => by
  have e (i) : (scene ρ { s with W := W } t).party i = (scene ρ s t).party i := by
    rw [← member_trim, ← member_trim (scene ρ s t)]
    refine congrArg (Scene.party · i) (congrArg (fun W' => (⟨{ s with W := W' }, t, ρ.lay t, 0, 0, 0, 0⟩ : Scene G)) (funext fun k => ?_))
    show (if k ∈ t.old then W k else 0) = if k ∈ t.old then s.W k else 0
    split_ifs with hk
    exacts [h k hk, rfl]
  simp only [answer, Engine.Shared.real, real, e]
end MoulinUnaided.Whole.CrsLayer
