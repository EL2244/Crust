import Refine.MoulinMajorityFull.Proof.LocalFlowNs
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β γ : Type} (X : Tables)

def PointsIn (q : Prog Query Query.Ans α) (l : Line) (pts : List Point) : Prop :=
  ∀ z ∈ pointsAsked X q l, Risky z → z ∈ pts

theorem pointsIn_nil {q : Prog Query Query.Ans α} {l : Line} (h : pointsAsked X q l = []) (pts : List Point) :
    PointsIn X q l pts := by
  intro z hz; rw [h] at hz; exact absurd hz (List.not_mem_nil)

theorem pointsAsked_pure {a : α} (l : Line) : pointsAsked X (pure a : Prog Query Query.Ans α) l = [] := rfl

theorem pointsAsked_run_bind (x : Run G α) (f : α → Run G β) (H : Here G) (l : Line) :
    pointsAsked X (Run.prog (x >>= f) H) l = pointsAsked X (Run.prog x H) l ++ match exec X (Run.prog x H) l with
      | (.ok (.ok (a, H')), l') => pointsAsked X (Run.prog (f a) H') l' | _ => [] := by
  simp only [Run.prog, StateT.run_bind]
  rw [pointsAsked_prg_bind]
  rcases exec X (x.run H).run l with ⟨(e | ⟨a, H'⟩) | _ | _, l'⟩ <;> rfl

theorem ended_points (lock : Bool) (H : Here G) (L : Line) :
    pointsAsked X (Run.prog (Here.ended lock : Run G γ) H) L = [] := by
  unfold Here.ended
  rw [pointsAsked_run_bind, run_get, pointsAsked_pure, exec_pure, List.nil_append]
  dsimp only
  split_ifs
  · rw [pointsAsked_run_bind, run_lift]
    simp [halt, query, lift]
    exact ⟨rfl, rfl⟩
  · simp [run_lift, halt]
    rfl
theorem pointsAsked_run_bind_halts (x : Run G α) (f : α → Run G β) (H : Here G) (l : Line)
    (hx : ∀ v l', exec X (Run.prog x H) l ≠ (.ok (.ok v), l')) :
    pointsAsked X (Run.prog (x >>= f) H) l = pointsAsked X (Run.prog x H) l := by
  rw [pointsAsked_run_bind]
  rcases he : exec X (Run.prog x H) l with ⟨(e | ⟨a, H'⟩) | _ | _, l'⟩
  · simp
  · exact absurd he (hx _ _)
  · simp
  · simp

theorem stop_points (K : Kem) {p : Paused G β} {kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)} {lock : Bool}
    {rest : Last (PrepResult G) → Run G β} (hE : p.Early K kf lock rest) (L : Line) (pts : List Point) :
    PointsIn X (p.prog none) L pts := by
  apply pointsIn_nil
  have e : p.prog none = Run.prog ((Here.ended lock >>= Here.onward (fun r l => early K (kf r l))) >>= rest) p.H := by
    unfold Paused.prog; rw [hE]; rfl
  rw [e, pointsAsked_run_bind_halts, pointsAsked_run_bind_halts, ended_points]
  · exact fun v l' => ended_exec X lock p.H L l' v
  · intro v l' h
    rw [exec_run_bind] at h
    rcases he : exec X (Run.prog (Here.ended lock : Run G (Last (Broadcast G × (Party G → Vals)))) p.H) L with
      ⟨(e | ⟨a, H'⟩) | _ | _, l''⟩ <;> rw [he] at h
    · cases h
    · exact ended_exec X lock p.H L l'' (a, H') he
    · cases h
    · cases h
end Refine.MoulinMajorityFull
