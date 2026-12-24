import Refine.MoulinMajorityFull.Proof.JoinPointsLocalPieces
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β γ : Type} (X : Tables)

def keyedAt (K : Kem) (y : Landing G) (H : Here G) (l : Line) : Here G × Line :=
  match exec X (Run.prog (lift (if y.n = 0 ∧ H.bare = false then H.keyed K y.x else pure H) : Run G (Here G)) H) l with
  | (.ok (.ok (H', _)), l') => (H', l')
  | _ => (H, l)
def freshKey (l : Line) : Option Bytes :=
  match exec X (query (.fresh 3)).run l with
  | (.ok (.ok (some u)), _) => some (u.read 0 64)
  | _ => none
def tailPts (K : Kem) (y : Landing G) (H : Here G) (l : Line) : List Point :=
  let H' := (keyedAt X K y H l).1
  (if y.n = 0 then namedPts H'.l.task H'.l.party H'.runs H'.keys H'.l.sid else []) ++
  (if y.n = 1 then ditherPts H'.seeds H'.l.dither else []) ++
  (if y.n = 22 ∧ (H'.l.task matches .keygen _) then (freshKey X (keyedAt X K y H l).2).elim [] widePts else [])

theorem pointsIn_ite {c : Prop} [Decidable c] {p q : Prg α} {l : Line} {S : List Point} (hp : c → PointsIn X p.run l S)
    (hq : ¬ c → PointsIn X q.run l S) : PointsIn X (if c then p else q).run l S := by
  split_ifs with h
  exacts [hp h, hq h]

theorem exec_lift_pure (v : α) (H : Here G) (l : Line) :
    exec X (Run.prog (lift (pure v) : Run G α) H) l = (.ok (.ok (v, H)), l) := by
  rw [run_lift]; rfl

theorem pointsIn_get_bind {f : Here G → Run G β} {H : Here G} {l : Line} {S : List Point}
    (h : PointsIn X (Run.prog (f H) H) l S) : PointsIn X (Run.prog (get >>= f) H) l S := h

theorem pointsIn_takeTail (K : Kem) (y : Landing G) (H : Here G) (l : Line) :
    PointsIn X (Run.prog (Here.takeTail K y) H) l (tailPts X K y H l) := by
  unfold Here.takeTail
  apply pointsIn_get_bind
  dsimp only
  refine pointsIn_run_bind X (pointsIn_of_allQ X (allR_lift _ _ ?_) l) fun a H₀ l₀ he => ?_
  · split_ifs
    · exact allQ_keyed H _ K y.x
    · exact allQ_prg_pure _
  have hH₀ := exec_lift_state X _ H H₀ a l l₀ he
  subst hH₀
  have hk : keyedAt X K y H₀ l = (a, l₀) := by simp only [keyedAt, he]
  unfold tailPts
  rw [hk]
  dsimp only
  refine pointsIn_run_bind X (pointsIn_lift X (pointsIn_of_allQ X ?_ l₀)) fun nm H₁ l₁ he1 => ?_
  · by_cases h0 : y.n = 0
    · simp only [h0, if_true]
      exact allQ_within_mono (fun z hz => by simp [hz]) (allQ_named a)
    · simp only [h0, if_false]
      exact allQ_prg_pure _
  have hH₁ := exec_lift_state X _ H₀ H₁ nm l₀ l₁ he1
  subst hH₁
  refine pointsIn_run_bind X (pointsIn_lift X (pointsIn_of_allQ X ?_ l₁)) fun d H₂ l₂ he2 => ?_
  · by_cases h1 : y.n = 1
    · simp only [h1, if_true]
      exact allQ_within_mono (fun z hz => by simp [hz]) (allQ_dithers a _)
    · simp only [h1, if_false]
      exact allQ_prg_pure _
  have hH₂ := exec_lift_state X _ H₁ H₂ d l₁ l₂ he2
  subst hH₂
  refine pointsIn_run_bind X (pointsIn_lift X ?_) fun wd H₃ l₃ he3 => ?_
  · by_cases hw : y.n = 22 ∧ (a.l.task matches .keygen _)
    · rw [if_pos hw]
      refine pointsIn_ite X (fun hc => ?_) (fun hc => absurd hw hc)
      have h0 : ¬ y.n = 0 := by omega
      have h1 : ¬ y.n = 1 := by omega
      rw [if_neg h0, exec_lift_pure] at he1
      rw [if_neg h1, exec_lift_pure] at he2
      obtain ⟨-, rfl⟩ := Prod.mk.inj he1
      obtain ⟨-, rfl⟩ := Prod.mk.inj he2
      refine pointsIn_prg_bind X (pointsIn_of_allQ X (allQ_query (.fresh _) trivial) _) fun o l' heo => ?_
      rcases o with _ | u
      · exact pointsIn_of_allQ X (allQ_halt _) _
      · refine pointsIn_prg_bind X (pointsIn_of_allQ X (allQ_query (.filled _) trivial) _) fun s l'' _ => ?_
        refine pointsIn_ite X (fun _ => ?_) (fun _ => pointsIn_of_allQ X (allQ_halt _) _)
        refine pointsIn_of_allQ X (allQ_prg_map _ (allQ_each _ _ fun j => allQ_gAt_in _ _ _ ?_)) _
        have hf : freshKey X l₀ = some (u.read 0 64) := by simp only [freshKey, heo]
        rw [hf]
        simp only [Option.elim, widePts, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨j.val, j.2, rfl⟩
    · rw [if_neg hw]
      exact pointsIn_ite X (fun hc => absurd hc hw) (fun _ => pointsIn_of_allQ X (allQ_prg_pure _) _)
  · refine pointsIn_of_allQ X ?_ l₃
    exact allR_set_bind _ _ _ (allR_pure _ _)
end Refine.MoulinMajorityFull
