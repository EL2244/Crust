import Rime.Mldsa87.Proof.BoxJoinDraw
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample lawWith_bind lawWith_pure)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)

def acceptedAt (H : Bytes → Out) (k : PK) (mu : Dig) (y : Bytes) : Option Bytes :=
  (Strong.sigDecode y).elim none fun s => let x := mu.bytes ++ w1Encode (w1At k s (sampleInBall (H s.ct)))
    if size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (H x) then some x else none
theorem fixed_accepted {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (H : Bytes → Out)
    (hH : ∀ y, fixed g (hash y) = PMF.pure (H y)) (k : PK) (mu : Dig) (y : Bytes) :
    fixed g (accepted hash k mu y) = PMF.pure (acceptedAt H k mu y) := by
  unfold accepted acceptedAt
  cases Strong.sigDecode y with
  | none => rfl
  | some s =>
    simp only [Option.elim, fixed_bind, hH, PMF.pure_bind]
    rfl

def Dead (s : Front ρ W (Wait ρ W)) : Prop := s.lost = true
theorem dead_ending (g : (z : Sp W) → SV W Cn z) (o : Dig × Bytes) (s : Front ρ W (Wait ρ W)) (d : Dead s) :
    fixed g ((s.ending (fun y => deep (.f y)) o).via route) true = 0 := by
  rw [fixed_route]; unfold Front.ending
  rcases s.img with _ | img
  · show (PMF.pure false) true = 0; simp
  · simp only [Option.elim_some, fixed_map]
    exact Rime.Core.Join.map_none _ fun r => by simp [Dead] at d; simp [d]
theorem common_lost {κ} (x : Call ρ W) (s : Front ρ W κ) : Leaves (fun r => s.lost = true → r.2.lost = true) (common C' x s) := by
  match x with
  | .tries => exact id
  | .deal img =>
    show s.lost = true → (Front.deal C' s img).2.lost = true
    unfold Front.deal; split_ifs <;> exact id
  | .load i E =>
    simp only [common]
    show s.lost = true → (Front.load C' s i E).2.lost = true
    unfold Front.load
    split
    · dsimp only; split_ifs <;> intro h <;> first | exact h | rfl
    · exact id
  | .activate .. => exact id
  | .commit .. | .ask .. | .askOff .. => exact id
  | .f _ | .gm _ | .ct .. | .digits .. | .offset .. => exact Hop.leaves_map _ fun _ => id
theorem stays (g : (z : Sp W) → SV W Cn z) (x : Call ρ W) (s : Front ρ W (Wait ρ W)) (d : Dead s) :
    ∀ r ∈ (fixed g (waiting C' O cellGet x s)).support, Dead r.2 := by
  have d' : s.lost = true := d
  cases x with
  | commit i S =>
    have : s.fresh i S = none := by simp [Front.fresh, d']
    simp only [waiting, this]; intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  | ask n tk mu =>
    have : (s.book.may n tk mu).filter (fun _ => ¬ s.lost) = none := by simp [d']
    simp only [waiting, this]; intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  | askOff n ct c =>
    have : (s.book.mayOff n ct).filter (fun _ => ¬ s.lost) = none := by simp [d']
    simp only [waiting, this]; intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact d
  | _ => exact fun r hr => fixed_leaves g (p := (common C' _ s).via (route (Cn := Cn))) (leaves_via (common_lost C' _ s)) r hr d'
end Rime.Mldsa87.Box.Join
