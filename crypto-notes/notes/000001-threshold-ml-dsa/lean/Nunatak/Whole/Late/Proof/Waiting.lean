import Nunatak.Whole.Late.Proof.Hosts
/-! # The reduction for one instance: its invariant, and draws made first -/
noncomputable section
namespace Nunatak.Whole.Late.Steps
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)
open Nunatak.Engine.Keygen.Bind (put)
variable (j : ℕ) (spare : Keygen.Run G κ (Both L L'))
theorem waits_next (w : Draws κ) (x) {t : Waiting G κ L L'} (h : Waits c k w t) :
    Leaves (fun y => Waits c k w y.2) (waitingOn c D nm Mac prf expandA dg pk j spare (plant c (pairAt c k) w) x t) := by
  rcases t with s | ⟨k', u⟩
  swap
  · exact leaves_map _ (leaves_all (fun _ => nofun) _)
  obtain ⟨l, i⟩ := h s rfl
  simp only [waitingOn]
  split
  · refine leaves_map _ (leaves_mono (Keygen.Bind.leaves_and (l.next D nm Mac prf expandA dg x)
      (Keygen.Bind.host_next c D nm Mac prf expandA dg (W := fun _ => True) (leaves_all (fun _ => trivial) _) x)) ?_)
    rintro y ⟨a, b⟩ _ ⟨⟩
    exact ⟨a.1, b.inv i⟩
  · exact leaves_map _ (leaves_all (fun _ => nofun) _)
theorem waiting_congr {new new' : Instances G κ L L' → OProg G κ (Draws κ)} (x) {t : Waiting G κ L L'}
    (e : ∀ s, t = .inl s → Keygen.Bind.isStart x → new s = new' s) :
    waitingOn c D nm Mac prf expandA dg pk j spare new x t = waitingOn c D nm Mac prf expandA dg pk j spare new' x t := by
  rcases t with s | u
  · simp only [waitingOn, Keygen.Bind.host_congr c D nm Mac prf expandA dg x (e s rfl)]
  · rfl
theorem waiting_length (new x) (t : Waiting G κ L L') : Leaves (fun y => ∀ s', y.2 = .inl s' → ∃ s, t = .inl s ∧
    s'.length = s.length + (Keygen.Bind.isStart x).toNat) (waitingOn c D nm Mac prf expandA dg pk j spare new x t) := by
  rcases t with s | ⟨k', u⟩
  swap
  · exact leaves_map _ (leaves_all (fun _ => nofun) _)
  simp only [waitingOn]
  split
  · refine leaves_map _ (leaves_mono (Keygen.Bind.host_length c D nm Mac prf expandA dg new x s) ?_)
    rintro y a _ ⟨⟩
    exact ⟨s, rfl, a⟩
  · exact leaves_map _ (leaves_all (fun _ => nofun) _)
theorem plant_one (f : ℕ → Draws κ → Draws κ) (i : Party) (m : ℕ) (hf : ∀ w v, f m (put i w v) = put i w (f m v))
    (p : Keygen.Bind.Adversary G κ (Raw L) α) :
    (p.serve (waitingOn c D nm Mac prf expandA dg pk j spare fun s => f s.length <$> draws) (.inl [])).Same
      (sample (unif (Draws κ)) >>= fun w => p.serve (waitingOn c D nm Mac prf expandA dg pk j spare fun s =>
        (fun v => if s.length = m then put i w (f s.length v) else f s.length v) <$> draws) (.inl [])) := by
  refine Keygen.Bind.early_run _ (fun t => ∃ s, t = .inl s ∧ s.length ≤ m) (fun x t h => ⟨fun w => ?_, ?_⟩) (fun x t h => ?_) p _
  · exact waiting_congr c D nm Mac prf expandA dg pk j spare x fun s e _ => by
      simp only [if_neg (show s.length ≠ m from fun a => h ⟨s, e, a.le⟩)]
  · refine leaves_mono (waiting_length c D nm Mac prf expandA dg pk j spare _ x t) fun y e ⟨s', a, b⟩ => ?_
    obtain ⟨s, rfl, l⟩ := e s' a
    exact h ⟨s, rfl, by omega⟩
  obtain ⟨s, rfl, -⟩ := h
  by_cases a : Keygen.Bind.isStart x ∧ s.length = m
  swap
  · refine .inl fun w => waiting_congr c D nm Mac prf expandA dg pk j spare x ?_
    rintro _ ⟨⟩ e
    simp only [if_neg (show s.length ≠ m from fun b => a ⟨e, b⟩)]
  obtain ⟨e, rfl⟩ := a
  refine .inr ⟨?_, fun w => leaves_mono (waiting_length c D nm Mac prf expandA dg pk j spare _ x _) fun y h ⟨s', a, b⟩ => ?_⟩
  swap
  · obtain ⟨_, ⟨⟩, l⟩ := h s' a
    rw [e] at l; simp at l; omega
  obtain ⟨ρ, rfl⟩ : ∃ ρ, x = .inr (.start ρ) := by
    rcases x with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases e
  simp only [waitingOn, partner, Keygen.Bind.hostOn, if_true, Functor.map_map, ← hf]
  simp only [map_eq_pure_bind]
  exact (Keygen.Bind.draws_same _).trans ((Keygen.Bind.put_same i _).symm.trans ((Prog.Same.sample_swap _ _ _).trans
    (Prog.Same.right _ fun w => (Keygen.Bind.draws_same _).symm)))
theorem waiting_early (K : Party → ℕ) (p : Keygen.Bind.Adversary G κ (Raw L) α) :
    (p.serve (waitingOn c D nm Mac prf expandA dg pk j spare fun _ => draws) (.inl [])).Same (sample (unif (Draws κ)) >>= fun w =>
      p.serve (waitingOn c D nm Mac prf expandA dg pk j spare (plant c K w)) (.inl [])) := by
  have n : c + 1 ≠ c + 2 := (by decide : ∀ c : Party, c + 1 ≠ c + 2) c
  have a := plant_one c D nm Mac prf expandA dg pk j spare (fun _ v => v) (c + 1) (K (c + 1)) (fun _ _ => rfl) p
  simp only [id_map'] at a
  refine a.trans ((Prog.Same.right _ fun w => (plant_one c D nm Mac prf expandA dg pk j spare
    (fun m v => if m = K (c + 1) then put (c + 1) w v else v) (c + 2) (K (c + 2)) (fun w' v => ?_) p).trans
      (Prog.Same.right _ fun w' => .of_eq ?_)).trans (Keygen.Bind.put_same (c + 2) _))
  · split
    exacts [Keygen.Bind.put_comm n .., rfl]
  refine congrArg (fun new => p.serve (waitingOn c D nm Mac prf expandA dg pk j spare new) (.inl [])) (funext fun s => ?_)
  refine congrArg (· <$> draws) (funext fun v => ?_)
  obtain ⟨n₁, n₂, n₃, -, -, all⟩ := Keygen.Control.parties c
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) ?_)
  iterate 2
    · rcases all j with rfl | rfl | rfl <;> split_ifs <;> simp [Keygen.Bind.planted, put, *, Ne.symm] <;> (intro; omega)
  split_ifs <;> rfl
end Nunatak.Whole.Late.Steps
