import Refine.Nunatak.Statement.Joined
import Common.Tools.Law
/-! # The byte game of key generation does not read the entries that joint fixes -/
noncomputable section
namespace Refine.Nunatak.Joined
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
section
variable {G : FieldQ} {κ : Kem} {Yb X : Type} {RX : X → Type} {L : ℕ} [Fintype Yb] [Nonempty Yb]
  (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (c : Party) (expandA : Rho → Mat)
  (φ : Name → (Yb × Wire.Link L) × KRec G → (Yb × Wire.Link L) × KRec G)
variable (h : Spares φ)
include h
theorem bent_answer (m : Mode G κ (Yb × Wire.Link L) X RX) : answer F c (bent φ m) = answer F c m := by
  obtain ⟨k, p, v⟩ := m
  funext r i x T
  cases x
  case derive => cases p <;> simp [answer, bent, bend, pairRec, (h.2 _ _).2]
  case seed => cases v <;> simp [answer, bent, bend, valsRec, (h.2 _ _).2]
  all_goals rfl
theorem bent_linkAt (m : Mode G κ (Yb × Wire.Link L) X RX) : Wire.linkAt F c (bent φ m) = Wire.linkAt F c m := by
  obtain ⟨k, p, v⟩ := m
  funext st q x T
  cases v <;> simp [Wire.linkAt, bent, bend, valsRec, (h.2 _ _).1]
theorem bent_linkHost (m : Mode G κ (Yb × Wire.Link L) X RX) : Wire.linkHost Mac F c (bent φ m) = Wire.linkHost Mac F c m := by
  funext src r i rd j w x T
  cases x <;> simp only [Wire.linkHost, bent_linkAt F c φ h, bent_answer F c φ h]
theorem bent_deliver (m : Mode G κ (Yb × Wire.Link L) X RX) :
    Wire.deliver C nm Mac F c expandA (bent φ m) = Wire.deliver C nm Mac F c expandA m := by
  funext src r i bad honest xs
  have a : runStep F c expandA (bent φ m) = runStep F c expandA m := by
    funext r i e b; simp only [runStep, bent_answer F c φ h]
  simp only [Wire.deliver, Nunatak.Engine.Keygen.Wire.receive, Nunatak.Engine.Keygen.Wire.send, bent_linkHost Mac F c φ h, a]
theorem bent_host (mode : ℕ → Mode G κ (Yb × Wire.Link L) X RX) (src) :
    Wire.host C nm Mac F c expandA (fun k => bent φ (mode k)) src = Wire.host C nm Mac F c expandA mode src := by
  funext x s
  rcases x with x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, y⟩ | ⟨k, i⟩
  · rfl
  · rfl
  · simp only [Wire.host, bent_deliver C nm Mac F c expandA φ h]
  · rfl
  · simp only [Wire.host, host]
    split
    · rfl
    · split
      · rfl
      · split
        · simp only [bent]
          generalize (mode k).vals = v
          cases v <;> simp [bend, valsRec, h.1]
        · rfl
  · rfl
end
theorem fixedUnread : FixedUnread := fun _ _ _ _ _ _ _ _ C nm Mac F c expandA φ h mode src A => by
  simp only [Wire.play, bent_host C nm Mac F c expandA φ h]

end Refine.Nunatak.Joined
