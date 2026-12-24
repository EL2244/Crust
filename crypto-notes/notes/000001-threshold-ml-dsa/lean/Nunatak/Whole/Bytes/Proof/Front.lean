import Nunatak.Whole.Bytes.Proof.Calls
import Nunatak.Whole.Proof.Guess
import Nunatak.Engine.Proof.Laws.Tools
/-! # The planted key below the layer of the links -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)

/-- The reads of a share or a record in the byte game. -/
def isByteRead : ByteCall G κ L → Bool | .inr (.share ..) | .inr (.batch ..) => true | _ => false
theorem elim_blind {β γ Y : Type} (o : Option β) (a : γ) {f : β → KeyProg G κ Y γ} (h : ∀ b, (f b).Calls isRead 0) :
    (o.elim (pure a) f).Calls isRead 0 := by
  cases o
  exacts [trivial, h _]
theorem foe_blind (n l r i w) (y : Keygen.Wire.LCall G) :
    (Keygen.Wire.foe (κ := κ) (Yb := Raw L) Mac prf c n l r i w y).Calls isRead 0 := by
  cases y
  case heads b =>
    simp only [Keygen.Wire.foe, Keygen.Wire.expected]
    split
    · trivial
    split
    swap
    · trivial
    refine bind0 ?_ fun _ => Prog.Calls.pure _ _
    exact elim_blind _ _ fun _ => Prog.Calls.map (.call_zero rfl 0)
  all_goals trivial
theorem via_foe {β : Type} (p : Keygen.Wire.LProg G L' β) (n l r i w) :
    (p.via (Keygen.Wire.foe (κ := κ) (Yb := Raw L) Mac prf c n l r i w)).Calls isRead 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun y => foe_blind c Mac prf n l r i w y) (.none _ _)
theorem layer_blind (x : ByteCall G κ L) (N) :
    (Keygen.Wire.layer D nm Mac prf c x N).Calls isRead (1 * (isByteRead x).toNat) := by
  rcases x with x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩
  · exact Prog.Calls.map (.call_zero rfl _)
  · exact bind0 (.call_zero rfl 0) fun _ => trivial
  · simp only [Keygen.Wire.layer]
    split
    · trivial
    refine .ite trivial (bind0 ?_ fun _ => bind0 (.call_zero rfl 0) fun o => ?_)
    · unfold Keygen.Wire.input
      exact .ite trivial (bind0 (.call_zero rfl 0) fun _ => bind0 (via_foe ..) fun _ => trivial)
    · cases o
      · trivial
      · exact bind0 (.call_zero rfl 0) fun _ => bind0 (via_foe ..) fun _ => bind0 (Prog.Calls.map fun _ => trivial) fun _ => trivial
  · exact Prog.Calls.map (Prog.Calls.call_one _)
  · exact Prog.Calls.map (Prog.Calls.call_one _)
  · exact Prog.Calls.map (.call_zero rfl _)
theorem front_is (j : ℕ) : Front (X := wired G κ L L') (G := G) (κ := κ) Prod.fst (front c D nm Mac prf expandA j) j := by
  refine ⟨⟨fun i s => ?_, fun i p x s => ?_, fun i s => ?_⟩, fun shut x s => ?_⟩
  iterate 3
    simp only [askRun, askByte, serve_map, serve_call, front, others, if_true, Keygen.Wire.layer, Functor.map_map]
    rfl
  have pass : ∀ x : RunCall G κ L, (∀ k i, x ≠ .inl (.inr (.share k i))) → (∀ k i p y, x ≠ .inl (.inr (.batch k i p y))) →
      ((call (R := RunReply G κ L L') x).serve (front c D nm Mac prf expandA j) s).Calls isRead 0 := fun x a b => by
    rw [serve_call]
    refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (layer_blind c D nm Mac prf) ?_ _)
    refine others_calls c D nm Mac prf expandA j x s.1 (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_
    · intros; exact le_rfl
    · intros; exact le_rfl
    · exact fun _ _ h => absurd h (a _ _)
    · exact fun _ _ _ _ h => absurd h (b _ _ _ _)
    · intros; exact le_rfl
  show ((guard (L' := L') shut x).serve _ s).Calls _ _
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inl.inr.share => trivial
  case inl.inr.batch => trivial
  case inr =>
    simp only [guard]; split
    exacts [trivial, pass _ nofun nofun]
  all_goals exact pass _ nofun nofun
theorem raw_law : (unif (Both L L')).map Prod.fst = unif (Raw L) := Laws.unif_map_fst
/-- **The planted key** for run j. -/
theorem plants [EarlyRule] (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong j) (B : Forger (wired G κ L L') F M (.plain H expandA)) {N : ℕ}
    (hN : B.BatchCalls (Wire.back FAsk.isRead) N) :
    Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c (oneRun c e e' Fw D nm Mac prf expandA H C strong j B)) ≤
      (World.plain H expandA).Pr (aside (fun _ => unif (Wire.Record F M L))
        (Wire.openProg (.plain H expandA) (corrupt c) C Fw strong (bytesAt c D nm Mac prf expandA H j B))) + N / 2 ^ 304 := by
  refine le_of_eq_of_le (congrArg _ ?_) (plants_of c prf H expandA C e e' Fw B (front_is c D nm Mac prf expandA j) strong ([], [])
    raw_law hN)
  rw [Keygen.Wire.toLink, oneRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  rfl
end Nunatak.Whole.Bytes
