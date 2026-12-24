import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Proof.JoinedLink.All
import Nunatak.Whole.Bytes.Kmac.Main
import Nunatak.Whole.Kmac.Main
/-! # The reads of the adversary that tests for a forged MAC -/
noncomputable section
namespace Refine.Nunatak.Joined
open Classical Function Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine _root_.Nunatak.Whole
open _root_.Nunatak.Whole.Kmac (Bytewise handedReads')
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem spotted_reads {F : Field₂} {M : EtaMac} {L : ℕ} {X : _root_.Nunatak.Whole.Runs L} {α : Type} [EarlyRule] (c : Party) (e : B32 ≃ F.E)
    (e' : B32 ≃ M.F) (Fw) (H : Bytes → Out) (expand : Rho → Mat) (C : Nunatak.Engine.Wire.Code F M L) (φ : α → Prop) {o : X.O → Bool}
    (ho : Bytewise X o) (J) (B : Nunatak.Whole.Forger X F M (.plain H expand)) (p : B.σ → Key → BothProg X F M (.plain H expand) α)
    {N : ℕ} (h : ∀ x pk, (p x pk).Calls (Sum.elim (fun _ => false) (Nunatak.Engine.Wire.back FAsk.isRead)) N) :
    (spotted c e e' Fw H expand C φ J B p).Calls o (138 * N + 2) := by
  have z : ∀ {α β : Type} {p : Prog X.O X.RO α} {f : α → Prog X.O X.RO β} {m}, p.Calls o 0 → (∀ a, (f a).Calls o m) →
      (p >>= f).Calls o m := fun hp hf => hp.bind_le hf (by omega)
  refine z (Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (ho.guard ..).map) (.none _ _) _)
    fun ⟨⟨k, x⟩, _⟩ => .ite ?_ trivial
  unfold spot
  refine z (ho.share ..) fun u => z (ho.share ..) fun v => ?_
  rcases u with _ | u <;> rcases v with _ | v
  · trivial
  · trivial
  · trivial
  exact .ite (Prog.Calls.map (handedReads' H expand F M e e' L C Fw c X o α k u v _ N ho.bytes ho.link
    (closed_calls k (o := fun _ => false) (ho.guard _) ((Prog.Calls.none _ 0).of_le (by rintro (_ | _) g <;> exact g)))
    (closed_calls k (o₁ := fun _ => false) (fun _ => .none _ _) (h x u.key)))) trivial
theorem forgedReads : ForgedReads := fun h g B D F e e' c A b j hb => by
  letI := EarlyRule.specified
  have rd (x : A.σ × List Keygen.Game.Note) (key : Key) : (second c D.O.mac (A.rest x.1 key true) x.2 key true).Calls
      (Sum.elim (fun _ => false) (Nunatak.Engine.Wire.back FAsk.isRead)) (3 * b) := by
    rw [second_eq]
    refine calls_second D.O.mac key true _ (Prog.Calls.of_map (f := fun r => (bytes r.1.msg.val, Code.sigOf (bytes r.1.sig.val))) ?_)
    exact Whole.counts_of (k₁ := 0) (k₂ := 1) (k₃ := 1) (k₄ := 1) (k₅ := 1) (k₆ := 1) (k₇ := 1) (k₈ := 0)
      (o := Nunatak.Engine.Wire.back FAsk.isRead)
      (by constructor <;> intros <;> simp [Nunatak.Engine.Wire.back, FAsk.isRead]) (corrupt c) D.O.mac (fun _ => rfl) 3
      (fun | .hash y => by cases y <;> exact le_rfl | .oracle _ => le_rfl | .step _ => le_rfl | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => by simp [Whole.price, Whole.Move.batch])
      (stripped true (A.rest x.1 key true)) (fun _ => calls_strip true (hb x.1 key)) ((), key)
  have := spotted_reads c e e' D.Fw H Keygen.expandA (Engine.Exchange.crateCode h) (·.2.2.notes.forged = true) (X := Runs B)
    (o := (· matches .inl (.inr (.batch ..))))
    ⟨fun shut x => ?_, fun _ _ => .call_zero rfl _, fun _ _ _ _ => .call_one _, fun _ _ => Prog.Calls.map (.call_zero rfl _)⟩
    {j} (toJoined c D.O.mac A) (fun x key => second c D.O.mac (A.rest x.1 key true) x.2 key true) rd
  · unfold forgedRun
    rw [← one_mul (138 * (3 * b) + 2)]
    refine (this.serve (fun x s => Bytes.others_calls c _ _ _ F _ j x s (Bytes.own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _).map
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr => exact .ite trivial (.call_zero rfl _)
    all_goals first | trivial | exact .call_zero rfl _

end Refine.Nunatak.Joined
