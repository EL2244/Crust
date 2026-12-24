import Nunatak.Engine.Keygen.Proof.Control
import Nunatak.Engine.Keygen.Proof.Sound.Count
import Nunatak.Engine.Keygen.Proof.Wire.Read
import Nunatak.Engine.Keygen.Witness.Opening
/-! # The control meets the counts, and the ideal game completes

The control of `Statement.Game` starts one run and makes 20 deliveries and at most 2,000 calls of the oracles. So the premises of
`Realizes` on counts can be met by an adversary that sees key generation complete, and the ideal game completes for it too, up
to the bound of `Realizes`: the simulator does not win by refusing to let the honest parties keep their shares. The file also
shows that `Wire.RealizesRead` gives `Wire.Realizes` back, and that the premises of `FalseRho` can be met. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Witness
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {Yb α β : Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)
  (expandA : Rho → Mat)

section Counts
variable {o : Call G κ ⊕ Ask G κ Yb → Bool} {e f a : ℕ} (he : ∀ x, (o (.inl x)).toNat ≤ e)
  (hf : ∀ k i b h, (o (.inr (.deliver k i b h))).toNat ≤ f) (hs : ∀ k i, o (.inr (.share k i)) = false)
  (ha : ∀ ρ, (o (.inr (.start ρ))).toNat ≤ a)
omit [Fintype Yb] [Nonempty Yb]
include he hf
theorem round_calls (coins : Party → κ.Coins) (s) : (controlRound F c expandA coins s).Calls o (2 * f + 200 * e) := by
  obtain ⟨st, mine, theirs⟩ := s
  have own (x : PCall G κ) : (ownAnswer F coins x).Calls o (e * (Sound.isOracle x).toNat) := by
    cases x with
    | oracle x => exact (Prog.Calls.call _).mono (by simpa [Sound.isOracle] using he x)
    | _ => trivial
  unfold controlRound
  refine .bind_le ((Prog.Calls.call _).mono (hf ..)) (b := f + 200 * e) (fun _ => .bind_le ((Prog.Calls.call _).mono (hf ..))
    (b := 200 * e) (fun _ => .ite trivial (.bind_le (Prog.Calls.via own (Sound.step_calls ..)) (b := 0) (fun r => ?_) (by omega)))
    le_rfl) (by omega)
  cases r <;> trivial
include hs ha
theorem control_calls (roles : Roles) : (control (κ := κ) F c expandA roles).Calls o (a + 10 * (2 * f + 200 * e)) := by
  have fold (coins : Party → κ.Coins) (l : List ℕ) (s) :
      (l.foldlM (fun s _ => controlRound F c expandA coins s) s).Calls o (l.length * (2 * f + 200 * e)) := by
    induction l generalizing s with
    | nil => trivial
    | cons x l ih =>
      rw [List.foldlM_cons]
      exact .bind_le (round_calls F c expandA he hf coins s) (fun _ => ih _) (by rw [List.length_cons]; exact le_of_eq (by ring))
  unfold control
  exact .sample_bind fun _ => .sample_bind fun _ => .bind_le ((Prog.Calls.call _).mono (ha _)) (b := 10 * (2 * f + 200 * e))
    (fun _ => .bind_le (fold ..) (b := 0) (fun _ => .bind_le (.call_zero (hs ..) 0) (b := 0)
      (fun _ => .bind_le (.call_zero (hs ..) 0) (b := 0) (fun _ => trivial) le_rfl) le_rfl) (by simp)) le_rfl
end Counts

/-- **The ideal game completes.** The control starts one run and makes at most 20 deliveries and 2,000 calls. In the ideal game it
sees three shares that agree on a key, but for four times ML-KEM's rate of failure and the other terms of `Realizes` at these
counts. -/
def IdealCompletes : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (expandA : Rho → Mat)
    (c : Party) (roles : Roles), 2 ^ 16 < Fintype.card G.E →
    let A := control (κ := κ) F c expandA roles
    A.Calls (fun x => x matches .inr (.start _)) 1 ∧ A.Calls (fun x => x matches .inr (.deliver ..)) 20 ∧
      A.Calls Sum.isLeft 2000 ∧
      1 - 4 * κ.fails - |κ.drawn.cca .closed (toCca F c expandA A 0)| -
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared F c expandA A)| -
        |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair F c expandA A)| - slack G 1 20 2000 ≤
        idealPr F c expandA A
theorem idealCompletes_of (hr : Realizes) : IdealCompletes := by
  intro G κ Yb _ _ F expandA c roles hG A
  have n : A.Calls (fun x => x matches .inr (.start _)) 1 := control_calls F c expandA (e := 0) (f := 0) (a := 1)
    (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ => le_rfl) roles
  have d : A.Calls (fun x => x matches .inr (.deliver ..)) 20 := control_calls F c expandA (e := 0) (f := 1) (a := 0)
    (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ => le_rfl) roles
  have q : A.Calls Sum.isLeft 2000 := control_calls F c expandA (e := 1) (f := 0) (a := 0)
    (fun _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ => rfl) (fun _ => le_rfl) roles
  refine ⟨n, d, q, ?_⟩
  have x := hr G κ Yb F expandA c A 1 20 2000 hG n d q
  have y := controlWins G κ Yb F expandA c roles
  simp only [sum_range_one] at x
  have := (abs_le.1 x).2
  linarith

omit [Fintype Yb] [Nonempty Yb] in
theorem through_id (B : Wire.Adversary G κ Yb) : Wire.through id B = B := by
  unfold Wire.through
  refine Eq.trans (congrArg (fun h => Prog.via h B) (funext ?_)) (via_self B)
  rintro (x | ρ | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩)
  all_goals first | rfl | skip
  show Prog.ask _ _ = Prog.ask _ _
  congr 1; funext o; cases o <;> rfl
/-- **The two forms on bytes are equivalent**: with the identity as the reader, `RealizesRead` is `Realizes`. -/
theorem read_iff : Wire.RealizesRead ↔ Wire.Realizes := by
  refine ⟨fun h G κ Yb _ _ L C nm Mac F expandA c B n d q hE hn hd hq => ?_, Wire.read_of⟩
  have := h G κ Yb Yb id L C nm Mac F expandA c B n d q hE hn hd hq
  rwa [show Wire.readBy id F = F from rfl, through_id] at this
omit [Fintype Yb] [Nonempty Yb] in
/-- **The premises of `FalseRho` can be met** in every setup, role and round. -/
theorem falseRho_met (w : Honest.Setup G κ Yb) (b : Role) (n : ℕ) (J : List Role) :
    ∃ st v, Honest.Knows w st b n J ∧ v ≠ (w.recAt (w.roles b)).rho := by
  obtain ⟨v, hv⟩ := exists_ne (w.recAt (w.roles b)).rho
  refine ⟨{ (PState.init (w.roles b) w.roles 0 : PState G κ) with
      sid := w.sid, keys := w.key, got := fun r j => w.body r (w.roles.symm j) b }, v,
    ⟨rfl, rfl, rfl, fun _ _ => rfl, fun r a x _ h => ?_⟩, hv⟩
  simpa using h

end Nunatak.Engine.Keygen.Witness
