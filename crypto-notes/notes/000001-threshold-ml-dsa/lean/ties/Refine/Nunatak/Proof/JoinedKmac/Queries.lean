import Refine.Nunatak.Statement.JoinedReads
import Refine.Nunatak.Proof.JoinedKmac.Reads
import Refine.Nunatak.Proof.JoinedBound.All
import Nunatak.Whole.Late.Main
/-! # The queries of the solvers at both adversaries -/
noncomputable section
namespace Refine.Nunatak.Joined
open Classical Function Common Common.Channels Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine _root_.Nunatak.Whole
open _root_.Nunatak.Whole.Bytes.Kmac (toKmac queries' runReads')
open _root_.Nunatak.Whole.Kmac (fewer)
open _root_.Nunatak.Engine.Labels (kmac)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Game (padLength padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem any_total {G : Nunatak.Engine.Keygen.FieldQ} {κ L L'} (ι : (Fin 11 → Fq) ≃ G.E) (D : Nunatak.Engine.Keygen.Wire.Code G L') (nm Mac) (K : PairKey → Bytes × ℕ → Fin 256)
    (prf : PairKey → Nunatak.Engine.Keygen.Name → Bytes.Both L L' × Nunatak.Engine.Keygen.KRec G) (c : Party) (ex : Rho → Mat) (X : Nunatak.Engine.Keygen.Wire.Adversary G κ (Raw L))
    (r i : ℕ) (sign : Bool) (s : X.Calls (fun x => x matches .inr (.start _)) 1) (t : X.Calls (fun x => x matches .inr (.batch ..)) r) :
    (toOneKey K i (toKmac ι sign (Nunatak.Engine.Keygen.Wire.toPrfShared D nm Mac prf c ex X))).Calls Sum.isRight ((270656 + 864 + 27 * L') * 20000) ∧
    (toOneKey K i (toKmac ι sign (Nunatak.Engine.Keygen.Wire.toPrfPair D nm Mac prf c ex X))).Calls Sum.isRight
      ((270656 + 864 + 27 * L') * 20000 + (5123456 + 2050 * L) * r) ∧
    (toOneKey Mac i (Nunatak.Engine.Keygen.Wire.toPrfMac D nm Mac prf c ex X)).Calls Sum.isRight 28 := by
  have := queries' G κ L L' ι D nm Mac prf c ex X 1 r sign (s.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g))
    (t.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g))
  exact ⟨fewer _ _ _ _ K _ i _ this.1, fewer _ _ _ _ K _ i _ this.2, fewer _ _ _ _ Mac _ i _
    (Bytes.toPrfMac_few D nm Mac prf c ex (n := 1) (s.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)))⟩
theorem queried_of {B : Keygen.Hashes} {g c X r} (s : X.Calls (fun x => x matches .inr (.start _)) 1)
    (t : X.Calls (fun x => x matches .inr (.batch ..)) r) : Queried (B := B) g c X r :=
  ⟨t.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g), fun i sign => any_total coefficients _ _ _ kmac _ c expandA X r i sign
    (s.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)) (t.of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g))⟩
theorem single_start {B : Keygen.Hashes} (g : Keygen.Game.Coded) (c : Party) (F : Prf B) (j : ℕ) (p : Above B Prop) :
    (Prod.fst <$> p.serve (Bytes.others c (Keygen.Game.code g) (padName B) (linkMac B) F expandA j) []).Calls
      (fun x => x matches .inr (.start _)) 1 :=
  (((Bytes.others_starts c (Keygen.Game.code g) (padName B) (linkMac B) F expandA j _ []).mono (by simp)).map (f := Prod.fst)).of_le
    (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)
theorem queries : Queries := fun h g B D e e' c A n d r m b o j M => by
  letI := EarlyRule.specified
  refine ⟨queried_of (single_start g c _ j _) ((forgedReads h g B D _ e e' c A b j fun x key => (M.batches x key true).2.1).of_le
    (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)), fun strong => queried_of (single_start g c _ j _) ?_⟩
  exact (runReads' H expandA _ _ _ _ e e' _ _ _ _ _ _ _ _ c strong _ j (3 * b)
    (counted B c D.O.mac A n d r m b o M).2.2.2.1.2.2.2.2.1).of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)

namespace Bound
theorem pair_reads (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
    (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (A : Adversary B) (n₁ n d r m b o k : ℕ) (M : A.Makes n₁ n d r m b o) :
    (forgedPair D c keys F e e' h g k A).Calls (· matches .inr (.batch ..)) (138 * (3 * b) + 2) := by
  letI := EarlyRule.specified
  have rd (k' : ℕ) (x) (key : Key) : (staged D c A k' x key).Calls
      (Sum.elim (fun _ => false) (Nunatak.Engine.Wire.back FAsk.isRead)) (3 * b) :=
    closed_calls k' (o₁ := fun _ => false) (fun _ => .none _ _)
      (Prog.Calls.of_map ((counted B c D.O.mac A n₁ n d r m b o M).2.2.2.1.2.2.2.2.1 x key true))
  have := spotted_reads c e e' D.Fw H Keygen.expandA (Engine.Exchange.crateCode h) (·.2.2.notes.forged = true) (X := Runs B)
    (o := (· matches .inl (.inr (.batch ..))))
    ⟨fun shut x => ?_, fun _ _ => .call_zero rfl _, fun _ _ _ _ => .call_one _, fun _ _ => Prog.Calls.map (.call_zero rfl _)⟩
    {0} (atPair D c keys F g k A) (fun y key => Prod.fst <$> (staged D c A y.1.1 y.1.2 key).serve (fun
      | .inl x, s => (front c keys F g k x s).via fun z => call (R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))) (.inl z)
      | .inr x, s => (·, s) <$> call (R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))) (.inr x)) y.2) (N := 3 * b) fun y key => ?_
  · unfold forgedPair
    rw [← one_mul (138 * (3 * b) + 2)]
    refine (this.serve (fun x s => Bytes.others_calls c _ _ _ F _ 0 x s (Bytes.own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _).map
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr => exact .ite trivial (.call_zero rfl _)
    all_goals first | trivial | exact .call_zero rfl _
  · rw [← one_mul (3 * b)]
    refine ((rd y.1.1 y.1.2 key).serve (fun x s => ?_) _).map
    rcases x with x | x
    · exact Joined.no_left _ _ _
    · rw [one_mul]; exact .map (.call _)
theorem queries : Bound.Queries := fun h g B D e e' c keys A n₁ n d r m b o k M => by
  letI := EarlyRule.specified
  refine ⟨queried_of (single_start g c _ 0 _) ((pair_reads h g B D _ e e' c keys A n₁ n d r m b o k M).of_le
    (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)), fun strong => queried_of (single_start g c _ 0 _) ?_⟩
  have t := (Nunatak.Whole.Bound.counts' _ expandA _ _ _ _ _ _ (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B) c
    (Nunatak.Engine.Keygen.Bind.byFunction (Keygen.Bound.digest B keys)) (toBound c D.O.mac A) k fun _ _ => trivial).2 _ _
    (counted B c D.O.mac A n₁ n d r m b o M).2.2.2.1.2.2.2.2.1
  exact (runReads' H expandA _ _ _ _ e e' _ _ _ _ _ _ _ _ c strong _ 0 (3 * b) t).of_le
    (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)
theorem late_reads (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
    (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (A : Adversary B) (n₁ n d r m b o k : ℕ) (M : A.Makes n₁ n d r m b o) :
    (forgedLate D c keys F e e' h g k A).Calls (· matches .inr (.batch ..)) (138 * (3 * b) + 2) := by
  letI := EarlyRule.specified
  have rd (k' : ℕ) (x) (key : Key) : (staged D c A k' x key).Calls
      (Sum.elim (fun _ => false) (Nunatak.Engine.Wire.back FAsk.isRead)) (3 * b) :=
    closed_calls k' (o₁ := fun _ => false) (fun _ => .none _ _)
      (Prog.Calls.of_map ((counted B c D.O.mac A n₁ n d r m b o M).2.2.2.1.2.2.2.2.1 x key true))
  have := spotted_reads c e e' D.Fw H Keygen.expandA (Engine.Exchange.crateCode h) (·.2.2.notes.forged = true) (X := Runs B)
    (o := (· matches .inl (.inr (.batch ..))))
    ⟨fun shut x => ?_, fun _ _ => .call_zero rfl _, fun _ _ _ _ => .call_one _, fun _ _ => Prog.Calls.map (.call_zero rfl _)⟩
    {0} (latePair D c keys F g k A) (fun y key => Prod.fst <$> (staged D c A y.1.1 y.1.2 key).serve (fun
      | .inl x, s => (lateFront c keys F g k x s).via fun z => call (R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))) (.inl z)
      | .inr x, s => (·, s) <$> call (R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))) (.inr x)) y.2) (N := 3 * b) fun y key => ?_
  · unfold forgedLate
    rw [← one_mul (138 * (3 * b) + 2)]
    refine (this.serve (fun x s => Bytes.others_calls c _ _ _ F _ 0 x s (Bytes.own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _).map
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
    case inr => exact .ite trivial (.call_zero rfl _)
    all_goals first | trivial | exact .call_zero rfl _
  · rw [← one_mul (3 * b)]
    refine ((rd y.1.1 y.1.2 key).serve (fun x s => ?_) _).map
    rcases x with x | x
    · exact Joined.no_left _ _ _
    · rw [one_mul]; exact .map (.call _)
theorem lateQueries : Bound.LateQueries := fun h g B D e e' c keys A n₁ n d r m b o k M => by
  letI := EarlyRule.specified
  refine ⟨queried_of (single_start g c _ 0 _) ((late_reads h g B D _ e e' c keys A n₁ n d r m b o k M).of_le
    (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)), fun strong => queried_of (single_start g c _ 0 _) ?_⟩
  have t := Nunatak.Whole.Late.onPair_batches c (Keygen.Game.code g) (padName B) (linkMac B) (kmacJoint B) expandA
    (Nunatak.Engine.Keygen.Bind.byFunction (Keygen.Bound.digest B keys)) k (toBound c D.O.mac A)
    (counted B c D.O.mac A n₁ n d r m b o M).2.2.2.1.2.2.2.2.1
  exact (runReads' H expandA _ _ _ _ e e' _ _ _ _ _ _ _ _ c strong _ 0 (3 * b) t).of_le
    (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)
end Bound

end Refine.Nunatak.Joined
