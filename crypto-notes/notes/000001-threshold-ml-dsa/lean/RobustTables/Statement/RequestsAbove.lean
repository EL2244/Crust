import RobustTables.Statement.Requests
import RobustTables.Statement.Joined.Whole

/-! # Robust Frazil, the games above `Parties`: the calls of the forger, counted by requests

The claims on lattices of these games charge the forger 36,992 calls of the hash for each move that their simulators pass down. No simulator adds a call of the hash or a request for Commit,
List or a later message. So each forger calls the hash at most `h + 1,088 r` times, as in `RequestCalls`, whatever accounts, answers, runs and batches number. No premise on the
setting is read. The other terms of these bounds keep their counts, and running time is not counted. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire Firm
open MoulinTables.Run (Frame)
open Batch (Yard Rules)

/-- The forger around `A` calls the hash at most `n` times. -/
def Firm.ForgerHashes {p : Profile} {X : Firm p} (C C' : Finset p.Party) (A : KeyShown → X.Player (Bytes × Sig)) (n : ℕ) : Prop :=
  ∀ Q ν μ k, Law.Calls (fun _ => true) (forger C C' Q (reduce C C' Q ν μ A) k) n

/-- The forger of `SwornLattices`. -/
def SwornRequests : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (A : KeyShown → Y.Player C (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr (.move x) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C C' (fun w => Ledger.unsworn C' (A w)) (h + 1088 * r)
/-- The forger of `RunToLattices`. -/
def RunRequests : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Course) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f)
  (A : KeyShown → Y.Player C (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr (.inl x) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C U.1 (fun w => Course.unrun U (A w)) (h + 1088 * r)
/-- The forger of `BothLattices`. -/
def BothRequests : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f)
  (A : KeyShown → J.Player C (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr (.move (.inl x)) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C U.1 (fun w => Course.unrun U (Joint.unsworn U (A w))) (h + 1088 * r)
/-- The forger of `JoinedLattices`. -/
def JoinedRequests : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (U : Sets p.Party p.f)
  (A : KeyShown → J.Player C (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr (.move (.inl x)) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C U.1 (fun w => Course.unshown U (Knit.unsworn U (A w))) (h + 1088 * r)
/-- The forger of `Batch.OnLattices`. -/
def BatchRequests : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : RobustTools.Extra (F.setting C C')) (X : Rules F C C')
  (A : KeyShown → Batch.Player Y E (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr (.move x) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C C'.1 (fun w => Batch.translate X (A w)) (h + 1088 * r)
/-- The forger of `Chain.OnChain`. -/
def ChainRequests : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : RobustTools.Extra (F.setting C C')) (R : Y.firm.Course)
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) (A : KeyShown → Chain.Player E R (Bytes × Sig)) (h r : ℕ),
  (∀ w, Law.Calls Sum.isLeft (A w) h) → (∀ w, Law.Calls (fun | .inr (.batch (.move x)) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C C'.1 (fun w => Course.unshown C' (Chain.translate X code (A w))) (h + 1088 * r)
/-- The forger of `Whole.OnWhole`. At `h = 2^128` and `r = 2^100` it calls the hash at most `2^128 + 2^111` times, where that claim counts `2^148.8`. -/
def WholeRequests : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Joint)
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) (many : ℕ) (A : KeyShown → Whole.Player E J (Bytes × Sig)) (h r : ℕ),
  (∀ w, Prog.Calls Sum.isLeft (A w) h) → (∀ w, Prog.Calls (fun | .inr (.move (.batch (.move x))) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C C'.1 (fun w => Course.unshown C' (Chain.translate X code (Whole.unsworn X many (A w)))) (h + 1088 * r)
/-- The forger of `Whole.Knit.OnJoinedWhole`. -/
def JoinedWholeRequests : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Knit)
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) (many : ℕ) (A : KeyShown → Whole.Knit.Player E J (Bytes × Sig)) (h r : ℕ),
  (∀ w, Prog.Calls Sum.isLeft (A w) h) → (∀ w, Prog.Calls (fun | .inr (.move (.batch (.move x))) => x.Requests | _ => false) (A w) r) →
  ForgerHashes C C'.1 (fun w => Course.unshown C' (Chain.translate X code (Whole.Knit.unsworn X many (A w)))) (h + 1088 * r)

end RobustTables
