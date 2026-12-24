import Steps.OutStmt
import MoulinBinary.PartedStmt
import MoulinBinary.SettleStmt
import MoulinBinary.BatchCoordStmt
/-! The statements on shares, encrypted shares of the response and parts in phases, on claims and on batches at ML-DSA-65, with the calls as parameters. -/
namespace Threshold.Moulin.Free
open Skel Processor Classical
open E2E (tab encRespPt partPt)

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (M : ι × Caller Entry → Machine XQ Lang.Store)
def answersBy (w : World Lang.Store) : List (LastOn ι) → Orc (List (Proc Lang.Store × Bytes × List (Bytes × Bytes)))
  | [] => .ret []
  | x :: l => (answers (M x.2) w [x.1]).bind fun a => (answersBy w l).map (a ++ ·)
def triesBy (w : World Lang.Store) (e : Entry) (pts : Nat → List Fields.FP → List Bytes) :
    List (TryOn ι) → Orc (List (Proc Lang.Store × Try × List (Bytes × Bytes) × Bytes))
  | [] => .ret []
  | x :: l => (tries (M x.2) w e pts [x.1]).bind fun a => (triesBy w e pts l).map (a ++ ·)
def Aligned (red : (Num → Com) → Prog (CmdOn ι) Ans (List (LastOn ι)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (LastOn ι))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w => (answersBy M w (o.take 128)).map fun l =>
      decide ((∀ x ∈ o.take 128, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) ∧ astray W w ((o.take 128).map (·.1)) l)) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def Locked (red : (Num → Com) → Prog (CmdOn ι) Ans (List (TryOn ι)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w =>
      (triesBy M w .free (fun g x => E2E.tab 61 (E2E.encRespPt g x)) (o.take 128)).map fun l =>
        decide ((∀ x ∈ o.take 128, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) ∧
          (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ w.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g))) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r)) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def Parted (red : (Num → Com) → Prog (CmdOn ι) Ans (List (TryOn ι)) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w =>
      (triesBy M w .phase (fun j x => [E2E.partPt j x 0, E2E.partPt j x 1]) (o.take 128)).map fun l =>
        decide ((∀ x ∈ o.take 128, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
          ¬ w.NoGood W ∧ ((o.take 128).map (·.1.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2))) A ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ (q + 2 ^ 33 * (n + 129)) (n + 128) (k * r) +
        ((q + 2 ^ 33 * (n + 129) : Nat) : Rat) ^ 2 / 2 ^ 512) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
def AlignedA (red : (Num → Com) → AdvA (CmdOn ι) (List (LastOn ι)) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
    (fun o s => (answersBy M s.2.1 (s.stand (·.1.1) o)).map fun l =>
    decide ((∀ x ∈ s.stand (·.1.1) o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) ∧
      astray s.1 s.2.1 ((s.stand (·.1.1) o).map (·.1)) l)) A) (checks z ν) (red W A z) z 128 γ
def LockedA (red : (Num → Com) → AdvA (CmdOn ι) (List (TryOn ι)) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
    (fun o s =>
    (triesBy M s.2.1 .free (fun g x => tab 61 (encRespPt g x)) (s.stand (·.1.1) o)).map fun l =>
      decide ((∀ x ∈ s.stand (·.1.1) o, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ unlocked s l)) A)
    (checks z ν) (red W A z) z 128 γ
def PartedA (red : (Num → Com) → AdvA (CmdOn ι) (List (TryOn ι)) → Size → KemA) : Prop := ∀ W A z ν γ, WithinOn B code W A z ν γ →
  Below (chance (adaptive (fun c : CmdOn ι => some c.1) fun W s c => step0 (M c.2) W s c.1) (W, start _, ())
    (fun o s =>
    (triesBy M s.2.1 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.stand (·.1.1) o)).map fun l =>
      decide ((∀ x ∈ s.stand (·.1.1) o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) ∧
        unparted s ((s.stand (·.1.1) o).map (·.1.1)) l)) A) (checks z ν + (z.all 128 : Rat) ^ 2 / 2 ^ 512) (red W A z) z 128 γ
theorem answers_same : answersBy (machine B code) = answersOn B code := by
  funext w l; induction l with | nil => rfl | cons x l ih => rw [answersBy, answersOn, ih]
theorem tries_same : triesBy (machine B code) = triesOn B code := by
  funext w e p l; induction l with | nil => rfl | cons x l ih => rw [triesBy, triesOn, ih]
theorem sameSide : let m := machine B code
    Aligned B code m = AlignedOn B code ∧ Locked B code m = LockedOn B code ∧ Parted B code m = PartedOn B code ∧
    AlignedA B code m = AlignedOnA B code ∧ LockedA B code m = LockedOnA B code ∧ PartedA B code m = PartedOnA B code := by
  delta Aligned Locked Parted AlignedA LockedA PartedA
  simp only [answers_same, tries_same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
end Threshold.Moulin.Free
namespace Threshold.Moulin.Out.Free
open Skel Processor
variable {ι ι' ε : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (D : ι' → Binary ε) (phaseEntry : ε → Lang.Proc)
  (U : Callee ι Entry) (V : Callee ι' ε)
def Settled (R J : Coordinator) (ask : Lang.Proc) (red) :=
  Bounded B code D phaseEntry U V red (fun c => c.2 :: c.1.strings) fun m x W c w P => unsettled code R J ask W c w P m x
def Tabled (red : (Num → Com) → Prog (CmdOn ι) Ans Copies → (n k r g : Nat) → KemAdv) : Prop :=
  Bounded B code D phaseEntry U V red (fun c => c.name :: c.ks.map fun k => c.name ++ k.2.2.1 ++ k.2.2.2) fun m _ => misheld m
def ViaBatchCoord (J : BatchCoord) (red₁ red₂ red₃ red₄) := Tabled B code D phaseEntry U V red₁ ∧
  (Bounded B code D phaseEntry U V red₂ (fun c => c.2.req :: c.1.strings) fun _ x W c w P => unsheeted J W c w P x) ∧
  (∀ rd, (∀ y, Line.Short (rd y)) → Bounded B code D phaseEntry U V red₃ (fun _ => []) fun m x W c w P => framed code J rd W c w P (m 0) x) ∧
  ∀ rd, (∀ y k, ((rd y).2 k).1.length ≤ 2 ^ 24) → Bounded B code D phaseEntry U V red₄ (·.raw.strings) fun m x W c w P => misread code J rd W c w P m x
theorem sameBatchCoord : Settled B code D phaseEntry (chosen B code) (chosen D phaseEntry) = SettlesOn B code D phaseEntry ∧
    ViaBatchCoord B code D phaseEntry (chosen B code) (chosen D phaseEntry) = BatchCoordOn B code D phaseEntry := ⟨rfl, rfl⟩
end Threshold.Moulin.Out.Free
