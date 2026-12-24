import Ml87.Nilas.Proof.QuantumCells
import Ml87.Common.Hops.Main
-- A copy of `Nilas.Proof.QuantumCore` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The types of private oracles, and the game's host under any answers -/
noncomputable section
namespace Nilas.Layers
open Common Common.Hop Quantum ShortLived ShortLived.Layers Nilas.Plan Classical Function
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {qI : ℕ}

/-! ## The layer of `toCore` -/
abbrev Cells (P : Params) := (Dig × ℕ × Seed → Option (Dig × Vec 8 Fq)) × (Dig × ℕ × Seed → Option (Dig × Pad P.b))
/-- The code of a pad is that of the commitment's whole value. -/
def sideOf {G : Type} (code : (β : Type) → β → G) : (z : Priv I.PK P.b) → z.Ans → G
  | .sharePad _ _ d => fun pad => code (Dig × Vec 8 Fq) (d, pad)
  | .noncePad _ _ d => fun pad => code (Dig × Pad P.b) (d, pad)
  | z => code z.Ans
theorem uniform_priv (z : Priv I.PK P.b) : ∃ (_ : Fintype z.Ans) (_ : Nonempty z.Ans), z.law = unif _ := by
  cases z <;> exact ⟨_, inferInstance, rfl⟩
theorem uniform_point (z : Point I.PK P.b) : ∃ (_ : Fintype z.Ans) (_ : Nonempty z.Ans), z.law = unif _ := by
  cases z <;> exact ⟨_, inferInstance, rfl⟩
theorem kinds_priv (z : Priv I.PK P.b) : z.Ans ∈ kinds P := by cases z <;> simp [kinds]
theorem kinds_point (z : Point I.PK P.b) : z.Ans ∈ kinds P := by cases z <;> simp [kinds]
theorem small_moves : Hop.Small Move.isOracle (Move.Reply (P := P) (I := I)) :=
  small_of_kinds (kinds P) (by simp only [kinds, List.forall_mem_cons]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> infer_instance)
    fun x hx => by
      cases x with
      | point x => exact kinds_point x
      | _ => cases hx

/-! ## The game's host under any answers -/
section Host
variable {o : Point I.PK P.b ⊕ ℕ × Bytes → Bool} {kP kS : ℕ} (hP : ∀ x, (o (.inl x)).toNat ≤ kP) (hS : ∀ y, (o (.inr y)).toNat ≤ kS)
theorem calls_lift {α : Type} {p : Code I.PK P.b α} {k : ℕ} (h : p.Calls (fun x => o (.inl x)) k) : (lift P I p).Calls o k := by
  induction p generalizing k with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_run {α : Type} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)} {k : ℕ}
    (h : ∀ r, (f r).Calls (fun x => o (.inl x)) k) (ℓ g) : (onRun P I ℓ g f).Calls o k := by
  unfold onRun
  split
  · exact Prog.Calls.ite trivial (Prog.Calls.bind (b := 0) (calls_lift (h _)) fun _ => trivial)
  · trivial
include hP hS
theorem calls_full (a) {x : Move P I} (hx : ¬ x.isOracle) (g : State P I) :
    (host P I a x g).Calls o (cost P.T kP kP kP + kS) := by
  have m : Marks (fun x => o (.inl x)) kP kP kP := by constructor <;> intros <;> exact hP _
  have sg (p msg) : (signBy P I p msg).Calls o kS := (Prog.Calls.call (o := o) (.inr (p, msg))).mono (hS _)
  cases x with
  | point x => exact (hx rfl).elim
  | offer p L i =>
    unfold host
    dsimp only
    split
    · exact Prog.Calls.ite (Prog.Calls.sample_bind fun s => Prog.Calls.sample_bind fun op => Prog.Calls.bind_le (b := 0)
        (calls_lift (calls_offer m ..)) (fun _ => trivial) (by omega)) trivial
    · trivial
  | «open» => exact (calls_run (calls_open m _ _ _ _ _) ..).mono (by omega)
  | commit ℓ => exact fun y op => (calls_run (calls_commit m a y op) ..).mono (by omega)
  | finish ℓ ops =>
    unfold host
    refine Prog.Calls.bind (calls_run (calls_finish m a ops) ..) fun y => ?_
    split
    · exact Prog.Calls.bind (b := 0) (sg ..) fun _ => trivial
    · trivial
  | reveal => exact Prog.Calls.bind_le (b := 0) (calls_run (calls_reveal m a _ _ _ _ _ _) ..) (fun _ => trivial) (by omega)
  | answer => exact (calls_run (calls_answer m a _ _) ..).mono (by omega)
  | other p ctx M =>
    unfold host
    dsimp only
    split
    · exact Prog.Calls.ite ((sg ..).map.mono (by omega)) trivial
    · trivial
  | corrupt p => unfold host; dsimp only; split <;> trivial
end Host
/-- A point costs one call and a signature `qI` calls. -/
theorem calls_answered {Q : Type} {R : Q → Type} {c : Q → Bool}
    {f : (x : Point I.PK P.b ⊕ ℕ × Bytes) → Prog Q R (Two Point.Ans (fun _ => Option I.Sig) x)}
    (h1 : ∀ x, (f (.inl x)).Calls c 1) (h2 : ∀ y, (f (.inr y)).Calls c qI) (a) {x : Move P I} (hx : ¬ x.isOracle)
    (g : State P I) (n : ℕ) : ((host P I a x g).via f).Calls c (perMove P n qI) :=
  (Prog.Calls.via_two (o := Sum.isLeft) (k := 1) (k' := qI) (fun | .inl x => h1 x | .inr y => h2 y)
    (calls_full (kP := 1) (kS := 0) (fun _ => le_rfl) (fun _ => le_rfl) a hx g)
    (calls_full (kP := 0) (kS := 1) (fun _ => le_rfl) (fun _ => le_rfl) a hx g)).mono
    (by unfold cost perMove; nlinarith [Nat.zero_le (n * qI)])
end Nilas.Layers
