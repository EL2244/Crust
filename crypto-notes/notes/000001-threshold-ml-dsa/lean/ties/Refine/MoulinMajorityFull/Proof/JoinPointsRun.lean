import Refine.MoulinMajorityFull.Proof.ClaimBad
import Refine.MoulinMajorityFull.Proof.JoinEval
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Common (Nothing)
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

def runCT (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) :
    Prog Q R α → σ → Feed → (α × σ × Feed) × List Point
  | .ret a, s, f => ((a, s, f), [])
  | .ask q k, s, f => let r := ans q s f; let y := runCT ch ans (k r.1.1) r.1.2.1 r.1.2.2; (y.1, r.2 ++ y.2)
  | .draw p k, s, f => runCT ch ans (k (ch f.i p)) s ⟨f.u, f.i + 1⟩
def runPT (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) :
    Prog Q R α → σ → Feed → (α × σ × Feed) × List Point
  | .ret a, s, f => ((a, s, f), [])
  | .ask q k, s, f => let r := ans q s f; let y := runPT ch ans (k r.1.1) r.1.2.1 r.1.2.2; (y.1, r.2 ++ y.2)
  | .draw (β := γ) p k, s, f => if h : γ = Sixty' then (match f.u with
      | x :: u => runPT ch ans (k (cast h.symm x)) s ⟨u, f.i⟩
      | [] => runPT ch ans (k (ch f.i p)) s ⟨[], f.i + 1⟩)
    else runPT ch ans (k (ch f.i p)) s ⟨f.u, f.i + 1⟩

theorem runCT_fst (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α) :
    ∀ s f, (runCT ch ans p s f).1 = runC ch (fun q s f => (ans q s f).1) p s f := by
  induction p with
  | ret a => intro s f; rfl
  | ask q k ih => intro s f; exact ih _ _ _
  | draw p k ih => intro s f; exact ih _ _ _

theorem runPT_fst (ch : Pick) (ans : (q : Q) → σ → Feed → (R q × σ × Feed) × List Point) (p : Prog Q R α) :
    ∀ s f, (runPT ch ans p s f).1 = runP ch (fun q s f => (ans q s f).1) p s f := by
  induction p with
  | ret a => intro s f; rfl
  | ask q k ih => intro s f; exact ih _ _ _
  | draw p k ih =>
    intro s f
    simp only [runPT, runP]
    split_ifs with h
    · rcases f with ⟨_ | ⟨x, u⟩, i⟩
      · exact ih _ _ _
      · exact ih _ _ _
    · exact ih _ _ _

variable (k : Kit G) (X : Tables) (ch : Pick)
def safeAns : (q : KemCall G ⊕ Fun) → KemState G → Feed → Two KemCall.Reply Fun.Ans q × KemState G × Feed
  | .inl z, r, f => let w := ringAt k ch z r f; ((w.1 : Two KemCall.Reply Fun.Ans (.inl z)), w.2.1, w.2.2)
  | .inr g, r, f => ((X.fn g : Two KemCall.Reply Fun.Ans (.inr g)), r, f)
def safeAnsT : (q : KemCall G ⊕ Fun) → KemState G → Feed → (Two KemCall.Reply Fun.Ans q × KemState G × Feed) × List Point
  | .inl z, r, f => (safeAns k X ch (.inl z) r f, [])
  | .inr g, r, f => (safeAns k X ch (.inr g) r f, [.inr g])
def safeAtT (x : SecretCall G) (s : Safe G × KemState G) (f : Feed) : (x.Reply × (Safe G × KemState G) × Feed) × List Point :=
  let y := runPT ch (safeAnsT k X ch) (s.1.answer k true x) s.2 f
  ((y.1.1.1, (y.1.1.2, y.1.2.1), y.1.2.2), y.2)
def coreAtT (x : StepCall G) (z : GameState G) (f : Feed) : (x.Reply × GameState G × Feed) × List Point :=
  let y := runCT ch (fun (q : Ora) (_ : Unit) (f : Feed) => ((X.ora q, (), f), [(.inl q : Point)])) (x.answer z) () f
  ((y.1.1.1, y.1.1.2, y.1.2.2), y.2)
def vaultAnsT : (q : StepCall G ⊕ SecretCall G) → GameState G × Safe G × KemState G → Feed →
    (Beneath G q × (GameState G × Safe G × KemState G) × Feed) × List Point
  | .inl y, b, f => let w := coreAtT X ch y b.1 f; (((w.1.1 : Beneath G (.inl y)), (w.1.2.1, b.2), w.1.2.2), w.2)
  | .inr y, b, f => let w := safeAtT k X ch y b.2 f; (((w.1.1 : Beneath G (.inr y)), (b.1, w.1.2.1), w.1.2.2), w.2)
def vaultAtT (x : Vault G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    (x.Reply × (GameState G × Safe G × KemState G) × Feed) × List Point :=
  runCT ch (vaultAnsT k X ch) (x.answer false) b f
def wireAtT (x : ByteMove G) (s : Wires G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    (x.Reply × (Wires G × GameState G × Safe G × KemState G) × Feed) × List Point :=
  let y := runCT ch (vaultAtT k X ch) (Wires.answer k x s) b f
  ((y.1.1.1, (y.1.1.2, y.1.2.1), y.1.2.2), y.2)

theorem safeAtT_fst (x : SecretCall G) (s : Safe G × KemState G) (f : Feed) : (safeAtT k X ch x s f).1 = safeAt k X ch x s f := by
  simp only [safeAtT, safeAt]
  rw [runPT_fst]
  congr!
  all_goals (rename_i q r f; cases q <;> rfl)

theorem coreAtT_fst (x : StepCall G) (z : GameState G) (f : Feed) : (coreAtT X ch x z f).1 = coreAt X ch x z f := by
  simp only [coreAtT, coreAt]
  rw [runCT_fst]

theorem vaultAnsT_fst : (fun q b f => (vaultAnsT k X ch q b f).1) = fun (q : StepCall G ⊕ SecretCall G) (b : GameState G × Safe G × KemState G) (f : Feed) =>
    (match q with
      | .inl y => let w := coreAt X ch y b.1 f; ((w.1 : Beneath G (.inl y)), (w.2.1, b.2), w.2.2)
      | .inr y => let w := safeAt k X ch y b.2 f; ((w.1 : Beneath G (.inr y)), (b.1, w.2.1), w.2.2) :
      Beneath G q × (GameState G × Safe G × KemState G) × Feed) := by
  funext q b f
  rcases q with y | y
  · simp only [vaultAnsT, ← coreAtT_fst]
  · simp only [vaultAnsT, ← safeAtT_fst]

theorem vaultAtT_fst (x : Vault G) (b : GameState G × Safe G × KemState G) (f : Feed) :
    (vaultAtT k X ch x b f).1 = vaultAt k X ch x b f := by
  simp only [vaultAtT, vaultAt]
  rw [runCT_fst, vaultAnsT_fst]
  rfl

end Refine.MoulinMajorityFull
