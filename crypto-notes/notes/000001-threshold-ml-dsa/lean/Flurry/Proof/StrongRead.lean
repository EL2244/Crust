import Flurry.Statement.Strong
import Flurry.Proof.Base
import Common.Tools.Verify
import Common.Basic
import Common.Oracle
import Common.MLDSA
import Common.Prog
import Common.Tools.Mean
import Common.Dist
/-! # The one-more form: what the verifier's calls give when a function answers H -/
noncomputable section
open Common
namespace Flurry.Strong
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} {w : ℕ}

/-! ## The values -/
section
variable (F : Bytes → Out)
def muBy (k : PK) (msg : Bytes) : Bytes := take 64 (F (take 64 (F k.encode) ++ msg))
def readBy (k : PK) (msg : Bytes) (s : Sig) : Read := (muBy F k msg, w1At k s (F s.ct), sampleInBall (F s.ct))
def okBy (k : PK) (msg : Bytes) (s : Sig) : Prop :=
  size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (F (muBy F k msg ++ w1Encode (w1At k s (F s.ct))))
def passBy (f : Many G w) (i : Fin f.m) : Prop := okBy F f.pk f.msg (f.sig i)
def pointsBy (f : Many G w) (i : Fin f.m) : Read := readBy F f.pk f.msg (f.sig i)
def allBy (rho : Rho) (A : Mat) (f : Many G w) : Prop :=
  (∀ i, passBy F f i) ∧ Injective f.sig ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)
/-- All tests pass, at distinct points if the key begins with rho. -/
def Apart (rho : Rho) (A : Mat) (f : Many G w) : Prop := (∀ i, passBy F f i) ∧ f.r.pk = f.pk.encode ∧
  (f.pk.rho = rho → f.pk.A = A ∧ Injective fun i => (pointsBy F f i).2.1)
/-- The wrapper's output. -/
def wrapped (rho : Rho) (A : Mat) (f : Many G w) : Forgery G :=
  ⟨f.r, f.pk, f.msg, ⟨.replicate (if Apart F rho A f then f.m else 0) 0, 0, fun _ => false⟩⟩
end

/-! ## Programs whose result is known -/
/-- A notion of a known result that pure and bind keep. -/
structure Yields {M : Type → Type 1} [Monad M] (Y : (α : Type) → M α → α → Prop) : Prop where
  pure : ∀ (α : Type) (a : α), Y α (pure a) a
  bind : ∀ (α β : Type) (p : M α) (f : α → M β) a b, Y α p a → Y β (f a) b → Y β (p >>= f) b
section
variable {M : Type → Type 1} [Monad M] {Y : (α : Type) → M α → α → Prop} (hY : Yields Y) {hash : Bytes → M Out}
  {F : Bytes → Out} (hF : ∀ y, Y _ (hash y) (F y))
include hY
theorem Yields.each {n : ℕ} {f : Fin n → M α} {v : Fin n → α} (h : ∀ i, Y _ (f i) (v i)) : Y _ (each n f) v := by
  induction n with
  | zero => exact (funext fun i : Fin 0 => i.elim0 : Fin.elim0 = v) ▸ hY.pure _ _
  | succ n ih =>
    exact hY.bind _ _ _ _ _ _ (h 0) (hY.bind _ _ _ _ _ _ (ih fun i => h i.succ) (Fin.cons_self_tail v ▸ hY.pure _ _))
include hF
theorem Yields.recompute (k msg s) : Y _ (recompute hash k msg s) (readBy F k msg s) :=
  hY.bind _ _ _ _ _ _ (hY.bind _ _ _ _ _ _ (hF _) (hY.bind _ _ _ _ _ _ (hF _) (hY.pure _ _)))
    (hY.bind _ _ _ _ _ _ (hF _) (hY.pure _ _))
theorem Yields.verify (k msg s) : Y _ (verify hash k msg s) (okBy F k msg s) :=
  hY.bind _ _ _ _ _ _ (hY.recompute hF k msg s) (hY.bind _ _ _ _ _ _ (hF _) (hY.pure _ _))
theorem Yields.tests (f : Many G w) :
    Y _ (Common.each f.m fun i => Common.verify hash f.pk f.msg (f.sig i)) (passBy F f) :=
  hY.each fun _ => hY.verify hF _ _ _
theorem Yields.points (f : Many G w) :
    Y _ (Common.each f.m fun i => Common.recompute hash f.pk f.msg (f.sig i)) (pointsBy F f) :=
  hY.each fun _ => hY.recompute hF _ _ _
end

/-! ## The last checks at a fixed oracle -/
/-- From each state that meets I, the act gives a and a state that meets I. -/
def Gives (g : (z : Z) → V z) (I : σ → Prop) (α : Type) (p : StateT σ (Prog Z V) α) (a : α) : Prop :=
  ∀ s, I s → ∃ s', I s' ∧ Common.fixed g (p s) = .pure (a, s')
theorem yields_gives (g : (z : Z) → V z) (I : σ → Prop) : Yields (Gives g I) where
  pure _ _ s hs := ⟨s, hs, rfl⟩
  bind _ _ p f a b hp hf s hs := by
    obtain ⟨s1, h1, e1⟩ := hp s hs
    obtain ⟨s2, h2, e2⟩ := hf s1 h1
    refine ⟨s2, h2, ?_⟩
    show Common.fixed g (p s >>= fun r => f r.1 r.2) = _
    rw [fx_bind, e1, PMF.pure_bind]; exact e2
variable {g : (z : Z) → V z} {I : σ → Prop} {c : Code G σ V} {F : Bytes → Out}
theorem gives_fips (hf : ∀ y s, I s → Common.fixed g (c.h y s) = .pure (F y)) (hn : ∀ y d s, I s → I (c.note y d s)) (y) :
    Gives g I _ (c.callH y) (F y) := fun s hs =>
  ⟨_, hn (.inr y) (head (F y)) s hs, by unfold Code.callH; rw [fx_map, hf y s hs, PMF.pure_map]⟩
theorem gives_readingAll (hF : ∀ y, Gives g I _ (c.callH y) (F y)) (A : Mat)
    (E : (f : Many G w) → Prop → (Fin f.m → Read) → Mem G → σ → α) (rho f) :
    Gives g I _ (readingAll c A E rho f) (E f (allBy F rho A f) (pointsBy F f)) :=
  have hY := yields_gives g I
  hY.bind _ _ _ _ _ _ (hY.tests hF f) (hY.bind _ _ _ _ _ _ (hY.points hF f) (hY.pure _ _))
theorem gives_reading (hF : ∀ y, Gives g I _ (c.callH y) (F y)) (A : Mat) (E : Forgery G → Prop → Read → Mem G → σ → α)
    (rho f) : Gives g I _ (reading c A E rho f) (E f (okBy F f.pk f.msg f.sig ∧ f.r.pk = f.pk.encode ∧
      (f.pk.rho = rho → f.pk.A = A)) (readBy F f.pk f.msg f.sig)) :=
  have hY := yields_gives g I
  hY.bind _ _ _ _ _ _ (hY.verify hF _ _ _) (hY.bind _ _ _ _ _ _ (hY.recompute hF _ _ _) (hY.pure _ _))

/-! ## The wrapper -/
/-- The wrapper's part after the adversary. -/
def after (rho : Rho) (A : Mat) (f : Many G w) : Prog (Call G) Call.Reply (Forgery G) := wrap (fun _ _ => pure f) rho A
theorem wrap_eq (𝒜 : Player G (Many G w)) (rho A) : wrap 𝒜 rho A = 𝒜 rho A >>= after rho A := rfl
theorem yields_after {Y : (α : Type) → Prog (Call G) Call.Reply α → α → Prop} (hY : Yields Y)
    (hF : ∀ y, Y _ (askH y) (F y)) (rho A) (f : Many G w) : Y _ (after rho A f) (wrapped F rho A f) := by
  refine hY.bind _ _ _ _ _ _ (hY.pure _ _) (hY.bind _ _ _ _ _ _ (hY.tests hF f) (hY.bind _ _ _ _ _ _ (hY.points hF f) ?_))
  refine (congrArg (Y _ _) ?_).mp (hY.pure _ _)
  unfold wrapped Apart; congr
theorem yields_run (h : Kernel R σ) (s : σ) : Yields fun α (p : Prog Q R α) a => run h p s = .pure (a, s) where
  pure _ _ := rfl
  bind _ _ p f a b hp hf := by rw [run_bind, hp, PMF.pure_bind]; exact hf
/-- Against a game that answers the hash by a function of its state, the wrapper is the adversary with another output. -/
theorem worth_wrap (h : Kernel (Call.Reply (G := G)) σ) (F : σ → Bytes → Out)
    (hf : ∀ y s, h (.h y) s = .pure (some (F s y), s)) (fin : Forgery G → σ → ℝ≥0∞) (𝒜 : Player G (Many G w)) (rho A s) :
    worth h fin (wrap 𝒜 rho A) s = worth h (fun f s => fin (wrapped (F s) rho A f) s) (𝒜 rho A) s := by
  rw [wrap_eq, worth, run_bind, mean_bind, worth]
  refine congrArg _ (funext fun r => ?_)
  rw [yields_after (F := F r.2) (yields_run h r.2) (fun y => by rw [askH, run_map, run_call, hf, PMF.pure_map]; rfl) rho A r.1,
    mean_pure]
/-- A step on a call of H, at a fixed oracle. -/
theorem atFixed_f {F : σ → Bytes → Out} (hf : ∀ y s, Common.fixed g (c.h y s) = .pure (F s y)) (rho A y) (s : Mem G × σ) :
    atFixed g c rho A (.h y) s = .pure (some (F s.2 y), s) := by
  show Common.fixed g ((fun o => (some o, s)) <$> c.h y s.2) = _
  rw [fx_map, hf, PMF.pure_map]
end Flurry.Strong
