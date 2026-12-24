import Adaptive.Corruption
import Moulin.ClockQ
/-! Adaptive corruption at any time, at the price of a sum over the families of corrupt sets with which the play may end. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Q Classical
open E2E (Y advMLWE succSTM)

abbrev Sets := Num → List Nat
/-- The family W with the corrupt sets β. -/
def fixed (W : Num → Com) (β : Sets) (d : Num) : Com := { W d with bad := β d }
variable {Q σ C τ F : Type}
/-- Party p has a stored share of the name at the start of x. -/
def Has (w : World σ) (p : Id) (x : Octets) : Prop := ∃ y ∈ w.files, y.1 = p ∧ y.2.1.take 64 = x.nat.take 64
/-- A join needs more than f parties of the old committee that are corrupt or have a stored share of the name. -/
def Vouched (W : Num → Com) (w : World σ) : Cmd Q → Prop
  | .start _ e d _ _ x _ => e = .join → (W d).f < ((List.range (W d).N).filter fun i => i ∈ (W d).bad ∨ Has w (d, i) x).length
  | _ => True
abbrev St (Q σ C τ : Type) := (Num → Com) → World σ × τ → C → Prog Q Y (Ans × World σ × τ)
noncomputable def vouch (cmd : C → Option (Cmd Q)) (st : St Q σ C τ) : St Q σ C τ := fun W s c =>
  if ∀ q ∈ cmd c, Vouched W s.1 q then st W s c else .ret (.seen [], s)
/-- Parties are corrupted in the committees of D. A play that ends with the corrupt sets α is judged at the sets read α, or not at all. -/
structure Pick where
  D : Num → Prop
  read : Sets → Option Sets
  L : List Sets
/-- These sets hold α, and have the parties of a family in L. -/
def Pick.Ok (x : Pick) (W : Num → Com) : Prop := (∀ β ∈ x.L, ∀ d, (β d).length ≤ (W d).f) ∧
  ∀ α : Sets, (∀ d, (α d).length ≤ (W d).f ∧ (W d).bad ⊆ α d ∧ (¬ x.D d → α d = (W d).bad)) → ∀ β ∈ x.read α,
    (∀ d, α d ⊆ β d) ∧ ∃ β' ∈ x.L, ∀ p, Honest (fixed W β) p ↔ Honest (fixed W β') p
noncomputable def outside (D : Num → Prop) : Adaptive C → Nat | .corrupt p => if D p.1 then 0 else 1 | _ => 0
/-- Reports of parties that are corrupt in W do not count. -/
noncomputable def lasting (W : Num → Com) (w : World σ) : World σ := { w with procs := w.procs.filter (Honest W ·.who) }
abbrev End (Q σ τ F : Type) := (Num → Com) → F → World σ × τ → Prog Q Y Bool
/-- The flag is set, or the test fin holds at the sets that are read. -/
noncomputable def ends (fin : End Q σ τ F) (read : Sets → Option Sets) (o : F) (s : State σ τ) : Prog Q Y Bool :=
  if s.2.1.flag then .ret true else match read fun d => (s.1 d).bad with
    | some β => fin (fixed s.1 β) o (lasting (fixed s.1 β) s.2.1, s.2.2)
    | none => .ret false
noncomputable def play (cmd : C → Option (Cmd Q)) (st : St Q σ C τ) (t : τ) (fin : End Q σ τ F) (W : Num → Com) (read : Sets → Option Sets)
    (A : Prog (Adaptive C) (Ans ⊕ Loot σ) F) : Rat :=
  (((A.via (adaptive cmd (vouch cmd st)) (W, start σ, t)).bind fun r => ends fin read r.1 r.2).run (lazy (MM.univ Y)) []).Pr (·.1)
/-- Calls of the oracles through the commands of the game. -/
def asLate {α : Type} (up : Cmd XQ → C) : Prog XQ Y α → Prog (Adaptive C) (Ans ⊕ Loot σ) α
  | .ret x => .ret x
  | .ask p k => .ask (.base (up (.xof p))) fun a => match a with | .inl (.y y) => asLate up (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => asLate up (k b)

/-- The conclusions of Secure and SecureQ, for the chance x; s bounds the calls of the solvers in superposition. -/
def Bounded (x : Rat) (B : Red) (γ : Rat) (q n k r g : Nat) : Prop :=
  let all := q + 2 ^ 33 * (n + 1)
  x ≤ 21 / 20 * (g * (153 / 100 * (advMLWE B.dist + succSTM B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) ∧
  (∀ sb M t, Prog.Budget (fun _ => 1) (B.solve sb M t) all) ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
def BoundedQ (x : Rat) (B : QRed) (γ : Rat) (s q n k r g : Nat) : Prop :=
  let all := q + 2 ^ 32 * (n + 1)
  (Large fun z => Large fun z' => x ≤ 21 / 20 * (21 / 20 * g * (159 / 100 * B.adv z z' + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) g)) ∧
  (∀ g g' E M t, ((B.dist g g' E M t).Budget (fun _ => 1) 1 all ∧ (B.solve g g' E M t).Budget (fun _ => 1) 1 all) ∧
    (B.dist g g' E M t).Budget (fun _ => 0) 1 s ∧ (B.solve g g' E M t).Budget (fun _ => 0) 1 s) ∧
  Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
/-- x is at most a sum over L of values that have the bound P. -/
def Summed (x : Rat) (L : List Sets) (P : Sets → Rat → Prop) : Prop := ∃ y : Sets → Rat, x ≤ lsum L y ∧ ∀ β ∈ L, P β (y β)
/-- The premises on the family, the pick, the ciphertexts and the budgets. has f a n: calls cost f, calls in superposition a, n in all. -/
def Given (cmd : C → Option (Cmd XQ)) (has : (Adaptive C → Nat) → Nat → Nat → Prop) (W : Num → Com) (P : Pick) (γ : Rat) (q n k r g : Nat) : Prop :=
  let at' := fun (f : Cmd XQ → Nat) => Adaptive.cost (fun c => ((cmd c).map f).getD 0) 0
  (∀ d, (W d).Fit) ∧ P.Ok W ∧ Spread γ ∧ q + 2 ^ 31 * n ≤ 2 ^ 252 ∧ n ≤ 2 ^ 59 ∧ has (outside P.D) 0 0 ∧
  has (at' Cmd.isXof) 1 q ∧ has (at' Cmd.isCall) 0 n ∧ has (at' Cmd.isMake) 0 k ∧ has (at' Cmd.isKeyRun) 0 r ∧ has (at' Cmd.isKeygen) 0 g
abbrev Adv (C : Type) := Prog (Adaptive C) (Ans ⊕ Loot Lang.Store) Forgery
abbrev QAdv (G : Reg XQ Y) (C : Type) := QP G (Adaptive C) (Ans ⊕ Loot Lang.Store) Forgery

variable (code : Entry → Lang.Proc)
noncomputable def won0 (W : Num → Com) (o : Forgery) (s : World Lang.Store × Unit) := won (codeMachine code) W s.1 Fips.verify o
/-- For each pick: the chance is at most the sum over its list of the bounds of Secure, at q + 2^31 n queries. Corruptions are free. -/
def Secure (red : (Num → Com) → Sets → Adv (Cmd XQ) → (n k r g : Nat) → Red) : Prop :=
  ∀ W P A γ q n k r g, Given some (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (play some (step0 (codeMachine code)) () (won0 code) W P.read A) P.L fun β x =>
      Bounded x (red W β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def SecureT (red : (Num → Com) → Clock → Sets → Adv (Timed XQ) → (n k r g : Nat) → Red) : Prop :=
  ∀ W C P A γ q n k r g, 0 < C.per → Given Timed.cmd (fun f _ => A.Budget f) W P γ q n k r g →
    Summed (play Timed.cmd (stepT (codeMachine code) · C) {} (wonT (codeMachine code) · C Fips.verify) W P.read A) P.L fun β x =>
      Bounded x (red W C β A n k r g) γ (q + 2 ^ 31 * n) n k r g
def SecureQ (red : (G : Reg XQ Y) → (Num → Com) → Sets → QAdv G (Cmd XQ) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W P A γ q n k r g, Plain A → Given some (A.Budget · · ·) W P γ q n k r g →
    Summed (play some (step0 (codeMachine code)) () (won0 code) W P.read (A.den (asLate id))) P.L fun β x =>
      BoundedQ x (red G W β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
def SecureTQ (red : (G : Reg XQ Y) → (Num → Com) → Clock → Sets → QAdv G (Timed XQ) → (n k r g : Nat) → QRed) : Prop :=
  ∀ G W C P A γ q n k r g, 0 < C.per → Plain A → Given Timed.cmd (A.Budget · · ·) W P γ q n k r g →
    Summed (play Timed.cmd (stepT (codeMachine code) · C) {} (wonT (codeMachine code) · C Fips.verify) W P.read (A.den (asLate .base))) P.L fun β x =>
      BoundedQ x (red G W C β A n k r g) γ q (q + 2 ^ 31 * n) n k r g
end Threshold.Moulin.Guess
