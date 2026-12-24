import Aggregate.Counted.Statement.Planted
import Aggregate.Counted.Proof.Layer
/-! # The three reductions as one layer around the player -/
noncomputable section
namespace Aggregate.Planted
open Classical Common Cost Form Function
open Forgers (Signs pick)
variable {X : Setting} {U : ℕ} (ρ : Role X) {I Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

abbrev Log (X : Setting) := X.F.proof.In → Option X.F.proof.Out
abbrev Low (R : Q → Type) := Prog (Q ⊕ X.Place) (Two R fun _ => ρ.Coins)
/-- Keys, salt, seed and planted place; the messages signed under the guessed key, whether it is corrupt, and the log; the
record of registrations. -/
abbrev State (U : ℕ) := ((Fin U → X.Γ.PK × X.Γ.SK) × X.F.Salt × ρ.Seed × X.Place) × ((Bytes → Prop) × Prop × Log X) ×
  List (X.F.List' × X.F.Salt)
/-- What a role does with what lies below it. -/
structure Below (U : ℕ) (I : Type) (R : Q → Type) where
  opening : I → Low ρ R ((Fin U → X.Γ.PK × X.Γ.SK) × X.F.Salt × ρ.Seed)
  request : X.Γ.SK → Bytes → Low ρ R (Option X.Γ.Sig)
  salt : X.F.List' → Low ρ R X.F.Salt
  got : X.Place → Low ρ R ρ.Got
variable {ρ} (W : Below ρ U I R) (u : Fin U)
def cell (c : X.F.proof.In) (T : Log X) : Prog Q' R' (X.F.proof.Out × Log X) :=
  (T c).elim ((fun v => (v, update T c (some v))) <$> sample (unif X.F.proof.Out)) fun v => pure (v, T)
def read (k : ρ.Seed) (a β : X.Place) : Low ρ R X.D.Entry :=
  W.got β >>= fun z => (fun c => ρ.make (k, β = a, z, c)) <$> call (R := Two R fun _ => ρ.Coins) (.inr β)
def first (i : I) : Low ρ R (((Fin U → X.Γ.PK) × X.F.Salt) × State ρ U) :=
  (fun z => ((fun j => (z.1 j).1, z.2.1), (z.1, z.2.1, z.2.2, X.addr (z.1 u).1), (fun _ => False, False, fun _ => none), [])) <$>
    W.opening i
def host : (x : Move X U) → State ρ U → Low ρ R (Reply X U x × State ρ U)
  | .inl (.inl (.inl x)), s => if x.1 = u then
      (fun r => (r, s.1, (update s.2.1.1 x.2 True, s.2.1.2), s.2.2)) <$> W.request (s.1.1 x.1).2 x.2
      else (·, s) <$> inside (X.Γ.sign (s.1.1 x.1).2 x.2)
  | .inl (.inl (.inr (.inl i))), s => pure ((s.1.1 i).2, s.1, (s.2.1.1, s.2.1.2.1 ∨ i = u, s.2.1.2.2), s.2.2)
  | .inl (.inl (.inr (.inr l))), s => (if X.F.hashed l then s.2.2.lookup l else none).elim
      ((fun r => (r, s.1, s.2.1, (l, r) :: s.2.2)) <$> W.salt l) fun r => pure (r, s)
  | .inl (.inr β), s => (·, s) <$> read W s.1.2.2.1 s.1.2.2.2 β
  | .inr c, s => (fun r => (r.1, s.1, (s.2.1.1, s.2.1.2.1, r.2), s.2.2)) <$> cell c s.2.1.2.2
/-- Reads the listed places in order, and keeps the first value for each. -/
def gather (rd : X.Place → Prog Q' R' X.D.Entry) (l : List X.Place) : Prog Q' R' (X.Place → Option X.D.Entry) :=
  l.foldlM (fun T β => (fun x => update T β (some ((T β).getD x))) <$> rd β) fun _ => none
def filled (T : X.Place → Option X.D.Entry) : X.D.Table := fun β => (T β).getD (choice inferInstance)
def last (y : X.Y) (s : State ρ U) : Low ρ R ρ.Out :=
  gather (read W s.1.2.2.1 s.1.2.2.2) (X.names (X.said y).1) >>= fun T =>
    (fun r => ρ.finish (y, if r.1 ∧ ¬ s.2.1.2.1 then pick (s.1.1 u).1 s.2.1.1 (X.F.asserts (X.said y).1) else none, s.1.2.1, s.1.2.2.1)
      (filled T) r.2) <$> (check (y, s.1.2.1) (filled T) s.2.2).serve cell s.2.1.2.2
def layer : Layer ((Fin U → X.Γ.PK) × X.F.Salt) (Reply X U) X.Y I R ρ.Out :=
  ⟨State ρ U, X.Place, fun _ => ρ.Coins, fun _ => unif ρ.Coins, first W u, host W u, last W u⟩

def forgerBelow (X : Setting) [Data X.P.Secret] [Data X.P.Coins] (u : Fin U) : Below (forger X) U X.Γ.PK (Signs X.Γ) where
  opening pk := sample (unif X.P.Secret) >>= fun k => (each U fun _ => inside X.Γ.keygen) >>= fun made =>
    (fun s => (update made u (pk, (made u).2), s, k)) <$> sample (unif X.F.Salt)
  request _ m := call (R := Two (Signs X.Γ) fun _ => X.P.Coins) (.inl (.inr m))
  salt _ := sample (unif X.F.Salt)
  got _ := pure ()
open Digest.Family in
def testerBelow (U : ℕ) {q : Params} [Data (RP q)] (write : X.D.Entry → KeyMatrix q → X.D.Entry) (good) (r : Fin q.width) :
    Below (tester write good r) U Unit (fun _ : X.Place × Fin q.width => (Fin q.rank → RP q) × RP q) where
  opening _ := sample (unif (tester write good r).Seed) >>= fun k => (each U fun _ => inside X.Γ.keygen) >>= fun keys =>
    (fun s => (keys, s, k)) <$> sample (unif X.F.Salt)
  request sk m := inside (X.Γ.sign sk m)
  salt _ := sample (unif X.F.Salt)
  got β := each q.width fun c => call (R := Two (fun _ : X.Place × Fin q.width => (Fin q.rank → RP q) × RP q) _) (.inl (β, c))
def playerBelow (U κ : ℕ) {V : Type} [Data V] (shown : X.F.proof.Wit → V) : Below (player shown) U (Keys X U κ × X.F.Salt)
    (Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry) where
  opening i := pure (i.1.1, i.2, ())
  request sk m := inside (X.Γ.sign sk m)
  salt l := call (R := Two (Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry) _) (.inl (.inl l))
  got β := call (R := Two (Two (fun _ : X.F.List' => X.F.Salt) fun _ : X.Place => X.D.Entry) _) (.inl (.inr β))
end Aggregate.Planted
