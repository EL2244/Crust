import Common.OracleGames.Statement.Relay
import Common.OracleGames.Statement.Hide
import Common.OracleGames.Statement.Search
import Common.OracleGames.Statement.Collide
import Common.OracleGames.Statement.SmallRange
import Common.Prog
import Common.Oracle
/-! # The games as rules on an adversary

Each rule says that no relay within stated counts turns the adversary into a player that does better than a stated
bound. A theorem takes such rules as its only premises on calls of oracles, and its proof supplies the relays. Counted
gives each rule for a program with q calls. Quantum.Statement.Rules gives them for shadows of quantum adversaries, apart from Collide, which Quantum.Statement.HashChainRules gives. -/
noncomputable section
namespace Common
open Classical
variable {Q X α : Type} {R : Q → Type} {Y : X → Type}

/-- A program as a player of Hide, whose calls that o marks are asks and whose other calls are messages. -/
def Hide.playerLaw (o : Q → Bool) : Prog Q R α → Hide.Player R R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => playerLaw o (k b)
  | .ask x k => if o x then .ask (.ask x) fun r => playerLaw o (k r) else .ask (.send x) fun r => playerLaw o (k r)
/-- The same for a program with coins. -/
def Hide.player (o : Q → Bool) (p : Coin.Prog Q R α) : Hide.Player R R α := playerLaw o (ofCoins p)
/-- Each host whose set is hidden at μ keeps the chance in world true near that in world false. -/
def Hide.Resists (D : Player R Y α) (μ x e : ℝ) : Prop := ∀ (Z : Type) (V : Z → Type) (C : Host R Y V) out,
  C.Ok → Hidden C μ → Near (chance C true D out) (chance C false D out) x e
variable (o : Q → Bool)
/-- The rule for each player that a relay makes of p, with k calls for a call and n calls of its own. -/
def Hide.ResistsBy (p : Prog Q R α) (k n : ℕ) (μ x e : ℝ) : Prop := ∀ (Q' X : Type) (R' : Q' → Type) (Y : X → Type)
  (W : Relay R (Call.Reply R' Y)), W.Fits o (· matches .ask _) (fun c => !c matches .send _) p k n → Resists (W.run p) μ x e
/-- The gap is at most e for each relay that answers calls by ask, with at most m sets and a mean sum P of largest masses. -/
def Reprogram.Resists (p : Prog Q R Bool) (k n m : ℕ) (P e : ℝ) : Prop := ∀ (X S Y : Type) [Fintype Y] [Nonempty Y]
  (W : Relay R (Call.Reply (X := X) (S := S) Y)), W.Fits o (· matches .ask _) (· matches .ask _) p k n →
  Law.Calls (· matches .set _) (W.run p) m → masses (W.run p) (fun _ => none) ≤ .ofReal P → gap (W.run p) ≤ e
/-- The chance is at most e for each relay that answers no call by look, on rare sets of mean chance at most ε. -/
def Search.Resists (p : Prog Q R α) (k n : ℕ) (ε e : ℝ) : Prop := ∀ (W X Z : Type) (Y : X → Type) (V : Z → Type)
  (Γ : Game W V Y) ε' (H : W → Relay R (Call.Reply V Y)), Γ.Ok ε' → ∑' w, Γ.ω w * ε' w ≤ .ofReal ε →
  (∀ w, (H w).Fits o (fun c => !c matches .look _) (fun c => !c matches .other _) p k n) →
  chance Γ (fun w => (fun _ => ()) <$> (H w).run p) ≤ .ofReal e
/-- The chance is at most e for each relay that answers calls by ask, on marks that meet with chance at most γ. -/
def Collide.Resists (p : Prog Q R α) (k n : ℕ) (γ e : ℝ) : Prop := ∀ (W X T : Type) (Y : X → Type) (ω : PMF W) μ
  (f : W → (x : X) → Y x → T) (H : W → Relay R fun c : Probe X => Y c.point), Spread μ f γ →
  (∀ w, (H w).Fits o (· matches .ask _) (fun _ => true) p k n) → chance ω μ f (fun w => (fun _ => ()) <$> (H w).run p) ≤ e
/-- The worlds are near both ways for each relay that answers calls by ask, on first parts with at least M values. -/
def SmallRange.Resists (p : Prog Q R Bool) (k n M : ℕ) (x e : ℝ) : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y]
  [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P) (W : Relay R fun c : Probe X => Y × Z (s c.point)),
  M ≤ Fintype.card Y → W.Fits o (· matches .ask _) (fun _ => true) p k n →
  Near (chance s true (W.run p)) (chance s false (W.run p)) x e ∧ Near (chance s false (W.run p)) (chance s true (W.run p)) x e
/-- The rules for programs with at most q calls of oracles, where N = k q + n. -/
def Counted : Prop :=
  (∀ (Q X α : Type) (R : Q → Type) (Y : X → Type) (D : Hide.Player R Y α) (q : ℕ) (μ : ℝ),
    Law.Calls (fun x => !x matches .send _) D q → Hide.Resists D μ 0 (q * μ)) ∧
  (∀ (Q α : Type) (R : Q → Type) o (p : Prog Q R α) (q k n : ℕ) (ε : ℝ), Law.Calls o p q → let N : ℝ := k * q + n
    Law.Calls (fun x => !x matches .send _) (Hide.playerLaw o p) q ∧ Hide.ResistsBy o p k n ε 0 (N * ε) ∧
    Search.Resists o p k n ε (N * ε) ∧ (0 ≤ ε → Collide.Resists o p k n ε (N * (N - 1) / 2 * ε))) ∧
  ∀ (Q : Type) (R : Q → Type) o (p : Prog Q R Bool) (q k n m M : ℕ) (P : ℝ), Law.Calls o p q → let N : ℝ := k * q + n
    (0 ≤ P → Reprogram.Resists o p k n m P (N * P)) ∧ (0 < M → SmallRange.Resists o p k n M 0 (N * (N - 1) / 2 / M))
end Common
