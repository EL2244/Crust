import Rime.Mldsa87.Proof.KeyGeneration.NameTool
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufForge
import Rime.Mldsa87.Statement.Identity
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen Rime.Mldsa87.Keygen.Shell
open Rime.Identity (unformat scheme hedged GivesUp strip)
variable {G : Setting} {T : Signer G} {Z : Type} {V : Z → Type}

def lift (τ : Route T) : (c : Sg G ⊕ Ora T ⊕ Cell G) → Full T (Two (Signing G.W.identity (HonestParty G)) (Below T) c)
  | .inl c => call (Sum.inl c) | .inr z => Shell.low (τ z)
def routed (τ : ℕ → Route T) : ToEuf T :=
  { toEuf T with host := fun x s => (Shell.serve x s).via (lift (if x.isOra then call else τ (slot s.1 x))) }
def toFresh (T : Signer G) : ToEuf T := routed fresh

abbrev St (T : Signer G) := Now T × (HonestParty G → Key) × Asked G
def step (c : Call T) (t : St T) : Low T (c.Reply × St T) :=
  (fun r => (r.1.1, r.1.2, t.2.1, r.2)) <$> (Shell.serve c t.1).serve (track t.2.1) t.2.2
abbrev Reading (T : Signer G) (V : Z → Type) := (z : Ora T ⊕ Cell G) → Prog Z V (Below T z)
def opening : Prog Z V ((Party G → Option G.W.identity.VK) × St T) :=
  (fun x : HonestParty G → Key => ((Shell.begin (T := T) fun j => (G.W.identity.gen (x j)).1).1, (Shell.begin fun j => (G.W.identity.gen (x j)).1).2, x, [])) <$>
    sample (unif (HonestParty G → Key))
def read (att : Reading T V) (τ : ℕ → Reading T V) (c : Call T) (t : St T) : Prog Z V (c.Reply × St T) :=
  (step c t).via (if c.isOra then att else τ (slot t.1.1 c))
def host (att : Reading T V) (τ : ℕ → Reading T V) (c : Call T) (t : St T) : Prog Z V (c.Reply × St T) :=
  (hedge c).serve (read att τ) t
def closing (att : Reading T V) (i : HonestParty G) (f : Forgery G) (t : St T) : Prog Z V Bool :=
  (fun y => decide (∃ a ∈ y, a.1 = i ∧ Wins t.2.1 a t.2.2)) <$> (Shell.found f t.1).via att
def played (att : Reading T V) (τ : ℕ → Reading T V) (i : HonestParty G) (A : Attacker T) : Prog Z V Bool :=
  play opening (host att τ) (closing att i) A
def trackR (x : HonestParty G → Key) : (c : Sg G ⊕ Ora T ⊕ Cell G) → Asked G → Low T (Two (Signing G.W.identity (HonestParty G)) (Below T) c × Asked G)
  | .inl c, L => (fun r => (signs x (c.1, c.2.1, r), after x (c.1, c.2.1, r) L)) <$> sample (unif Key)
  | .inr z, L => .ask z fun v => .ret (v, L)
def stepR (c : Call T) (t : St T) : Low T (c.Reply × St T) :=
  (fun r => (r.1.1, r.1.2, t.2.1, r.2)) <$> (Shell.serve c t.1).serve (trackR t.2.1) t.2.2
def readR (att : Reading T V) (τ : ℕ → Reading T V) (c : Call T) (t : St T) : Prog Z V (c.Reply × St T) :=
  (stepR c t).via (if c.isOra then att else τ (slot t.1.1 c))
def hostR (att : Reading T V) (τ : ℕ → Reading T V) (c : Call T) (t : St T) : Prog Z V (c.Reply × St T) :=
  (hedge c).serve (readR att τ) t
def game (τ : ℕ → Route T) (i : HonestParty G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (Shell.law T) opening (host call τ) (closing call i)
def gameR (τ : ℕ → Route T) (i : HonestParty G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  Game.on (Shell.law T) opening (hostR call τ) (closing call i)
def named (m : ℕ) : Route T
  | .inr (.seed _ (.run ..)) => cell (.sigma m)
  | z => call z
def early (m : ℕ) : Route T
  | .inl (.h (.draw _ U x)) => if m < G.W.qRun then cell (.sigma m) >>= fun s => base (.h (.draw s U x)) else cell (.draw m U x)
  | z => call z
def late (m : ℕ) : Route T
  | .inl (.h (.draw _ U x)) => cell (.draw m U x)
  | z => call z

def Each (P : ∀ {G} (T : Signer G) (_ : HonestParty G) (_ : Attacker T) (_ : Gains) (_ : ℕ), Prop) : Prop :=
  ∀ G (T : Signer G) C' ld w i A (v : Gains) N, Keygen.Fit T C' ld w → v.Bounds Call.isOra A → Sends Call.isOra A N →
    P T i A v (calls G w N)
def Ties : Prop := ∀ G (T : Signer G) i (A : Attacker T), Hedged A →
  euf G.W.identity ((toSigner G.W.identity i).run ((toEuf T).run A)) = (game (fun _ => call) i).chance A ∧
  euf G.W.identity ((toSigner G.W.identity i).run ((toFresh T).run A)) = (game fresh i).chance A
def Makes : Prop := Each fun {G} _ i A _ _ => (game (fun _ => call) i).chance A ≤ (game named i).chance A + G.W.qRun ^ 2 / 2 ^ 257
def Names : Prop := Each fun _ i A _ _ => (game named i).chance A ≤ (game early i).chance A
def Hides : Prop := Each fun {G} _ i A v n => let μ : ℝ := G.W.qRun / 2 ^ 512
  Near ((game early i).chance A) ((game late i).chance A) (v.hideX 1 n μ) (v.hideE 1 n μ + G.W.qRun ^ 2 / (2 * 2 ^ 512))
def Onces : Prop := Each fun _ i A v n => (game late i).chance A ≤ (game fresh i).chance A + v.collide 1 n (1 / 2 ^ 512)
def redraw {L : Scheme} (x : Signed × Key) : Prog (Signed × Key) (fun _ => Option L.Sig) (Option L.Sig) := do
  call (x.1, ← sample (unif Key))
structure Plain (L : Scheme) (B : Forger L) (q : ℕ) : Prop where
  (fresh : ∀ vk, Alike (B vk) ((B vk).via redraw)) (asks : ∀ vk, Keygen.Asks (·.1.1.length < 256) (B vk))
  (leaves : ∀ vk, Leaves (∀ y ∈ ·, y.1.1.length < 256) (B vk)) (count : ∀ vk, Law.Calls (fun _ => true) (B vk) q)
def Standard : Prop := ∀ (L : Scheme) (B : Forger L) q δ d, Plain L B q → 0 ≤ δ → GivesUp L δ →
  euf L B ≤ hedged L ((strip L d).run B) + q * δ
def Redraws : Prop := ∀ G (T : Signer G) i (A : Attacker T), (game fresh i).chance A = (gameR fresh i).chance A
def TiesR : Prop := ∀ G (T : Signer G) i (A : Attacker T), Hedged A →
  euf G.W.identity ((toSigner G.W.identity i).run ((toRedraw T).run A)) = (gameR fresh i).chance A
def Plains : Prop := ∀ G (T : Signer G) C' ld w i (A : Attacker T) N, Keygen.Fit T C' ld w → Sends Call.isOra A N →
  Plain G.W.identity ((toSigner G.W.identity i).run ((toRedraw T).run A)) (N + 4)
theorem hop_of (a : Ties) (b : Makes) (c : Names) (d : Hides) (e : Onces) (r : Redraws) (a' : TiesR) (f : Standard) (g : Plains) :
    Hop := by
  intro G T C' ld w A v N δ s fit hv hN hA δ0 up i
  have b := b G T C' ld w i A v N fit hv hN
  have c := c G T C' ld w i A v N fit hv hN
  have d := d G T C' ld w i A v N fit hv hN
  have e := e G T C' ld w i A v N fit hv hN
  have f := f _ _ _ δ s (g G T C' ld w i A N fit hN) δ0 up
  rw [a' G T i A hA, ← r G T i A] at f
  rw [(a G T i A hA).1]
  refine b.trans ((add_comm _ _).trans_le (add_le_add le_rfl (c.trans ?_)))
  rw [← Real.sq_sqrt (chance_nonneg (game early i) A)]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans d (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl)) 2
  unfold forger; linarith
end Rime.Mldsa87.Identity
