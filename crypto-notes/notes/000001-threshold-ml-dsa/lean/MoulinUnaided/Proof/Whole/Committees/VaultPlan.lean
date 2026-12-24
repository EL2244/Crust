import MoulinUnaided.Proof.Whole.Channels.VaultPlan
import MoulinUnaided.Whole.Pairwise.Hosts
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {α Q' : Type} {R' : Q' → Type} {N : Hosts G}
def asked (p : Asking N T α) : Over (Ora.Reply (N := N) (T := T)) α :=
  Prod.fst <$> p.serve (fun y _ => (·, ()) <$> Coin.call (With.ora y)) ()
section
variable (K : Kem) (pk : Host N → Bytes)
def setup : Coin.Prog Q' R' ((Host N → Bytes × Bytes) × (Slot N → Block)) := do
  pure (K.gen ∘ (← Coin.unif (Host N → Wide)), ← Coin.unif _)
def table (m : Slot N → Block) (s : Slot N) : Bytes × Block := K.enc (pk s.1) (m s)
end
abbrev Caller (N : Hosts G) (T : Kinds) := (Host N → Bytes) → (Slot N → Bytes) → Over (Svc.Reply (N := N) (T := T)) Bool
abbrev Table (N : Hosts G) (T : Kinds) := (y : Ora N T) → Option y.Reply
variable (K : Kem) (f : Public N → Prf G T) (H : Bytes → Out)
def onStore (g : Prf G T) (level : ℕ) (tab : Slot N → Bytes) (p : Over (Svc.Reply (N := N) (T := T)) Bool) :
    Over (Ora.Reply (N := N) (T := T)) Bool := do
  let (b, v) ← p.serve (fun | .base a, v => (·, v) <$> Coin.call (With.base a) | .ora y, v => asked (vault g level tab y v))
    (Vault.empty : Vault N T)
  pure (b || v.lost)
variable (D : Caller N T)
def mixed (level n : ℕ) : ℝ := PrM H do
  let (k, m) ← setup (N := N) K; let u ← Coin.unif (Slot N → Block)
  let c := table K (k · |>.1) m
  (onStore (f (k · |>.1)) level (c · |>.1) (D (k · |>.1) (c · |>.1))).under Coin.call (fun
    | .dec a y, _ => pure (K.dec (k a).2 y, ())
    | .table s x, _ => pure (f (k · |>.1) (if place s < n then u s else (c s).2) x, ())
    | .named _ x, _ => pure (f (k · |>.1) 0 x, ())) ()
def random {Q' : Type} {R' : Q' → Type} (sk : Host N → Bytes) : (y : Ora N T) → Table N T → Coin.Prog Q' R' (y.Reply × Table N T)
  | .dec a y, F => pure (K.dec (sk a) y, F) | y, F => lazily y F
def lazy (level : ℕ) : ℝ := PrM H do
  let (k, m) ← setup (N := N) K; let c := table K (k · |>.1) m
  (onStore (f (k · |>.1)) level (c · |>.1) (D (k · |>.1) (c · |>.1))).under Coin.call (random K (k · |>.2)) fun _ => none
def named : ℝ := PrM H do
  let (k, m) ← setup (N := N) K; let c := table K (k · |>.1) m
  (onStore (f (k · |>.1)) 2 (c · |>.1) (D (k · |>.1) (c · |>.1))).under Coin.call (σ := Table N T × (Known G T → Option Block)) (fun
    | .named n x, F => (fun r => (f (k · |>.1) r.1 x, F.1, r.2)) <$> lazily (V := fun _ => Block) n F.2
    | y, F => (fun r => (r.1, r.2, F.2)) <$> random K (k · |>.2) y F.1) (fun _ => none, fun _ => none)
def kemOn (s : Slot N) (key : Bytes) (c₀ : Bytes × Block) : Over (fun _ : Bytes => Option Block) Bool := do
  let (k, m) ← setup (N := N) K; let u ← Coin.unif (Slot N → Block)
  let pk := Function.update (k · |>.1) s.1 key
  let c (s' : Slot N) := if s' = s then c₀ else let c := table K pk m s'; (c.1, if place s' < place s then u s' else c.2)
  (onStore (f pk) 1 (c · |>.1) (D pk (c · |>.1))).under (fun a => Coin.call (With.base a)) (fun
    | .dec a y, _ => if a = s.1 then (fun r : Option Block => (r.getD 0, ())) <$> Coin.call (With.ora y)
        else pure (K.dec (k a).2 y, ())
    | .table s x, _ => pure (f pk (c s).2 x, ()) | .named _ x, _ => pure (f pk 0 x, ())) ()
def tableOn : Over (fun y : Slot N × Public N × Input G T => y.2.2.Val) Bool := do
  let (k, m) ← setup (N := N) K; let c := table K (k · |>.1) m
  (onStore (f (k · |>.1)) 1 (c · |>.1) (D (k · |>.1) (c · |>.1))).under (fun a => Coin.call (With.base a)) (fun
    | .dec a y, _ => pure (K.dec (k a).2 y, ()) | .table s x, _ => (·, ()) <$> Coin.call (With.ora (s, (k · |>.1), x))
    | .named _ x, _ => pure (f (k · |>.1) 0 x, ())) ()
def pairOn : Over (fun y : Known G T × Public N × Input G T => y.2.2.Val) Bool := do
  let (k, m) ← setup (N := N) K; let c := table K (k · |>.1) m
  (onStore (f (k · |>.1)) 2 (c · |>.1) (D (k · |>.1) (c · |>.1))).under (σ := (y : Slot N × Input G T) → Option y.2.Val)
    (fun a => Coin.call (With.base a)) (fun
    | .dec a y, F => pure (K.dec (k a).2 y, F) | .table s x, F => lazily (s, x) F
    | .named n x, F => (·, F) <$> Coin.call (With.ora (n, (k · |>.1), x))) fun _ => none
def Fails {β : Type} : Over (Svc.Reply (N := N) (T := T)) β → ℕ → Prop
  | .ret _, _ => True
  | .coin _ k, n => ∀ i, Fails (k i) n
  | .ask (.ora (.test ..)) k, n => Fails (k true) n ∧ 0 < n ∧ Fails (k false) (n - 1)
  | .ask _ k, n => ∀ r, Fails (k r) n
def Each (p : ∀ (G : Setup) (T : Kinds) (N : Hosts G), Kem → (Public N → Prf G T) → (Bytes → Out) → Caller N T → Prop) :
    Prop :=
  ∀ G T N K f H D, p G T N K f H D

def HopDecaps : Prop := Each fun _ _ N K f H D => mixed K f H D 0 0 ≤ Fintype.card (Slot N) * K.fail + mixed K f H D 1 0
def HopKem : Prop := Each fun _ _ N K f H D =>
  mixed K f H D 1 0 ≤ ∑ s, K.ccaM H (kemOn K f D s) + mixed K f H D 1 (Fintype.card (Slot N))
def HopTable : Prop := Each fun _ _ N K f H D => mixed K f H D 1 (Fintype.card (Slot N)) ≤ prfM H (joint N f) (tableOn K f D) + lazy K f H D 1
def HopPair : Prop := Each fun _ _ N K f H D => lazy K f H D 1 ≤
  #{p : Slot N × Slot N | place p.1 < place p.2 ∧ p.1.1 = p.2.1} * K.clash + named K f H D
def HopNamed : Prop := Each fun _ _ N K f H D => named K f H D ≤ prfM H (joint N f) (pairOn K f D) + lazy K f H D 2
def HopGuess : Prop := Each fun _ _ _ K f H D => ∀ n, (∀ pk tab, Fails (D pk tab) n) → lazy K f H D 2 ≤ n / 2 ^ 256 + lazy K f H D 3
end MoulinUnaided.Whole.Pairwise.OnHosts
