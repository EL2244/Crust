import Flurry.Statement.Ideal
import Flurry.Proof.Box
import Flurry.Proof.Base.Plan
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.MLDSA
import Common.OracleGames.Statement.Relay
import Common.Dist
/-! # The games between the real game of shared keys and the reductions

The games run on H and the oracles of Own. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Gm σ α φ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {RG : Gm → Type}

/-! ## Games and their chances -/
abbrev Plain (G : Setting) := Over G fun _ : Bytes => Out
def plainLaw : (z : Bytes ⊕ Own G) → PMF (Plain G z) | .inl _ => unif Out | .inr x => x.law
/-- The chance that a program on these oracles accepts. -/
def chance (p : Prog (Bytes ⊕ Own G) (Plain G) Prop) : ℝ≥0∞ := lazy plainLaw p (fun _ => none) True
abbrev Attacker (G : Setting) := Player G (Forgery G)
/-- Draws A and the first state, runs the adversary and reads W at the end. -/
def game (c : Mat → Code G σ R) (start : PMF σ) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (𝒜 : Attacker G) :
    Prog Q R Prop := do
  let A ← sample (unif Mat); let s ← sample start; play (c A) A s 𝒜 (reading (c A) A W)
/-- game as a relay. -/
def relay (ν : (z : Z) → PMF (V z)) (c : Mat → Code G σ (Two RG V)) (start : PMF σ)
    (W : Forgery G → Prop → Read → Mem G → σ → Prop) :
    Relay (Q := Frame (Call G) (Forgery G)) (Frame.Reply Call.Reply (Rho × Mat)) RG where
  σ := (Rho × Mat) × Mem G × σ
  Z := Z
  V := V
  ν := ν
  start := ((0, 0), .empty, start.support_nonempty.some)
  answer
    | .start, _ => do
      let A ← sample (unif Mat); let s ← sample start; let rho ← sample (unif _); pure ((rho, A), (rho, A), .empty, s)
    | .call x, ((rho, A), s) => (fun r => (r.1, (rho, A), r.2)) <$> (step (c A) rho A x).run s
    | .finish f, ((rho, A), s) => (fun r => (decide (r.1 s.1 r.2), (rho, A), s.1, r.2)) <$> reading (c A) A W rho f s.2
/-- An act, and a code, with each call answered by h. -/
def Act.via (h : (x : Q) → Prog Q' R' (R x)) (p : Act σ R α) : Act σ R' α := OptionT.mk fun s => (p.run s).via h
def Code.via (c : Code G σ R) (h : (x : Q) → Prog Q' R' (R x)) : Code G σ R' where
  g x s := (c.g x s).via h
  h y s := (c.h y s).via h
  note := c.note
  offer m grp i := (c.offer m grp i).via h
  «open» m o k := (c.open m o k).via h
  keep m κ k r g s := (c.keep m κ k r g s).via h
  enter m κ k r g s v := (c.enter m κ k r g s v).via h
  commit m k := (c.commit m k).via h
  reveal m τ k a ct := (c.reveal m τ k a ct).via h
  answer m τ k a ct g e β := (c.answer m τ k a ct g e β).via h
  give m k j x := (c.give m k j x).via h
  take m k j x tag := (c.take m k j x tag).via h

/-! ## The games up to the guards -/
/-- Kept, with the pair keys, and by a state's number its opening, its piece or nonce and its share. sum adds the turned
nonces of a request's earlier binders. -/
structure Mid (G : Setting) extends Kept G where
  (pair : Party G → Party G → PairKey) (seed : ℕ → Seed) (x : ℕ → Pair) (F : ℕ → Share) (sum : Request G → Pair)
def Mid.empty (p : Party G → Party G → PairKey) : Mid G := ⟨.empty, p, 0, 0, 0, 0⟩
abbrev MidCode (G : Setting) := Code G (Mid G) (Plain G)
abbrev MidAct (G : Setting) := Act (Mid G) (Plain G)
abbrev ByPair (G : Setting) := Mem G → Party G → Party G → (x : Paired G) → MidAct G x.Ans
def fipsCall (y : Bytes) : Prog (Bytes ⊕ Own G) (Plain G) Out := call (Sum.inl y)
def withKey : ByPair G := fun m i j x => do up (own (.g (.pair (pairKey m (← get).pair i j) x)))
/-- Draws an opening, hides v under its pad, logs the call and keeps the opening and the secret x. -/
def shut (m : Mem G) (st : Label G) (x : Pair) (v : Cover) : MidAct G (Dig × Cover) := do
  let sd ← up (sample (unif Seed)); let o ← up (own (.g (.commit st sd)))
  modify fun K => { K with
    log := (.inl (.commit st sd), o.1) :: K.log, fresh := o.1 :: K.fresh
    seed := update K.seed m.next sd, x := update K.x m.next x }
  pure (o.1, v + o.2)
def shareBy (b : ByPair G) (m : Mem G) (κ : ℕ) (k : Key G) (r : Vouch G) (g : Party G → ZMod 512) (sum : Share) :
    MidAct G Tag := do
  let u ← each G.N fun j => if j ∈ k.D then b m k.i j (.deal k.grp j k.i (k.ds j)) else pure 0
  let F := sum + ∑ j ∈ k.D, rot (g j) (u j)
  modify fun K => { K with F := update K.F κ F }; b m k.i k.i (.keep k.i k.grp r k.ds F)
def masksBy (b : ByPair G) (m : Mem G) (k : Key G) (J : Finset (Party G)) (β : Dig) : MidAct G (Party G → Share) :=
  each G.N fun j => if j ∈ J then b m k.i j (.mask k.kid β (min k.i j) (max k.i j)) else pure 0
variable (A : Mat)
def tokenPad (k : Key G) (x : Pair) : Cover := full (enc k.row.b (image A x))
/-- The parties' code with a log, on pair keys or on the functions of pairs. -/
def logs (b : ByPair G) : MidCode G where
  g x _ := own (.g x)
  h y _ := fipsCall y
  note x d K := { K with log := (x, d) :: K.log }
  offer m grp i := do
    let x ← up (sample G.piece); let sent ← shut m (.piece grp i) x (ofPlain (image A x))
    let u ← each G.N fun j => b m i j (.deal grp i j sent.1)
    pure (sent, padded G.T i (modq x.1) u)
  «open» _ o _ := do pure ((← get).seed o)
  keep := shareBy b
  enter m κ k r g sum v := do test ((← shareBy b m κ k r g sum) = v); up (sample (unif Dig))
  commit m k := do let x ← up (sample k.row.nonce); shut m (k.token k.i) x (tokenPad A k x)
  reveal _ τ _ _ _ := do pure ((← get).seed τ)
  answer m τ k a ct g c β := do
    let v ← masksBy b m k (ct.S.erase k.i) β; let K ← get
    pure (rot (g k.i) (modq (K.x τ).1) + scale c (weight ct.S k.i • K.F a.key) + signed ct.S k.i v)
  give m k j x := b m k.i j (.tag k.kid k.i j x)
  take m k j x tag := do pure ((← b m k.i j (.tag k.kid j k.i x)) = tag)
abbrev logged : MidCode G := logs A withKey
abbrev hiddenKeys : MidCode G := logs A byPair
/-- v_i reads base in place of F_i, and the honest dealers' streams are read at Answer. If strict holds, Enter needs its
input among those kept, and Take an honest giver's gift among those given. -/
def based (strict : Prop) : MidCode G := { hiddenKeys A with
  keep := fun m κ k r g sum => do
    let b ← baseOf m k g sum
    modify fun K => { K with base := update K.base κ b, kept := (k.i, k.grp, r, k.ds, b) :: K.kept }
    byPair m k.i k.i (.keep k.i k.grp r k.ds b)
  enter := fun m κ k r g sum v => do
    let b ← baseOf m k g sum
    test ((strict → (k.i, k.grp, r, k.ds, b) ∈ (← get).kept) ∧ (← byPair m k.i k.i (.keep k.i k.grp r k.ds b)) = v)
    modify fun K => { K with base := update K.base κ b }; up (sample (unif Dig))
  answer := fun m τ k a ct g c β => do
    let v ← masksBy byPair m k (ct.S.erase k.i) β; let r ← turnsOf k
    let u ← each G.N fun j => if j ∈ k.D \ G.C then byPair m k.i j (.deal k.grp j k.i (k.ds j)) else pure 0
    let K ← get; let F := K.base a.key + ∑ j ∈ k.D \ G.C, rot (r j) (u j)
    pure (rot (g k.i) (modq (K.x τ).1) + scale c (weight ct.S k.i • F) + signed ct.S k.i v)
  take := fun m k j x tag => do
    pure ((← byPair m k.i j (.tag k.kid j k.i x)) = tag ∧ (strict → j ∉ G.C → (k.kid, j, k.i, x) ∈ m.given)) }

/-! ## The games from dealing to the Gaussian distributions -/
/-- An offer's streams less L s1: drawn at honest parties, and kept. -/
def pointsOf (m : Mem G) (grp : Bytes) (i : Party G) (d : Dig) : MidAct G (Party G → Share) := do
  let u ← each G.N fun j => if j ∈ G.C then byPair m i j (.deal grp i j d) else up (sample (unif Share))
  modify fun K => { K with points := update K.points m.next u }; pure u
def Mid.piece (K : Mid G) (o : ℕ) (k : Key G) (s : Pair) : Mid G :=
  { K with pieces := update K.pieces k.kid (update (K.pieces k.kid) k.i (K.points o, s)) }
/-- F_i from base and the pieces opened under kid. -/
def Kept.share (K : Kept G) (κ : ℕ) (k : Key G) (r : Party G → ZMod 512) : Share :=
  K.base κ + ∑ j ∈ k.D \ G.C, rot (r j) ((K.pieces k.kid j).1 k.i + line G.C k.i • modq (K.pieces k.kid j).2.1)
def dealing : MidCode G := { based A True with
  offer := fun m grp i => do
    let x ← up (sample G.piece); let sent ← shut m (.piece grp i) x (ofPlain (image A x))
    pure (sent, padded G.T i 0 (← pointsOf m grp i sent.1))
  «open» := fun _ o k => do modify fun K => K.piece o k (K.x o); pure ((← get).seed o)
  answer := fun m τ k a ct g c β => do
    let v ← masksBy byPair m k (ct.S.erase k.i) β; let r ← turnsOf k; let K ← get
    pure (rot (g k.i) (modq (K.x τ).1) + scale c (weight ct.S k.i • K.share a.key k r) + signed ct.S k.i v) }
/-- An answer is uniform but for the last of its request, which pays the debt. own is the part that holds the nonce, and
last is added to the last answer. -/
def settle (mine : Mid G → Share) (last : Mid G → Share) (m : Mem G) (k : Key G) (a : Token G) (ct : Request G)
    (c : Fin 256 → ℤ) (β : Dig) : MidAct G Share := do
  let v ← masksBy byPair m k (ct.S ∩ G.C) β; let r ← turnsOf k; let K ← get
  let pay := mine K + scale c (weight ct.S k.i • K.share a.key k r) + signed (ct.S ∩ G.C) k.i v
  if Final ct.S k.i fun j => (j, ct) ∈ m.answered then pure (pay + K.debt ct + last K) else
    let z ← up (sample (unif Share)); set { K with debt := update K.debt ct (K.debt ct + pay - z) }; pure z
def masked : MidCode G := { dealing A with
  answer := fun m τ k a ct g => settle (fun K => rot (g k.i) (modq (K.x τ).1)) 0 m k a ct }
/-- A written cell, or else G's own answer. -/
def readWhole : (x : GIn G) → Kept G → Prog (Z ⊕ Own G) (Over G V) x.Ans
  | .commit st sd, K => (K.cells (st, sd)).elim (own (.g (.commit st sd))) pure
  | x, _ => own (.g x)
/-- write, which marks the run dead only if watch holds. -/
def Mid.write (K : Mid G) (watch : Prop) (st : Label G) (sd : Seed) (v : Dig × Cover) : Mid G :=
  { K with toKept := { K.toKept.write st sd v with dead := K.dead ∨ watch ∧ ∃ d, (.inl (.commit st sd), d) ∈ K.log } }
/-- The digest and pad are drawn, and the opening waits. -/
def shutLate (m : Mem G) (x : Pair) (v : Cover) : MidAct G (Dig × Cover) := do
  let o ← up (sample (unif (Dig × Cover)))
  modify fun K => { K with fresh := o.1 :: K.fresh, x := update K.x m.next x }; pure (o.1, v + o.2)
/-- Openings are drawn when they are shown. -/
def opened (watch : Prop) : MidCode G := { masked A with
  g := fun x K => readWhole x K.toKept
  offer := fun m grp i => do
    let x ← up (sample G.piece); let sent ← shutLate m x (ofPlain (image A x))
    pure (sent, padded G.T i 0 (← pointsOf m grp i sent.1))
  «open» := fun _ o k => do
    let sp ← up (sample (unif Seed))
    modify fun K => (K.write watch (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain (image A (K.x o)))).piece o k (K.x o)
    pure sp
  commit := fun m k => do let x ← up (sample k.row.nonce); shutLate m x (tokenPad A k x)
  reveal := fun _ τ k a _ => do
    let sd ← up (sample (unif Seed))
    modify fun K => K.write watch (k.token k.i) sd (a.cm, a.sw - tokenPad A k (K.x τ)); pure sd }
def shutBare : MidAct G (Dig × Cover) := do
  let o ← up (sample (unif (Dig × Cover))); modify fun K => { K with fresh := o.1 :: K.fresh }; pure o
/-- Pieces are drawn at Open and nonces at Reveal, from the distributions given. split holds after Factor. -/
def redrawn (split : Bool) (piece : PMF Pair) (nonce : ℕ → PMF Pair) : MidCode G := { masked A with
  g := fun x K => if split then readG x K.toKept else readWhole x K.toKept
  offer := fun m grp i => do let sent ← shutBare; pure (sent, padded G.T i 0 (← pointsOf m grp i sent.1))
  «open» := fun _ o k => do
    let sp ← up (sample (unif Seed)); let s ← up (sample piece)
    modify fun K => (K.write True (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain (image A s))).piece o k s
    pure sp
  commit := fun _ _ => shutBare
  reveal := fun _ τ k a _ => do
    let sd ← up (sample (unif Seed)); let x ← up (sample (nonce #k.D))
    modify fun K => { K.write True (k.token k.i) sd (a.cm, a.sw - tokenPad A k x) with x := update K.x τ x }; pure sd }
abbrev sampled (split : Bool) : MidCode G := redrawn A split G.piece fun T => (G.row T).nonce
abbrev gaussian : MidCode G := redrawn A true (gauss₂ G.π1 G.π2) fun T => (G.row T).wide 1
def rot₂ (g : ZMod 512) (x : Pair) : Pair := (rot g x.1, rot g x.2)
/-- The last opener's piece is a numbered secret, and the last binder finds the last answer ahead. If new holds, it draws
the hash's value at its point and sets it. -/
def ahead (new : Bool) : MidCode G := { gaussian A with
  h := fun y K => if new then readH fipsCall y K.toKept else fipsCall y
  «open» := fun m o k => if Final k.D k.i (m.Opened k.kid) then do
      let sp ← up (sample (unif Seed)); let r ← turnsOf k; let s ← up (sample (gauss₂ G.π1 G.π2))
      modify fun K => { (K.write True (.piece k.grp k.i) sp
          (k.ds k.i, k.body - ofPlain (rot (-r k.i) (image A s)))).piece o k 0 with
        plant := update K.plant k.kid (K.count, image A s), secret := update K.secret K.count s, count := K.count + 1 }
      pure sp
    else (gaussian A).open m o k
  reveal := fun m _ k a ct => do
    let sd ← up (sample (unif Seed)); let g ← spinsOf ct; let K ← get
    let pad (x : Pair) := a.sw - full (enc k.row.b (rot (-g k.i) (image A x)))
    if Final ct.S k.i (m.Bound ct) then
      test (∀ j, (j, ct) ∉ m.answered)
      let p ← need (K.plant k.kid)
      let pads ← each G.N fun j => if j ∈ ct.S ∩ G.C then up (own (.pad (k.token j) (ct.L j))) else pure (K.pads ct j)
      let x ← up (sample (k.row.wide 1)); let y := point A k.row ct g (update pads k.i (pad x))
      let out ← up (if new then sample (unif Out) else fipsCall y)
      let o ← up (if new then readH fipsCall (take 48 out) K.toKept else fipsCall (take 48 out))
      let c := G.clip (sampleInBall o)
      set { K.write True (k.token k.i) sd (a.cm, pad x) with
        set := update K.set y out, z := update K.z ct (modq (scale₂ c (K.secret p.1) + (x + K.sum ct)).1)
        chal := update K.chal ct c }
    else
      let x ← up (sample (k.row.wide 1))
      set { K.write True (k.token k.i) sd (a.cm, pad x) with
        pads := update K.pads ct (update (K.pads ct) k.i (pad x)), early := update K.early ct (K.early ct + image A x)
        sum := update K.sum ct (K.sum ct + x) }
    pure sd
  answer := fun m _ k a ct _ c β => do test (∀ c' ∈ (← get).chal ct, c' = c); settle 0 (·.z ct) m k a ct c β }
end Flurry
