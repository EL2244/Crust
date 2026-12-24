import MoulinMajority.Model.AllKeys
import MoulinMajority.Proof.Reduction.Plan
open Common Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Constants TheoremG Mixes eMatrix eCell dithered swapped Good)
open Shared.Gauss (Key)
open Common (Game Layer Gains Nothing Sends)
variable (C : Caps)

def pooledBy (last : Box.Output → List KeyState → X Bool) : Game Unit IdealSigner.Call.Reply Box.Output := .on Ora.law (pure ((), [])) (fun
  | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then IdealSigner.answer C (IdealSigner.step C) (.under κ (.use u)) l
      else pure (none, l)
  | x, l => IdealSigner.answer C (IdealSigner.step C) x l) last
def musOf (l : List Attempts) : List Bytes := l.flatMap (·.mus)
def apart {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (pk : PK) (mus : List Bytes) (m : Bytes) (σ : Sig) :
    Prog Q R Bool := do
  let ok ← verify hash pk m σ; let mu ← digest hash pk m; let tr ← take 64 <$> hash pk.encode
  pure (decide (ok ∧ mu ∉ mus ∧ tr ∉ mus))
def strict (good : Bool) (o : Box.Output) (l : List KeyState) : X Bool := do
  let forged ← match o.forgery with
    | some (κ, m, σ) => match l[κ]? with
      | some { live := some (pk, _), .. } => apart (fun y => call (Ora.h y)) pk (musOf (l.map KeyState.tries)) m σ
      | _ => pure false
    | none => pure false
  pure ((forged || decide (∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2)) &&
    decide (good → ∀ k ∈ l, ∀ x ∈ k.live, Good k.cls x.1.A))

structure Kept where (cls : Moulin.Proof.Class) (rho : Key) (A : Mat) (s : Pair) (tries : Attempts)
def Kept.T (k : Kept) : Vec 6 Fq := Common.image k.A k.s
def Kept.pk (k : Kept) : PK := ⟨k.rho, k.A, high (Common.image k.A k.s)⟩
inductive Ask | f (y : Bytes) | join (cls : Moulin.Proof.Class) (rho : Key) (A : Mat) (s : Pair) | use (i : ℕ) (u : IdealSigner.Use)
abbrev Ask.Reply : Ask → Type | f _ => Out | join .. => Bool | use _ u => Option u.Value
def Ask.isOra : Ask → Bool | f _ => true | _ => false
abbrev Inner := Unit → Prog Ask Ask.Reply Box.Output
abbrev Store := List Kept × Cover
def share (l : List Kept) (i : ℕ) : Caps := { C with
  blocks := C.blocks - ((l.eraseIdx i).map (·.tries.blocks.length)).sum
  opens := C.opens - ((l.eraseIdx i).map (·.tries.mus.length)).sum }
def reply (m : Moulin.Proof.Class → Chain.Mode) : (x : Ask) → Store → P (x.Reply × Store)
  | .f y, σ => (·, σ) <$> Chain.read σ.2 y
  | .join cls rho A s, σ => pure (if Passes cls.row s ∧ Good cls A then (true, σ.1 ++ [⟨cls, rho, A, s, ⟨[], []⟩⟩], σ.2)
      else (false, σ))
  | .use i u, σ => match σ.1[i]? with
    | some k => (fun | some x => (some x.1, σ.1.set i { k with tries := x.2.1 }, x.2.2) | none => (none, σ)) <$>
        Reduction.code (share C σ.1 i) (m k.cls) k.s k.cls.row k.pk k.T u (k.tries, σ.2)
    | none => pure (none, σ)
def ending (o : Box.Output) (σ : Store) : P Bool := do
  let forged ← match o.forgery with
    | some (i, m, s) => match σ.1[i]? with
      | some k => apart (Chain.read σ.2) k.pk (musOf (σ.1.map Kept.tries)) m s
      | none => pure false
    | none => pure false
  pure (forged || decide (∃ g ∈ o.guesses, ∃ k ∈ σ.1[g.1]?, Finds k.A k.T g.2))
def core (m : Moulin.Proof.Class → Chain.Mode) : Game Unit Ask.Reply Box.Output :=
  .on (fun _ : Bytes => unif Out) (pure ((), [], fun _ => none)) (reply C m) ending

def side {α : Type} (p : X α) : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) α := p.via fun z => call (Sum.inr z)
def toKeys : Layer Unit IdealSigner.Call.Reply Box.Output Unit Ask.Reply Box.Output where
  σ := List KeyState × List ℕ × Bool
  Z := Ora
  V := Ora.Ans
  ν := Ora.law
  first _ := pure ((), [], [], false)
  host
    | .ora (.h y), s => .ask (.inl (.f y)) fun o => .ret (o, s)
    | .ora z, s => .ask (.inr z) fun o => .ret (o, s)
    | .under κ (.use u), s => if κ ∈ s.2.1 then .ask (.inl (.use (s.2.1.idxOf κ) u)) fun v => .ret (v, s) else pure (none, s)
    | .under κ .publish, s => side (IdealSigner.answer C (IdealSigner.step C) (.under κ .publish) s.1) >>= fun r =>
        match r.1, r.2[κ]? with
        | some _, some k@{ live := some (pk, _), .. } => .ask (.inl (.join k.cls pk.rho pk.A k.s)) fun b =>
            .ret (r.1, r.2, if b then (s.2.1 ++ [κ], s.2.2) else (s.2.1, true))
        | _, _ => .ret (r.1, r.2, s.2)
    | x, s => (fun r => (r.1, r.2, s.2)) <$> side (IdealSigner.answer C (IdealSigner.step C) x s.1)
  last o s := pure (if s.2.2 then ⟨none, []⟩ else
    ⟨o.forgery.bind fun f => if f.1 ∈ s.2.1 then some (s.2.1.idxOf f.1, f.2) else none,
      (o.guesses.filter (·.1 ∈ s.2.1)).map fun g => (s.2.1.idxOf g.1, g.2)⟩)

def Clash : Prop := ∀ C B (v : Gains), v.Bounds IdealSigner.Call.isOra B → (pooled C).chance B ≤
  (pooledBy C (strict false)).chance B + v.collide 1 (34 * C.opens + 7) (1 / 2 ^ 512) + C.keys ^ 2 / 2 ^ 250
def Guards : Prop := ∀ C B, (pooledBy C (strict false)).chance B ≤ (pooledBy C (strict true)).chance B + C.keys * eMatrix
def Enters : Prop := ∀ C B, (pooledBy C (strict true)).chance B ≤ (core C fun _ => .real).chance ((toKeys C).run B)
def Dithers : Prop := ∀ C B, (core C fun _ => .real).chance B ≤ dithered ^ (4 * C.blocks) * (core C fun _ => .split).chance B
def Tilts : Prop := ∀ C L B cls (m : Moulin.Proof.Class → Chain.Mode), TheoremG L → Mixes → (∀ c, m c = .split ∨ m c = .sim) →
  (core C (update m cls .split)).chance B ≤ tilt C L ((core C (update m cls .sim)).chance B)
def Sets : Prop := ∀ C B (v : Gains), v.Bounds Ask.isOra B → let n := 34 * C.opens + 7
  Near ((core C fun _ => .sim).chance B) ((core C fun _ => .set).chance B) (v.freshX 1 n C.opens eCell) (v.freshE 1 n C.opens eCell)
def Swaps : Prop := ∀ C B, (core C fun _ => .set).chance B ≤ swapped ^ C.opens * (core C fun _ => .first).chance B
def Ends : Prop := ∀ C B, (core C fun _ => .first).chance ((toKeys C).run B) ≤ forging C ((toBare C).run B)
def Relays : Prop := ∀ C, (∃ ans, (toKeys C).Reads IdealSigner.Call.isOra Ask.isOra (fun _ => ()) ans (max · 1)) ∧
  (toKeys C).Steps IdealSigner.Call.isOra (onBelow Ask.isOra) (fun _ => True) 0

def capped : Game Unit IdealSigner.Call.Reply Box.Output := .on Ora.law (pure ((), [])) (IdealSigner.answer C (IdealSigner.step C)) fun o l =>
  (· && decide ((l.map (·.tries.blocks.length)).sum ≤ C.blocks ∧ (l.map (·.tries.mus.length)).sum ≤ C.opens)) <$> verdict o l
def Pools : Prop := ∀ C B, (capped C).chance B ≤ (pooled C).chance B
def Counts : Prop := ∀ (G : Setup) (A : Adversary G Win), G.Ok →
  (game (adversaryWins true)).chance A ≤ checkError G + samplerFactor G * (capped G.caps).chance ((simulator G).run A)
end MoulinMajority.AllKeys
