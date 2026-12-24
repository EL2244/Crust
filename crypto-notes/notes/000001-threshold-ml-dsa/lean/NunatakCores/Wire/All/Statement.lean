import NunatakCores.Wire.Statement
import NunatakCores.Entries.Statement
/-! # Nunatak on cores: signing on messages, with all honest entries

The game of `Wire.Statement` over the functionality of `Entries.Statement`: each honest signer enters with masks and bits of its own, and sends
`8 m_j + u_j` under pads in the last step. Points, pads, tags and what stays ideal are as there. The set `C⁺` whose points the adversary names may differ from
the sets whose bits and terms it sees. Each key has tag keys and pads of its own. -/
noncomputable section
namespace NunatakCores.Wire.All
open Classical Finset Function Common Common.KeyOnly Entries
variable {p : Profile} {Γ : Parties} {R : Rings Γ}

variable (p R) in
abbrev Move := Entries.Move p Γ × Named R
abbrev Move.Reply (x : Move p R) : Type := x.1.Reply × Option (Message p R)
/-- Each move also shows the book. -/
abbrev Move.Shows (x : Move p R) : Type := x.Reply × Book p Γ
variable (p R) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Move p R) (Two (fun _ => Out) Move.Shows) α
variable (p R) in
abbrev State := Entries.State p Γ × Links p R
/-- `8 m_j + u_j`. -/
def mine (masks : Name → Γ.Party → Pair) (bits : Name → Entries.Bits Γ) (r : Request p Γ) (a : Name) (j : Γ.Party) : Vec 5 ℤ :=
  released {j} (masks a) (bits (r.plan a.1 a.2).nonce)
variable (e : Extra Γ) (C' : Finset Γ.Party) (Q : ℕ) (key : Key) (k : Γ.Party → R.Keys)
/-- The message of `j` under `l`, on the values of an attempt that was rounded. -/
def post (N : Named R) (B : Book p Γ) (X : Full p Γ) (U : Name → High) (W : Links p R) (j : Γ.Party) (l : Label p) :
    PMF (Option (Message p R) × Links p R) :=
  let a := l.attempt
  match B.requests[a.1]?, B.rounds a with
  | some r, some (ρ, _) =>
    let x := X.draw a (U a); let own := mine X.masks X.bits r a j
    let w := x.top ⟨⟨default, 0, 0⟩, fun b => X.named ((X.plans a).block b), 0⟩ ρ
    W.send (Γ.honest r.crew) j l (term C' r.crew j { N with rest := own } { shared key.2 k N.theta (bitsOf p ρ.J w) x with own } l)
  | _, _ => .pure (none, W)
/-- One move. -/
def move : (x : Move p R) → State p R → P (x.Reply × State p R)
  | (.old (.act n (.finish i j ψ)) _, N), ((M, B, s), W) => match waits B (n, i) j with
    | some v => if N.reply + W.kept (n, i) v j = R.tag (k j) (told B (n, i) v.top v.low ψ) then
        if Passes p ψ then
          let B := { B.close j (n, i) with sent := update B.sent (n, i) (insert j (B.sent (n, i))) }
          (fun o => ((some none, o.1), (M, B, s), o.2)) <$> sample (post C' key k N B s.1 s.2 W j (.release (n, i) v ψ))
        else pure ((some none, none), (M, B.close j (n, i), s), W)
      else pure ((none, none), (M, B, s), W)
    | none => pure ((none, none), (M, B, s), W)
  | (.old x h, N), (s, W) => do
    let o ← Entries.move e Q key (.old x h) s
    (fun m => ((o.1, m.1), o.2, m.2)) <$> sample ((sends o.2.2.1 x o.1).elim (.pure (none, W)) fun z =>
      post C' key k N o.2.2.1 o.2.2.2.1 o.2.2.2.2 W z.1 z.2)
  | (.step n x, _), (s, W) => (fun o => ((o.1, none), o.2, W)) <$> Entries.move e Q key (.step n x) s
variable (p R) in
/-- The state with the tag keys of corrupt signers. -/
abbrev Held := State p R × (Γ.Party → R.Keys)
def start : Held p R := ((({}, {}, {}, 0), {}), ({} : Named R).bad)
def after (B : Book p Γ) (bad : Γ.Party → R.Keys) : Move p R → Γ.Party → R.Keys
  | (.old x _, N) => named B bad (x, N)
  | _ => bad
def step (x : Move p R) (s : Held p R) : P (x.Shows × Held p R) :=
  (fun o => ((o.1, o.2.1.2.1), o.2, after s.1.1.2.1 s.2 x)) <$> move e C' Q key (keys s.2 k) x s.1
variable (R) in
/-- A key, and tag keys for the honest signers. -/
def dealt : PMF (Key × (Γ.Party → R.Keys)) := do
  let key ← ideal Stock.key; pure (key, ← unif _)
/-- The game for one key. -/
def game (A : Player p R (Bytes × Sig)) : P Prop := do
  let d ← sample (dealt R)
  let ((msg, σ), (s, _), _) ← A.serve (σ := Held p R) (fun
    | .inl x, s => (·, s) <$> call x | .inr x, s => step e C' Q d.1 d.2 x s) start
  pure ((← accepts call 55 d.1.pub.pk msg σ) ∧ msg ∉ s.2.1.signed)

/-! ## The reduction to one hidden signer -/
def ask (x : Call p Γ) (N : Named R := {}) : Wire.Player p R (Wire.Move.Shows (x, N)) := call (R := Two (fun _ => Out) Wire.Move.Shows) (.inr (x, N))
/-- The act of batch `n` that makes a call of the functionality. -/
def toAct (n : ℕ) : (y : Bytes ⊕ Ask p) → Wire.Player p R (Two (fun _ => Out) Ask.Reply y)
  | .inl x => call (R := Two (fun _ => Out) Wire.Move.Shows) (.inl x)
  | .inr (.nonce a v rest) => (·.1.1) <$> ask (.act n (.nonce a.2 v rest))
  | .inr (.enter a _ T) => (·.1.1) <$> ask (.act n (.enter a.2 T))
  | .inr (.showNonce m) => (·.1.1) <$> ask (.act n (.showNonce m))
  | .inr (.showBlock b) => (·.1.1) <$> ask (.act n (.showBlock b))
  | .inr (.spoil a) => (·.1.1) <$> ask (.act n (.showAttempt a.2))
  | .inr _ => pure none
/-- The masks and bits of the signer that ends an attempt. -/
def rest (B : Book p Γ) (W : Side p Γ) : Call p Γ → Vec 5 ℤ
  | .act n (.finish i j _) => B.requests[n]?.elim 0 fun r => mine W.masks W.bits r (n, i) j
  | _ => 0
/-- The steps run as in `Entries.relay`, through acts of the game on messages. A rounding calls no functionality, so it is passed on apart. -/
def relay : (x : Move p R) → Entries.Notes p Γ × Book p Γ × Side p Γ → Wire.Player p R (x.Reply × Entries.Notes p Γ × Book p Γ × Side p Γ)
  | (.old x _, N), (M, B, W) => (fun o => (o.1, M, o.2, W)) <$> ask x { N with rest := rest B W x }
  | (.step n x, _), (M, B, W) => do
    let o ← (Entries.relay e Q (.step n x) (M, B, W)).via (toAct n)
    match x, o.1 with
    | .round i ρ void, some _ => (fun _ => ((o.1, none), o.2)) <$> ask (.act n (.round i (M.turned (n, i) ρ) void))
    | _, _ => pure ((o.1, none), o.2)
/-- The book of the game with all entries, which holds no entry of `h` and no shown item. -/
def outward (B : Book p Γ) : Book p Γ := { B with entered := fun _ => none, tries := 0, shown := ∅ }
def hide {α : Type} (A : Player p R α) : Wire.Player p R α :=
  Prod.fst <$> A.serve (fun
    | .inl x, s => (·, s) <$> call (R := Two (fun _ => Out) Wire.Move.Shows) (.inl x)
    | .inr x, s => (fun o => ((o.1, outward o.2.2.1), o.2)) <$> relay e Q x s) ({}, {}, {})

/-! ## Many keys -/
variable (p R) in
abbrev AnyPlayer (K : ℕ) := Prog (Bytes ⊕ Fin K × Move p R) (Two (fun _ => Out) fun x => x.2.Shows) (Fin K × Bytes × Sig)
variable {K : ℕ}
/-- The game with `K` keys under one profile and one corrupt set. -/
def gameMany (A : AnyPlayer p R K) : P Prop := do
  let d ← sample (each K fun _ => dealt R)
  let ((n, msg, σ), st) ← A.serve (σ := Fin K → Held p R) (fun
    | .inl x, st => (·, st) <$> call x
    | .inr x, st => (fun r => (r.1, update st x.1 r.2)) <$> step e C' Q (d x.1).1 (d x.1).2 x.2 (st x.1)) fun _ => start
  pure ((← accepts call 55 (d n).1.pub.pk msg σ) ∧ msg ∉ (st n).1.1.2.1.signed)
/-- The adversary against one key. It guesses a place for this key, and runs the other keys itself. -/
def anyKey [NeZero K] (A : AnyPlayer p R K) : Player p R (Bytes × Sig) := do
  let n ← sample (unif (Fin K)); let d ← sample (each K fun _ => dealt R)
  let ask := call (R := Two (fun _ => Out) (Move.Shows (p := p) (R := R)))
  (·.1.2) <$> A.serve (σ := Fin K → Held p R) (fun
    | .inl x, st => (·, st) <$> ask (.inl x)
    | .inr x, st => if x.1 = n then (·, st) <$> ask (.inr x.2) else
      (fun r => (r.1, update st x.1 r.2)) <$> (step e C' Q (d x.1).1 (d x.1).2 x.2 (st x.1)).via fun y => ask (.inl y)) fun _ => start

/-! ## The claims -/
/-- **One hidden signer, on messages.** -/
def Hides : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (e : Extra Γ) (C' : Finset Γ.Party) (Q : ℕ)
    (A : Player p R (Bytes × Sig)), e.Ok → Pr (game e C' Q A) = Pr (Wire.game C' Q (hide e Q A)) ∧
  ∀ h m, Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
    Law.Calls Sum.isLeft (hide e Q A) (h + 4 * m) ∧ Law.Calls Sum.isRight (hide e Q A) (2 * m)
/-- **The theorem on messages,** for `K` keys and all honest entries. -/
def Unforgeable : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (e : Extra Γ) (C' : Finset Γ.Party) (Q K : ℕ) [NeZero K]
    (A : AnyPlayer p R K) (h m : ℕ) (ε : ℝ), p.Ok → e.Ok → R.Ok ε → Γ.C ⊆ C' → #C' = Γ.f →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Pr (gameMany e C' Q A) ≤ K * (bound Q (simulate C' Q (hide e Q (anyKey e C' Q A))) (h + 16 * m) (2 * m) + 2 * m * ε)
/-- **In numbers,** at up to `2^67` attempts a key, `h + 16 m ≤ 2^128`, `2^99` other calls and tags that fail with a chance of `2^-252`. -/
def InNumbers : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (e : Extra Γ) (C' : Finset Γ.Party) (Q K : ℕ) [NeZero K]
    (A : AnyPlayer p R K) (h m : ℕ) (ε : ℝ), p.Ok → e.Ok → R.Ok (1 / 2 ^ 252) → Γ.C ⊆ C' → #C' = Γ.f →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → Q ≤ 2 ^ 67 → h + 16 * m ≤ 2 ^ 128 → m ≤ 2 ^ 99 →
  let B := simulate C' Q (hide e Q (anyKey e C' Q A))
  (∀ n < Q, (∀ copies, |World.rom.mlwe p.mask (detach Q B copies n)| ≤ ε) ∧ World.rom.mlwe p.mask (swap Q B n) ≤ ε) →
  Pr (gameMany e C' Q A) ≤ K * (World.rom.nma65 true (forger Q B) + 3 * Q * ε + 1 / 2 ^ 231 + m / 2 ^ 251)
end NunatakCores.Wire.All
