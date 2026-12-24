import Channels.Statement.Game
/-! # The handshake of peer links: where seeds and coins come from

A session takes 32 fresh bytes and expands them with a keyed function, on an input that holds the hedge, the time and
the peer's bytes. Here the adversary chooses hedge and time. The claim moves each bound from ideal draws to these. -/
noncomputable section
namespace Channels
open Common Consensus Classical Finset

/-- The 98 bytes drawn for the curve: 66 from which a scalar is formed, and 32 for the library's random scale. -/
abbrev Scalar := List.Vector (Fin 256) 98
instance : Nonempty Scalar := ⟨.replicate 98 0⟩
/-- What a session draws: two blocks of 32 bytes and one of 98. -/
abbrev Blocks := Key × Key × Scalar
/-- A seed is all three blocks, and coins are the first and the last. -/
def seedOf (y : Blocks) : Bytes := y.1.1 ++ y.2.1.1 ++ y.2.2.1
def coinsOf (y : Blocks) : Bytes := y.1.1 ++ y.2.2.1
/-- The ideal draws are uniform blocks. -/
def Kem.Uniform (M : Kem) : Prop := M.seeds = (unif Blocks).map seedOf ∧ M.coins = (unif Blocks).map coinsOf

variable (G : Setting) (F : Key → Bytes → Blocks) (n m N : ℕ) (fake : Option Key) {Q : Type} {R : Q → Type}
/-- The box that takes its blocks from y. -/
def boxOf (y : Prog Q R Blocks) : Box Q R where
  gen _ := (fun y => (seedOf y, G.pub (seedOf y))) <$> y
  enc _ ek input := (fun y => let x := G.enc ek (coinsOf y); (coinsOf y, x.1, G.kdf x.2 (input x.1))) <$> y
  dec _ _ seed ct input := G.kdf (G.dec seed ct) input
/-- The input of the expansion: a byte for the role, hedge and time, the peer's bytes and the namespace. -/
def input : Call → (aux : Bytes) → Bytes
  | .dial _ ns peer, aux => 0 :: aux ++ peer ++ ns
  | .listen _ ns peer ek, aux => 1 :: aux ++ peer ++ ek ++ ns
  | _, _ => []
/-- An adversary that adds hedge and time to each call. -/
abbrev Timed := Prog (Call × Bytes) (fun _ => Option Bytes) Prop
def expanded (x : Bytes) : Prog Q R Blocks := (F · x) <$> sample (unif Key)
/-- The game with expanded draws. -/
def runDrawn (A : Timed) : Keyed (Prop × State) :=
  A.serve (fun c st => answer G n m call (boxOf G (expanded F (input c.1 c.2))) fake c.1 st) start
/-- The same adversary in the game with ideal draws. -/
def Timed.plain (A : Timed) : Adversary := A.via fun c => call c.1

/-- Sessions before k draw uniform blocks, session k asks `get`, and later sessions expand. -/
def hybrid (ask : KeyCall → Prog Q R (Option Bytes)) (k : ℕ) (get : Bytes → Prog Q R Blocks) (c : Call × Bytes)
    (st : State) : Prog Q R (Option Bytes × State) :=
  let x := input c.1 c.2
  let y := if st.sessions.length < k then sample (unif Blocks) else if st.sessions.length = k then get x else expanded F x
  answer G n m ask (boxOf G y) fake c.1 st
/-- The solver against the expansion, for an event P. -/
def toSource (A : Timed) (P : Prop × State → Prop) (k : ℕ) : Asking Blocks Prop :=
  (fun r => P r.1) <$> (A.serve (hybrid G F n m fake (R := Two (fun _ => Option Bytes) fun _ => Blocks)
    (fun c => call (Sum.inl c)) k fun x => call (Sum.inr x)) start).serve (pass G N) ([], [])

/-- **Draws.** The probabilities of an event under expanded and ideal draws differ by advantages of solvers that decide
the event themselves, so the bound speaks of events that are cheap to decide. -/
def Draws : Prop := ∀ (G : Setting) (F : Key → Bytes → Blocks) (N n m : ℕ) (fake : Option Key) (A : Timed)
    (P : Prop × State → Prop), G.Uniform →
  |chance (P <$> close G N (runDrawn G F n m fake A)) - chance (P <$> close G N (run G n m fake A.plain))| ≤
    ∑ k ∈ range n, |prfOf F (toSource G F n m N fake A P k)|
/-- The solver against the expansion calls its function once at most. -/
def OneDraw : Prop := ∀ (G : Setting) (F : Key → Bytes → Blocks) (N n m : ℕ) (fake : Option Key) (A : Timed)
    (P : Prop × State → Prop) (k : ℕ), (toSource G F n m N fake A P k).Calls Sum.isRight 1

/-! ## The three theorems with expanded draws -/

/-- **Authentication, as the code draws.** -/
def DrawnAuthentication : Prop := ∀ (G : Setting) (F : Key → Bytes → Blocks) (N n m : ℕ) (γ : ℝ) (fake : Option Key)
    (A : Timed), G.Uniform → G.Spread γ →
  chance ((fun r => Broken r.2) <$> close G N (runDrawn G F n m fake A)) ≤
    authBound G n m N γ fake A.plain + ∑ k ∈ range n, |prfOf F (toSource G F n m N fake A (fun r => Broken r.2) k)|
/-- **Agreement, as the code draws**, for a dial and its first J answers. -/
def DrawnAgreement : Prop := ∀ (G : Setting) (F : Key → Bytes → Blocks) (N n m J : ℕ) (fake : Option Key) (A : Timed),
    G.Uniform → chance (Split J <$> close G N (runDrawn G F n m fake A)) ≤
      n * J * G.failure + ∑ k ∈ range n, |prfOf F (toSource G F n m N fake A (Split J) k)|
def winsDrawn (J : ℕ) (b : Bool) (A : Timed) : ℝ := chance do
  let r ← sample (unif Key)
  Wins J <$> close G N (runDrawn G F n m (if b then none else some r) A)
/-- **Secrecy, as the code draws.** -/
def DrawnSecrecy : Prop := ∀ (G : Setting) (F : Key → Bytes → Blocks) (N n m J : ℕ) (γ : ℝ) (A : Timed),
    G.Uniform → G.Spread γ →
  |winsDrawn G F n m N J true A - winsDrawn G F n m N J false A| ≤ secrecyBound G n m N J γ A.plain +
    ∑ k ∈ range n, |prfOf F (toSource G F n m N none A (Wins J) k)| +
    (∑ r : Key, ∑ k ∈ range n, |prfOf F (toSource G F n m N (some r) A (Wins J) k)|) / Fintype.card Key

/-! ## The expansion from its two parts -/

variable (mac : Key → Bytes → Blocks) (stretch : Key → Blocks)
/-- A listener takes its blocks from a keyed hash. A dialer takes one block, the seed of its KEM key, and stretches it. -/
def twoParts (e : Key) (x : Bytes) : Blocks := if x.head? = some 0 then stretch (mac e x).1 else mac e x
/-- A pseudorandom generator: tell the stretch of a uniform seed from uniform blocks. -/
def prg (D : Blocks → Closed Prop) : ℝ :=
  chance (do D (stretch (← sample (unif Key)))) - chance (do D (← sample (unif Blocks)))
def toMac (D : Asking Blocks Prop) : Asking Blocks Prop := D.via fun
  | .inl e => e.elim
  | .inr x => (fun y : Blocks => if x.head? = some 0 then stretch y.1 else y) <$> call (Sum.inr x)
def toStretch (D : Asking Blocks Prop) (z : Blocks) : Closed Prop := D.via fun
  | .inl e => e.elim
  | .inr x => if x.head? = some 0 then pure z else sample (unif Blocks)
/-- **Two parts.** Against a solver with one call, the expansion is as good as the keyed hash and the generator. -/
def TwoParts : Prop := ∀ (mac : Key → Bytes → Blocks) (stretch : Key → Blocks) (D : Asking Blocks Prop), D.Calls Sum.isRight 1 →
  prfOf (twoParts mac stretch) D = prfOf mac (toMac stretch D) + prg stretch (toStretch D) ∧
    (toMac stretch D).Calls Sum.isRight 1

end Channels
