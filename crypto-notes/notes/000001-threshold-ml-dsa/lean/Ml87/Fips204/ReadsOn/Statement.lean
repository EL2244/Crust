import Ml87.Fips204.Counters.Ball
import Ml87.Glaze.Common.Hardness
-- A copy of `Fips204.ReadsOn.Statement` at the constants of ML-DSA-87, cut to the step on random oracles and to `Standard`.
/-! # From 256 bytes of SampleInBall to code that reads on

The games read SampleInBall on the 256 bytes of one answer of the hash. The standard reads on where these run out, that is, where the answer is *short* (`LongBall.short`).
This file transfers a bound on a game to each game that runs as the first until an answer is short and then does anything. Such games arise from parties and verifiers that
read on, that stop at a later bound or that refuse.

* On a random oracle the step costs 2^-331 for each classical call (`Lifts`), or the gain of a search (`LiftsGames`).
* At a fixed hash, `whole X` is a function of the games' type at which their verifier is Verify with no bound on
  SampleInBall, for messages that are not empty (`Standard`).
* `Onward` and `Instances` show that the game in which all honest code reads on is among the games covered. The bytes past the first 256 are any
  fixed function, which the adversary knows. -/
noncomputable section
namespace ReadsOn
open Common Common.Hop Fips204.LongBall Classical
open Fips204 (Xof Bound ml87 stream expandA verifyInternal pkDecode sigDecode toPK toSig)
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Games that agree up to a short answer -/
/-- The second program draws and calls as the first until a call z gets an answer in bad z, and from there on does anything.
Where no such answer comes, the results meet r. -/
inductive Until (bad : (z : Z) → Set (V z)) (r : α → β → Prop) : Prog Z V α → Prog Z V β → Prop
  | ret {a b} : r a b → Until bad r (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ c, Until bad r (k c) (k' c)) → Until bad r (.draw p k) (.draw p k')
  | ask (z : Z) {k k'} : (∀ v ∉ bad z, Until bad r (k v) (k' v)) → Until bad r (.ask z k) (.ask z k')
/-- Where the hash H stands among the oracles Z: short z holds the answers to the call z that are short answers of H. S is the set of short answers. -/
structure HashAt (ν : (z : Z) → PMF (V z)) (S : Set Out := Fips204.LongBall.short) where
  (isH : Z → Bool) (read : (z : Z) → V z → Out) (uniform : ∀ z, isH z → (ν z).map (read z) = unif Out)
variable {ν : (z : Z) → PMF (V z)} {S : Set Out}
def HashAt.short (H : HashAt ν S) (z : Z) : Set (V z) := {v | H.isH z ∧ H.read z v ∈ S}
/-- p is the run of a game with its adversary, on the random oracles ν. Each run that agrees with it up to a short answer of H, and
that wins without one only where p wins, is won with chance at most x. -/
def Within (H : HashAt ν S) (p : Prog Z V Prop) (x : ℝ) : Prop :=
  ∀ p', Until H.short (fun a b => b → a) p p' → (Env.random ν).Pr p' ≤ x
/-- The step for a classical run with at most n calls of H in all: those of the adversary, the honest parties and the verifier. Where the results
are equal the step leads both ways. -/
def Lifts : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (H : HashAt ν) p (n : ℕ), Law.Calls H.isH p n →
  Within H p ((Env.random ν).Pr p + n / 2 ^ 331) ∧
  ∀ p', Until H.short Eq p p' → |(Env.random ν).Pr p - (Env.random ν).Pr p'| ≤ n / 2 ^ 331

/-- A second game on the oracles of Γ, with states of its own. From states that correspond, it answers oracle calls, which o marks, as Γ does, and each
other step agrees with that of Γ up to a short answer and ends in states that correspond. On other states it does anything. -/
structure Follows (Γ : Game I R α) (H : HashAt Γ.ν S) (o : Q → Bool) where
  (σ : Type) (same : Γ.σ → σ → Prop)
  (first : Prog Γ.Z Γ.V (I × σ)) (host : (x : Q) → σ → Prog Γ.Z Γ.V (R x × σ)) (last : α → σ → Prog Γ.Z Γ.V Bool)
  (starts : Until H.short (fun y y' => y.1 = y'.1 ∧ same y.2 y'.2) (raise (Γ.first ())) first)
  (oracle : ∀ x s s', o x → same s s' → Until (fun _ => ∅) (fun y y' => y.1 = y'.1 ∧ same y.2 y'.2) (raise (Γ.host x s)) (host x s'))
  (moves : ∀ x s s', ¬ o x → same s s' → Until H.short (fun y y' => y.1 = y'.1 ∧ same y.2 y'.2) (raise (Γ.host x s)) (host x s'))
  (ends : ∀ a s s', same s s' → Until H.short (fun b b' => b' = true → b = true) (raise (Γ.last a s)) (last a s'))
/-- A wins each such game with chance at most x. Here A may read its oracles everywhere, as the shadow of a quantum adversary does. -/
def WithinGames (Γ : Game I R α) (H : HashAt Γ.ν S) (o : Q → Bool) (A : I → Prog Q R α) (x : ℝ) : Prop :=
  ∀ F : Follows Γ H o, (Game.on Γ.ν F.first F.host F.last).chance A ≤ x
/-- The step for a game that answers an oracle call by at most k calls and makes at most n calls of H of its own, against classical and quantum
adversaries (`LongBall.Gain` gives the term in numbers). -/
def LiftsGames : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) (H : HashAt Γ.ν) o (A : I → Prog Q R α) (v : Gains) (k n : ℕ),
  Γ.Profile o (fun _ => false) (fun _ => k) → v.Bounds o A → Γ.Own o (onSide H.isH) A n →
  WithinGames Γ H o A (Γ.chance A + max 0 (v.search k n (1 / 2 ^ 331)))

/-! ## Code that reads on -/
/-- The standard's SampleInBall on the first m bytes of the stream s. -/
def ball (s : ℕ → Fin 256) (m : ℕ) : Option Fips204.R := Fips204.sampleInBall ml87 ⟨fun _ => s, fun _ => s⟩ ⟨m, 0, 0, 0⟩ []
/-- The first 256 bytes of a stream. -/
def cut (s : ℕ → Fin 256) : Out := fun i => s i
/-- The first 256 bytes do not suffice, and some 256 bytes give the challenge that the standard gets from the whole stream. -/
def Late (s : ℕ → Fin 256) : Prop := cut s ∈ short ∧ ∃ o : Out, ∃ m, ∃ c ∈ ball s m, c ∈ ball (stream o) 256
/-- 256 bytes from which the games' SampleInBall gets the challenge of the whole stream. They are the first 256 if these suffice, or if the standard never ends. -/
def onward (s : ℕ → Fin 256) : Out := if h : Late s then h.2.choose else cut s
def Onward : Prop := ∀ s, (cut s ∉ short → onward s = cut s) ∧
  ∀ m, ∀ c ∈ ball s m, onward s ∉ short ∧ Common.sampleInBall (onward s) = c.get
/-- The hash of the games for code that reads on. Inputs of 64 bytes are commitment hashes. Keys, the inputs for the commitment hash and the inputs for μ of messages that are not empty have other lengths. -/
def whole (X : Xof) (x : Bytes) : Out := if x.length = 64 then onward (X.H x) else X.out x
/-- At `whole X` the games' verifier accepts what Verify on bytes accepts at some bound on SampleInBall, and no more if SampleInBall ends. The message is not empty, as in each format of the standard. A signer's commitment hash and
challenge are the standard's. -/
def Standard : Prop := ∀ X : Xof,
  (∀ (b : Bound) pk M sig, pk.length = 2592 → M ≠ [] → ∀ A ∈ expandA ml87 X b (pkDecode ml87 pk).1,
    let stock := ∃ m, verifyInternal ml87 X { b with ball := m } pk M sig = some true
    let model := sig.length = 4627 ∧ ∃ ct z h, sigDecode ml87 sig = (ct, z, some h) ∧
      fixed (whole X) (accepts (call : Bytes → P Out) 75 (toPK pk A) M (toSig ct z h)) = PMF.pure True
    (stock → model) ∧ ((∃ m, (ball (X.H (sigDecode ml87 sig).1) m).isSome) → model → stock)) ∧
  ∀ (mu : Bytes) w1, mu.length = 64 → let ct := X.h (mu ++ Common.w1Encode w1) 64
    ∀ b, ∀ c ∈ Fips204.sampleInBall ml87 X b ct, fixed (whole X) (challengeOf (call : Bytes → P Out) mu w1) = PMF.pure (ct, c.get)

/-- The stream whose first 256 bytes are o and whose byte i is later i from there on. -/
def join (o : Out) (later : ℕ → Fin 256) (i : ℕ) : Fin 256 := if h : i < 256 then o ⟨i, h⟩ else later i
/-- The code p, where each answer v to a call z is read as re z v. -/
def reading (re : (z : Z) → V z → V z) (p : Prog Z V α) : Prog Z V α := p.via fun z => re z <$> call z
/-- Let re change only answers in bad, such as short ones. A run in which the first step, the answers to messages and the last step read through re is among the runs and games
covered, and so is a run that reads through re as a whole. For H alone, reading on into any later bytes is such a map, and through it
code on X reads `whole X`. -/
def Instances : Prop :=
  (∀ (I Q Z α σ : Type) (R : Q → Type) (V : Z → Type) (bad : (z : Z) → Set (V z)) (re : (z : Z) → V z → V z),
    (∀ z, ∀ v ∉ bad z, re z v = v) → (∀ (β : Type) (p : Prog Z V β), Until bad Eq p (reading re p)) ∧
    ∀ (β : Type) (o : Q → Bool) first (host : (x : Q) → σ → Prog Z V (R x × σ)) (last : α → σ → Prog Z V β) (A : I → Prog Q R α),
      Until bad Eq (play first host last A) (play (reading re first)
        (fun x s => if o x then host x s else reading re (host x s)) (fun a s => reading re (last a s)) A)) ∧
  (∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) (S : Set Out) (H : HashAt Γ.ν S) o (re : (z : Γ.Z) → Γ.V z → Γ.V z), (∀ z, ∀ v ∉ H.short z, re z v = v) →
    ∀ A x, WithinGames Γ H o A x → (Game.on Γ.ν (reading re (raise (Γ.first ())))
      (fun x s => if o x then raise (Γ.host x s) else reading re (raise (Γ.host x s))) fun a s => reading re (raise (Γ.last a s))).chance A ≤ x) ∧
  ∀ later : Bytes → ℕ → Fin 256, let re (x : Bytes) (o : Out) := if x.length = 64 then onward (join o (later x)) else o
    (∀ x, ∀ o ∉ short, re x o = o) ∧
    ∀ X : Xof, (∀ x i, 256 ≤ i → X.H x i = later x i) → ∀ (β : Type) (p : P β), fixed X.out (reading re p) = fixed (whole X) p

/-- A world on random oracles. `World.rom` and `World.romWith` are cases. -/
def world (ν : (z : Z) → PMF (V z)) (hash : Bytes → Prog Z V Out) (μ : PMF (Rho × Mat)) : World := ⟨Z, V, .random ν, hash, sample μ⟩
/-- The assumed problems with SampleInBall on 256 bytes and with a challenger that reads on differ by 2^-331 for each call of H, for the same solver. -/
def Problems : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (H : HashAt ν) hash μ (re : (z : Z) → V z → V z) (n : ℕ),
  (∀ x, (hash x).Calls H.isH 1) → (∀ z, ∀ v ∉ H.short z, re z v = v) →
  let W := world ν hash μ; let W' := world ν (fun x => reading re (hash x)) μ
  (∀ b₁ b₂ B, (∀ a t, Law.Calls H.isH (B a t) n) → |W.stmsis b₁ b₂ B - W'.stmsis b₁ b₂ B| ≤ (n + 2 : ℕ) / 2 ^ 331) ∧
  (∀ full χ ω B, (∀ k, Law.Calls H.isH (B k) n) → |W.nma full χ ω B - W'.nma full χ ω B| ≤ (n + 4 : ℕ) / 2 ^ 331) ∧
  ∀ full L (m : ℕ) B, (∀ k, Law.Calls Sum.isLeft (B k) n ∧ Law.Calls Sum.isRight (B k) m) →
    |W.euf87 full L B - W'.euf87 full L B| ≤ (n + (2 * L + 2) * m + 4 : ℕ) / 2 ^ 331
/-- Agreement passes to sequences and to programs under hosts that agree, so it reaches games that nest such parts. -/
def Nests : Prop := ∀ (Q Z α β σ : Type) (R : Q → Type) (V : Z → Type) (bad : (z : Z) → Set (V z)), (∀ p : Prog Z V α, Until bad Eq p p) ∧
  (∀ (p p' : Prog Z V α) (f f' : α → Prog Z V β), Until bad Eq p p' → (∀ a, Until bad Eq (f a) (f' a)) → Until bad Eq (p >>= f) (p' >>= f')) ∧
  (∀ (h h' : (x : Q) → σ → Prog Z V (R x × σ)) (A : Prog Q R α) s, (∀ x s, Until bad Eq (h x s) (h' x s)) → Until bad Eq (A.serve h s) (A.serve h' s)) ∧
  ∀ (h h' : (x : Q) → Prog Z V (R x)) (A : Prog Q R α), (∀ x, Until bad Eq (h x) (h' x)) → Until bad Eq (A.via h) (A.via h')

/-! ## Where H stands -/
/-- H alone, as in `World.rom`. -/
def alone : HashAt (V := fun _ : Bytes => Out) fun _ => unif Out := ⟨fun _ => true, fun _ o => o, fun _ _ => PMF.map_id _⟩
/-- H beside further oracles, as in `World.romWith`. -/
def beside (ν : (z : Z) → PMF (V z)) : HashAt (V := Two (fun _ : Bytes => Out) V) fun | .inl _ => unif Out | .inr z => ν z :=
  ⟨Sum.isLeft, fun | .inl _, o => o | .inr _, _ => 0, fun | .inl _, _ => PMF.map_id _ | .inr _, h => nomatch h⟩
/-- At both places the answers that count as short are those of H. -/
def Marks : Prop := (∀ y o, o ∈ alone.short y ↔ o ∈ short) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) y o, o ∈ (beside ν).short (.inl y) ↔ o ∈ short
end ReadsOn
