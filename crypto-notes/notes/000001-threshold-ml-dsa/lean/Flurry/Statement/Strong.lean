import Flurry.Statement.Ideal
/-! # The one-more form with ideal set-up, counted by complete requests

The adversary ends with a vouched string, the key in it, one message and `m` distinct signatures that the stock verifier
accepts. It wins if `m` passes the number of requests on the message under that string that all honest signers bound. At
`m = 1` this is `Forged`. This is a count and no SUF-CMA claim: after `k` complete requests any `k` signatures are no win, whether or
not the sessions produced them. Two signatures with one point `(μ, w₁)` solve ML-DSA-65's own MSIS. Otherwise one of the `m` points
belongs to no complete request, and the chain of reductions runs on a wrapper that makes the verifier's tests itself. -/
noncomputable section
open Common
namespace Flurry.Strong
open Classical Finset Function
variable {G : Setting} {Q σ α : Type} {R : Q → Type} {w : ℕ}

/-! ## The game -/
/-- A vouched string, the key in it, a formatted message and `m` signatures, for an `m` up to `w`. -/
structure Many (G : Setting) (w : ℕ) where
  (r : Vouch G) (pk : PK) (msg : Bytes) (m : ℕ) (few : m ≤ w) (sig : Fin m → Sig)
/-- The verifier's test of each signature, that they differ and that the key is the vouched one, and then `μ`, `w₁` and `c` of
each signature. -/
def readingAll (c : Code G σ R) (A : Mat) (E : (f : Many G w) → Prop → (Fin f.m → Read) → Mem G → σ → α) :
    Last G (Many G w) σ R α := fun rho f => do
  let ok ← each f.m fun i => verify c.callH f.pk f.msg (f.sig i)
  let x ← each f.m fun i => recompute c.callH f.pk f.msg (f.sig i)
  pure (E f ((∀ i, ok i) ∧ Injective f.sig ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A)) x)
/-- The probability of an event of the game, with ideal pair keys. -/
def odds (𝒜 : Player G (Many G w)) (E : Many G w → Prop → Mem G → Prop) : ℝ := Pr (aside GIn.law do
  let A ← sample (unif Mat); let p ← sample (unif _)
  play (real A) A ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (readingAll (real A) A fun f ok _ m _ => E f ok m))
/-- All signatures pass, and they outnumber the complete requests. -/
def Outnumbers (f : Many G w) (ok : Prop) (s : Mem G) : Prop := ok ∧ (complete s f.r f.msg).encard < f.m
/-- The same under a key for which an honest party vouched. -/
def Beyond (f : Many G w) (ok : Prop) (s : Mem G) : Prop := s.Backs f.r ∧ Outnumbers f ok s

/-! ## The wrapper and the reductions -/
/-- A call of `H` by the adversary. -/
def askH (y : Bytes) : Prog (Call G) Call.Reply Out := (fun r : Option Out => r.getD 0) <$> call (Call.h y)
/-- The adversary, then the verifier's tests made by calls of its own. It hands in the string, the key, the message, and `m`
bytes if all tests pass, at distinct points if the key begins with the game's `ρ`, or else no byte. -/
def wrap (𝒜 : Player G (Many G w)) : Player G (Forgery G) := fun rho A => do
  let f ← 𝒜 rho A
  let ok ← each f.m fun i => verify askH f.pk f.msg (f.sig i)
  let x ← each f.m fun i => recompute askH f.pk f.msg (f.sig i)
  let good := (∀ i, ok i) ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A ∧ Injective fun i => (x i).2.1)
  pure ⟨f.r, f.pk, f.msg, ⟨.replicate (if good then f.m else 0) 0, 0, fun _ => false⟩⟩
/-- The wrapper's event: an honest party vouched, and the count of bytes passes the count of complete requests. -/
def Past : Event G := fun f _ s => s.Backs f.r ∧ (complete s f.r f.msg).encard < f.sig.ct.length
/-- **To SelfTargetMSIS.** It runs the adversary with the target as the key with the number `τ`, and outputs a signature whose
point the simulator did not set. -/
def toSis (𝒜 : Player G (Many G w)) (τ : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target :=
  let c := sim a.2 (solo (target a.2 t τ))
  aside Own.law (play (guard c) a.2 .empty 𝒜 (readingAll c a.2 fun f _ x _ K =>
    (((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD
      ([], 0, 0) : World.Target)))
/-- **To MSIS.** It runs the game itself, and outputs the difference of `z` between two signatures with one `w₁`. -/
def toMsis (𝒜 : Player G (Many G w)) (a : Rho × Mat) : World.rom.Prog (Vec 5 Fq × Vec 6 Fq) := aside GIn.law do
  let p ← sample (unif _)
  play (real a.2) a.2 ⟨(pairKey · p), 0, 0, 0⟩ 𝒜 (readingAll (real a.2) a.2 fun f _ x _ _ =>
    let d := epsilon fun d => ∃ i j, i ≠ j ∧ (x i).2.1 = (x j).2.1 ∧ d = (f.sig i).z - (f.sig j).z
    (d, -a.2.app d))

/-! ## The claim -/
/-- All terms: MSIS if two signatures may be output, and the terms of `IdealBound` at the wrapper, whose tests add `7 w` hash
calls. -/
def terms (eS a1 a2 : ℝ) (𝒜 : Player G (Many G w)) (qS qD v : ℕ) (r : Rules) : ℝ :=
  (if 1 < w then World.rom.msis65 (toMsis 𝒜) else 0) +
    Flurry.terms eS Past (wrap 𝒜) qS qD v (.of (r.under id (7 * w)) (mine G qS) G.N qD v)
      (keyTerms a1 a2 Past (wrap 𝒜) v fun τ => World.rom.stmsis65 (toSis 𝒜 τ))
/-- **One-more unforgeability with ideal set-up.** -/
def IdealBound : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 →
  ∀ (w : ℕ) (𝒜 : Player G (Many G w)) qS qD v r, Sends 𝒜 qS qD v → Obeys r 𝒜 → odds 𝒜 Beyond ≤ terms eS a1 a2 𝒜 qS qD v r
end Flurry.Strong
