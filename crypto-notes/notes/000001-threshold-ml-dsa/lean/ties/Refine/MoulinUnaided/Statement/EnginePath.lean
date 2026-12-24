import Refine.MoulinUnaided.Statement.EngineModel
/-! # A run of the steps is a run of the model's party

The claim takes a run of the steps that refuses nothing, and replies of the model that hold what the steps read. Then the
model's party, on the first draws that the upload reads, has a path with these replies on which its five messages of the
engine have the bytes that the steps send. Each draw on it takes the value that the code's sampler for its law reads from a
stream, and Tables holds these samplers to the model's. Which stream serves which draw is fixed by the steps, and Apart shows that no two draws share bytes. The rounds of the program between the products and toss 2 enter as any path of
their own. The path is for loose inputs 0, so its dealing in message 2 is not that of a key session. -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Finset Common _root_.Moulin.Engine
open Refine.MoulinUnaided.Wire (Calls Stream Landed)
open _root_.Moulin (Fp)
variable {G : Setup}

/-- Which values may answer a draw from a law, and which may answer a coin with n sides. -/
structure Rule where (draw : Dist → ℤ → Prop) (coin : ℕ → ℤ → Prop)
/-- The values that the code's samplers read from a stream under one of the keys: by the table or the chain of a law, by
rejection for an interval, and prime by prime below Q. Coins of 2^1000 sides or more are tosses and vectors of uniform values,
which stay free. -/
def Sampled (H : Calls) (keys : List Bytes) : Rule where
  draw l z := ∃ dk ∈ keys, ∃ title k i, match l with
    | .small => z = small H dk title k i | .wide n last => z = chain H dk n last title k i | .around .. => False
  coin n z := 2 ^ 1000 ≤ n ∨ ∃ dk ∈ keys, ∃ title k i, n % 2 = 0 ∧ z = interval H dk (n / 2) title k i + (n / 2 : ℕ) ∨
    n = Q ∧ z = inTurn .Q1 4608 (stream H dk title k) i
/-- The keys of draws of the four steps that draw. -/
def keysOf (f : ℕ → Stream) : List Bytes := [1, 2, 3, 6].map fun n => (f n).first 64
/-- A path answers each coin and each draw by a value that the rule A allows, and lists the messages with their replies. -/
inductive PathBy (A : Rule) {α : Type} : PartyProg G α → List (Sent G × Got G) → α → Prop
  | ret (a) : PathBy A (.ret a) [] a
  | coin {n k t a} (i) : A.coin (n + 1) i.val → PathBy A (k i) t a → PathBy A (.coin n k) t a
  | draw {l k t a} (z) : A.draw l z → PathBy A (k z) t a → PathBy A (.ask (.draw l) k) t a
  | send {m k t a} (r) : PathBy A (k r) t a → PathBy A (.ask (.send m) k) ((m, r) :: t) a
/-- A path with any values. -/
abbrev Path {α : Type} : PartyProg G α → List (Sent G × Got G) → α → Prop := PathBy ⟨fun _ _ => True, fun _ _ => True⟩
/-- A run of the steps from the scene D on the replies l n, which refuses nothing and gets back its own listed entries (C2).
The model's replies r n hold what the steps read. Reply 3 holds no field of the ring, so it leaves the scene's fields as they are. -/
def Ran (H : Calls) (j : Party G) (D : Scene G) (f : ℕ → Stream) (l : ℕ → Landed) (a : ℕ → ℕ) (t : ℕ → Wire.Coin) (r : ℕ → Got G)
    (weigh : Stream → Form × Fp) (s₃ s₅ : Held G) (b : ℕ → List Bytes) (shares : List Fp) : Prop :=
  let s₁ := Held.upload H j (f 1) D; let s₂ := s₁.1.jointKey H j (l 1) (a 1) (f 2) (co (Moulin.Engine.padOf (r 1).held))
  let Own (n k : ℕ) := (l n).entry (a n + k) ((signers D).idxOf j) = (b n).getD k []
  (∀ i e, In 16 (D.s.Ae i e)) ∧ b 1 = s₁.2.1 ∧ b 2 = s₂.2 ∧ ∃ s₄ s₆,
    s₂.1.multiply H j (l 2) (a 2) (t 1) (f 3) = .ok (s₃, b 3, shares) ∧ s₃.projected (l 3) (a 3) = .ok s₄ ∧
    s₄.commit H j (t 2) (f 6) weigh = .ok (s₅, b 6) ∧ s₅.respond H j (l 6) (a 6) (t 3) = .ok (s₆, b 8) ∧
    s₆.finish (l 8) (a 8) = .ok () ∧ Own 1 0 ∧ Own 6 36 ∧ Own 8 0 ∧
    (r 1).body.ring = got D (l 1) (a 1) .upload ∧ (r 2).body.ring = got D (l 2) (a 2) .jointKey ∧ (r 2).coin.1 = s₃.D.c1 ∧
    (r 3).body.ring = s₃.D.V ∧ (r 3).body.pr = s₄.pr ∧ (r 6).body.ring = got D (l 6) (a 6) .commit ∧
    challenge (r 7).coin.2.2 = s₆.γ ∧ (r 8).body.ring = got D (l 8) (a 8) .respond
/-- The program's rounds and toss 2 lead from the scene after the products to that of the commit step. -/
def Between (j : Party G) (r : ℕ → Got G) (s₃ s₅ : Held G) (σ : Var → Fp) (between : List (Sent G × Got G)) (kept : Kept G) : Prop :=
  ∃ w, Path (s₃.D.middle j σ (r 2).given 0 (r 3)).run between (some (kept, { s₅.D with c2 := (s₅.D.c2.1, w) }))
def OnPath : Prop := ∀ (G : Setup) H (j : Party G) D f l a t r weigh s₃ s₅ b shares, Ran H j D f l a t r weigh s₃ s₅ b shares →
  let x := drawnOf H ((f 1).first 64) j 0
  ∃ (σ : Var → Fp) (m : ℕ → Sent G), (∀ k c, σ (.inl (k, c)) = cell (D.phase x k) c) ∧
    shares = slotted D.L.pairs.length (fun p c => σ (.inr (p, c)) - s₃.D.back j (r 3) (p, c)) ∧
    b 1 = sent D j (m 1).body.ring 0 .upload ∧ b 2 = sent D j (m 2).body.ring 0 .jointKey ∧
    b 3 = sent D j (m 3).body.ring (m 3).body.pr .multiply ∧ b 6 = sent D j (m 6).body.ring 0 .commit ∧
    b 8 = sent D j (m 8).body.ring 0 .respond ∧ ∀ between kept, Between j r s₃ s₅ σ between kept →
      PathBy (Sampled H (keysOf f)) (D.party j x).run ([(m 1, r 1), (m 2, r 2), (m 3, r 3)] ++ between ++ [(m 6, r 6), (m 7, r 7), (m 8, r 8)]) (some kept)
/-- The draws of the upload answer the model's first draws, each under its law, for loose inputs that are drawn so. Such inputs exist. -/
def FirstDrawn : Prop := ∀ (G : Setup) H (j : Party G) dk, let A := Sampled H [dk]
  (∃ lo, PathBy (G := G) A drawLoose [] lo) ∧
    ∀ lo, PathBy (G := G) A drawLoose [] lo → PathBy A (drawn j) [] (drawnOf H dk j lo)
/-- These samplers are the ones that the model's parties run: a table is one function φ of 16 bytes, which the model draws and
the code reads from a stream, and a law sums its tables under the same weights. -/
def Tables : Prop := ∃ φ : ℝ → ℕ → (Fin 16 → Fin 256) → ℤ,
  (∀ G : Setup, let draw s K : PartyProg G ℤ := φ s K <$> Coin.unif _
    Dist.small.built = draw 4.2 48 ∧ ∀ n last, (Dist.wide n last).built =
      (Moulin.Sampler.weights n last).foldl (fun acc (w : ℕ) => do pure ((← acc) + w * (← draw 13.2 155))) (pure 0)) ∧
  ∀ H dk title k i, let read s K t := φ s K fun b => stream H dk title (4 * k + i % 4) (16 * t + b)
    small H dk title k i = read 4.2 48 (i / 4) ∧ ∀ n last, let ws := Moulin.Sampler.weights n last
      chain H dk n last title k i = ∑ t : Fin ws.length, ws[t] * read 13.2 155 (ws.length * (i / 4) + t)
/-- Control: under some calls the rule refuses a mask 0, and a value that was drawn under another last weight. -/
def Tells : Prop := ∃ H, ∀ keys, ¬ (Sampled H keys).draw (.wide 3 0) 0 ∧
  ∀ dk title k i, ¬ (Sampled H keys).draw (.wide 45 0) (chain H dk 45 1 title k i)
/-- Such a run exists, with a path between for all values σ. The witness has one signer, no ciphertexts and hashes picked for it. -/
def Runnable : Prop := ∃ (G : Setup) (H : Calls) (j : Party G) (D : Scene G), ∃ f l a t r weigh s₃ s₅ b shares,
  Ran H j D f l a t r weigh s₃ s₅ b shares ∧ ∀ σ, ∃ between kept, Between j r s₃ s₅ σ between kept
end Refine.MoulinUnaided.Engine
