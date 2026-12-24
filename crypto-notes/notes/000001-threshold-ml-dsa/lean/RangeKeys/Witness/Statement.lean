import RangeKeys.Statement.Claims
import ShortLived.Statement.Rows
/-! # Range keys: witnesses and controls

The premises can be met, and honest parties reach a response (`Progress.Reaches` goes on to the verifier). Two controls are
played in a game: too many corrupt parties, and a vouch with no hold. The other controls are facts on states, sets and
vectors that show what a guard prevents. No control removes the holds before openings or the tests of the ledger. -/
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function
variable {G : Setting} {α : Type}

/-! ## The premises -/
/-- The specification's parameters for `N` parties on the row `w`, with ML-DSA-65 for identity keys. A vouch is a fixed
prefix (the context and the hash of the list), the key and the terms. -/
def committee (N U L : ℕ) (C : Finset (Fin N)) (w : Row) (pre : Bytes) : Setting :=
  let ny := (L * ((N - 1) / 3 + 1) + N - 1) / N
  ⟨N, U, L, w.B, 16 + ny + 48, 16, ny, w.b, w.R, C, w.share, w.nonce, World.rom.mldsa false Stock.key 1000 55,
    fun pk terms => pre ++ pk.encode ++ terms⟩
/-- Each committee of up to 128 parties with at most `f` corrupt meets the premises on each row, with factors of at most
1.004 up to the row's cap, and a well-formed deal exists. -/
def Met : Prop := ∀ (N U L : ℕ) (C : Finset (Fin N)) (pre : Bytes), ∀ w ∈ rows, 1 ≤ N → N ≤ 128 → #C ≤ (N - 1) / 3 →
  let G := committee N U L C w pre
  (∃ E, G.Fit E 2002) ∧ G.signer.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧ (∃ d : Deal G, d.Ok) ∧
  (L ≤ w.cap → keyFactor G.signer w.widths (1 / 2 ^ 77) ≤ 1.004 ∧ endFactor G.signer w.widths (1 / 2 ^ 77) ≤ 1.004)

/-! ## Honest parties sign -/
/-- The value at 0 of the polynomial of degree `f` through the values `u` of the `D` parties `S`. -/
def atZero {M : Type} [AddCommGroup M] [Module Fq M] (S : Fin G.D ↪ Party G) (u : Party G → M) : M :=
  ∑ i, (∏ j ∈ univ.erase i, (((S j).val + 1 : ℕ) : Fq) / ((((S j).val + 1 : ℕ) : Fq) - ((S i).val + 1 : ℕ))) • u (S i)
/-- The shares of any `D` parties give the dealt values. -/
def Decodes : Prop := ∀ (G : Setting), G.N ≤ 128 → ∀ (S : Fin G.D ↪ Party G) (c : Coins G),
  atZero S c.share = (c.op, modq c.x.1)
/-- Fixed functions for the hashes and fixed coins. -/
abbrev Oracles (G : Setting) := (z : Point G) → z.Ans
/-- The program returns `x` for sure. -/
def Gives (g : Oracles G) (p : O G α) (x : α) : Prop := fixed g p = .pure x
/-- Under these functions each identity key signs each string, and the signature passes. This fails for a signer that may give
up, as in `committee`. `RangeKeys.Witness.SteadyStatement` has ML-DSA-65 keys that meet it. -/
def SignsWell (g : Oracles G) : Prop := ∀ k ∈ (fixed g (G.Γ.keygen.via hash)).support, ∀ m,
  ∀ o ∈ (fixed g ((G.Γ.sign k.2 m).via hash)).support, ∃ σ, o = some σ ∧ Gives g ((G.Γ.verify k.1 m σ).via hash) True
/-- A party, a request and the reply. -/
abbrev Turn (G : Setting) := Party G × (x : Ask G) × x.Value
/-- Honest parties of session `κ` take the requests in turn, refuse none and give these replies. -/
inductive Runs (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) : List (Turn G) → State G → State G → Prop
  | nil (s) : Runs g a κ [] s s
  | cons {l x r rest s s' s''} : l ∉ G.C → Gives g ((act s κ l a x).via (real a.2)) (some r, s') →
      Runs g a κ rest s' s'' → Runs g a κ (⟨l, x, r⟩ :: rest) s s''
/-- The sum of the short vectors at the places of the key or of a nonce. -/
def total (g : Oracles G) (κ : Fin G.U) (π : Plan G) (w : Option ℕ) : Pair :=
  ∑ i, (g (.coins (κ, π.place w i)) : Coins G).x
/-- **An honest run.** The corrupt parties are silent. An honest coordinator forms each request from earlier replies: the
deal from the digests, the sums from the bodies, and the openings from the shares of any `D` honest parties `S`. Then no
honest party refuses. All form the key `t = Ā s` of the summed key lots and vouch for it, hold the request, and compute
the challenge `c` on the sum of the nonce lots' rounded images. The shares of the response give `y₁ + c s₁`. -/
def HonestRun : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U)
  (d₀ : Deal G) (r : ℕ) (P : Fin (r + 1) ↪ Party G) (K S : Fin G.D ↪ Party G) (terms msg : Bytes) (v : ℕ),
  d₀.Ok → (∀ i, P i ∉ G.C) → (∀ i, K i ∈ Set.range P) → (∀ i, S i ∉ G.C) → v < min G.L ((r + 1) * G.ny / G.D) →
  (v + 1) * 2402 ≤ G.B → let hs := G.Cᶜ.toList
  ∃ (dealt : Party G → (Ask.deal (G := G)).Value) (spare : Party G → (Ask.spares (G := G)).Value)
    (ko no : Party G → Fin G.D → Op) (z : Party G → Vec 5 Fq) (s : State G),
    let d : Deal G := { d₀ with counted := G.Cᶜ, cm := fun i b => ((dealt i).1 b).1 }
    let π : Plan G := ⟨d, r, P, K, ∑ i, ((dealt (K i)).1 (d.key (K i))).2.1⟩
    let sum := ∑ i, ((dealt (π.place (some v) i).1).1 (π.place (some v) i).2).2.2
    Runs g a κ (hs.map (fun l => ⟨l, .deal, dealt l⟩) ++ (hs ×ˢ hs).map (fun x => ⟨x.1, .take x.2, ()⟩) ++
      hs.map (fun l => ⟨l, .echoDeal d, ()⟩) ++ hs.map (fun l => ⟨l, .spares, spare l⟩) ++
      hs.map (fun l => ⟨l, .echoPlan π, ()⟩) ++ hs.map (fun l => ⟨l, .openKey, ko l⟩) ++
      hs.map (fun l => ⟨l, .vouch (atZero S ko) terms, ()⟩) ++ hs.map (fun l => ⟨l, .request v msg sum, ()⟩) ++
      hs.map (fun l => ⟨l, .open v, no l⟩) ++ hs.map (fun l => ⟨l, .answer v (atZero S no), z l⟩)) .empty s ∧
    let t := image a.2 (total g κ π none)
    let W := ∑ i, enc G.b (image a.2 (g (.coins (κ, π.place (some v) i)) : Coins G).x)
    ∃ mu ct c, Gives g (digest hash (PK.of a t) msg) mu ∧ Gives g (challengeOf hash mu (steered G.R a.2 (dec W))) (ct, c) ∧
      (∀ l ∉ G.C, (l, G.str (PK.of a t) terms) ∈ s.vouched ∧ (s.proc κ l).t = some t ∧
        s.HoldsRequest κ l π v ⟨msg, mu, sum⟩ ∧ (s.proc κ l).known v = some c) ∧
      atZero S z = modq ((total g κ π (some v)).1 + scale c (total g κ π none).1)

/-! ## Controls -/
/-- With `f + 1` corrupt parties the game is won for sure: they vouch for the key 0, under which `z = 0` passes. -/
def Overrun : Prop := ∀ (G : Setting) (who : Fin G.D ↪ Party G), (∀ i, who i ∈ G.C) → Nonempty G.Γ.Sig →
  ∃ 𝒜 : Adversary G, Asks 𝒜 0 1 ∧ (∀ i, Law.Calls Move.isHash (𝒜 i) 3) ∧ chance 𝒜 Ending.Forged = 1
/-- The steps, but a party vouches once it has echoed a plan, held or not. -/
def laxAct (s : State G) (κ : Fin G.U) (l : Party G) (a : Rho × Mat) : (x : Ask G) → Step G (Option x.Value × State G)
  | .vouch ops terms => let p := s.proc κ l
      match p.plan with
      | some π => if p.t = none then do
          pure ((← pads κ π none ops).elim (none, s) fun pad => let t := π.sum - pad.1
            (some (), { s.put κ l { p with t := some t } with vouched := (l, G.str (PK.of a t) terms) :: s.vouched }))
        else pure (none, s)
      | none => pure (none, s)
  | x => act s κ l a x
def laxHost (a : Rho × Mat) : (x : Move G) → State G → Prog _ (Below G) (x.Reply × State G)
  | .ask κ l x, s => if l ∈ G.C then pure (none, s) else (laxAct s κ l a x).via fun y => call (Sum.inl y)
  | x, s => host a x s
def laxGame (𝒜 : Adversary G) : O G (Ending G) := do
  let a ← sample (unif (Rho × Mat)); let k ← each G.N fun _ => G.Γ.keygen.via hash; let pub := fun i => (k i).1
  let r ← ((𝒜 (a, pub)).serve (laxHost a) .empty).via (below a.2 fun i => (k i).2)
  pure ⟨a, pub, r.1, ← (passes a pub r.1).via hash, r.2⟩
/-- Without the hold before a vouch, `f ≥ 1` corrupt parties win for sure. The coordinator opens the key with the other honest
parties, and then gives one party a sum that leads to the key 0. This form names no program, so an adversary that finds secret
keys meets it in the game with the hold too. `GuardNeeded` names the program and gives the contrast. -/
def LaxVouch : Prop := ∀ (G : Setting) E w, G.Fit E w → 1 ≤ G.f → #G.C = G.f → 0 < G.U → (∃ d : Deal G, d.Ok) →
  (∀ g : Oracles G, SignsWell g) →
  ∃ 𝒜 : Adversary G, lazy Point.law (Ending.Forged <$> laxGame 𝒜) (fun _ => none) True = 1
/-- Some scheme of identity keys signs well under all functions, with no call of `H`. -/
def SomeSign : Prop := ∃ Γ : SigScheme Bytes fun _ => Out, ∀ G : Setting, G.Γ = Γ → ∀ g : Oracles G, SignsWell g
/-- With `f + 1` corrupt parties of four, two honest parties hold different deals. With `f` corrupt parties, two sets of
`N - f - 1` can have no honest party in common. -/
def Splits : Prop :=
  (∀ G : Setting, G.N = 4 → #G.C = 2 → ∀ (κ : Fin G.U) (d d' : Deal G),
    ∃ (s : State G) (l l' : Party G), l ∉ G.C ∧ l' ∉ G.C ∧ s.HoldsDeal κ l d ∧ s.HoldsDeal κ l' d') ∧
  ∀ G : Setting, G.N = 3 * G.f + 1 → #G.C = G.f → ∃ A B : Finset (Party G), Disjoint A B ∧ A ⊆ G.Cᶜ ∧ B ⊆ G.Cᶜ ∧
    G.N - G.f - 1 ≤ #A + #G.C ∧ G.N - G.f - 1 ≤ #B + #G.C
/-- A sum of `f` lots of distinct dealers may hold no honest lot. -/
def TooFew : Prop := ∀ G : Setting, #G.C = G.f → ∃ dealer : Fin G.f ↪ Party G, ∀ i, dealer i ∈ G.C
/-- Shares of responses on one nonce lot `y` under two challenges give `(c - c') s₁`, and two challenges of ML-DSA-65 can
differ by 2, which gives `s₁`. A response on a lot that was shown as a spare gives `c s₁` with no noise. -/
def Leaks : Prop := (∀ (G : Setting), G.N ≤ 128 → ∀ (S S' : Fin G.D ↪ Party G) (y k : Coins G) (c c' : Fin 256 → ℤ),
    let z (c : Fin 256 → ℤ) (l : Party G) := (y.share l).2 + scale c (k.share l).2
    atZero S (z c) - atZero S' (z c') = scale (c - c') (modq k.x.1) ∧
    (c - c' = Pi.single 0 2 → (2 : Fq)⁻¹ • (atZero S (z c) - atZero S' (z c')) = modq k.x.1) ∧
    atZero S (z c) - modq y.x.1 = scale c (modq k.x.1)) ∧
  ∃ c ∈ Ball, ∃ c' ∈ Ball, c - c' = Pi.single 0 2
/-- An offset that is chosen after the nonce's image is seen fixes `w₁`, so the sum must be held before the opening. -/
def LateOffset : Prop := ∀ (G : Setting) (A : Mat) (target : Pad G.b), ∃ o : Pad G.b → Pad G.b,
  ∀ x, G.signer.point (A, o x) x = steered G.R A (dec target)
end RangeKeys.Witness
