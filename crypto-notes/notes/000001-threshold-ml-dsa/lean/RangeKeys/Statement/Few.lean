import RangeKeys.Statement.Full
/-! # Range keys: many names, few sessions

Here the number `U` of session names may be huge, and the adversary may call the hashes of lots under any name. The bound
counts only the `u` sessions in which it sends requests. The reduction to one signer guesses the rank of a session in the
order of first openings. The terms `(U N Λ)^2/(2 q^17)` for two lots with one opening or seed fall away, since each lot has its
own label (`Common.Hop.KeysApart`). The limits of the games stay, and the draws of bits for a shown vector and of exact
Gaussians are not counted (`RangeKeys.Statement.Sampler`). -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical Finset Function
variable {G : Setting} {X : Full.Dealing G}

/-- A forgery in the game with a fixed corrupt set, under the key of an honest party in some session, counted against the
requests held in that session. A card holds a vouch from outside any `f` places, and unless it is forged it names such a
session. -/
def InSession (e : Ending G) : Prop := e.ok ∧ ∃ κ l t, (e.s.proc κ l).t = some t ∧ (PK.of e.a t).encode = e.f.pk.encode ∧
  #{x ∈ e.s.heldOn e.a e.f.pk e.f.msg | x.1 = κ} < e.f.sigs.length
/-- On every path, the calls of `p` name at most `u` sessions. -/
def Names {Q α : Type} {R : Q → Type} (session : Q → Option (Fin G.U)) (p : Prog Q R α) (u : ℕ) : Prop :=
  Leaves (#·.2 ≤ u) (p.serve (fun x (S : Finset (Fin G.U)) => (·, (session x).elim S (insert · S)) <$> call x) ∅)
/-- The session to which a move sends a request, in the first game and in the game with seeds. -/
def asked : RangeKeys.Move G → Option (Fin G.U) | .ask κ .. => some κ | _ => none
def askedFull : Full.Move G X → Option (Fin G.U) | .base x => asked x | .seeds κ _ => some κ | _ => none
/-- The sessions in the order of their first openings. -/
def ranked (o : List (Fin G.U)) : Need G → List (Fin G.U)
  | .openings κ .. | .response κ .. => if κ ∈ o then o else o ++ [κ]
  | _ => o
variable (E : Fin G.f ↪ Party G)
/-- `toOne` for the session of rank `j`. -/
def toRank (𝒜 : RangeKeys.Adversary G) (j : ℕ) : ShortLived.Adversary G.signer := fun a => aside (V := ShortLived.Move.Reply) Own.law do
  let h (x : Bytes) : RangeKeys.Lower G Out := call (Sum.inl (ShortLived.Move.hash x : ToSigner G))
  let k ← each G.N fun _ => G.Γ.keygen.via h
  let r ← ((𝒜 (a, fun i => (k i).1)).serve (RangeKeys.host a) .empty).serve (fun x (K : List (Fin G.U) × Shown G) => match x with
    | .inl y => (fun r => (r.1, ranked K.1 y, r.2)) <$> simulated E a.2 (ranked K.1 y)[j]? y K.2
    | .inr y => (·, K) <$> (G.Γ.sign (k y.1).2 y.2).via h) ([], fun _ => none)
  pure (r.1.1.msg, r.1.1.sigs)
/-- ML-DSA-65's own MLWE and SelfTargetMSIS (two calls of `H`), once for each rank. -/
def latticeFew (𝒜 : RangeKeys.Adversary G) (u : ℕ) (W : Widths) (eS : ℝ) : ℝ :=
  ∑ j ∈ range u, (keyFactor G.signer W eS * World.rom.mlwe65 (toKey W (toRank E 𝒜 j))
    + endFactor G.signer W eS * World.rom.stmsis65 (toSis W (toRank E 𝒜 j)))
/-- The same two instances with no factor, as in `RangeKeys.stock`. -/
def stockFew (𝒜 : RangeKeys.Adversary G) (u : ℕ) (W : Widths) : ℝ :=
  ∑ j ∈ range u, (max 0 (World.rom.mlwe65 (toKey W (toRank E 𝒜 j))) + World.rom.stmsis65 (toSis W (toRank E 𝒜 j)))
/-- The value `x`, with the gains `y` and the gain from finding a hidden opening or seed after `c` calls of the reduction's own. -/
def liftFew (v : Rules) (c : ℕ) (y x : ℝ) : ℝ := (√(x + y + v.hideE 1 c (1 / q ^ 17)) + v.hideX 1 c (1 / q ^ 17)) ^ 2
/-- The bound of the first game for `u` sessions, with no term for identity keys. -/
def innerFew (𝒜 : RangeKeys.Adversary G) (u : ℕ) (W : Widths) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ := let c := G.extra w n m
  (if m ≤ 1 then 0 else World.rom.msis65 (toMsis 𝒜)) + liftFew v c (v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512))
    (u * v.set 2 (4 * G.L + 8 * m + 4 + c) G.L (G.L * μ) + latticeFew E 𝒜 u W eS)
/-- With a fixed corrupt set, a forgery counted by session needs no forged vouch, and the bound reads `u` in place of `U`. -/
def FewSessions : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Full.Adversary G X) n m u (v : Rules), Full.Asks 𝒜 n m → (∀ i, Names askedFull (𝒜 i) u) → v.Bounds Full.Move.isHash 𝒜 →
  Full.chance 𝒜 InSession ≤ liftFew v 0 0 (innerFew E (Full.toBase E 𝒜) u W eS μ w n m v)
/-- The same for classical adversaries with at most `k` calls of the three hashes. -/
def FewClassically : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ W eS μ, G.signer.Fit W eS μ →
  ∀ (𝒜 : Full.Adversary G X) (k n m u : ℕ), Full.Asks 𝒜 n m → (∀ i, Names askedFull (𝒜 i) u) →
  (∀ i, Law.Calls Full.Move.isHash (𝒜 i) k) → let c : ℝ := 2 * k + G.extra w n m
  Full.chance 𝒜 InSession ≤ (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (Full.toBase E 𝒜))) + latticeFew E (Full.toBase E 𝒜) u W eS
    + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17 + u * G.L * (c + 4 * G.L + 8 * m + 4) * μ
end RangeKeys.Lists
