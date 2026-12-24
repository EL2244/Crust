import Nunatak.Engine.Proof.Slips.SignerRun
/-! # The dealer's message with the weights fixed

The honest dealer's message holds, for each signer's proof, its pair and its tags on the coins, each added to a pad. So two
families of seeds that differ in coins and pads alone give one message if these sums agree. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The seeds of each piece, by name. -/
abbrev Family (F : Field₂) (M : EtaMac) := Piece → Sid → Seed F M
/-- A family of seeds without coins and pads. -/
def stripAll (seed : Family F M) : Family F M := fun K s => strip (seed K s)
/-- A family of seeds with the given coins and pads. -/
def dressAll (N : Family F M) (x : Piece → Sid → Dress F M) : Family F M := fun K s => dressSeed (x K s) (N K s)
theorem exists_dressAll {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) :
    ∃ N x x', seed = dressAll N x ∧ seed' = dressAll N x' :=
  ⟨stripAll seed, fun K s => dressOf (seed K s), fun K s => dressOf (seed' K s), rfl, by rw [← e]; rfl⟩

variable (A : Mat) (rq : Request) (sd : Sid)
/-- The tables of signer `i`'s proof that the dealer holds. -/
def ownTables (seed : Family F M) (i : Signer) : List ℕ × (ℕ → Adder.Bit) × (ℕ → Adder.Bit) :=
  batchTables rq fun s k c => Engine.Adder.signerRel₁ s.shape i (localAtDealer A rq sd (seed 0) (seed 1) i s k c)
/-- The coins of signer `i`'s proof. -/
def coinsFor (seed : Family F M) (i : Signer) : Coins F := (seed (pieceOf (1 - i)) sd).coins i
/-- The dealer's pair of signer `i`'s proof and its tags on that proof's coins. -/
def plain (seed : Family F M) (Wt : Wts F) (i : Signer) : Pd F :=
  let t := ownTables A rq sd seed i
  let c := coinsFor sd seed i
  (Check.Field.pair₁ F t.1 t.2.1 t.2.2 (wfun (Wt c.1)) ((seed (pieceOf i) sd).proof i) (points c),
    coinTags ((seed (pieceOf i) sd).coinKeys i) c)
/-- The pad of the dealer's part for the verifier of signer `i`'s proof. -/
def padPart (seed : Family F M) (i : Signer) : Part F M :=
  if i = 0 then .inr ((seed 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)) else .inl (seed 0 sd).padOne
/-- The padded part of the dealer's message for the verifier of signer `i`'s proof. -/
def outPart (i : Signer) (out : (PartOne F M × B32) × (PartTwo F M × B32)) : Part F M := if i = 0 then .inr out.2.1 else .inl out.1.1

/-- The calls of the dealer's own proof: its levels and digests. -/
def dealHead (sA sB : Sid → Seed F M) : Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64)) := do
  let loc := localAtDealer A rq sd sA sB
  let t₁ := batchTables rq fun side k i => Engine.Adder.dealerRel₁ side.shape (loc 0 side k i)
  let t₂ := batchTables rq fun side k i => Engine.Adder.dealerRel₂ side.shape (loc 1 side k i)
  let g0 ← ask' (.digest (sB sd).salt sd (.dealt (dealtHalves A rq sd sA sB .nonce, dealtHalves A rq sd sA sB .commit)))
  let x ← proveFS t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 (sA sd).proofDealer ((sB sd).proofDealer 0) (sB sd).salt sd g0
  pure (x.1, x.2.1)
/-- The two padded parts with their MACs. -/
def dealTail (k₁ k₂ : B32) (one : PartOne F M) (two : PartTwo F M) : Ask F M ((PartOne F M × B32) × (PartTwo F M × B32)) := do
  pure ((one, ← ask' (.mac k₁ (.one one))), (two, ← ask' (.mac k₂ (.two two))))
/-- The plain part for `E₁`. -/
def onePlain (sA sB : Sid → Seed F M) (kA : ModPair) (gs : Fin 6 → B64) (d : Pd F) : PartOne F M :=
  (gs, d.1, d.2, fun k => encodeTag ((signingTags A rq sd sA sB 0 kA).1 k),
    fun a => encodeAttempt ((signingTags A rq sd sA sB 0 kA).2 a))
/-- The plain part for `E₂`. -/
def twoPlain (sA sB : Sid → Seed F M) (kB : ModPair) (lv : Fin 5 → LevelVals F) (d : Pd F) : PartTwo F M :=
  ((dealtHalves A rq sd sA sB .nonce, dealtHalves A rq sd sA sB .commit), lv, d.1, d.2,
    fun k => encodeTag ((signingTags A rq sd sB sA 1 kB).1 k), fun a => encodeAttempt ((signingTags A rq sd sB sA 1 kB).2 a))
theorem via_proveFS (Wt : Wts F) (pr : List ℕ) (u v l₁ l₂ : ℕ → Adder.Bit) (st₁ : Stream F) (pv : F.E) (salt : B32) (s : Sid)
    (g0 : B64) : (proveFS (M := M) pr u v l₁ l₂ st₁ pv salt s g0).via (subW Wt) = proveFS pr u v l₁ l₂ st₁ pv salt s g0 := rfl
theorem dealer_via (seed : Family F M) (Wt : Wts F) (kA kB : ModPair) :
    (dealer A rq sd (seed 0) (seed 1) kA kB).via (subW Wt) = dealHead A rq sd (seed 0) (seed 1) >>= fun x =>
      dealTail (seed 0 sd).linkMac (seed 1 sd).linkMac
        ((onePlain A rq sd (seed 0) (seed 1) kA x.2 (plain A rq sd seed Wt 1) + (seed 0 sd).padOne).restrict rq)
        ((twoPlain A rq sd (seed 0) (seed 1) kB x.1 (plain A rq sd seed Wt 0) +
          (seed 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq) := by
  unfold dealer dealHead
  dsimp only
  rw [via_bind, bind_assoc]
  refine seq_congr rfl fun g0 => ?_
  rw [via_bind, via_proveFS, bind_assoc]
  refine seq_congr rfl fun ⟨lv, gs, _, _⟩ => ?_
  rfl
/-- Each padded part holds the pair and the tags, each plus its pad. -/
theorem dealer_leaves (seed : Family F M) (Wt : Wts F) (kA kB : ModPair) :
    Leaves (fun out => ∀ i, Inputs.otherFromPart (outPart i out) =
      plain A rq sd seed Wt i + Inputs.otherFromPart (padPart rq sd seed i)) ((dealer A rq sd (seed 0) (seed 1) kA kB).via (subW Wt)) := by
  rw [dealer_via]
  refine lv_seq _ fun x => fun m₁ m₂ i => ?_
  fin_cases i <;> rfl
theorem dealHead_dress (N : Family F M) (x x' : Piece → Sid → Dress F M) :
    dealHead A rq sd (dressAll N x' 0) (dressAll N x' 1) = dealHead A rq sd (dressAll N x 0) (dressAll N x 1) := rfl
theorem onePlain_dress (N : Family F M) (x x' : Piece → Sid → Dress F M) (kA : ModPair) :
    onePlain A rq sd (dressAll N x' 0) (dressAll N x' 1) kA = onePlain A rq sd (dressAll N x 0) (dressAll N x 1) kA := rfl
theorem twoPlain_dress (N : Family F M) (x x' : Piece → Sid → Dress F M) (kB : ModPair) :
    twoPlain A rq sd (dressAll N x' 0) (dressAll N x' 1) kB = twoPlain A rq sd (dressAll N x 0) (dressAll N x 1) kB := rfl
theorem add_five {a b c d : Type} [Add a] [AddCommGroup b] [AddCommGroup c] [Add d] (g : a) (t : d) (x x' : b × c)
    (p : a × b × c × d) : ((g, x'.1, x'.2, t) : a × b × c × d) + (p.1, (x + (p.2.1, p.2.2.1) - x').1, (x + (p.2.1, p.2.2.1) - x').2,
      p.2.2.2) = (g, x.1, x.2, t) + p := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp
theorem add_six {e a b c d : Type} [Add e] [Add a] [AddCommGroup b] [AddCommGroup c] [Add d] (h : e) (g : a) (t : d) (x x' : b × c)
    (p : e × a × b × c × d) : ((h, g, x'.1, x'.2, t) : e × a × b × c × d) + (p.1, p.2.1, (x + (p.2.2.1, p.2.2.2.1) - x').1,
      (x + (p.2.2.1, p.2.2.2.1) - x').2, p.2.2.2.2) = (h, g, x.1, x.2, t) + p := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))) <;> simp
/-- **One message.** -/
theorem dealer_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (Wt Wt' : Wts F) (kA kB : ModPair)
    (h : ∀ i, padPart rq sd seed' i = fixPart (plain A rq sd seed Wt i + Inputs.otherFromPart (padPart rq sd seed i) -
      plain A rq sd seed' Wt' i) (padPart rq sd seed i)) :
    (dealer A rq sd (seed' 0) (seed' 1) kA kB).via (subW Wt') = (dealer A rq sd (seed 0) (seed 1) kA kB).via (subW Wt) := by
  rw [dealer_via, dealer_via]
  have h₀ := h 0
  have h₁ := h 1
  simp only [padPart, if_pos, Fin.isValue, one_ne_zero, if_false, fixPart, Sum.inr.injEq, Sum.inl.injEq,
    Inputs.otherFromPart] at h₀ h₁
  generalize plain A rq sd seed' Wt' = p' at *
  generalize plain A rq sd seed Wt = p at *
  rw [h₀, h₁]
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e
  rw [dealHead_dress A rq sd N x x', onePlain_dress A rq sd N x x', twoPlain_dress A rq sd N x x']
  refine seq_congr rfl fun y => ?_
  exact congrArg₂ (dealTail _ _) (congrArg _ (add_five _ _ _ _ _)) (congrArg _ (add_six _ _ _ _ _ _))
end Nunatak.Engine.Slips.Signer
