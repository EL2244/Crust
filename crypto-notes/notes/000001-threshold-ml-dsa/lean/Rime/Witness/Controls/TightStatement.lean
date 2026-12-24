import Rime.Witness.ControlsStatement
/-! # Rime: T corrupt parties forge at 3 of 5

Seized of Rime/Witness/ControlsStatement.lean stands at the rows with N = T + 1. Here N = T + 2, the first T parties are corrupt, and the last two, u and h, are
honest. The corrupt parties deal every piece, and they alone hold a piece D that both honest parties miss. They list an image for D that cancels the other
images, both honest parties certify the key 0, and anyone signs under it. Such a D has T - 1 ≥ 2 parties, so among the rows this is 3 of 5. At 2 of 4 and 2 of 5 each piece has an
honest holder beside T corrupt parties, this move fails, and no control is given. -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Controls.Tight
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

/-- All pieces, from the seed 0, if the shares of u and h pass the key check. -/
def every (u : Fin ρ.n) (sid : Dig) : Y (signer ρ W) (PieceSet (setting ρ W) → Pair) := do
  let E ← (pieceSets _).mapM fun C => piece 0 sid C
  let E (C : PieceSet (setting ρ W)) : Pair := (E[(pieceSets _).idxOf C]?.map (·.2)).getD 0
  test (∀ i, i = u ∨ i = W.h → ∀ S : SignerSet (setting ρ W), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)); pure E
/-- The private message from j to the honest party k, its tag and the identifier of the pair key. -/
def toward (k : Fin ρ.n) (ek : W.kem.EK) (vw₂ sid : Dig) (j : Fin ρ.n) : Y (signer ρ W) (Parcel (setting ρ W) × Dig × Dig) := do
  let e := W.kem.enc ek 0; let ps ← H (.pair e.2 vw₂ (number (G := setting ρ W) j) (number (G := setting ρ W) k) e.1)
  let y := hide (zeros (W := W) j k) (← H (.pad ps)); let tag ← H (.tag ps y)
  pure ((e.1, y), tag, ← keyId (← H (.pairKey (← H (.give ps)))) sid k j)
/-- The images that j lists, under the opening 0. -/
def images (vw₂ : Dig) (im : PieceSet (setting ρ W) → Vec 6 Fq) (j : Fin ρ.n) : Y (signer ρ W) (Option (Dig × List Wide)) := do
  let o ← H (.image vw₂ j 0)
  pure (if dealtBy (G := setting ρ W) j = [] then none else
    some (o.1, List.zipWith Wide.xor ((dealtBy j).map fun C => Wide.of (im C)) (List.ofFn o.2)))
/-- The adversary. It stops with true if the two honest identity keys are equal, or if a piece fails its draw or a share its check. -/
def taken (u : Fin ρ.n) (D : PieceSet (setting ρ W)) (vk : Keys ρ W) : Play ρ W (Output ρ W) := do
  let h := W.h; let y := epsilon (Spare vk)
  let some κ := vk u | throw false
  let some κ' := vk h | throw false
  if κ = κ' then throw true else
  let p : Description (setting ρ W) := ⟨[], update (update (fun j => (W.identity.gen (y j)).1) u κ) h κ'⟩
  go (.name p)
  let some (.one a₁) ← go (.start u) | throw false
  let some (.one b₁) ← go (.start h) | throw false
  let pid ← run false (H (.description p))
  let e₁ ← run false (each ρ.n fun j => do
    pure (⟨0, ← H (.coin pid j 0), ← (above j).mapM fun k => H (.dealDigest pid j k (zeros (W := W) j k))⟩ : FirstEntry))
  let e₁ := update (update e₁ u a₁) h b₁
  let some (.two a₂) ← go (.deliver 0 (.one e₁)) | throw false
  let some (.two b₂) ← go (.deliver 1 (.one e₁)) | throw false
  let vw₁ ← run false (view pid 1 fun j => .one (e₁ j)); let m : SecondEntry (setting ρ W) := ⟨a₂.1.ek, 0⟩
  let e₂ ← run false (each ρ.n fun j => do
    pure (m, ← signed y j "round" (← H (.round vw₁ 2 (number (G := setting ρ W) j) (← H (.entry (.two m)))))))
  let e₂ := update (update e₂ u a₂) h b₂
  let some (.three a₃ l) ← go (.deliver 0 (.two e₂)) | throw false
  let some (.three b₃ _) ← go (.deliver 1 (.two e₂)) | throw false
  let vw₂ ← run false (view vw₁ 2 fun j => .two (e₂ j).1)
  let (rho, sid) ← run false (H (.rho vw₁ fun j => (e₂ j).1.coin)); let A ← run false (expandA rho)
  let E ← run true (every u sid)
  let im (C : PieceSet (setting ρ W)) : Vec 6 Fq := if C = D then -∑ C' ∈ univ.erase D, Common.image A (E C') else Common.image A (E C)
  let x ← run false (each ρ.n (toward u a₂.1.ek vw₂ sid)); let x' ← run false (each ρ.n (toward h b₂.1.ek vw₂ sid))
  let o ← run false (each ρ.n (images vw₂ im))
  let e₃ (j : Fin ρ.n) : ThirdEntry (setting ρ W) := let at' (k : Fin ρ.n) := if k = u then (x j).2 else (x' j).2
    ⟨(above (G := setting ρ W) j).map fun k => (at' k).1, 0, (above (G := setting ρ W) j).map fun k => (at' k).2, none, o j⟩
  let e₃ := update (update e₃ u a₃) h b₃
  let some (.four _) ← go (.deliver 0 (.three e₃ fun j => (x j).1)) | throw false
  let some (.four _) ← go (.deliver 1 (.three e₃ (update (fun j => (x' j).1) u (l[(above (G := setting ρ W) u).idxOf h]?.getD (x' u).1)))) | throw false
  let e₄ (j : Fin ρ.n) : Option Seed := if dealtBy (G := setting ρ W) j = [] then none else some 0
  let some (.certification _ _ s) ← go (.deliver 0 (.four e₄)) | throw false
  let some (.certification vw₄ pub s') ← go (.deliver 1 (.four e₄)) | throw false
  let gid ← run false (do H (.group pid vw₄ (← H (.publicValues pub))))
  let seals ← run false (each ρ.n fun j => do
    let b : Box := (.replicate (32 * secretLength (G := setting ρ W) j) 0, 0)
    pure (b, ← signed y j "certify" (← H (.certify gid (number (G := setting ρ W) j) b))))
  let f (z : Bytes) : Y (signer ρ W) Out := OptionT.lift (call (Ora.f z))
  let ct ← run false (do pure (take 48 (← f ((← digest f ⟨rho, A, 0⟩ (format [] [])) ++ w1Encode 0))))
  pure ⟨⟨vw₄, pub, update (update seals u s) h s'⟩, [], [], epsilon fun z => Strong.sigDecode z = some ⟨ct, 0, fun _ => false⟩⟩
def winner (u : Fin ρ.n) (D : PieceSet (setting ρ W)) (d : Output ρ W) : Player (typed (signer ρ W)) (Output ρ W) :=
  fun vk => (·.toOption.getD d) <$> (taken u D vk).run
/-- The chance that A wins, with its calls counted, or that the identity keys of u and h are equal, in which case no description can be named. -/
def winOrEqual (x : Tests) (u : Fin ρ.n) (k : Counts) (least : Prop) (weak : Bool) (A : Player (typed (signer ρ W)) (Output ρ W)) : ℝ :=
  (Game.on Ora.law setup (host x (typed _)) fun f s => (· || decide (s.vk u = s.vk W.h)) <$> final k least weak f s).chance (tallied A)
/-- At each row with N = T + 2, on typed oracles, the first T parties reach both wins in 11 moves and 2^12 calls, unless the two honest identity keys are equal, if
the primitives work, the pieces pass their checks and some piece set holds both honest parties. -/
def Forge : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 2 → ∀ (W : World ρ.n) (u : Fin ρ.n), Works W → Passes W → u.val = ρ.t → W.h.val = ρ.t + 1 →
  W.C = Iio u → ∀ D : PieceSet (setting ρ W), u ∈ D.1 → W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 2 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH →
  #W.C = ρ.t ∧ Sends Sum.isLeft (winner u D d) 11 ∧ (∀ vk, Law.Calls Sum.isLeft (winner u D d vk) (2 ^ 12)) ∧
  winOrEqual ⟨false, e⟩ u k least weak (winner u D d) = 1
/-- The premises hold together at 3 of 5 with stock pieces, in a world where equal identity keys need equal outputs of the hash. -/
def Met : Prop := ∃ ρ ∈ allowed, ρ.dist = .uniform ∧ ρ.t = 3 ∧ ρ.n = 5 ∧ ∃ (W : World ρ.n) (u : Fin ρ.n), Works W ∧ Passes W ∧ u.val = ρ.t ∧
  W.h.val = ρ.t + 1 ∧ W.C = Iio u ∧ (∃ D : PieceSet (setting ρ W), u ∈ D.1 ∧ W.h ∈ D.1) ∧ Nonempty (Output ρ W) ∧
  Injective fun y => (W.identity.gen y).1
end Rime.Witness.Controls.Tight
