import Refine.Glaze.Statement.Reasons
import Glaze.Game.Statement.Closed
/-! # The carried game: its replies, chosen parts, and the join to the code -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Prog Pair fixed lawWith)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

/-- **The text and the game behind the front reply alike.** For a program with any output, such as all that it saw, the output
and the answered blocks have one law on each table of values that the oracles can give, and each call of the text ends. -/
def SameReplies : Prop := ∀ (Y : Setup) (K : Calls Y) R, Y.ρ ∈ rows → Y.Δ.Sound R → ∀ g, Y.Drawn g → ∀ (α : Type)
  (A : (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) α),
  ((fixed g Y.S.setup).bind fun d => (lawWith (host K g fun i => (d.2.1 i).1.1.1)
    (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z => (z.1, z.2.broke, z.2.answered)) =
  (fixed g (Y.model.play Y.C fun x => Prod.fst <$> (A x).serve (front K.φ x.1.1) {})).map fun z => (z.1, false,
    z.2.log.events.filterMap fun | .step _ _ (.inr (.answer id b _, _)) (.inner (.response _), _) _ => some (str id, b) | _ => none)
/-- Control: the game can be won. In the proof SHAKE256 is zero on the table, and the adversary makes no call. No claim shows a
chance above zero in the mean. -/
def CanWin : Prop := ∀ (Y : Setup) (K : Funs Y), ∃ g, Y.Drawn g ∧ (∃ A, wins K g A = 1) ∧ ∃ A, winsTold K g A = 1

/-! ## Dealer, steering, heavy draws and shape chosen -/

/-- The game's named dealer for the listed sets, its steering and its sampler of heavy draws, with kappa^-1 and phi by the
printed steps of Newton from the given starts, and the proved figures. Dealer and sampler compute on reals, and no key of the
crate is covered (Statement/Closed of the game). -/
def Setup.written (ρ : Row) (listed : Finset (Party ρ) → Prop) (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) (L : ℕ)
    (C : Finset (Party ρ)) (Qa Qs Qr q qM : ℕ) : Setup :=
  ⟨ρ, ρ.dealer listed, .spec ρ.T ρ.dev₂, Heavy.sampler ρ (2 ^ 19),
    fun x κ => (.ofFn (Spec.shape ρ reciprocal root x κ).1, .ofFn (Spec.shape ρ reciprocal root x κ).2), L, C, .proved Qa Qs q qM, Qr⟩


/-! ## The join to the code -/

/-- **At the crate's hashes, the signer of the game has the numbers, the key and seven programs of the code.** Take a group on a
row of Table 1 at level 192, with the blocks of the row, and a key that fits it. Let the group hold the game's public key. Then
the numbers agree, and so do normal values, rotation, latent, pad, dither and the hash, at Commit if the host's bytes past L are
those of cSHAKE256. If the key holds the dealt values, no list and pair keys that are apart, then the keys agree. If it also holds the values of shape and the group
has the game's matrix, then the nonce agrees. With no file the code steers at the deviation and the cells of the game's row.
Statement/Crate joins steering, leaf digest and verifier. -/
def SameAsOwn : Prop := ∀ [glaze.Ext] g A K Z a, Made g A Argument.level192 → params.ROWS = .ok a → g.row ∈ a.val →
  g.per_block = g.row.per_block → (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) →
  ∃ ρ ∈ rows, ∃ A', HEq A A' ∧ (∀ mu x T, (own g A Argument.level192 K Z).steer mu x T =
    Steering.steer (Steering.keyOf .MlDsa65 A' (g.public.t0.val.map ip) ρ.dev₂ 8184) mu x T) ∧
  ∀ Δ rules heavy shape L C n Qr, let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∀ (X : Outer) s i S f, X.H = cshake → X.shake = Fips204.real.H → (setting g).pk = s.1.pk.encode →
    let O := own g A Argument.level192 K Z; let P := programsFor (Y := Y) X s i S f; let κ := keyFor (Y := Y) X s i S
    let x := Δ.rest s.2.2.key S i; let t := Nonce.restOf K.tested
    setting g = Y.numbers X s.1 ∧ (∀ l y, l ≠ "glaze/commit" ∨ f = cshake l y → P.H l y = O.H l y) ∧ P.shake = O.shake ∧ P.fix = O.fix ∧
    (∀ seed, seed.length = 64 → P.expand seed = O.expand seed) ∧ P.rounded = O.rounded ∧ P.latent = O.latent ∧ P.padded = O.padded ∧
    P.dithered = O.dithered ∧
    (((keyOf K).id, (keyOf K).share, (keyOf K).scale, (keyOf K).kappa, (keyOf K).pairs, (keyOf K).set, (keyOf K).list, (keyOf K).apart) =
      (κ.id, κ.share, κ.scale, κ.kappa, κ.pairs, κ.set, none, true) → keyOf K = κ) ∧
    (Flat t.x x → t.scale = ρ.D → shape x (Δ.shape x) = (t.inverse, t.phi) → SameMatrix A' s.1 →
      ∀ v : Fin 257 → ℤ, P.nonce ((List.ofFn v).take 256) = O.nonce ((List.ofFn v).take 256))
/-- Witness: the premises of SameAsOwn on group and key hold at each row of Table 1. -/
def OwnMet : Prop := ∀ a, params.ROWS = .ok a → ∀ r ∈ a.val, ∃ (_ : glaze.Ext) (g : session.Group) (A : MatrixOf g) (K : session.Key) (Z : Prover),
  g.row = r ∧ Made g A Argument.level192 ∧ g.per_block = g.row.per_block ∧ (keyOf K).Fits (own g A Argument.level192 K Z) (setting g)
/-- **A rest that passes the check lies in the ranges of ownParts**, in which the crate computes these programs, if shape has the
errors that the game asks. The size of the share is not covered. -/
def DealtIn : Prop := ∀ (Y : Setup) x, Y.ρ ∈ rows → Y.shape.Sharp Y.ρ → Y.ρ.Passes x (Y.Δ.shape x) →
  let t := Y.shape x (Y.Δ.shape x)
  Nonce.KeyIn 5 6 ⟨polys x, Y.ρ.D, t.1, t.2, Spec.variance Y.ρ false, Spec.variance Y.ρ true, Spec.variance Y.ρ true⟩ ∧
  Small 31 (.ofFn (selfAdjoint (Y.Δ.shape x)))

end Refine.Glaze.Play
