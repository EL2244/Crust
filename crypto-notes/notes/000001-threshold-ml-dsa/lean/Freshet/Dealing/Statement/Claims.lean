import Freshet.Dealing.Statement.Game
/-! # Freshet: claims on the preparation

Seven facts about the preparation's game (`Freshet.Dealing.Statement.Game`), which deals what the views game
(`Freshet.Statement.Views`) takes as ideal. None of them is a forgery bound. `Dealing.Statement.Joined` states the
simulation of the preparation inside the views game and the forgery bound that it gives together with the views game's
reduction to the core (`Views.Reduces`) and one of the core's two bounds. The proof of the simulation uses neither
`Apart` nor `RowsConsistent` in the form stated here.
All claims take `Setting.Valid`, with exactly `f = ⌊(N - 1)/3⌋` corrupt parties fixed at the start.

* `Agree`, `Layout` and `Apart` (range keys' R2 and R3, on a plan with `K` keys): honest parties hold one deal and one plan in
  a session; in a well-formed plan each key and each nonce of the supply holds a kept lot of an honest dealer, at distinct
  places; and in every run an echoed plan is well formed and rests on the one deal that can be held, and a party with a
  key or a table holds a plan. `Dealing.Statement.Keys` gives the values of keys and tables, and agreement on keys.
* `HonestPasses`: an honest dealer passes both tests of scores at every party.
* `CatchesRows`: if a dealer's row points at a set of parties do not lie on a polynomial of degree `f`, the test at degree
  `f` passes at all of them with chance at most `(2/q)^reps` over the weights.
* `RowsConsistent`: in the game, a base dealer of a held deal whose row points at the honest parties that echoed it do
  not lie on polynomials of degree `f` appears with chance at most `3 Q C(N - f, f + 2) (2/q)^reps + 9 Q²/2^512`. Outside that
  event the columns of honest holders are columns of one polynomial, as Lemma 1 begins. The row of an honest party
  outside the base may differ from that polynomial's row here, by the coordinator's shifts.
* `PackedFits`: packed shares of degree `e` through the slots and `f` corrupt parties are those of `Views.shareOf`, and
  uniform values at the extra points make the corrupt shares uniform whatever the lot holds (Lemma 0's bijection). -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- The sizes that the claims need: those of range keys (at most 128 parties), a corrupt set of exactly `f`, at least one
key and one view for each, `1 ≤ ν ≤ 5`, points of parties, slots and extra points apart modulo `q`, coordinates of the
lock's field that are injective (so it has at most `q^9` elements), a sampler that gives each lot its distribution on
uniform bits (range keys' `Dealing.Fit`), and a layout of the test at degree `f` in which each coordinate of each row point
has a place. -/
def Setting.Valid (G : Setting) : Prop :=
  1 ≤ G.N ∧ G.N ≤ 128 ∧ G.C.card = G.f ∧ 1 ≤ G.K ∧ 1 ≤ G.ν ∧ G.ν ≤ 5 ∧ G.N + G.ν + G.f + 1 < Common.q ∧
    1 ≤ G.L ∧ Function.Injective G.coords ∧
    (∀ a : Fin G.Λ, (PMF.uniformOfFintype G.Bits).map (G.shape a) = if a.val < G.ks then G.share else G.nonce) ∧
    ∀ v k (c : Fin 9), ∃ a p, G.lay a p = some (.inr (v, k), c.castLE (by norm_num))

/-- **Agreement.** In any state, honest parties that hold a deal of a session hold the same one, and likewise for plans. -/
def Agree : Prop := ∀ (G : Setting), G.Valid → ∀ (s : State G) κ l l',
  (∀ d d', s.HoldsDeal κ l d → s.HoldsDeal κ l' d' → d = d') ∧ (∀ π π', s.HoldsPlan κ l π → s.HoldsPlan κ l' π' → π = π')

/-- A key, or a nonce whose number lies within the plan's supply (`Plan.size`). A table names no other nonce
(`Plan.Entries`). -/
def Plan.Uses (π : Plan G) : Fin G.K ⊕ Fin G.V → Prop
  | .inl _ => True | .inr v => v.val < π.size
/-- **Layout.** In a well-formed plan each place of a key, or of a nonce within the supply, names a counted dealer's kept lot of
the right kind and no spare, no lot has two places, and each such key and nonce holds a lot of an honest dealer. -/
def Layout : Prop := ∀ (G : Setting), G.Valid → ∀ π : Plan G, π.Ok → π.deal.Ok → ∀ w, π.Uses w →
  (∃ i, (π.place w i).1 ∉ G.C) ∧ ∀ i, (π.place w i).1 ∈ π.deal.counted ∧
    ¬ π.deal.Spare (π.place w i).1 (π.place w i).2 ∧ (((π.place w i).2.val < G.ks) ↔ w.isLeft) ∧
    ∀ w' i', π.Uses w' → π.place w i = π.place w' i' → w = w' ∧ i = i'

/-- **Apart.** At the end of every run, a plan that an honest party echoed is well formed and rests on the one deal that
can be held, so by `Layout` no lot that it uses is shown as a spare. A party with a key holds a plan. A party with a table
holds a plan, and the table names rising nonces of its supply. The claim reads neither the key's value nor `tab`, which
`KeyValue` gives. -/
def Apart : Prop := ∀ (G : Setting), G.Valid → ∀ 𝒜 : Adversary G, chance 𝒜 (fun e => ∀ κ l, l ∉ G.C →
  (∀ π, (e.s.proc κ l).plan = some π → π.Ok ∧ π.deal.Ok ∧ ∀ l' d, e.s.HoldsDeal κ l' d → d = π.deal) ∧
  (∀ k, (e.s.proc κ l).keys k ≠ none → ∃ π, e.s.HoldsPlan κ l π) ∧
  ∀ tab entries, (e.s.proc κ l).table = some (tab, entries) → ∃ π, e.s.HoldsPlan κ l π ∧ π.Entries entries) = 1

/-- **An honest dealer passes.** At every party, its published scores lie on polynomials of the right degrees and give the
party's own scores. -/
def HonestPasses : Prop := ∀ (G : Setting), G.Valid → ∀ (w : Weights G) (c : Coins G) (h : Party G → Holding G),
  (∃ ls : Lot G → Pair × Op, ∀ j, h j = ⟨fun a => poly (c.seed a).1 (c.seed a).2 j,
      fun a => if a.val < G.ks then poly (ls a).2 (c.opCoef a) j else 0, poly c.master.1 c.master.2 j,
      fun v k => Locks.evalRow (c.rows v k) (G.x j), fun a => Packed.share (modq (ls a).1.1) (c.extra a) j, []⟩) →
  ∀ l, Passes w (fun j => (h j).scores w (c.maskAt j)) (h l) (c.maskAt l) l

/-- **False rows are caught.** If some row's points at the parties of `H` lie on no polynomial of degree `f`, then for
uniform weights of the test at degree `f`, whatever the masks and the other values of degree `f`, the scores of all of `H`
lie on a polynomial of degree `f` at every repeat with chance at most `(2/q)^reps`. -/
def CatchesRows : Prop := ∀ (G : Setting), G.Valid → ∀ (H : Finset (Party G)) (h : Party G → Holding G)
  (m : Fin G.reps → Party G → Fq),
  (∃ v k, ¬ ∃ p : Row G, ∀ j ∈ H, (h j).rows v k = Locks.evalRow p (G.x j)) →
  (PMF.uniformOfFintype (Fin G.reps → (Fin G.chunks → Fq) × (Fin 128 → Fq))).toOuterMeasure
    {w | ∀ r, ∃ v coef, ∀ j ∈ H, RangeKeys.Progress.score (w r) (m r j) (h j).low = poly v coef j} ≤
      (2 / Common.q : ENNReal) ^ G.reps

/-- The honest parties that echoed deal `d` in session `κ`. -/
def State.echoers (s : State G) (κ : Fin G.U) (d : Deal G) : Finset (Party G) :=
  univ.filter fun j => j ∉ G.C ∧ (s.proc κ j).deal = some d
/-- A base dealer of a held deal whose row points at its honest echoers lie on no polynomial of degree `f`. -/
def Ending.FalseRows (e : Ending G) : Prop := ∃ κ l d, e.s.HoldsDeal κ l d ∧ ∃ b ∈ d.base, ∃ v k,
  ¬ ∃ p : Row G, ∀ j ∈ e.s.echoers κ d, (e.s.proc κ j).pt b v k = Locks.evalRow p (G.x j)
/-- The adversary's calls of roots, header digests and weights, and its requests `give` (each of which makes the game read
a corrupt dealer's root, header digest and weights once more). -/
def Move.isDealing : Move G → Bool
  | .call (.header ..) | .call (.weights ..) | .call (.root ..) | .ask _ _ (.give _) => true | _ => false
/-- **Rows are consistent.** Let `Q` bound the adversary's calls of roots, header digests and weights and its requests
`give`. False rows under a held deal appear with chance at most `3 Q C(N - f, f + 2) (2/q)^reps + 9 Q²/2^512`. The echoers
of a deal took one header digest and one set of scores. The digest binds the roots, and so each echoer's row points and
masks, before `G` gives the weights, but for a collision or a digest met late (the last term). The union runs over the
sets of `f + 2` honest parties, since a dealer may publish scores that fit one such set and let only that set echo. -/
def RowsConsistent : Prop := ∀ (G : Setting), G.Valid → ∀ (𝒜 : Adversary G) (Q : ℕ),
  (∀ i, (𝒜 i).Calls Move.isDealing Q) →
  chance 𝒜 Ending.FalseRows ≤ 3 * Q * ((G.N - G.f).choose (G.f + 2) : ℝ) * (2 / (Common.q : ℝ)) ^ G.reps + 9 * (Q : ℝ) ^ 2 / 2 ^ 512

/-- **Packed shares fit the views game.** With `f` corrupt parties, a party's packed share is `Views.shareOf` of the lot and
the corrupt parties' shares, and for uniform values at the extra points the corrupt parties' shares are uniform, whatever
the lot holds. -/
def PackedFits : Prop := ∀ (G : Setting), G.Valid → ∀ (v : Vec 5 Fq),
  (∀ (ex : Fin G.f → Share G) (l : Party G),
    Packed.share v ex l = Views.shareOf (St := G.views) v (fun c => Packed.share v ex c.1) l) ∧
  (PMF.uniformOfFintype (Fin G.f → Share G)).map (fun ex (c : G.C) => Packed.share v ex c.1) =
    PMF.uniformOfFintype (G.C → Share G)
end Freshet.Dealing
