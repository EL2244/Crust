import Refine.Freshet.Statement.Prepare.Sound
import Refine.Freshet.Statement.Prepare.Beside
import Freshet.Dealing.Statement.Opened
/-! # The bound from Hello on, paid for the sessions that honest parties join

A new name costs one hash, so U counts each name under which the adversary calls a table. Secure and SecureLate pay the terms of the core for all U K keys.
The claims here pay them for the K m keys of the m sessions in which the adversary sends an honest party a request after Join. A dealer refuses
such a request unless T - 1 other parties signed a join under the name, but the game plays no approval of joins and m counts refused requests too, so an m below U and the number of requests is a premise on the adversary. The shape of each name is fixed ahead, and costs show only where the shape of a note is found without a pass over all names. All limits of
Prepare.Game hold, with the term for failed links, which Prepare.Linked bounds. -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec _root_.Freshet

/-- The session of a request after Join. -/
def Move.session [Lock] {Y : Setting} : Move Y → Option (Fin Y.U) | .ask _ _ .hello | .ask _ _ (.join ..) => none | .ask κ .. => some κ | _ => none
/-- **The code is unforgeable from Hello on, at the core's second bound for each key of each opened session.** The other terms are those of SecureLate, but that
the loss of the locks reads no U. -/
def SecureOpened : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (m q n u : ℕ), Y.Ok → Counted A q n u → (∀ i, NamesAtMost Move.session m (A i) ∅) →
  ∀ (W : ShortLived.Widths) (eS μ e δ : ℝ), Y.G.views.S.Fit W eS μ → 0 ≤ e → Core.Late.RawNear W e δ → 0 ≤ δ →
  let qh := hashes Y q n; let qm := moves Y n
  chance A (·.1) ≤ chance A (¬ ·.2) + .ofReal (loss E A q n + guessed Y n u + Dealing.lossDeal Y.G (qh + qm * Y.G.perMove) +
    ∑ j ∈ Finset.range (Y.K * m), Dealing.perKeyLate W eS e δ (Y.G.coreCalls 0 qh qm) (Views.toNth j (Dealing.toViews (toModel E A))) +
    Views.lockLoss Y.G.views (qh + (2 * Y.s.n + 2 * Y.K + 10) * qm))
/-- **The same in figures**, for up to 2^156 names, which is 2^128 names for each of 2^28 shapes, up to 2^127 calls and guesses, and 2^64 requests. Beside failed
links and forged identity keys, each key of each opened session costs 1.004 εM, 1.005 (L + 1) εS and 1.001 · 2^-160, and each call or guess 1.1 · 2^-205, where a
request counts as 2^44 calls. At 2^30 views, L = 1024 and one try for each range, m K = 2^20. The factors are then 2^20 on MLWE and 2^30 on SelfTargetMSIS,
whatever the number of hashed names, and the last term is under 2^-77.8 (computed). -/
def SecureOpenedAtRows : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (m q n u : ℕ), Y.Ok → Counted A q n u →
  (∀ i, NamesAtMost Move.session m (A i) ∅) → q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 → 1 ≤ Y.U → Y.U ≤ 2 ^ 156 →
  ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ εM εS : ℝ,
  let B j := Views.toNth j (Dealing.toViews (toModel E A))
  0 ≤ εM → (∀ j < Y.K * m, World.rom.mlwe65 (Core.Late.toKey w.widths (B j)) ≤ εM ∧
    ∀ guess, World.rom.stmsis65 (Core.Late.toSis w.widths guess (B j)) ≤ εS) →
  chance A (·.1) ≤ chance A (¬ ·.2) + .ofReal (∑ i, Y.scheme.euf World.rom.env (toForger E A i) +
    m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205)
/-- **A finalization beside a notarization on another message**, as in Beside, with the first term in these figures. -/
def BesideOpened : Prop := ∀ [Lock] (Y : Setting) E (B : Claiming Y) O (m q n u : ℕ), Y.Ok → let A : Adversary Y := fun j => Prod.fst <$> B j
  Counted A q n u → (∀ i, NamesAtMost Move.session m (A i) ∅) → q + u ≤ 2 ^ 127 → n ≤ 2 ^ 64 → 1 ≤ Y.U → Y.U ≤ 2 ^ 156 →
  ∀ w ∈ Rows.rows, Y.row = { w with L := Y.row.L } → ∀ εM εS : ℝ, let C j := Views.toNth j (Dealing.toViews (toModel E A))
  0 ≤ εM → (∀ j < Y.K * m, World.rom.mlwe65 (Core.Late.toKey w.widths (C j)) ≤ εM ∧
    ∀ guess, World.rom.stmsis65 (Core.Late.toSis w.widths guess (C j)) ≤ εS) →
  Priced O B (∑ i, Y.scheme.euf World.rom.env (toForger E A i) +
    m * Y.K * (1.004 * εM + 1.005 * (Y.row.L + 1) * εS + 1.001 / 2 ^ 160) + 1.1 * (q + u + 2 ^ 44 * (n + 1)) / 2 ^ 205)
/-- **Each adversary meets the new premise**, at the number of all names and at the number of its requests. At 2^127 calls and L = 1024 the lattice terms pass one from m K = 2^48.2 (computed as for SecureAtRows). -/
def SessionsMet : Prop := ∀ [Lock] (Y : Setting) (A : Adversary Y) i, NamesAtMost Move.session Y.U (A i) ∅ ∧
  ∀ q n u, Counted A q n u → NamesAtMost Move.session n (A i) ∅

end Refine.Freshet.Whole
