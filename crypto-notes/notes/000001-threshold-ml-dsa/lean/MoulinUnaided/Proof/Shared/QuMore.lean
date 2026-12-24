import MoulinUnaided.Proof.Shared.QuRoster
import MoulinUnaided.Whole.Kit
open MoulinUnaided.Whole.Setting
noncomputable section
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws MoulinUnaided.Whole.Draws.Quit
open Shared.Gauss (selfTarget)
open Moulin.Proof.Chain (toKey toSis mlwe)
open MoulinUnaided.Whole.KeyStore (Store)

namespace MoulinUnaided.Whole.Committees
variable {G : Setup}
def Opens (k : Kit G) : Prop := ∀ p : Pairwise.OnHosts.Public k.N, (∀ a, (p a).length = k.width) →
  ∃ b, ∃ r ∈ readCommittee k.width b, Fit (r.shape p)
def Filled (k : Kit G) : Prop := G.R = 2 ^ 23 ∧ G.Rh = 2 ^ 22 ∧ G.B = 2 ^ 64 ∧ G.N = 2 ^ 64 ∧ G.coins = 2 ^ 30 ∧ k.nb = 2 ^ 64 ∧
  k.N.count = 2 ^ 24 ∧ k.N.cap = 2 ^ 32 ∧ k.width = 1568

namespace Called
open MoulinUnaided.Whole.Pairwise.OnHosts (Slot)
def _root_.MoulinUnaided.Whole.Setting.Mild (k : Setting.Kit G) : Prop := k.N.count ≤ 2 ^ 24 ∧ k.N.cap ≤ 2 ^ 32 ∧ k.K.fail ≤ 1 / 2 ^ 170 ∧ k.K.clash ≤ 1 / 2 ^ 170
def _root_.MoulinUnaided.Whole.Setting.Roomy : Prop := ∃ (G : Setup) (k : Setting.Kit G), G.Ok ∧ k.Ok ∧ Lined k.base ∧ Mild k ∧ Filled k.base ∧ Opens k.base ∧
  k.N.count + Fintype.card (Slot k.N) ≤ 2 ^ 64 ∧ k.c ≤ 26 ∧
  ∀ w, Leaves (fun y => y.1.length = k.width ∧ k.K.key y.1) (k.K.gen w)
end Called
end MoulinUnaided.Whole.Committees
