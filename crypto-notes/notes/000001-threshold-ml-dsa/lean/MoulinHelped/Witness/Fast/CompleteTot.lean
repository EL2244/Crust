import MoulinHelped.Proof.Fast.AlgGate
import MoulinHelped.Proof.Fast.AlgTerms
import MoulinHelped.Witness.Specs.WitSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G) (p : ReadyBatch) (o : Party G → OutputShares)

def total : OutputShares := ∑ i ∈ t.signers, additiveShares t i (keeperKeep t p o i) + hubKeep t p o
def Reads (x : Output) : Prop := x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ

theorem replied_lin (h : Party G) {L : OutputShares → Vals} (hL : Lin L) : replied t p o h (fun _ => L) = L (total t p o) := by
  let M : OutputShares →ₗ[Twin] Vals := IsLinearMap.mk' L hL
  show ∑ i ∈ t.signers, M _ + M _ = M _
  rw [← map_sum, ← map_add]; rfl

variable {t p o}
theorem total_off {x : Output} (hx : x ≠ .part) : total t p o x = ∑ i ∈ t.signers, weightIn t.signers i • o i x := by
  simp only [total, Pi.add_apply, Finset.sum_apply, additiveShares, if_neg hx, keeperKeep, update_of_ne hx, hubKeep, add_zero]

variable (hG : G.Ok) (ht : t.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (hb : t = .batch S key K) (hk : K.slots = 0)
include hb hk

theorem holders_old : t.holders = t.parties := by
  subst hb; rcases K with ⟨K, k, w, T⟩; simp only at hk; subst hk; rfl

include hG ht
theorem total_read {c : ℕ → OutputShares} (hfit : ∀ j ∈ t.holders, ∀ x, Reads x → o j x = curve t.f c (G.point j) x) {x : Output}
    (hx : Reads x) : total t p o x = c 0 x := by
  have hp : x ≠ .part := by rcases hx with rfl | rfl | ⟨τ, rfl | rfl | rfl⟩ <;> exact nofun
  have e := sum_weightIn_deg hG (t.keepers_old.trans ht.1) (keepers_card hG ht hb).2.1 (Deg.of_curve t.f c)
  rw [curve_nought] at e
  rw [total_off hp, ← e, Finset.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [Pi.smul_apply, hfit i (by rw [holders_old hb hk]; exact t.keepers_old hi) x hx]

theorem total_part {c : ℕ → OutputShares} (hfit : ∀ j ∈ t.holders, ∀ x, Reads x → o j x = curve t.f c (G.point j) x)
    (hpad : ∑ j ∈ t.holders, o j .pad = 0) : total t p o .part = cut t.terms (depositProducts t p (c 0)) := by
  have hn : t.receivers = ∅ := by subst hb; rfl
  have hkh : t.signers ⊆ t.holders := by rw [holders_old hb hk]; exact t.keepers_old
  have e1 : total t p o .part = ∑ j ∈ t.holders, depositShare t j p (o j) := by
    simp only [total, Pi.add_apply, Finset.sum_apply, additiveShares, keeperKeep, update_self, hubKeep, if_true]
    rw [add_comm]; exact sum_sdiff hkh
  have e2 : ∑ j ∈ t.holders, depositShare t j p (o j) =
      cut t.terms (∑ j ∈ t.holders, weightIn t.dealers.toFinset j • depositProducts t p (o j) + ∑ j ∈ t.holders, o j .pad) := by
    rw [← sum_add_distrib, ← cutL_apply, map_sum]; rfl
  have e3 : ∑ j ∈ t.holders, weightIn t.dealers.toFinset j • depositProducts t p (o j) =
      ∑ j ∈ t.dealers.toFinset, weightIn t.dealers.toFinset j • depositProducts t p (curve t.f c (G.point j)) := by
    rw [← sum_subset (dealers_holders t) fun j _ hj => by rw [weightIn, if_neg hj, zero_smul]]
    refine sum_congr rfl fun j hj => ?_
    have hj' := dealers_holders t hj
    rw [deposited_congr p ⟨hfit j hj' _ (.inl rfl), hfit j hj' _ (.inr (.inl rfl)),
      fun τ => ⟨hfit j hj' _ (.inr (.inr ⟨τ, .inl rfl⟩)), hfit j hj' _ (.inr (.inr ⟨τ, .inr (.inl rfl)⟩)),
        hfit j hj' _ (.inr (.inr ⟨τ, .inr (.inr rfl)⟩))⟩⟩]
  rw [e1, e2, hpad, add_zero, e3, sum_deposited p hG ht hn c]
end MoulinHelped.Fast.Witness
