import MoulinMajority.Proof.Findings.AuditRunGame
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup} {t : Task G}

theorem rounder_dealer (hn : t.receivers = ∅) (ht : t.Ok) {j : Party G} (hj : j ∈ t.rounders) : j ∈ t.dealers := by
  unfold Task.rounders at hj
  cases t with
  | reshare S k ρ => exact absurd hn (ht.2.2.2.2.2).ne_empty
  | _ => exact List.take_subset_take_left _ (by omega) (List.mem_toFinset.1 hj)

theorem both_congr {x y : ℕ → Moulin.Fp} (h : ∀ n < 2816, x n = y n) : both x = both y :=
  Prod.ext (funext fun k => h _ (by have := k.2; omega)) (funext fun k => h _ (by have := k.2; omega))
theorem residues_deal (hG : G.Ok) (hb : t.Batch) {j : Party G} (hj : j ∈ t.rounders) {o o' : Party G → PartyState G}
    (hk : ∀ j' ∈ t.parties.erase j, (o j).streams j' = (o' j).streams j') (hh : t.receives 1 0 (o j).received = t.receives 1 0 (o' j).received)
    {k : ℕ} (lt : k < t.candidates) (hd : (o j).dither k = (o' j).dither k) : residues t o j k = residues t o' j k := by
  have e := share_sameDeal hG hb hj hk hh
  have same : both (after (2816 * k) (t.plan.additiveShare t j (o j))) = both (after (2816 * k) (t.plan.additiveShare t j (o' j))) :=
    both_congr fun n hn => e _ (by have : 2816 * (k + 1) ≤ 2816 * t.candidates := Nat.mul_le_mul_left _ lt; omega)
  simp only [residues, same, hd]

theorem residues_shown_corrupt (hG : G.Ok) (hb : t.Batch) {h : RoundLog G} {w : Party G → Response G} (hc : h.Clean t w)
    (two : 2 ≤ h.rounds.length) {j : Party G} (hj : j ∈ t.rounders) (hC : j ∈ G.corrupt) {k : ℕ} (hk : k < t.candidates) :
    residues t (h.shownOwn t w) j k = residues t (fun j => dealOnly t (corruptOwn h j)) j k := by
  have hro : j ∈ t.parties := mem_old_of_rounder hj
  obtain ⟨kk, d, hw⟩ := hc.shown j hro
  obtain ⟨y1, hy1⟩ : ∃ y1, h.rounds[1]? = some y1 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine residues_deal hG hb hj (fun j' hj' => hc.keys j (Finset.mem_inter.2 ⟨hro, hC⟩) j' ⟨hj', Or.inl (rounder_dealer hb.new hb.1 hj)⟩)
    ?_ hk (hc.dith j (Finset.mem_inter.2 ⟨hj, hC⟩) k hk)
  simp only [RoundLog.shownOwn, hw, corruptOwn, dealOnly, hy1, Option.elim, hands_hands]
  exact fold_deal j _ hy1

end MoulinMajority.Find
