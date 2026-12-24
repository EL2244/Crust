import MoulinHelped.Proof.AlgPad
import MoulinHelped.Proof.AlgZero
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {b : Bool}

theorem seats_land (ht : t.Ok) (b : Bool) : (t.dealtTo b).toFinset ⊆ G.members (t.land b) ∧ t.degree b = G.f (t.land b) := by
  rw [seats_toFinset]
  cases t with
  | keygen ρ => cases b
                · exact ⟨(dealers_subset _).trans ht.1, rfl⟩
                · exact ⟨ht.1, rfl⟩
  | batch S k K => cases b
                   · exact ⟨(dealers_subset _).trans ht.1, rfl⟩
                   · exact ⟨ht.1, rfl⟩
  | reshare S k ρ => cases b
                     · exact ⟨(dealers_subset _).trans ht.1, rfl⟩
                     · rw [if_pos rfl, if_neg (show (Task.reshare S k ρ : Task G).receivers ≠ ∅ from ht.2.2.2.2.2.ne_empty)]
                       exact ⟨fun x hx => hx, rfl⟩

def mv (t : Task G) (b : Bool) (K : Finset (Party G)) (δ : Vals) (j s : Party G) : Vals :=
  fun g => lead K G.point t.width δ j g * vanishing (t.land b) s
def shiftArc (t : Task G) (b : Bool) (K : Finset (Party G)) (δ : Vals) (j s : Party G) : PairStreams := fun u =>
  if j ∈ K ∧ s ≠ j then
    (if u = .point b then (if s ∈ t.seeded b j then toArc (mv t b K δ j s) else 0)
      else if u = .deal b then (if t.Unseeded b j s then -toArc (mv t b K δ j s) else 0) else 0)
  else 0
theorem mv_add (K : Finset (Party G)) (δ δ' : Vals) (j s : Party G) : mv t b K (δ + δ') j s = mv t b K δ j s + mv t b K δ' j s := by
  funext g; simp only [mv, lead_add, Pi.add_apply, add_mul]
theorem mv_smul (K : Finset (Party G)) (c : Twin) (δ : Vals) (j s : Party G) : mv t b K (c • δ) j s = c • mv t b K δ j s := by
  funext g; simp only [mv, lead_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
def shiftL (t : Task G) (b : Bool) (K : Finset (Party G)) : Vals →ₗ[Twin] Table G where
  toFun δ := shiftArc t b K δ
  map_add' δ δ' := by
    funext j s u; simp only [shiftArc, Pi.add_apply, mv_add, toArc_add]
    split_ifs <;> simp [add_comm]
  map_smul' c δ := by
    funext j s u; simp only [shiftArc, Pi.smul_apply, mv_smul, toArc_smul, RingHom.id_apply]
    split_ifs <;> simp
theorem shiftL_apply (K : Finset (Party G)) (δ : Vals) (j s : Party G) : shiftL t b K δ j s = shiftArc t b K δ j s := rfl
theorem shift_other (K : Finset (Party G)) (δ : Vals) (j s : Party G) (u : Use) (h1 : u ≠ .point b) (h2 : u ≠ .deal b) :
    shiftL t b K δ j s u = 0 := by
  simp only [shiftL_apply, shiftArc, if_neg h1, if_neg h2]; split_ifs <;> rfl

theorem shift_self (K : Finset (Party G)) (δ : Vals) (j : Party G) : shiftL t b K δ j j = 0 := by
  funext u; simp [shiftL_apply, shiftArc]
theorem shift_of_not {K : Finset (Party G)} (δ : Vals) {j : Party G} (hj : j ∉ K) (s : Party G) : shiftL t b K δ j s = 0 := by
  funext u; simp [shiftL_apply, shiftArc, hj]
theorem shift_of_mv {K : Finset (Party G)} {δ : Vals} {j s : Party G} (h : mv t b K δ j s = 0) : shiftL t b K δ j s = 0 := by
  have h0 : toArc (0 : Vals) = 0 := rfl
  funext u; simp only [shiftL_apply, shiftArc, h, h0, neg_zero]; split_ifs <;> rfl
theorem mv_corrupt (hG : G.Ok) (ht : t.Ok) (K : Finset (Party G)) (δ : Vals) {s : Party G} (hs : s ∈ t.dealtTo b)
    (hc : s ∈ G.corrupt) (j : Party G) : mv t b K δ j s = 0 := by
  funext g
  simp only [mv, Pi.zero_apply]
  rw [Z_corrupt hG (mem_inter.2 ⟨(seats_land ht b).1 (List.mem_toFinset.2 hs), hc⟩), mul_zero]
theorem keys_fst (S : SessionView G) (T D : Table G) {j s : Party G} (h : ((S.own j).1.named s = none ∧ s ∉ G.corrupt) ∨ D j s = 0)
    (u : Use) : nth (((S.holds (T + D) j).streams s).1 u) = nth (((S.holds T j).streams s).1 u) + nth (D j s u) := by
  funext n
  rw [holds_add, Prod.fst_add, Pi.add_apply, nth_add', Pi.add_apply]
  congr 1
  split_ifs with hc
  · rfl
  · rw [h.resolve_left hc]; rfl
theorem keys_snd (S : SessionView G) (T D : Table G) {j s : Party G} (h : ((S.own j).1.named s = none ∧ s ∉ G.corrupt) ∨ D s j = 0)
    (u : Use) : nth (((S.holds (T + D) j).streams s).2 u) = nth (((S.holds T j).streams s).2 u) + nth (D s j u) := by
  funext n
  rw [holds_add, Prod.snd_add, Pi.add_apply, nth_add', Pi.add_apply]
  congr 1
  split_ifs with hc
  · rfl
  · rw [h.resolve_left hc]; rfl

theorem through_add_fn {ι : Type} (x : ι → ℕ) (s : Finset ι) (f g : ι → Vals) (e : ℕ) :
    through x s (fun a => f a + g a) e = through x s f e + through x s g e := by
  simp [through, smul_add, sum_add_distrib]
theorem through_congr' {ι : Type} (x : ι → ℕ) {s : Finset ι} {f g : ι → Vals} (h : ∀ a ∈ s, f a = g a) (e : ℕ) :
    through x s f e = through x s g e := sum_congr rfl fun a ha => by rw [h a ha]
theorem through_cut {ι : Type} (x : ι → ℕ) (s : Finset ι) (n : ℕ × ℕ) (f : ι → Vals) (e : ℕ) :
    through x s (fun a => cut n (f a)) e = cut n (through x s f e) := by
  simp only [through, ← cutL_apply, map_sum, map_smul]
theorem dealer_fst (hG : G.Ok) (ht : t.Ok) (K : Finset (Party G)) {S : SessionView G}
    (hS : S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset) (T : Table G) (δ : Vals) {j s : Party G}
    (hj : j ∈ t.dealers.toFinset \ G.corrupt) (hs : s ∈ t.dealtTo b) (u : Use) :
    nth (((S.holds (T + shiftL t b K δ) j).streams s).1 u) = nth (((S.holds T j).streams s).1 u) + nth (shiftL t b K δ j s u) := by
  refine keys_fst S T _ ?_ u
  by_cases hc : s ∈ G.corrupt
  · exact .inr (shift_of_mv (mv_corrupt hG ht K δ hs hc j))
  by_cases hsj : j = s
  · subst hsj; exact .inr (shift_self K δ j)
  exact .inl ⟨(hS j hj s (mem_sdiff.2 ⟨List.mem_toFinset.2 hs, hc⟩) hsj).1, hc⟩
theorem mv_curve (hG : G.Ok) (ht : t.Ok) (K : Finset (Party G)) (δ : Vals) (j : Party G) :
    Deg (t.degree b) fun e => zAt G (t.land b) e • fun g => lead K G.point t.width δ j g := by
  rw [(seats_land ht b).2]
  exact (zAt_deg hG (t.land b)).map (LinearMap.toSpanSingleton Twin Vals fun g => lead K G.point t.width δ j g)
theorem mv_eq (K : Finset (Party G)) (δ : Vals) (j s : Party G) :
    mv t b K δ j s = zAt G (t.land b) (G.point s) • fun g => lead K G.point t.width δ j g := by
  funext g; simp only [mv, Z_eq, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem curve_shift (hG : G.Ok) (ht : t.Ok) (hd : b = true ∨ t.receivers = ∅) (K : Finset (Party G)) {S : SessionView G}
    (hS : S.Keyed t.dealers.toFinset (t.dealtTo b).toFinset) (T : Table G) (δ : Vals) {j : Party G}
    (hj : j ∈ t.dealers.toFinset \ G.corrupt) (x : ℕ) : (S.holds (T + shiftL t b K δ) j).curve t j b x =
      (S.holds T j).curve t j b x + if j ∈ K then cut (2 ^ 21, 2 ^ 21) (zAt G (t.land b) x • fun g => lead K G.point t.width δ j g) else 0 := by
  have hjd : j ∈ t.dealers := List.mem_toFinset.1 (mem_sdiff.1 hj).1
  have hsub : (t.seeded b j).toFinset ⊆ G.members (t.land b) := (seeded_subset hG ht b hjd).trans (seats_land ht b).1
  unfold PartyState.curve
  rw [through_congr' G.point (g := fun s => nth (((S.holds T j).streams s).1 (.point b)) +
      (if j ∈ K then cut (2 ^ 21, 2 ^ 21) (mv t b K δ j s) else 0)) ?_ x, through_add_fn]
  · congr 1
    split_ifs with hjK
    · rw [through_cut]
      congr 1
      rw [show mv t b K δ j = fun s => zAt G (t.land b) (G.point s) • fun g => lead K G.point t.width δ j g from funext (mv_eq K δ j)]
      refine through_deg (fun a ha c hc e => point_injOn hG _ (hsub ha) (hsub hc) e) (fun a ha => (point_le hG a).2) ?_
        (mv_curve hG ht K δ j) x
      rw [seeded_card hG ht b hd hjd]
    · unfold through; exact sum_eq_zero fun a _ => by simp
  intro s hs
  have hs' := List.mem_toFinset.1 hs
  have hsj : s ≠ j := fun e => not_mem_seeded hG ht b hd hjd (e ▸ hs')
  rw [dealer_fst hG ht K hS T δ hj (List.mem_toFinset.1 (seeded_subset hG ht b hjd hs)) (.point b)]
  congr 1
  funext n
  simp only [shiftL_apply, shiftArc, hsj, ne_eq, not_false_eq_true, and_true, if_true, hs']
  split_ifs <;> simp [nth_toArc, nth_zero']
end MoulinHelped
