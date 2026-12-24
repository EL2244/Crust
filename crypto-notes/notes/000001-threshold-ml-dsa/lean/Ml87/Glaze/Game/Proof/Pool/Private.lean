import Ml87.Glaze.Game.Proof.Pool.PrivateBlind
import Ml87.Glaze.Game.Proof.Pool.PrivateCount
-- A copy of `Glaze.Game.Proof.Pool.Private` at the constants of ML-DSA-87.
/-! # The pads of honest pairs are private -/
noncomputable section
namespace Glaze.Game.Hybrid.Pads
open Common hiding Vec
open Common.Threshold Classical Function
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {set : Bool}

/-- Each call adds at most the keys that it names to the list. -/
theorem blind_list (x : PadOp Γ ⊕ Rest Γ) (t : BlindSt Γ) : ∀ r ∈ (blind C set x t).support,
    t.1.2.2 ⊆ r.2.1.2.2 ∧ r.2.1.2.2.length ≤ t.1.2.2.length + (names x).toNat := by
  intro r hr
  rcases x with x | x | x | x <;> obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact ⟨List.Subset.refl _, le_rfl⟩
  · cases x with
    | mask a b ct n =>
      unfold keyBlind at hu; dsimp only at hu
      split at hu <;> obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu <;> simp [names]
    | ora z => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; cases z <;> simp [names, guess]
    | pub z => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; cases z <;> simp [names, guess]
    | _ => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; simp [guess]
  · exact ⟨List.Subset.refl _, le_rfl⟩
  · exact ⟨List.Subset.refl _, le_rfl⟩
theorem found_stays (x : PadOp Γ ⊕ Rest Γ) (t : BlindSt Γ) (h : Found C K t.1.2.2) :
    ∀ r ∈ (blind C set x t).support, Found C K r.2.1.2.2 := fun r hr =>
  h.imp fun _ c => ⟨c.1, c.2.imp_left fun m => (blind_list x t r hr).1 m⟩
theorem blind_view (priv : Bool) (x : PadOp Γ ⊕ Rest Γ) (t : BlindSt Γ) : (∀ r ∈ (blind C set x t).support, Found C K r.2.1.2.2) ∨
    (blind C set x t).map (fun r => (r.1, view C K priv r.2.1.1 r.2.1.2.1, r.2.2)) =
      base C priv set x (view C K priv t.1.1 t.1.2.1, t.2) := by
  by_cases new : Found C K t.1.2.2
  · exact .inl (found_stays x t new)
  rcases x with x | x | x | x
  · refine .inr ((PMF.map_comp ..).trans ?_)
    unfold base; dsimp only; rw [← view_pad, PMF.map_comp]; rfl
  · refine (view_key priv x t.1 new).imp (fun b r hr => ?_) fun e => (PMF.map_comp ..).trans ?_
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact b u hu
    · unfold base; dsimp only; rw [← e, PMF.map_comp]; rfl
  · exact .inr (PMF.map_comp ..)
  · exact .inr (PMF.map_comp ..)

variable (C)
/-- The start of the blind base: the keys of honest pairs are struck. -/
def start (K : Keys Γ) : BlindSt Γ := (({ K := fun a b => if Honest C (a, b) then 0 else K a b }, fun _ => none, []), {}, {})
theorem view_start (priv : Bool) : (view C K priv (start C K).1.1 (start C K).1.2.1, (start C K).2) = ({ K := K }, {}, {}) := by
  unfold start view; dsimp only; congr 2
  · funext a b; split <;> rfl
  · funext z; cases z <;> simp [laid, masksAt]
  · funext z; cases z <;> simp [laid, padsAt]
  · simp
theorem card_key : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
  have : Fintype.card B32 = 256 ^ 32 := by simp
  rw [this, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
/-- A run of the blind base names a key of an honest pair with small chance. -/
theorem found_le {α : Type} {p : Prog (PadOp Γ ⊕ Rest Γ) (Two (fun _ => Coin) Rest.Ans) α} {m : ℕ}
    (hp : Paid (fun x => (names x).toNat) p m) :
    mean (Common.unif (Keys Γ)) (fun K => mean (lawWith (blind C set) p (start C K)) fun r => ind (Found C K r.2.1.2.2)) ≤
      Γ.ρ.N.choose 2 * ((m + Γ.ρ.N ^ 2 : ℕ) / 2 ^ 256) := by
  let S : Finset (Pr Γ) := Finset.univ.filter (Honest C)
  have card : S.card ≤ Γ.ρ.N.choose 2 := by
    have := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Party Γ.ρ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    exact Finset.card_le_card fun q hq => by simpa using (Finset.mem_filter.1 hq).2.1
  let E (q : Pr Γ) (K : Keys Γ) (G : List B32) := K q.1 q.2 ∈ G ∨ ∃ p', Honest C p' ∧ p' ≠ q ∧ K p'.1 p'.2 = K q.1 q.2
  have one : ∀ q ∈ S, mean (Common.unif (Keys Γ)) (fun K => mean (lawWith (blind C set) p (start C K)) fun r => ind (E q K r.2.1.2.2)) ≤
      (m + Γ.ρ.N ^ 2 : ℕ) / 2 ^ 256 := fun q hq => by
    have hq := (Finset.mem_filter.1 hq).2
    let sw (u : Keys Γ × B32) : Keys Γ × B32 := (fun a b => if (a, b) = q then u.2 else u.1 a b, u.1 q.1 q.2)
    have inv : Involutive sw := fun u => by
      refine Prod.ext (funext₂ fun a b => ?_) (if_pos rfl)
      dsimp only [sw]; split
      · subst q; rfl
      · rfl
    rw [mean_again inv]
    refine mean_le _ fun K _ => ?_
    have same (v) : start C (sw (K, v)).1 = start C K := by
      unfold start; congr 3; funext a b; dsimp only [sw]; split
      · rfl
      · exact if_neg fun e => by subst q; contradiction
    simp only [same]
    rw [mean_comm]
    refine mean_le _ fun r hr => ?_
    obtain ⟨n, len⟩ := hp.inv (h := blind C set) (Inv := fun n t => t.1.2.2.length + n ≤ m) (fun x t n l i r hr => by
      have := (blind_list x t r hr).2; omega) (s := start C K) (Nat.zero_add m).le r hr
    let W : Finset B32 := r.2.1.2.2.toFinset ∪ Finset.univ.image fun p' : Pr Γ => K p'.1 p'.2
    refine (mean_ind_mono _ (E' := (· ∈ (W : Set B32))) fun v _ e => ?_).trans ((mean_unif_set _ (m + Γ.ρ.N ^ 2) ?_).trans (by rw [card_key]))
    · simp only [E, sw, Prod.mk.eta, if_true] at e
      rcases e with e | ⟨p', -, ne, e⟩
      · simp [W, e]
      · rw [if_neg ne] at e; simp only [W, Finset.coe_union, Set.mem_union]; exact .inr (by simpa using ⟨_, _, e⟩)
    · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      refine (Finset.card_union_le ..).trans (add_le_add ((List.toFinset_card_le _).trans (by omega)) (Finset.card_image_le.trans ?_))
      simp [sq]
  calc _ ≤ mean (Common.unif (Keys Γ)) fun K => ∑ q ∈ S, mean (lawWith (blind C set) p (start C K)) fun r => ind (E q K r.2.1.2.2) :=
        mean_mono _ fun K _ => (mean_ind_mono _ fun r _ ⟨q, h, e⟩ => ⟨q, by simpa [S] using h, e⟩).trans (mean_ind_exists_le ..)
    _ ≤ ∑ _q ∈ S, ((m + Γ.ρ.N ^ 2 : ℕ) / 2 ^ 256 : ℝ≥0∞) := (mean_sum ..).le.trans (Finset.sum_le_sum one)
    _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr

theorem _root_.Glaze.Game.Hybrid.privatePads : Private := by
  intro Γ C Qa Qr D m row _ paid
  have small : Γ.ρ.N ≤ 32 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
  have found := found_le C (set := false) (paid_names C (Qa := Qa) (Qr := Qr) paid)
  have hop (priv K) := until_bad (h := base C priv false) (φ := fun t : BlindSt Γ => (view C K priv t.1.1 t.1.2.1, t.2))
    found_stays (blind_view priv) (·.1.1) ((D.serve (upper C Qa Qr) {}).serve (coinLayer (R := Rest.Ans) C false) {}) (start C K)
  simp only [view_start] at hop
  refine (toReal_le_add (e := Γ.ρ.N.choose 2 * ((m + Γ.ρ.N ^ 2 : ℕ) / 2 ^ 256)) (mean_ind_ne_top _ _) (by finiteness) ?_).trans
    (add_le_add_right ?_ _)
  · refine le_trans ?_ (add_le_add_right found _)
    rw [run, run, mean_bind, mean_bind, ← mean_add]
    refine mean_mono _ fun K _ => (hop false K).1.trans (le_trans ?_ (add_le_add_left (hop true K).2 _))
    exact (mean_ind_mono _ fun r _ h => by tauto).trans (mean_ind_or_le ..)
  · have : (Γ.ρ.N : ℝ) ^ 2 ≤ 2 ^ 15 := by exact_mod_cast (Nat.pow_le_pow_left small 2).trans (by norm_num)
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_div_assoc]
    have pos : (0 : ℝ) ≤ Qa * (Γ.ρ.N : ℝ) ^ 2 := by positivity
    have le : ((m + Γ.ρ.N ^ 2 : ℕ) : ℝ) ≤ calls Γ.ρ.N Qa m := by unfold calls; push_cast; linarith
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (Γ.ρ.N.choose 2)]

end Glaze.Game.Hybrid.Pads
