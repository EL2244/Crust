import RimeCapped.Proof.Any.Copy.Worth
import RimeCapped.Proof.Copy.Late
/-! # Any T of N: the pool keeps at least what the ledgers of all holders leave -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Matrix Common Row
variable {ρ : Row} {κ : Choice} {n h : ℕ} {c : Challenge}

theorem sum_changed {ι β M : Type} [DecidableEq ι] [AddCommMonoid M] (f : β → M) (b : ι → β) {H : Finset ι} {i : ι} (hi : i ∈ H)
    (b' : β) : ∑ j ∈ H, f (update b i b' j) + f (b i) = ∑ j ∈ H, f (b j) + f b' := by
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ (fun j => f (b j)) hi, update_self,
    sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
  abel
theorem all_changed {ι β : Type} [DecidableEq ι] {R : β → β → Prop} {b : ι → β} {i : ι} {b' : β} (same : ∀ j, R (b j) (b j))
    (h : R (b i) b') (j : ι) : R (b j) (update b i b' j) := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact same j

namespace Part
variable (X : Part ρ n) (g k : ℕ) (l : List (ℕ × Places ρ.m × Challenge)) (I : Places ρ.m)
/-- The part for a sum of h nonces. -/
def summed (h : ℕ) : Part ρ n := { X with var := fun I i => h * X.var I i }
theorem charge_summed (h : ℕ) (c : Challenge) : (X.summed h).charge I c = (h : ℝ)⁻¹ • X.charge I c := by
  have e : diagonal ((X.summed h).var I)⁻¹ = (h : ℝ)⁻¹ • diagonal (X.var I)⁻¹ := by
    rw [← diagonal_smul]; exact congrArg _ (funext fun i => mul_inv _ _)
  rw [charge, e, Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl
theorem shared_empty : X.shared g 0 [] = (g * X.pool) • 1 := by simp [shared]
theorem shared_opened : X.shared g (k + 1) l = X.shared g k l - X.p • 1 := by
  rw [shared, shared, Nat.cast_add_one, add_one_mul, ← sub_sub, sub_smul _ X.p, sub_right_comm]
theorem shared_closed {k : ℕ} (hk : 1 ≤ k) : X.shared g (k - 1) l = X.shared g k l + X.p • 1 := by
  conv_rhs => rw [← Nat.sub_add_cancel hk, shared_opened, sub_add_cancel]
theorem shared_answered {k : ℕ} (hk : 1 ≤ k) (h : ℕ) (c : Challenge) :
    X.shared g (k - 1) ((h, I, c) :: l) = X.shared g k l + (X.p • 1 - (X.summed h).charge I c) := by
  rw [← add_sub_assoc, ← X.shared_closed g l hk, charge_summed, charge, smul_smul, shared, shared, List.map_cons, List.sum_cons,
    div_eq_inv_mul]
  abel
variable {X}
theorem Fine.var_pos (hX : X.Fine) (i) : 0 < X.var I i := hX.spare.trans_lt (hX.wide I i)
theorem Fine.summed (hX : X.Fine) (h1 : 1 ≤ h) : (X.summed h).Fine :=
  ⟨hX.share, hX.spare, hX.reserve, hX.idle, fun I i => (hX.wide I i).trans_le
    (le_mul_of_one_le_left (hX.var_pos I i).le (Nat.one_le_cast.2 h1)), hX.peak, hX.pool⟩
theorem Fine.charge_psd (hX : X.Fine) (c : Challenge) : (X.charge I c).PosSemidef :=
  psd_of_form (X.charge_transpose I c) fun v => by
    rw [form_charge]; exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hX.var_pos I i).le)
/-- A response on h nonces uses at most the charge for one nonce. -/
theorem Fine.saved_psd (hX : X.Fine) (h1 : 1 ≤ h) (c : Challenge) : (X.charge I c - (X.summed h).charge I c).PosSemidef := by
  rw [charge_summed, ← one_smul ℝ (X.charge I c), smul_smul, mul_one, ← sub_smul]
  exact (hX.charge_psd I c).smul (sub_nonneg.2 (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h1)))
end Part

namespace Any
variable {G : Sharing} {ℓ : ℕ} {b : Party G → Books G.ρ} {g g' : Ledger G} {i : Party G} {b' : Books G.ρ}
/-- The precision of the pool, and what it keeps above the ledgers of the holders. -/
def pool (X : Part G.ρ n) (g : Ledger G) : Square n := X.shared (holders G) g.1 g.2
def slack (X : Part G.ρ n) (b : Party G → Books G.ρ) (g : Ledger G) : Square n := pool X g - ∑ i ∈ G.C.1ᶜ, X.left (b i)
theorem mem_holders (hi : i ∉ G.C.1) : i ∈ G.C.1ᶜ := mem_compl.2 hi
theorem slack_changed (X : Part G.ρ n) (hi : i ∉ G.C.1) :
    slack X (update b i b') g' = slack X b g + (pool X g' - pool X g - (X.left b' - X.left (b i))) := by
  rw [slack, slack, eq_sub_of_add_eq (sum_changed X.left b (mem_holders hi) b')]; abel
theorem Fit.card_holders (F : Fit G κ ℓ) : #G.C.1ᶜ = holders G := by
  have := F.sizes
  rw [card_compl, G.C.2, Fintype.card_fin, holders]; omega
theorem slack_empty (F : Fit G κ ℓ) (X : Part G.ρ n) : slack X (fun _ => .empty) (0, []) = 0 := by
  rw [slack, pool, Part.shared_empty, Part.left_empty, sum_const, F.card_holders, mul_smul, Nat.cast_smul_eq_nsmul, sub_self]

/-- What holds of the books and the ledger of the pool along each run of a box. -/
structure Fair (b : Party G → Books G.ρ) (g : Ledger G) : Prop where
  sound : ∀ i, (b i).Sound
  holds : ∀ i, (b i).Holds 0
  honest : ∀ i, ∀ ℓ ∈ (b i).slots, i ∉ G.C.1
  count : g.1 = ∑ i ∈ G.C.1ᶜ, #(b i).slots
  slack : (slack (part1 G.ρ) b g).PosSemidef ∧ (slack (part2 G.ρ) b g).PosSemidef
theorem Fair.empty (F : Fit G κ ℓ) : Fair (fun _ => (.empty : Books G.ρ)) (0, []) :=
  ⟨fun _ => .empty, fun _ => Books.holds_empty F.row.1, by simp [Books.empty], by simp [Books.empty], by
    rw [slack_empty F, slack_empty F]; exact ⟨.zero, .zero⟩⟩
theorem Fair.psd (h : Fair b g) : (pool (part1 G.ρ) g).PosSemidef ∧ (pool (part2 G.ρ) g).PosSemidef := by
  constructor <;> rw [← sub_add_cancel (pool _ g) (∑ i ∈ G.C.1ᶜ, Part.left _ (b i))]
  · exact h.slack.1.add (posSemidef_sum _ fun i _ => ((Books.holds_zero _).1 (h.holds i)).1)
  · exact h.slack.2.add (posSemidef_sum _ fun i _ => ((Books.holds_zero _).1 (h.holds i)).2)
theorem Fair.pos (h : Fair b g) {s : ℕ} (hs : s ∈ (b i).slots) : 1 ≤ g.1 :=
  h.count ▸ (card_pos.2 ⟨s, hs⟩).trans_le (single_le_sum (f := fun i => #(b i).slots) (fun _ _ => zero_le) (mem_holders (h.honest i s hs)))
theorem Fair.changed (h : Fair b g) (hi : i ∉ G.C.1) (sound : b'.Sound) (holds : b'.Holds 0)
    (count : g'.1 + #(b i).slots = g.1 + #b'.slots)
    (more : ∀ n (X : Part G.ρ n), X.Fine → (pool X g' - pool X g - (X.left b' - X.left (b i))).PosSemidef) (F : Fit G κ ℓ) :
    Fair (update b i b') g' := by
  refine ⟨all_changed (R := fun _ => Books.Sound) h.sound sound, all_changed (R := fun _ => (Books.Holds · 0)) h.holds holds,
    fun j s hs => ?_, ?_, ?_⟩
  · by_cases e : j = i
    · exact e ▸ hi
    · exact h.honest j s (by rwa [update_of_ne e] at hs)
  · have : ∑ j ∈ G.C.1ᶜ, #(update b i b' j).slots + #(b i).slots = ∑ j ∈ G.C.1ᶜ, #(b j).slots + #b'.slots :=
      sum_changed (fun x : Books G.ρ => #x.slots) b (mem_holders hi) b'
    have := h.count
    omega
  · rw [slack_changed _ hi, slack_changed _ hi]
    exact ⟨h.slack.1.add (more _ _ F.row.1.part1), h.slack.2.add (more _ _ F.row.1.part2)⟩
theorem Fair.opened (F : Fit G κ ℓ) (h : Fair b g) (hi : i ∉ G.C.1) (o : (b i).MayOpen) :
    Fair (update b i ((b i).opened 1)) (g.1 + 1, g.2) :=
  h.changed hi ((h.sound i).opened o.1) (o.2.opened (h.sound i).below) (by rw [Books.card_opened (h.sound i).below]; omega)
    (fun n X _ => by simp [pool, Part.shared_opened, X.left_opened (h.sound i).below, PosSemidef.zero]) F
theorem Fair.closed (F : Fit G κ ℓ) (h : Fair b g) {s : ℕ} (hs : s ∈ (b i).slots) :
    Fair (update b i ((b i).closed {s})) (g.1 - 1, g.2) :=
  h.changed (h.honest i s hs) ((h.sound i).closed _) ((h.holds i).closed F.row.1 hs)
    (by have := h.pos hs; rw [← Books.card_closed hs]; omega)
    (fun n X _ => by simp [pool, X.shared_closed _ _ (h.pos hs), X.left_closed hs, PosSemidef.zero]) F
theorem Fair.drawn (F : Fit G κ ℓ) (h : Fair b g) {s : ℕ} (o : (b i).MayDraw s) : Fair (update b i ((b i).drawn 1)) g :=
  h.changed (h.honest i s o.2) ((h.sound i).drawn o.1) (h.holds i) rfl (fun n X _ => by simp [X.left_drawn, PosSemidef.zero]) F
/-- A response that draws no sum uses nothing of the pool. -/
theorem Fair.passed (F : Fit G κ ℓ) (h : Fair b g) {s : ℕ} (o : (b i).MayAnswer s) (I : Places G.ρ.m) (hc : Peak G.ρ.P c) :
    Fair (update b i ((b i).answered s I c)) (g.1 - 1, g.2) :=
  h.changed (h.honest i s o.2) ((h.sound i).answered o.1 s I c) ((h.holds i).answered F.row.1 o.2 I hc)
    (by have := h.pos o.2; rw [← Books.card_answered o.2 I c]; omega)
    (fun n X hX => by simpa [pool, X.shared_closed _ _ (h.pos o.2), X.left_answered o.2] using hX.charge_psd I c) F
theorem Fair.answered (F : Fit G κ ℓ) (h : Fair b g) {s k : ℕ} (o : (b i).MayAnswer s) (I : Places G.ρ.m) (hc : Peak G.ρ.P c)
    (hk : 1 ≤ k) : Fair (update b i ((b i).answered s I c)) (g.1 - 1, (k, I, c) :: g.2) :=
  h.changed (h.honest i s o.2) ((h.sound i).answered o.1 s I c) ((h.holds i).answered F.row.1 o.2 I hc)
    (by have := h.pos o.2; rw [← Books.card_answered o.2 I c]; omega)
    (fun n X hX => by simpa [pool, X.shared_answered _ _ _ (h.pos o.2), X.left_answered o.2] using hX.saved_psd I hk c) F
end Any
end RimeCapped
