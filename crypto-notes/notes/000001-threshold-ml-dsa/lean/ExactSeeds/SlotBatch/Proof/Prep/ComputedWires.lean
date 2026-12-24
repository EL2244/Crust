import ExactSeeds.SlotBatch.Statement.Dealers
import SeedEngine.Proof.PlainWires
import Common.Regularity.Proof.Ring
/-! # The values of the wires of the batch -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Matrix Design
open Common hiding shown
open SeedEngine (Setting)
open SeedEngine.Setting (known)
open SeedEngine.Proof.Plain (wireLaws)
open scoped BigOperators

variable {N : ℕ} {D : Design N} (y : D.Order) (h : D.setting.Hand) (e : D.setting.Replies)
/-- The value of a wire. -/
abbrev val {k : SeedEngine.Kind D.base.H D.base.σ} (w : D.setting.Wire k) : k.P := (flat y).wire w none h e
/-- The sum of the pieces over the sets without `j`. -/
def tot {α : Type} [AddCommMonoid α] (j : Option D.base.H) (g : D.setting.Stream → α) : α :=
  ∑ U : D.setting.Sets with ∀ i ∈ j, i ∉ U.1, g (h.t U)
/-- A bit as a value. -/
abbrev up (D : Design N) : Bit →+* D.base.E := ZMod.castHom (dvd_refl 2) D.base.E
theorem pr_up (b : Bit) : D.base.prE (up D b) = b := D.base.bits.pr_up b

theorem tot_eq {α : Type} [AddCommMonoid α] (j : Option D.base.H) (g : D.setting.Stream → α) :
    tot h j g = part (known h.t) j g + if ∀ i ∈ j, i ∉ D.base.plus.1 then g (h.t D.base.plus) else 0 := by
  unfold tot part
  have e (U : D.setting.Sets) : g (h.t U) = ((known h.t U).map g).getD 0 + if U = D.base.plus then g (h.t D.base.plus) else 0 := by
    unfold known
    by_cases c : U = D.base.plus
    · subst c; simp
    · simp [c]
  rw [sum_congr rfl fun U _ => e U, sum_add_distrib, sum_ite_eq']
  simp
theorem own_eq {α : Type} [AddCommMonoid α] (j : D.base.H) (x) (g : D.Src → α) :
    own ((flat y).own j h x) g = tot h (some j) fun t => g t.1 := by
  unfold own tot
  rw [sum_filter]
  refine sum_congr rfl fun U _ => ?_
  show (((SeedEngine.Setting.Program.held (G := D.setting) j h.t U).map fun t => g t.1).getD 0) = _
  unfold SeedEngine.Setting.Program.held
  by_cases c : j ∈ U.1 <;> simp [c]
theorem map_tot {α β F : Type} [AddCommMonoid α] [AddCommMonoid β] [FunLike F α β] [AddMonoidHomClass F α β] (f : F) (j)
    (g : D.setting.Stream → α) : f (tot h j g) = tot h j fun t => f (g t) := map_sum ..

section Laws
variable {k k' : SeedEngine.Kind D.base.H D.base.σ}
theorem val_public (s) (c : D.setting.Replies → k.W) : val y h e (.public' s c) = c e :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.2.2.1 k s c
theorem val_add {w w' : D.setting.Wire k} (c : w.slot = w'.slot) : val y h e (w.add w') = val y h e w + val y h e w' :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.2.2.2.1 k w w' c
theorem val_times (w : D.setting.Wire k) (c : D.setting.Replies → k.W) :
    val y h e (w.map fun e => .times k (c e)) = c e * val y h e w :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.2.2.2.2 k k w _
theorem val_known (j) (g : D.setting.Stream → k.W) :
    val y h e (.known (G := D.setting) D.base.base j g) = tot h (some j) fun t => (g t : k.P) := by
  refine ((wireLaws _ (flat y) none h e).1 k _ _ g).trans ?_
  unfold tot
  rw [sum_filter]
  exact sum_congr rfl fun U _ => by simp
theorem val_drawn (g : D.setting.Stream → k.W) :
    val y h e (.drawn (G := D.setting) D.base.base g) = tot h none fun t => (g t : k.P) := by
  refine ((wireLaws _ (flat y) none h e).1 k _ _ g).trans ?_
  unfold tot
  rw [sum_filter]
  exact sum_congr rfl fun U _ => by simp
theorem val_set (U) (g : D.setting.Stream → k.W) :
    val y h e (.ofSet (G := D.setting) D.base.base U fun t _ _ => g t) = g (h.t U) := by
  refine ((wireLaws _ (flat y) none h e).2.1 k _ U _).trans ?_
  exact (sum_ite_eq' ..).trans (if_pos (mem_univ _))
theorem slot_linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (hw : ∀ a, (w a).slot = D.base.base) (c z) :
    (linear w c z).slot = D.base.base := by
  unfold linear
  cases (univ : Finset α).toList
  exacts [rfl, hw _]
theorem val_linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (hw : ∀ a, (w a).slot = D.base.base) (c z) :
    val y h e (linear w c z) = ∑ a, c e a * val y h e (w a) + z e := by
  rw [← sum_map_toList]
  unfold linear
  induction (univ : Finset α).toList with
  | nil => simpa using val_public y h e _ z
  | cons a l ih =>
    rw [List.foldr_cons, val_add, val_times, ih, List.map_cons, List.sum_cons, add_assoc]
    cases l
    exacts [hw _, (hw _).trans (hw _).symm]
end Laws

/-! ## Masks -/

theorem masked_input {p j value} (c : role y p = .input j value) :
    (flat y).masked p none h = tot h (some j) fun t => (D.kind p.ring).up (t.2 p) := by
  have c' : (flat y).role p = .input j value := c
  simp only [SeedEngine.Setting.Program.masked, c', tot, sum_filter]
  exact sum_congr rfl fun U _ => by
    unfold SeedEngine.without
    by_cases c : j ∈ U.1 <;> simp [c]; rfl
theorem masked_kept {p S φ} (c : role y p = .kept S φ) :
    (flat y).masked p none h = tot h none fun t => (D.kind p.ring).up (t.2 p) := by
  have c' : (flat y).role p = .kept S φ := c
  simp only [SeedEngine.Setting.Program.masked, c', tot, sum_filter]
  exact sum_congr rfl fun U _ => by simp; rfl
theorem val_input {p j value} (c : role y p = .input j value) :
    val y h e (Design.kept p (some j)) = (flat y).masked p none h + (D.kind p.ring).up (e p) :=
  (wireLaws _ (flat y) none h e).2.2.1 p j value _ c (.inr rfl)
theorem val_kept {p S φ} (c : role y p = .kept S φ) :
    val y h e (Design.kept p none) = (flat y).masked p none h + (D.kind p.ring).up (e p) :=
  (wireLaws _ (flat y) none h e).2.2.2.1 p S φ _ c (.inr rfl)

/-! ## Lines and parts -/

theorem val_column (c : Col D.n D.ι) : val y h e (column y c) = tot h (y.dealer c.2.2) (·.1.1 c) := val_known ..
/-- The residue of a line, from the columns of its group. -/
def row (s : Stock) (l : Fin D.n) : D.base.Res (D.mod s) :=
  ∑ d, (D.E (D.spot y.r s l.val) d : D.base.Res (D.mod s)) *
    D.at' (fun g => tot h (y.dealer d) (·.1.1 (s, g, d))) (D.spot y.r s l.val / D.M)
theorem slot_rows (s c z) : (rows y s c z).slot = D.base.base := slot_linear (fun _ => rfl) ..
theorem val_rows (s c z) : val y h e (rows y s c z) = ∑ l, c (seen y e) l * row y h s l + z (seen y e) := by
  unfold rows
  rw [val_linear y h e fun _ => rfl]
  congr 1
  simp only [val_column, row, mul_sum, sum_mul, Fintype.sum_prod_type, sum_filter]
  rw [sum_comm]
  refine (sum_congr rfl fun d _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun l _ => sum_congr rfl fun d _ => ?_))
  unfold at'
  split_ifs with lt
  · rw [sum_eq_single (⟨_, lt⟩ : Fin D.n)]
    · simp [mul_assoc]
    · intro g _ hg
      rw [if_neg fun c => hg (Fin.ext c.symm), zero_mul]
    · simp
  · rw [mul_zero, mul_zero]
    exact sum_eq_zero fun g _ => by rw [if_neg fun c : _ = g.val => lt (c.trans_lt g.2), zero_mul]
theorem val_one (s) (l : Fin D.n) (a : D.base.Res (D.mod s)) (z) :
    val y h e (rows y s (fun _ l' => if l' = l then a else 0) z) = a * row y h s l + z (seen y e) := by
  rw [val_rows]
  simp
theorem slot_part (P i t) : (partWire y P i t).slot = D.base.base := slot_rows ..
theorem val_part (fits : D.lines y.r ≤ D.n) (P i t) : val y h e (partWire y P i t) =
    (lineAt D.batch y.r (seen y e).top P i t).elim 0 fun l =>
      D.at' (row y h .nonce) l + D.toQ (8191 - 2 ^ 20 * (seen y e).top l - 524288 + 1) := by
  unfold partWire
  rw [val_rows]
  cases c : lineAt D.batch y.r (seen y e).top P i t with
  | none => simp
  | some l =>
    have lt : l < D.n := by
      unfold lineAt at c
      split_ifs at c
      exact ((D.fill y.r).kept _ _ _ _ c).1.trans_le fits
    rw [sum_eq_single (⟨l, lt⟩ : Fin D.n)]
    · simp [at', lt]
    · intro l' _ hl
      rw [if_neg fun c => hl (Fin.ext (Option.some.inj c).symm), zero_mul]
    · simp
theorem slot_nonce (x) : (nonceWire y x).slot = D.base.base := by
  unfold nonceWire
  dsimp only
  split_ifs
  exacts [rfl, slot_part .., slot_part ..]
theorem val_carry (x) : val y h e (.carry (G := D.setting) D.base.base .large x) = h.car .large x :=
  (wireLaws _ (flat y) none h e).2.2.2.2.2.1 _ _ x
theorem val_diff (l : Fin D.n) : val y h e (diffWire y l) = D.toQ (4190208 - 16 * D.A.app
    (fun t => D.toQ.symm (val y h e (nonceWire y (⟨l / 1536, (Nat.div_le_self ..).trans_lt l.2⟩, t))))
    ⟨l % 1536, Nat.mod_lt _ (by decide)⟩) - row y h .round l := by
  unfold diffWire
  rw [val_add y h e ((slot_linear (fun _ => slot_nonce ..) ..).trans (slot_rows ..).symm), val_one,
    val_linear y h e fun _ => slot_nonce ..]
  generalize hw : (fun t : Fin (5 * 256) => D.toQ.symm (val y h e (nonceWire y (⟨l / 1536, _⟩, t)))) = w
  have e₁ (t : Fin 1280) : val y h e (nonceWire y (⟨l / 1536, (Nat.div_le_self ..).trans_lt l.2⟩, t)) = D.toQ (w t) := by
    rw [← hw, RingEquiv.apply_symm_apply]
  have e₂ (k) : D.A.app w k = ∑ t : Fin 1280, w t * D.A.app (Pi.single t 1) k := by
    conv_lhs => rw [pi_eq_sum_univ' w, Regularity.app_sum, Finset.sum_apply]
    exact sum_congr rfl fun t _ => by rw [Regularity.app_smul]; rfl
  rw [e₂, mul_sum, map_sub, map_sum, Pi.zero_apply, add_zero, neg_one_mul, ← sub_eq_add_neg, sub_eq_neg_add (D.toQ _),
    ← sum_neg_distrib]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_congr (Eq.refl _) fun t _ => ?_) (Eq.refl _)) (Eq.refl _)
  rw [e₁, ← map_neg]
  exact (map_mul D.toQ _ _).symm.trans (congrArg _ (by ring))
theorem slot_digit (u l) : (digitWire y u l).slot = D.base.base := slot_linear (fun v => slot_rows y (.digit v) _ _) ..
theorem val_digit (fits : ∀ v, D.digits y.r v ≤ D.n) (u) (l : Fin D.n) : val y h e (digitWire y u l) =
    (digitAt D.batch y.r (seen y e).digit u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).elim 0 fun x =>
      D.at' (row y h (.digit x.1)) x.2 + D.toP (3 - 2 ^ u.bits * ((seen y e).digit x.1 x.2).getD 0) := by
  unfold digitWire
  dsimp only
  rw [val_linear y h e (k := D.base.residue D.small) fun v => slot_rows y (.digit v) _ _]
  have one (v c z) : val y h e (k := D.base.residue D.small) (rows y (.digit v) c z) = _ := val_rows y h e (.digit v) c z
  simp only [one]
  obtain c | ⟨x, c⟩ := Option.eq_none_or_eq_some (digitAt D.batch y.r (seen y e).digit u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots))
  · simp [c]
  · have lt : x.2 < D.n := by
      unfold digitAt at c
      split_ifs at c
      obtain ⟨m, a, rfl⟩ := Option.map_eq_some_iff.1 c
      exact ((D.seat y.r).kept _ _ _ _ a).2.1.trans_le (fits _)
    rw [sum_eq_single x.1, sum_eq_single (⟨x.2, lt⟩ : Fin D.n)]
    · simp [at', lt, c]
    · intro l' _ hl
      rw [if_neg fun d => hl (Fin.ext (congrArg Prod.snd (Option.some.inj (c.symm.trans d))).symm), zero_mul]
    · simp
    · intro v _ hv
      rw [sum_eq_zero fun l' _ => by rw [if_neg fun d => hv (congrArg Prod.fst (Option.some.inj (c.symm.trans d))).symm, zero_mul]]
      simp
    · simp
theorem slot_power (u l k) : (powerWire y u l k).slot = D.base.base := by
  unfold powerWire
  split_ifs
  exacts [rfl, slot_digit .., rfl]
theorem val_bits (ρ : ℕ) (x : Lin (In D.n D.ι ⊕ D.Node)) (v : In D.n D.ι ⊕ D.Node → Bit)
    (hi : ∀ i, (∃ b ∈ D.since y.r (.inl i), b < ρ) → val y h e (Design.kept (.enter i) (some (y.dealer i.1.2.2))) = up D (v (.inl i)))
    (hn : ∀ i, D.keeps y.r i → D.round i < ρ → val y h e (Design.kept (.node i) none) = up D (v (.inr i))) :
    val y h e (bitWire y ρ x) =
      up D (∑ a with ∃ b ∈ D.since y.r a, b < ρ, x.coef (seen y e) a * v a + x.const (seen y e)) := by
  unfold bitWire
  rw [val_linear y h e (by rintro ⟨_ | _, _⟩ <;> rfl), map_add, map_sum,
    sum_subtype (p := fun a => ∃ b ∈ D.since y.r a, b < ρ) _ (by simp)]
  congr 1
  refine sum_congr rfl ?_
  rintro ⟨i | i, c⟩ -
  · exact (congrArg _ (hi i c)).trans (map_mul ..).symm
  · obtain ⟨a, c'⟩ : D.keeps y.r i ∧ D.round i < ρ := by simpa [since] using c
    exact (congrArg _ (hn i a c')).trans (map_mul ..).symm
end ExactSeeds.SlotBatch.Prep.Proof
