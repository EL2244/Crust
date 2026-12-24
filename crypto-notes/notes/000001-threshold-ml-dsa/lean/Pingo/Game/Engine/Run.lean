import Pingo.Game.Engine.RunCalls
import Pingo.Game.Honest.Can
import Pingo.Engine.Witness.Fields
import Pingo.Engine.Proof.Honest
/-! An honest run passes the engine on random oracles. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting IsNode)
open Pingo.Engine.Setting
open Pingo.Honest (of_random to_random mem_fixed can_bind can_map can_call)
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)} {L : Layout Γ}

theorem off_nodes (h : κ.Fit) : ∃ x, ¬ IsNode κ.node x := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (range 15).image κ.node := by
    by_contra c
    have := (card_le_card (s := univ) fun x _ => not_not.1 (not_exists.1 c x)).trans card_image_le
    rw [card_univ, h.1, card_range] at this
    norm_num at this
  exact ⟨x, fun ⟨m, hm, e⟩ => hx (mem_image.2 ⟨m, mem_range.2 hm, e⟩)⟩
/-- The coin of an entry at a level is a node. -/
def Node (L : Layout Γ) : (z : κ.Ora) → κ.Ans z → Prop
  | .inl _, _ => False
  | .inr z, v => IsLevel (G := κ.own) (κ.lay L) z.1 ∧ IsNode κ.node (v.2 none)
/-- A table with no node at a level extends to all entries, with any name at an input that it does not hold. -/
theorem extend (h : κ.Fit) {T : Tab κ.Ans} (no : ¬ ∃ z v, T z = some v ∧ Node L z v) (list) (pid : Dig) :
    ∃ g, (∀ z v, T z = some v → g z = v) ∧ Clean g L ∧ g (κ.name L list) = (T (κ.name L list)).getD pid := by
  obtain ⟨x, hx⟩ := off_nodes h
  let g₁ : (z : Ora Γ) → z.Ans := update (fun z => (laws Γ z).support_nonempty.some) (poolAt (L, list)) pid
  let g₀ : (z : κ.Ora) → κ.Ans z := Sum.rec g₁ fun _ => (0, fun _ => x)
  refine ⟨fun z => (T z).getD (g₀ z), fun z v e => by simp only [e, Option.getD_some], fun z l n => ?_,
    congrArg _ (show g₁ (poolAt (L, list)) = pid from update_self ..)⟩
  rcases e : T (.inr z) with _ | v <;> simp only [e, Option.getD_some, Option.getD_none] at n
  · exact hx n
  · exact no ⟨_, v, e, l, n⟩
/-- What the run returns, and what the set-up gives. -/
abbrev Result (Γ : Family) := (Place Γ → Salt) × (Place Γ → Option (Said Γ))
abbrev Setup (κ : Arith Γ) := Public Γ.X × (Party Γ → Signer κ) × Tapes Γ × κ.Pages
theorem play_eq (C : Finset (Party Γ)) : (model (whole κ)).play C (κ.pool L) = (whole κ).setup >>= after C L := rfl

theorem enginePasses : EnginePasses := by
  rintro Γ κ C L h ⟨r, T⟩ m no
  dsimp only at no ⊢
  have k (pid : Dig) : κ.Passed L r.1.2 r.2 ((T (κ.name L r.1.1)).getD pid) := by
    obtain ⟨g, e, c, n⟩ := extend (L := L) h.2.1 (T := T) (fun ⟨z, v, e, n⟩ => by
      cases z with
      | inl => exact n
      | inr z => exact no z v e n.1 n.2) r.1.1 pid
    obtain ⟨y, _, -, a⟩ := can_bind.1 (mem_fixed.1 (of_random (g := g) m e))
    exact n ▸ (passes_at h.on c y r (mem_fixed.2 a)).2.2
  rcases e : T (κ.name L r.1.1) with _ | pid
  · obtain ⟨_, a⟩ := k 0
    obtain ⟨_, b⟩ := k 1
    have j : Place Γ := ⟨0, by have := (Coin.Proof.rowSizes.2 _ h.1).corrupt; omega⟩
    rw [e] at a b
    exact absurd (congrFun ((a j).1.symm.trans (b j).1) 0) (show (0 : Fin 256) ≠ 1 by decide)
  · exact ⟨pid, rfl, by simpa only [e, Option.getD_some] using k pid⟩

/-! ## Chances -/
variable (κ L) in
/-- The run after the set-up, with a goal that reads the name. -/
def judged (C : Finset (Party Γ)) (P : Result Γ → Config (whole κ) → Dig → Prop) (y : Setup κ) : Prog κ.Ora κ.Ans Prop :=
  after C L y >>= fun r => P r.1 r.2 <$> call (κ.name L r.1.1)
/-- If no entry of the table holds a node at a level, the result is read on a run that has passed. -/
theorem judged_mem (h : RunsOn κ L C) {P y b T} (m : (b, T) ∈ (lawWith (ro (lawsAll κ)) (judged κ L C P y) fun _ => none).support)
    (no : ¬ ∃ z v, T z = some v ∧ Node L z v) : ∃ (r : Result Γ × Config (whole κ)) (pid : Dig), b = P r.1 r.2 pid ∧ T (κ.name L r.1.1) = some pid ∧ r.2.shared = y.2.2 ∧
      (∀ j, (r.2.state (L.S j)).state.part = (y.2.1 (L.S j)).state.part) ∧ κ.Passed L r.1.2 r.2 pid := by
  obtain ⟨⟨r, T₀⟩, m₀, m₁⟩ := mem_lawWith_seq.1 m
  obtain ⟨⟨pid, _⟩, m₂, e⟩ := mem_lawWith_map.1 m₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨t, e₂⟩ := ro_holds (z := κ.name L r.1.1) m₂
  dsimp only at t e₂ no ⊢
  obtain ⟨g, e, c, n⟩ := extend (L := L) h.2.1 no r.1.1 pid
  have := passes_at h c y r (of_random (g := g) m₀ fun z v k => e z v (e₂ z v k))
  rw [n, t] at this
  exact ⟨r, pid, rfl, t, this⟩
theorem judged_calls {o : κ.Ora → Bool} {n : ℕ} {P y} (h : Law.Calls o (after C L y) n) {a : ℕ} (h' : ∀ l, (o (κ.name L l)).toNat ≤ a) :
    Law.Calls o (judged κ L C P y) (n + a) := calls_bind h fun _ => ⟨h' _, fun _ => trivial⟩
theorem node_rare (h : κ.Fit) (P y) : mean (lawWith (ro (lawsAll κ)) (judged κ L C P y) fun _ => none)
    (fun r => ind (∃ z v, r.2 z = some v ∧ Node L z v)) ≤ (Γ.row.T * last (G := κ.own) (κ.lay L) : ℕ) * (15 / 2 ^ 256) := by
  have c : Law.Calls isChain (judged κ L C P y) (Γ.row.T * last (G := κ.own) (κ.lay L) + 0) :=
    judged_calls (chain_calls y) fun _ => Nat.le_refl 0
  rw [add_zero] at c
  refine rare_marked (lawsAll κ) (W := Node L) (fun z => ?_) c
  cases z with
  | inl z => exact mean_le _ fun _ _ => (ind_neg fun k : False => k).trans_le zero_le
  | inr z =>
    have := Pingo.Engine.Proof.mean_node (G := κ.own)
    rw [show Fintype.card κ.own.F = 2 ^ 256 from h.1, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [show (isChain (.inr z)).toNat = 1 from rfl, Nat.cast_one, one_mul]
    refine (mean_ind_mono _ fun _ _ k => k.2).trans (le_of_eq_of_le ?_ this)
    exact congrArg (mean · _) (unif_inst ..)
theorem adv_eq (P : Result Γ → Config (whole κ) → Dig → Prop) :
    (model (whole κ)).adv κ.rom C (fun r c => P r c <$> call (κ.name L r.1)) (κ.pool L) =
    (mean (unif (Rho × Mat)) fun a => mean Γ.deal fun d => mean (unif (Tapes Γ)) fun T => mean (unif κ.Pages) fun S =>
      mean (lawWith (ro (lawsAll κ)) (judged κ L C P (⟨(a, image a.2 d.1), d.2.1⟩, fun i => { state := ⟨⟨(a, image a.2 d.1), d.2.1⟩, d.2.2 i,
        ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩ }, T, S)) fun _ => none) fun r => ind r.1).toReal := by
  rw [Model.adv, Env.pr_eq_mean]
  refine congrArg _ ((mean_pure ..).trans ?_)
  show mean (lawWith (ro (lawsAll κ)) _ fun _ => none) _ = _
  simp only [Model.game, Model.play, bind_assoc, via_bind, via_sample, via_pure, onOracles, pure_bind]
  iterate 3 refine (mean_lawWith_sample_seq _ _ _ _ _).trans (mean_congr _ fun _ _ => ?_)
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans ((mean_const _ _).trans (mean_lawWith_sample_seq _ _ _ _ _))
theorem length_upTo (n : Serial) : (upTo n).length ≤ n := by
  rw [← List.toFinset_card_of_nodup (l := upTo n) ((List.nodup_finRange _).filter _), ← Fin.card_Iio n]
  exact card_le_card fun x hx => by simpa [upTo] using hx
theorem last_le (h : RunsOn κ L C) : last (G := κ.own) (κ.lay L) ≤ 35 := by
  obtain ⟨a, b, c⟩ := h.1.chain
  have d := h.1.sizes.chain.1
  have e : 217 + Γ.row.nE + ∑ l ∈ Icc 1 12, Pingo.Engine.carries Γ.row.active l ≤ 512 := by
    have := (by decide +kernel : ∀ n ≤ 17, ∑ l ∈ Icc 1 12, Pingo.Engine.carries n l ≤ 274) Γ.row.active (by have := h.1.small; omega)
    omega
  have p := (Pingo.Engine.circuitClaim Γ.row.active _ _ a b).2.2.2 d
  rw [c] at p
  have n : (κ.lay L).atts.length ≤ 2 ^ 16 :=
    (List.length_product ..).trans_le ((Nat.mul_le_mul (length_upTo _) (length_upTo _)).trans h.2.2.2.2)
  have s : (Setting.pairs (G := κ.own) (κ.lay L)).length ≤ 512 * 2 ^ 16 := by
    rw [Setting.pairs, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul (p.trans_le e) n
  have : Pingo.Engine.levels (count (G := κ.own) (κ.lay L)) ≤ 9 := Nat.clog_le_of_le_pow (by rw [count]; omega)
  show 25 + _ + 1 ≤ 35
  omega

theorem few (h : RunsOn κ L C) : Γ.row.T ≤ 17 := h.1.sizes.corrupt.2.2.2
theorem figure_le (h : RunsOn κ L C) : (Γ.row.T * last (G := κ.own) (κ.lay L) * 15 / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 242 := by
  have a : (Γ.row.T : ℝ) ≤ 17 := by exact_mod_cast few h
  have b : (last (G := κ.own) (κ.lay L) : ℝ) ≤ 35 := by exact_mod_cast last_le h
  have := mul_le_mul a b (Nat.cast_nonneg _) (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
theorem count_real (n : ℕ) : ((n : ℝ≥0∞) * (15 / 2 ^ 256)).toReal = (n : ℝ) * 15 / 2 ^ 256 := by
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, mul_div_assoc]
theorem count_top (n : ℕ) : (n : ℝ≥0∞) * (15 / 2 ^ 256) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.div_ne_top ENNReal.ofNat_ne_top (pow_ne_zero _ two_ne_zero))

theorem fails_rarely (h : RunsOn κ L C) : (model (whole κ)).adv κ.rom C (fun r c => (¬ κ.Passed L r.2 c ·) <$> call (κ.name L r.1)) (κ.pool L) ≤
    Γ.row.T * last (G := κ.own) (κ.lay L) * 15 / 2 ^ 256 := by
  refine (adv_eq fun r c pid => ¬ κ.Passed L r.2 c pid).trans_le ?_
  rw [← Nat.cast_mul, ← count_real]
  refine ENNReal.toReal_mono (count_top _) (mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ =>
    (mean_ind_mono _ fun ⟨b, T⟩ m k => by_contra fun no => ?_).trans (node_rare h.2.1 _ _))
  obtain ⟨r, pid, rfl, -, -, -, p⟩ := judged_mem h m no
  exact k p
theorem engineChance : EngineChance := fun _ _ _ _ h => ⟨fails_rarely h.on, last_le h.on, figure_le h.on⟩

/-- What can be read off a uniform value and planted in it again is uniform. -/
theorem mean_read {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (read : α → β) (plant : β → α → α)
    (h₁ : ∀ b a, read (plant b a) = b) (h₂ : ∀ b a, plant (read a) (plant b a) = a) (φ : β → ℝ≥0∞) :
    (mean (unif α) fun a => φ (read a)) = mean (unif β) φ := by
  rw [← mean_swap (f := fun x : β × α => (read x.2, plant x.1 x.2)) fun x => Prod.ext (h₁ ..) (h₂ ..)]
  simp only [h₁, mean_const]

theorem coinsAgree : CoinsAgree := fun Γ κ L hf => by
  let read (S : κ.Pages) : Pingo.Engine.Proof.Fairs κ.own := fun pid a i => value fun U => (S (L.group U) pid).1.fair a i
  refine ⟨fun z S pid e => ?_, ext_mean fun φ => ?_⟩
  · refine (congrArg curry (masked_eq (C := ∅) (z := z) (ρ := read S) rfl ?_ e)).trans (curry_uncurry _)
    funext a; simp only [coinsOf, group_lay]; rfl
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Place Γ))) (n := Γ.row.f) (by simpa using hf)
  let plant (ρ : Pingo.Engine.Proof.Fairs κ.own) (S : κ.Pages) : κ.Pages := fun A pid => if A = L.group ⟨U, hU⟩ then
    ({ (S A pid).1 with fair := (S A pid).1.fair + (ρ pid - read S pid) }, (S A pid).2) else S A pid
  have inj : Injective L.group := fun _ _ e => Pingo.Engine.Proof.group_injective (G := κ.own) (κ.lay L) (by rwa [group_lay, group_lay])
  have h₁ ρ S : read (plant ρ S) = ρ := by
    funext pid a i
    have this (V) : (plant ρ S (L.group V) pid).1.fair a i =
        (S (L.group V) pid).1.fair a i + if V = ⟨U, hU⟩ then ρ pid a i - read S pid a i else 0 := by
      simp only [plant, inj.eq_iff]
      split_ifs
      · rfl
      · exact (add_zero _).symm
    simp only [read, value, this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, add_sub_cancel]
  rw [mean_map, ← mean_fair (κ := κ) (C := ∅), ← mean_read read plant h₁ fun ρ S => ?_]
  · rfl
  funext A pid
  simp only [plant, h₁]
  split_ifs
  · simp only [add_assoc, sub_add_sub_cancel, sub_self, add_zero]
  · rfl

theorem arithExists : ArithExists := fun Γ hr => by
  have k : ∀ r ∈ Coin.rows, r.active ≤ r.T ∧ r.T ≤ 255 := by decide +kernel
  obtain ⟨b, hb⟩ := Pingo.Engine.Witness.exists_bit
  let κ : Arith Γ := ⟨Pingo.Engine.Witness.Large, Pingo.Engine.Witness.places (k _ hr).2, Pingo.Engine.Witness.node, b, (k _ hr).1⟩
  have fit : κ.Fit := ⟨Pingo.Engine.Witness.card_large, hb, Pingo.Engine.Witness.node_inj⟩
  obtain ⟨x, hx⟩ := off_nodes fit
  exact ⟨κ, fit, Sum.rec (fun z => (laws Γ z).support_nonempty.some) fun _ => (0, fun _ => x), fun _ => hx⟩
end Pingo.Game.Engine
