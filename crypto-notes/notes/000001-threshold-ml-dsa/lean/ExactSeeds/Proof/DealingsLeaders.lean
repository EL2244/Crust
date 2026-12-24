import ExactSeeds.Proof.DealingsCodes
import ExactSeeds.Proof.BatchPlain
import ExactSeeds.Proof.BatchForms
import Common.Tools.Ring
/-! # Leaders give the draws of the model, and true targets give the entries that open no difference -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open ExactSeeds.Sorter (Row)
open scoped BigOperators ENNReal
variable {N f : ℕ}

/-! ## Summands -/

section Parts
variable {S : Sets N f} {ℓ : Fin f ↪ Fin N} {m : ℕ} (known : Finset (Fin N) → ZMod m) (x : ZMod m)
theorem sum_part : ∑ o, S.part ℓ known x o = ∑ T ∈ powersetCard f univ, update known S.H x T := sum_fiberwise ..
theorem sum_sets (hS : S.Valid) :
    ∑ T ∈ powersetCard f univ, update known S.H x T = x + ∑ T ∈ (powersetCard f univ).erase S.H, known T := by
  rw [sum_update_of_mem (by simp [hS.2.1]), sdiff_singleton_eq_erase]
theorem part_of_ne (x' : ZMod m) {o : Option (Fin f)} (h : o ≠ S.summandOf ℓ S.H) : S.part ℓ known x o = S.part ℓ known x' o :=
  sum_congr rfl fun T hT => by
    have : T ≠ S.H := fun e => h (e ▸ (mem_filter.1 hT).2.symm)
    rw [update_of_ne this, update_of_ne this]
theorem enters_ne (hS : S.Valid) {o : Option (Fin f)} (h : S.Enters ℓ o) : o ≠ S.summandOf ℓ S.H ∧ o ≠ none := by
  obtain ⟨j, rfl, hj⟩ := h
  exact ⟨fun e => (hS.2.2.1 ℓ _ hS.2.1).2 j e.symm hj, nofun⟩
end Parts
theorem sum_update_rest {ι R : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup R] (t : ι → R) (o : ι) (x : R) :
    ∑ i, update t o (x - ∑ i ∈ univ.erase o, t i) i = x := by
  rw [sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase, sub_add_cancel]

/-! ## Entries from operands -/

theorem upper_sum {c : ℕ} (hc : c ≤ 23) : ∀ (f : ℕ) (v : Fin (f + 1) → Row), ∑ d, num 23 (v d) / 2 ^ c =
    num (23 - c) (upper c f v).1 + 2 ^ (23 - c) * ∑ j, ((upper c f v).2 j).val := by
  have high (v : Row) : num 23 v / 2 ^ c = num (23 - c) fun i => v (c + i) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hc, num_add]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt (num_lt _ _), zero_add]
  intro f
  induction f with
  | zero => intro v; simp [upper, high]
  | succ f ih =>
    intro v
    have := num_ripple (23 - c) (upper c f (Fin.tail v)).1 (fun i => v 0 (c + i)) 0
    rw [Fin.sum_univ_succ, high, show ∑ d : Fin (f + 1), num 23 (v d.succ) / 2 ^ c = _ from ih (Fin.tail v)]
    simp only [upper, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ZMod.val_zero, add_zero] at this ⊢
    rw [mul_add]
    omega
theorem entry_tie {f : ℕ} (hf : f ≤ 3) {V : Option (Fin f) → ℕ} {x : Fq} (h : ∀ o, V o < 2 ^ 23) (h0 : V none < q)
    (hx : ((∑ o, V o : ℕ) : Fq) = x) : (leadersRound f).Tie (leadersEntry f V) x := by
  have bound : (∑ o, V o) / 2 ^ 23 < 2 ^ 2 := by
    have : ∑ o, V o ≤ _ := sum_le_card_nsmul univ V (2 ^ 23 - 1) fun o _ => Nat.le_sub_one_of_lt (h o)
    simp only [card_univ, Fintype.card_option, Fintype.card_fin, smul_eq_mul] at this
    omega
  match f with
  | 0 => exact ⟨bound, hx⟩
  | 1 => exact ⟨h _, h0, by simpa [leadersEntry, add_comm] using hx⟩
  | _ + 2 => exact ⟨bound, hx⟩

variable {G : Program N} {S : Sets N G.f} {r : BatchReq N} {c : ℕ}
/-- The ties of a family hold if the named bits meet their aims and the aims add up. -/
theorem operands_true (hS : S.Valid) (hf : G.f ≤ 3) (hc : c ≤ 23) {lead : Pool → ℕ → Fin G.f ↪ Fin N}
    {v : Pool → ℕ → Option (Fin G.f) → Row} {aim : Cells (Option (Fin G.f))} {ξ : Residues} {D : ℕ → Vec 6 Fq} {F : Family}
    (h : ∀ s : Pool, s.family = F → ∀ l < s.count G r, (∀ o, S.Enters (lead s l) o → (num s.n (v s l o) : ZMod s.m) = aim s l o) ∧
      ∑ o, aim s l o = s.sign * ξ.line G s l + s.absorbs D l) : (S.operands G c lead v aim).True r ξ D F := by
  have sum (s : Pool) (hs : s.family = F) (l : ℕ) (hl : l < s.count G r) : ((∑ o, num s.n (if S.Enters (lead s l) o then v s l o
      else bit (aim s l o).val) : ℕ) : ZMod s.m) = s.sign * ξ.line G s l + s.absorbs D l := by
    rw [Nat.cast_sum, ← (h s hs l hl).2]
    refine sum_congr rfl fun o _ => ?_
    split_ifs with e
    exacts [(h s hs l hl).1 o e, by rw [num_val, ZMod.natCast_zmod_val]]
  dsimp only [Sets.operands]
  refine true_of (G := G.onLeaders c) (fun e l hl => ⟨num_lt _ _, upper_sum hc _ _, ?_⟩)
    (fun e l hl => entry_tie hf (fun _ => num_lt _ _) ?_ ?_) fun s hs hn l hl => ⟨?_, sum s hs l hl⟩
  · refine (congrArg _ ((finSuccEquiv G.f).sum_comp fun o => num 23 (if S.Enters (lead .nonce l) o then v .nonce l o
      else bit (aim .nonce l o).val))).trans ((sum .nonce e.symm l hl).trans ?_)
    simp [Pool.sign, Pool.family, Pool.absorbs, Residues.line]
  · rw [if_neg fun e => (enters_ne hS e).2 rfl]
    exact (num_val .round _).trans_lt (ZMod.val_lt _)
  · refine (sum .round e.symm l hl).trans ?_
    simp [Pool.sign, Pool.family]
    rfl
  · have := sum_le_card_nsmul univ (fun o => num s.n (if S.Enters (lead s l) o then v s l o else bit (aim s l o).val))
      (2 ^ s.n - 1) fun o _ => Nat.le_sub_one_of_lt (num_lt _ _)
    simp only [card_univ, Fintype.card_option, Fintype.card_fin, smul_eq_mul] at this
    rw [show 2 ^ s.n = 1024 by rw [hn]; norm_num] at this
    omega

/-! ## The two dealings -/

theorem line_fit (hS : S.Valid) (p : Sets.Led G) (κ : Cells Unit) (y : PerLine) {s : Pool} {l : ℕ} (hl : l < s.count G r) :
    ∑ T ∈ powersetCard G.f univ, update (p.2 s l) S.H ((S.leaders G c).fit r p κ y s l ()) T = y s l := by
  rw [sum_sets _ _ hS]
  exact (congrArg (· + _) (if_pos hl)).trans (sub_add_cancel ..)
theorem aim_fit (hS : S.Valid) (p : Sets.Led G) (κ : Cells Unit) (y : PerLine) (D : ℕ → Vec 6 Fq) {s : Pool} {l : ℕ}
    (hl : l < s.count G r) : ∑ o, S.aim G p ((S.leaders G c).fit r p κ y) D s l o = s.sign * y s l + s.absorbs D l := by
  simp only [Sets.aim, sum_add_distrib, ← mul_sum, sum_part, line_fit hS p κ y hl, sum_ite_eq', mem_univ, if_true]
theorem aim_enters (hS : S.Valid) (p : Sets.Led G) (x : Cells Unit) (D D' : ℕ → Vec 6 Fq) {s : Pool} {l : ℕ} {o}
    (h : S.Enters (p.1 s l) o) : S.aim G p 0 D' s l o = S.aim G p x D s l o := by
  simp only [Sets.aim, if_neg (enters_ne hS h).2, part_of_ne _ _ (x s l ()) (enters_ne hS h).1]
theorem leaders_sound (hS : S.Valid) (hf : G.f ≤ 3) (hc : c ≤ 23) : (S.leaders G c).Sound := by
  intro r p κ ξ e D F y he tie
  refine operands_true (S := S) (lead := p.1) (v := fun s => (e s.family).elim 0 (· s))
    (aim := S.aim G p ((S.leaders G c).fit r p κ (ξ.line G)) D) hS hf hc fun s hs l hl => ⟨fun o h => ?_, aim_fit hS p κ _ D hl⟩
  rw [hs, he]
  exact (tie s hs l hl o h).trans (aim_enters hS p _ D _ h)
theorem targets_sound (hS : S.Valid) (hf : G.f ≤ 3) (hc : c ≤ 23) : (S.targets G c).Sound := by
  intro r p κ ξ e D F y he tie
  dsimp only [Sets.targets] at tie ⊢
  refine operands_true hS hf hc fun s hs l hl => ?_
  by_cases a : s = .round
  · subst a
    obtain rfl : Family.round = F := hs
    rw [if_pos rfl] at tie
    simp only [update_self, Pool.family, he]
    refine ⟨fun o h => ?_, (sum_update_rest ..).trans (congrArg (· + _) ?_)⟩
    · rw [update_of_ne (enters_ne hS h).1]
      exact tie l hl o h
    · exact ((if_pos hl).trans (line_fit hS p κ _ hl)).trans (by simp [Pool.sign, Pool.family]; rfl)
  · have b : F ≠ .round := by cases s <;> simp [← hs, Pool.family] at a ⊢
    rw [if_neg b] at tie
    rw [update_of_ne a, hs, he]
    exact ⟨fun o h => (tie s hs l hl o h).trans (aim_enters hS p _ D _ h), aim_fit hS p κ _ D hl⟩
theorem leaders_back (hS : S.Valid) (p : Sets.Led G) {x : Cells Unit} (h : x ∈ (uniform Unit fun s => s.count G r).support) :
    (S.leaders G c).fit r p 0 ((S.leaders G c).line r p x) = x := funext fun s => funext fun l => funext fun _ => by
  simp only [Sets.leaders]
  split_ifs with hl
  · rw [sum_sets _ _ hS, add_sub_cancel_right]
    rfl
  · exact (congrFun (uniform_support h (not_lt.1 hl)) _).symm
theorem leaders_split (hS : S.Valid) (p : Sets.Led G) (g : PerLine → ℝ≥0∞) :
    (mean (uniform Unit fun s => s.count G r) fun x => g ((S.leaders G c).line r p x)) = mean (lines G r) g := by
  let e : ((s : Pool) → Fin (s.count G r) → Unit → ZMod s.m) ≃ ((s : Pool) → Fin (s.count G r) → ZMod s.m) :=
    Equiv.piCongrRight fun s => Equiv.piCongrRight fun l => (Equiv.funUnique Unit _).trans
      (Equiv.addRight (∑ T ∈ (powersetCard G.f univ).erase S.H, p.2 s l T))
  rw [mean_uniform, lines, mean_map]
  refine .trans (congrArg _ (funext fun x => congrArg g (funext fun s => funext fun l => ?_)))
    (@mean_unif_congr _ _ (_) (_) (_) (_) e fun a => g fun s => spread 0 (a s))
  simp only [Sets.leaders]
  split_ifs with hl
  · rw [sum_sets _ _ hS, spread_of_lt _ _ hl, spread_of_lt _ _ hl]
    rfl
  · rw [spread_of_le _ _ (not_lt.1 hl)]

/-! ## True targets -/

theorem part_sum {ι : Type} [Fintype ι] (z : Run G) {v : ι → ℕ → Fq} {w : ℕ → Fq} (h : ∀ l < G.lines z.r, ∑ o, v o l = w l)
    (P : Part) (i t : ℕ) : ∑ o, z.part (v o) P i t = z.part w P i t := by
  unfold Run.part
  cases e : lineAt G z.r z.top P i t with
  | none => simp
  | some l => exact h l (lineAt_some e).2.2.1
theorem whole_sum {ι : Type} [Fintype ι] (z : Run G) {v : ι → ℕ → Fq} {w : ℕ → Fq} (h : ∀ l < G.lines z.r, ∑ o, v o l = w l)
    (old : ι → Vec 5 Fq) (a : ℕ) : ∑ o, z.whole (v o) (old o) a = z.whole w (∑ o, old o) a := by
  funext t
  simp only [Finset.sum_apply, Run.whole]
  split_ifs <;> first | exact part_sum z h .. | rfl
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Classical Finset Function Common ExactSeeds.Lines ExactSeeds.Batch Batch
theorem programs : Programs := fun _ G cover => ⟨fun k a b => ⟨forms.1, forms.2.2.1 k a b, cover⟩, fun c a b =>
  ⟨forms.2.2.2 _ c a b, show Rounds (leadersRound G.f) from match G.f with
    | 1 => forms.2.1 | 0 | _ + 2 => forms.2.2.1 2 le_rfl (by norm_num), cover⟩⟩
theorem leadersDealt : LeadersDealt := fun _ c G S hS hf hc =>
  ⟨⟨leaders_sound hS hf hc, give_of (X := S.leaders G c) S hS _
      (fun _ p g => (leaders_split (c := c) hS p (g · 0)).trans (congrArg _ (funext fun _ => (mean_const ..).symm)))
      fun _ p _ => leaders_back (c := c) hS p⟩,
    targets_sound hS hf hc, give_of (X := S.targets G c) S hS _
      (fun _ p g => (leaders_split (c := c) hS p (g · 0)).trans (congrArg _ (funext fun _ => (mean_const ..).symm)))
      fun _ p _ => leaders_back (c := c) hS p⟩
theorem trueTargets : TrueTargets := by
  intro N c G S s p x μ hidden e D ℓ held hS lead sum X z share aim
  have wire (l : ℕ) (hl : l < G.lines s.r) : ∑ o, share x o l = z.wire l := by
    simp only [share, sum_add_distrib, sum_part, sum_ite_eq', mem_univ, if_true, Run.wire]
    rw [show z.ξ.nonce l = _ from if_pos hl]
    ring
  refine ⟨fun o h => funext fun l => congrArg (· + _) (part_of_ne _ _ _ ((lead l).1 ▸ h)), part_sum z wire,
    fun y he diff a ha k named => ⟨fun o h => named o (enters_ne hS h).1, ?_⟩⟩
  have total : ∑ o, aim a k o = 4190208 - 16 * s.A.app (z.wires a) k := by
    simp only [aim, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
    rw [← Finset.sum_apply, ← app_sum, whole_sum z wire, sum, Run.wires]
  have line : X.line s.r p x .round (1536 * a + k) + Pool.round.absorbs D (1536 * a + k) = ∑ o, aim a k o := by
    rw [total, Pool.absorbs, at_place D, ← diff, Run.diff, if_pos ha]
    exact add_sub_cancel ..
  dsimp only [z, X, Sets.targets, Sets.operands, Entries.of]
  refine congrArg _ (funext fun o => congrArg _ ?_)
  simp only [update_self, Pool.family, he, (lead _).2]
  replace named : ∀ o ≠ S.summandOf ℓ S.H, (some y).elim 0 (·.2 (1536 * a + k)) o = aim a k o := named
  refine if_congr Iff.rfl rfl (congrArg (fun t : Fq => bit t.val) ?_)
  by_cases h : o = S.summandOf ℓ S.H
  · rw [h, update_self, sub_eq_iff_eq_add]
    exact line.trans ((add_sum_erase _ _ (mem_univ _)).symm.trans
      (congrArg _ (sum_congr rfl fun o h => (named o (ne_of_mem_erase h)).symm)))
  · exact (update_of_ne h ..).trans (named o h)
end ExactSeeds.Proof
