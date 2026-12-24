import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Majority.Roster.LoneChainExitTop
import MoulinUnaided.Proof.Whole.Crs.Key
import MoulinUnaided.Proof.Whole.Crs.Law
open Common Common.Hop MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Chain
open Classical
open Finset hiding val
open Function (update)
open scoped ENNReal
open Common (avg)
open Shared.Gauss.Tool.Hyb (avg_map avg_bind' avg_comm avg_const)
open MoulinUnaided.Whole.SeedLayer (cellsOf place)
open MoulinUnaided.Whole.KeyStore (Source Store mem_rows)
open MoulinUnaided.Whole.KeyStore.Chain (again flatRows flat_secret avg_rows avg_mix)
variable {G : Moulin.Engine.Setup} {D : Finset (Fin 256)}
attribute [local irreducible] KeyStore.rows cellsOf valsOf

abbrev Fresh (D : Finset (Fin 256)) (G : Moulin.Engine.Setup) := Rows × Moulin.Engine.Crs (naming D G).N
def freshly (D : Finset (Fin 256)) (G : Moulin.Engine.Setup) : PMF (Fresh D G) := flatRows.bind fun c => (Moulin.Engine.distM 0 Moulin.Engine.crs).map (c, ·)
theorem avg_freshly (g : Fresh D G → ℝ≥0∞) :
    avg (freshly D G) g = avg flatRows fun c => avg (Moulin.Engine.distM 0 Moulin.Engine.crs) fun s => g (c, s) := by
  simp only [freshly, avg_bind', Shared.Gauss.Tool.Hyb.avg_map]
theorem mem_freshly {c} (h : c ∈ (freshly D G).support) : c.1 ∈ flatRows.support := by
  obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ha
def renew (k : Supply D G) (i : Fin G.R) (c : Fresh D G) : Supply D G := (Chain.again k.1 i c.1, rewide k.2 c.2 i)
variable {k : Supply D G} {i : Fin G.R} {c : Fresh D G} {m : Lead G}
theorem renew_wide (n : Name G) : (renew k i c).wide n =
    if ∃ b x, n = .inr (some i, b, x) then widesOf c.2 (Fintype.equivFin _ n) else k.wide n := by
  have e : InRow (D := D) i (Fintype.equivFin (Name G) n) ↔ ∃ b x, n = .inr (some i, b, x) := by
    unfold InRow
    erw [Equiv.symm_apply_apply]
  funext g x
  simp only [Supply.wide, renew, rewide, e]
  split_ifs <;> rfl
theorem renew_first : (renew k i c).first = k.first := by
  have e (x) : (renew k i c).wide (.inl x) = k.wide (.inl x) := (renew_wide _).trans (if_neg nofun)
  unfold Supply.first
  simp only [e]
  rfl
theorem renew_total (hk : k.1.blocks i ∈ flatRows.support) (hc : c.1 ∈ flatRows.support) : (renew k i c).total m = k.total m := by
  have e (s : Slot G) : ((Chain.again k.1 i c.1).ring s).2 = (k.1.ring s).2 := by
    rcases s with b | n
    · rfl
    by_cases h : n = i
    · subst h
      funext j
      simp only [Store.ring, Chain.again, Function.update_self, Rows.ring]
      split_ifs
      · rw [flat_secret (mem_rows hk).2, flat_secret (mem_rows hc).2]
      · rw [flat_secret (mem_rows hk).1, flat_secret (mem_rows hc).1]
    · simp only [Store.ring, Chain.again, Function.update_of_ne h]
  simp only [Supply.total, renew, e]
theorem renew_block (h : m.n ≠ i) : (renew k i c).block m = k.block m := by
  have e : (renew k i c).1.ring (Source.string 0 m.n).slot = k.1.ring (Source.string 0 m.n).slot := by
    simp only [Source.slot, renew]
    split
    · simp only [Store.ring, Chain.again, Function.update_of_ne fun e : (⟨m.n, ‹_›⟩ : Fin G.R) = i => h (congrArg Fin.val e)]
    · rfl
  have w (j : Moulin.Engine.Party G) : (renew k i c).wide (.row m.n j) = k.wide (.row m.n j) := (renew_wide _).trans (if_neg fun ⟨_, _, q⟩ => by
    have := (Prod.mk.inj (Sum.inr.inj q)).1
    split at this
    exacts [h (congrArg Fin.val (Option.some.inj this)), nomatch this])
  funext b
  simp only [Supply.block, e, w]
theorem block_eq (h : m.n = i) : ∃ (P Q : Fin 256 → Prop) (P' : Fin 128 → Prop) (c' : Fin 128 → Bool), ∀ (c : Fresh D G) b,
    (renew k i c).block m b = (fun x => if P x then (if Q x then cellsOf (c.1.2.1 x) else cellsOf (c.1.1.1 x)) else b.1 x,
      fun x => if P' x then widesOf c.2 (Fintype.equivFin (Name G) (.inr (some i, c' x, x))) else b.2.1 x, b.2.2) := by
  refine ⟨fun x => ∃ j ∈ m.d.1.new, place false j = x, fun x => ∃ h : ∃ j ∈ m.d.1.new, place false j = x, h.choose ∈ G.C,
    fun x => ∃ j ∈ m.d.1.new, rank j = x, fun x => if h : ∃ j ∈ m.d.1.new, rank j = x then decide (h.choose ∈ G.C) else false,
    fun c b => Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) rfl)⟩
  · have s : (Source.string 0 m.n).slot = .inr i := by simp only [Source.slot, h, i.2, dite_true]
    simp only [Supply.block]
    by_cases p : ∃ j ∈ m.d.1.new, place false j = x
    · rw [dif_pos p, if_pos p, s]
      simp only [Store.ring, renew, Chain.again, Function.update_self, Rows.ring, p.choose_spec.2]
      by_cases q : p.choose ∈ G.C
      · rw [if_pos q, if_pos ⟨p, q⟩]
      · rw [if_neg q, if_neg fun q' => q q'.2]
    · rw [dif_neg p, if_neg p]
  · simp only [Supply.block]
    by_cases p : ∃ j ∈ m.d.1.new, rank j = x
    · have r : Name.row m.n p.choose = .inr (some i, decide (p.choose ∈ G.C), x) := by
        simp only [Name.row, h, i.2, dite_true, p.choose_spec.2]
      rw [dif_pos p, if_pos p, dif_pos p, r, renew_wide, if_pos ⟨_, _, rfl⟩]
    · rw [dif_neg p, if_neg p]
attribute [local irreducible] widesOf PMF.uniformOfFintype avg Moulin.Engine.distM
theorem mix_wide {y : Fintype (Fin 128 → Wide)} (z : SeedLayer.Block → SeedLayer.Block) (P : Fin 128 → Prop)
    (c : Fin 128 → Bool) (g : Block → ℝ≥0∞) :
    avg (Moulin.Engine.distM 0 (Moulin.Engine.crs : Moulin.Engine.M (Moulin.Engine.Crs (naming D G).N))) (fun s => avg (unif Block) fun b =>
      g (z b.1, fun x => if P x then widesOf s (Fintype.equivFin (Name G) (.inr (some i, c x, x))) else b.2.1 x, b.2.2)) =
    avg (unif SeedLayer.Block) fun b => avg (PMF.uniformOfFintype (Fin 128 → Wide)) fun w =>
      avg (unif Bare) fun y => g (z b, w, y) := by
  have h (s : Moulin.Engine.Crs (naming D G).N) := avg_block (x := y) fun b =>
    g (z b.1, fun x => if P x then widesOf s (Fintype.equivFin (Name G) (.inr (some i, c x, x))) else b.2.1 x, b.2.2)
  rw [funext h, avg_comm]
  exact congrArg (avg _) (funext fun b => row_law (x := y) i P c fun w => avg (unif Bare) fun y => g (z b, w, y))
theorem block_law (h : m.n = i) (g : Block → ℝ≥0∞) :
    avg (freshly D G) (fun c => avg (unif Block) fun b => g ((renew k i c).block m b)) = avg (unif Block) g := by
  obtain ⟨P, Q, P', c', e⟩ := block_eq (k := k) h
  let y : Fintype (Fin 128 → Wide) := .ofFinite _
  obtain ⟨f, hf⟩ : ∃ f : SeedLayer.Block → ℝ≥0∞, ∀ a, avg (@PMF.uniformOfFintype (Fin 128 → Wide) y _)
    (fun w => avg (unif Bare) fun y => g (a, w, y)) = f a := ⟨_, fun _ => rfl⟩
  have one (a : Rows) := mix_wide (D := D) (i := i) (y := y)
    (fun b x => if P x then (if Q x then cellsOf (a.2.1 x) else cellsOf (a.1.1 x)) else b x) P' c' g
  rw [avg_freshly, avg_block (x := y) g]
  simp only [e, one, hf]
  exact (avg_rows fun a a' => avg (unif SeedLayer.Block) fun b =>
    f fun x => if P x then (if Q x then a' x else a x) else b x).trans ((avg_comm ..).trans
    ((avg_mix Q fun a => avg (unif SeedLayer.Block) fun b => f fun x => if P x then a x else b x).trans (avg_mix P f)))
theorem meets_le (l : Finset Moulin.Engine.Piece) (T : Written) (hl : ∀ s, T.1 (some s) ≠ none → s ∈ l) :
    avg (Moulin.Engine.Maj.Com.late m.K m.made) (fun y => indB (T.1 (some (k.total { m with y := y }))).isSome) ≤ #l / 2 ^ 512 := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ y, k.total { m with y := y } = y.1 + r :=
    ⟨k.total { m with y := (0, m.y.2) }, fun y => by simp only [Supply.total, zero_add, add_assoc]⟩
  simp only [Moulin.Engine.Maj.Com.late, avg_bind', Shared.Gauss.Tool.Hyb.avg_map, hr, Shared.Gauss.Tool.Hyb.avg_const]
  have hc : #{x | (T.1 (some (x + r))).isSome} ≤ #l :=
    card_le_card_of_injOn (· + r) (fun x hx => hl _ (Option.isSome_iff_ne_none.1 (mem_filter.1 hx).2))
      (add_left_injective r).injOn
  unfold avg
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Moulin.Engine.card_piece, indB, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]
  gcongr
theorem avg_renew (g : Supply D G → ℝ≥0∞) :
    avg (Moulin.Engine.distM 0 (supply D (KeyStore.upTo D i (comKeys 0)))) (fun k => avg (freshly D G) fun c => g (renew k i c)) =
      avg (Moulin.Engine.distM 0 (supply D (KeyStore.upTo D i (comKeys 0)))) g := by
  rw [mean_supply, mean_supply, ← Chain.avg_again (j := i) fun x => avg (Moulin.Engine.distM 0 Moulin.Engine.crs) fun s => g (x, s)]
  refine congrArg _ (funext fun x => ?_)
  simp only [avg_freshly, renew]
  rw [avg_comm]
  exact congrArg _ (funext fun a => avg_rewide i fun s => g (Chain.again x i a, s))
end MoulinUnaided.Whole.CrsLayer.Chain
