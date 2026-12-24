import LargeFew.Proof.Wire.Fresh.Tools
import OutsideTables.Proof.Wire.Grid
import Common.Tools.Ring

/-! # Points, rows and their weighed sums -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open OutsideTables.Wire (Grid)

section Through
variable {H σ F V : Type} [CommRing F] [AddCommGroup V] [Module F V] {G : Grid H σ F} {U : Finset σ} {B : Finset H} {m : σ → V} {y : H → V}
theorem nodes_apart (h : G.Apart) : ∀ u ∈ U.disjSum B, ∀ u' ∈ U.disjSum B, u ≠ u' → IsUnit (Sum.elim G.slots.x G.pts.x u - Sum.elim G.slots.x G.pts.x u') := by
  rintro (u | u) - (u' | u') - ne
  exacts [G.slots.apart _ _ (by simpa using ne), h u u', (h u').symm u, G.pts.apart _ _ (by simpa using ne)]
theorem at_node (h : G.Apart) {w : σ ⊕ H} (hw : w ∈ U.disjSum B) : ∑ u ∈ U.disjSum B, (∏ u' ∈ (U.disjSum B).erase u,
    (Sum.elim G.slots.x G.pts.x w - Sum.elim G.slots.x G.pts.x u') * Ring.inverse (Sum.elim G.slots.x G.pts.x u - Sum.elim G.slots.x G.pts.x u')) •
      Sum.elim m y u = Sum.elim m y w := by
  rw [sum_congr rfl fun u hu => by rw [Interp.weight_node _ _ (nodes_apart h) hu hw]]
  simp [hw]
theorem through_mem (h : G.Apart) {a : H} (ha : a ∈ B) : through G U B m y a = y a := by
  have := at_node (U := U) (m := m) (y := y) h (w := .inr a) (inr_mem_disjSum.2 ha)
  convert this using 1 <;> rfl
theorem fits_through (h : G.Apart) {s : σ} (hs : s ∈ U) : G.Fits s (#B + #U - 1) (through G U B m y) (m s) := by
  refine ⟨_, U.disjSum B, fun u => Interp.zeros (Sum.elim G.slots.x G.pts.x) (Sum.elim G.slots.x G.pts.x u) ((U.disjSum B).erase u), Sum.elim m y,
    fun u hu => (Interp.natDegree_zeros ..).trans ?_, fun a => ?_, ?_⟩
  · rw [card_erase_of_mem hu, card_disjSum, add_comm]
  · simp only [Interp.eval_zeros]; rfl
  · simp only [Interp.eval_zeros]; exact (at_node h (w := .inl s) (inl_mem_disjSum.2 hs)).symm
theorem through_congr {m' : σ → V} (e : ∀ s ∈ U, m s = m' s) (a : H) : through G U B m y a = through G U B m' y a :=
  sum_congr rfl fun u hu => by rcases u with u | u; exacts [by simp only [Sum.elim_inl, e u (inl_mem_disjSum.1 hu)], rfl]
theorem through_apply {ι : Type} {m : σ → ι → V} {y : H → ι → V} (a : H) (i : ι) : through G U B m y a i = through G U B (m · i) (y · i) a := by
  simp only [through, Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun u _ => by rcases u with u | u <;> rfl
end Through

variable {p : Profile} {R : Rings p} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {x : p.Req}
theorem weight_add (O : Finset p.Helper) (a) (s : Slot R) (z : Row R) (y y' : z.Val) : z.weight O a s (y + y') = z.weight O a s y + z.weight O a s y' := by
  cases z <;> first | exact smul_add .. | exact mul_add .. | rfl
def weightH (O : Finset p.Helper) (a : p.Helper) (s : Slot R) (z : Row R) : z.Val →+ z.Val := .mk' (z.weight O a s) (weight_add O a s z)
/-- The weighed sums are additive. -/
def weighH (x : p.Req) (E : Finset p.Helper) : (p.Helper → Rows R) →+ Slot R → Rows R := .mk' (weigh x E) fun r r' => by
  funext s z; simp only [weigh, Pi.add_apply, weight_add, sum_add_distrib]; split_ifs <;> simp
theorem weigh_eq (E : Finset p.Helper) (r : p.Helper → Rows R) : weigh x E r = weighH x E r := rfl
theorem weigh_congr {E : Finset p.Helper} {r r' : p.Helper → Rows R} {z : Row R} (h : z.Used x → ∀ a ∈ z.senders x, a ∉ E → r a z = r' a z) (s) :
    weigh x E r s z = weigh x E r' s z := by
  simp only [weigh]; split_ifs with c
  exacts [sum_congr rfl fun a ha => by rw [h c a (mem_sdiff.1 ha).1 (mem_sdiff.1 ha).2], rfl]
theorem weigh_off (E : Finset p.Helper) {r : p.Helper → Rows R} {z : Row R} (h : z.Used x → ∀ a ∈ E, r a z = 0) (s) : weigh x E r s z = weigh x ∅ r s z := by
  simp only [weigh, sdiff_empty]; split_ifs with c
  · refine sum_subset sdiff_subset fun a ha hn => ?_
    rw [h c a (by simpa [ha] using hn)]; exact (weightH _ a s z).map_zero
  · rfl

variable (C' x) in
/-- The value of each row of a before its streams. -/
def points (J : Job R) (G : Fin p.most → Slot R → Guards R) (a : p.Helper) : Rows R :=
  (Wires.fill C' x.slots (truth x J.named J.key.2 J.vault.nonces J.vault.kits G) (modq J.key.2.1) J.named.points a).rows
    fun g s => modq (∑ t with p.maker x (nameOf x.attempts g s) t = a, J.vault.noise x (nameOf x.attempts g s) t).1
variable (x) in
/-- The values of all rows at a slot. -/
def held (J : Job R) (G : Fin p.most → Slot R → Guards R) (s : Slot R) : Rows R := fun z => if z.Used x then
  (truth x J.named J.key.2 J.vault.nonces J.vault.kits G s).rows (fun g s => modq (∑ t, J.vault.noise x (nameOf x.attempts g s) t).1) z else 0
theorem mem_all {g : Fin p.most} {s : ℕ} (hg : g ∈ x.groups) (hs : s < x.slots) : nameOf x.attempts g s ∈ x.allAttempts :=
  mem_image.2 ⟨(g, s), mem_product.2 ⟨hg, mem_range.2 hs⟩, rfl⟩
theorem mem_kits {g : Fin p.most} {s : ℕ} (hg : g ∈ x.wires) (hs : s < x.slots) : nameOf x.kits g s ∈ x.allKits :=
  mem_image.2 ⟨(g, s), mem_product.2 ⟨hg, mem_range.2 hs⟩, rfl⟩
theorem card_slots (h : x.slots ≤ R.κ) : #({s | s.val < x.slots} : Finset (Slot R)) = x.slots := by rw [Fin.card_filter_val_lt, min_eq_right h]
theorem points_mem (ok : Fine R C Cs C') {J : Job R} (hJ : J.Ok C x) (G) {a} (ha : a ∈ C) {z : Row R} (hz : z.Used x) :
    points C' x J G a z = (J.named.points a).rows 0 z := by
  obtain ⟨a₁, a₂, a₃⟩ := ok.rings.apart
  have h := ok.sub ha
  cases z with
  | noise g s =>
    simp only [points, Wires.rows]
    rw [sum_eq_zero fun t ht => (hJ _ (mem_all hz.1 hz.2) t).1 (by rw [(mem_filter.1 ht).2]; exact ha)]
    exact modq_zero
  | _ => simp only [points, Wires.rows, Wires.fill, through_mem a₁ h, through_mem a₂ h, through_mem a₃ h]
/-- **The weighed points of all senders give the values.** -/
theorem weigh_points (ok : Fine R C Cs C') (sz : Sized x) {J : Job R} (hJ : J.Ok C x) (G) {s : Slot R} (hs : s.val < x.slots) :
    weigh x ∅ (points C' x J G) s = held x J G s := by
  obtain ⟨a₁, a₂, a₃⟩ := ok.rings.apart
  obtain ⟨k₁, k₂⟩ := ok.rings.slots _ _ sz.2
  have hU : s ∈ ({s | s.val < x.slots} : Finset (Slot R)) := by simpa using hs
  let m := truth x J.named J.key.2 J.vault.nonces J.vault.kits G
  let w := Wires.fill C' x.slots m (modq J.key.2.1) J.named.points
  have d : #C' + #({s | s.val < x.slots} : Finset (Slot R)) - 1 = p.f + x.slots - 1 := by rw [ok.card, card_slots k₂]
  have fu : R.gridP.Fits s (p.f + x.slots - 1) (fun a => (w a).u) (m s).u := d ▸ fits_through a₁ hU
  have fg : R.gridP.Fits s (p.f + x.slots - 1) (fun a => (w a).gram) (m s).gram := d ▸ fits_through a₁ hU
  have fk (o) : R.gridP.Fits s (p.f + x.slots - 1) (fun a => ((w a).kit o).1) ((m s).kit o).1 := d ▸ fits_through a₁ hU
  have fk' (o) : R.gridK.Fits s (p.f + x.slots - 1) (fun a => ((w a).kit o).2) ((m s).kit o).2 := d ▸ fits_through a₂ hU
  have fb : R.gridK.Fits s (p.f + x.slots - 1) (fun a => (w a).bit) (m s).bit := d ▸ fits_through a₂ hU
  have fs : R.gridQ.Fits () p.f (fun a => (w a).s₁) (modq J.key.2.1) := by
    have := fits_through (U := univ) (B := C') (m := fun _ => modq J.key.2.1) (y := fun a => (J.named.points a).s₁) a₃ (mem_univ ())
    rwa [ok.card, card_univ, Fintype.card_unit, Nat.add_sub_cancel] at this
  funext z
  simp only [weigh, held]; split_ifs with hz; swap; rfl
  have need := (ok.rings.senders x sz z).1
  have e₁ : p.f + x.slots - 1 < p.f + x.slots := by omega
  have e₂ : p.f + x.slots - 1 + (p.f + x.slots - 1) < 2 * p.f + 2 * x.slots - 1 := by omega
  cases z with
  | u g k => exact ((fu.apply g).apply k).weigh (e₁.trans_le need)
  | keyU g o k => exact ((fk o).snd.fst.smul ((fu.apply g).apply k)).weigh (e₂.trans_le need)
  | gram k => exact (fg.apply k).weigh (e₁.trans_le need)
  | keyGram o k => exact ((fk o).snd.fst.smul (fg.apply k)).weigh (e₂.trans_le need)
  | rho o => exact (fk o).fst.weigh (e₁.trans_le need)
  | key o => exact (fk o).snd.fst.weigh (e₁.trans_le need)
  | screen o => exact (fk o).snd.snd.fst.weigh (e₁.trans_le need)
  | keyRho o => exact ((fk o).snd.fst.smul (fk o).fst).weigh (e₂.trans_le need)
  | factor o l => exact ((fk o).snd.snd.snd.apply l).weigh (e₁.trans_le need)
  | factorScreen o l => exact (((fk o).snd.snd.snd.apply l).smul (fk o).snd.snd.fst).weigh (e₂.trans_le need)
  | screen₂ o => exact (fk' o).snd.fst.weigh (e₁.trans_le need)
  | keyBit o j => exact ((fk' o).fst.smul (fb.apply o |>.apply j)).weigh (e₂.trans_le need)
  | factor₂ o l b => exact (((fk' o).snd.snd.apply l).apply b).weigh (e₁.trans_le need)
  | factorScreen₂ o l b =>
    exact ((((fk' o).snd.snd.apply l).apply b).smul ((fk' o).snd.fst.add (.ite (b = true) (fk' o).fst (.zero ..)))).weigh (e₂.trans_le need)
  | s₁ i => exact (fs.apply i).weigh ((Nat.lt_succ_self _).trans_le need)
  | noise g s' =>
    have hn := mem_all hz.1 hz.2
    simp only [Line.senders, Line.weight, points, Wires.rows, sdiff_empty]
    rw [← modq_sum, ← Prod.fst_sum, sum_image fun a _ b _ e => ok.ok.distinct _ _ e, Prod.fst_sum, Prod.fst_sum]
    congr 1
    rw [← sum_filter_add_sum_filter_not univ fun t : Fin p.T₂ => t.val < p.T₁, sum_eq_zero (s := filter (fun t => ¬ _) _) fun t ht =>
      (hJ _ hn t).2 (not_lt.1 (mem_filter.1 ht).2), add_zero]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_eq_single_of_mem t (by simp) fun t' ht' ne => (ne (ok.ok.distinct _ _ (mem_filter.1 ht').2)).elim]
variable (C x) in
/-- What Sums.rest computes from the rows. -/
def restOf (J : Job R) (ρ : p.Helper → Rows R) : Slot R → Rows R := weigh x ∅ fun a => if a ∈ C then (J.named.points a).rows 0 else ρ a
/-- The shares of all honest signers give the values, less the rest. -/
theorem weigh_rows (ok : Fine R C Cs C') (sz : Sized x) {J : Job R} (hJ : J.Ok C x) (G) (ρ : p.Helper → Rows R) {s : Slot R} (hs : s.val < x.slots) :
    weigh x C (points C' x J G - ρ) s = held x J G s - restOf C x J ρ s := by
  rw [← weigh_points ok sz hJ G hs, restOf, weigh_eq ∅, weigh_eq ∅, ← Pi.sub_apply, ← map_sub]
  funext z
  rw [← weigh_eq, ← weigh_off C fun hz a ha => by simp [ha, points_mem ok hJ G ha hz]]
  exact weigh_congr (fun _ a _ ha => by simp [ha]) s
/-- Jobs that agree give the same rows. -/
theorem sentBy_agree (fit : Fits x) {J J' : Job R} (h : J.Agree x J') (G) (a) (w : Rows R) :
    sentBy x a (points C' x J G a - w) = sentBy x a (points C' x J' G a - w) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  funext z
  simp only [sentBy]; split_ifs with c; swap; rfl
  have hz := c.1
  have eu (g) (hg : g ∈ x.groups) : (Wires.fill C' x.slots (truth x J.named J.key.2 J.vault.nonces J.vault.kits G) (modq J.key.2.1) J.named.points a).u g =
      (Wires.fill C' x.slots (truth x J'.named J'.key.2 J'.vault.nonces J'.vault.kits G) (modq J'.key.2.1) J'.named.points a).u g := by
    simp only [Wires.fill, through_apply a g, ← h₁, ← h₂]
    exact through_congr (fun s hs => by funext k; simp only [truth, (h₃ _ (mem_all hg (by simpa using hs))).1]) a
  have ek (o) (ho : o ∈ x.wires) : (Wires.fill C' x.slots (truth x J.named J.key.2 J.vault.nonces J.vault.kits G) (modq J.key.2.1) J.named.points a).kit o =
      (Wires.fill C' x.slots (truth x J'.named J'.key.2 J'.vault.nonces J'.vault.kits G) (modq J'.key.2.1) J'.named.points a).kit o := by
    simp only [Wires.fill, ← h₁, ← h₂]
    exact Prod.ext (through_congr (fun s hs => by simp only [truth, h₄ _ (mem_kits ho (by simpa using hs))]) a) rfl
  have eb (o) (ho : o ∈ x.wires) : (Wires.fill C' x.slots (truth x J.named J.key.2 J.vault.nonces J.vault.kits G) (modq J.key.2.1) J.named.points a).bit o =
      (Wires.fill C' x.slots (truth x J'.named J'.key.2 J'.vault.nonces J'.vault.kits G) (modq J'.key.2.1) J'.named.points a).bit o := by
    simp only [Wires.fill, through_apply a o, ← h₁, ← h₂]
    exact through_congr (fun s hs => by funext k; simp only [truth, h₄ _ (mem_kits ho (by simpa using hs))]) a
  have eg : (Wires.fill C' x.slots (truth x J.named J.key.2 J.vault.nonces J.vault.kits G) (modq J.key.2.1) J.named.points a).gram =
      (Wires.fill C' x.slots (truth x J'.named J'.key.2 J'.vault.nonces J'.vault.kits G) (modq J'.key.2.1) J'.named.points a).gram := by
    simp only [Wires.fill, ← h₁, ← h₂]; rfl
  have pr {g o} (h : (g, o) ∈ x.pairs) := mem_product.1 (fit.2.2.2 h)
  refine congrArg (· - w z) ?_
  cases z with
  | u g k => simp only [points, Wires.rows, eu g hz]
  | keyU g o k => simp only [points, Wires.rows, eu g (pr hz).1, ek o (pr hz).2]
  | gram k => simp only [points, Wires.rows, eg]
  | keyGram o k => simp only [points, Wires.rows, eg, ek o hz]
  | rho o | key o | screen o | keyRho o | screen₂ o => simp only [points, Wires.rows, ek o hz]
  | keyBit o j => simp only [points, Wires.rows, ek o hz, eb o hz]
  | factor o l | factorScreen o l | factor₂ o l b | factorScreen₂ o l b => simp only [points, Wires.rows, ek o hz.1]
  | s₁ i => simp only [points, Wires.rows, Wires.fill, h₁, h₂]
  | noise g s => simp only [points, Wires.rows, (h₃ _ (mem_all hz.1 hz.2)).2]
/-- Streams on the rows for β_l a reach each vector of shares. -/
theorem weigh_onto (ok : Fine R C Cs C') (sz : Sized x) (y : Slot R → R.P) {o l} (hz : (Line.factorScreen o l : Row R).Used x) {s : Slot R} (hs : s.val < x.slots)
    {r : p.Helper → Rows R} (hr : ∀ a, r a (.factorScreen o l) = through R.gridP {s | s.val < x.slots} C' y 0 a) : weigh x C r s (.factorScreen o l) = y s := by
  obtain ⟨k₁, k₂⟩ := ok.rings.slots _ _ sz.2
  rw [weigh_off C fun _ a ha => (hr a).trans (through_mem ok.rings.apart.1 (ok.sub ha))]
  simp only [weigh, if_pos hz, hr]
  refine (fits_through ok.rings.apart.1 (by simpa using hs)).weigh (lt_of_lt_of_le ?_ (ok.rings.senders x sz _).1)
  rw [ok.card, card_slots k₂]; simp only [Line.need]; omega

end LargeFew.Wire.Fresh
