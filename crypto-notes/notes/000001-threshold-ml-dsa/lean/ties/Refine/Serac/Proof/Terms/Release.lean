import Refine.Serac.Proof.Terms.Own
import Refine.Serac.Proof.Terms.Draws
/-! # The release of the second kind -/
noncomputable section
namespace Refine.Serac.Terms.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Classical Finset
open Refine.NunatakCores (block deg slotE slotOf bar)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Terms.Second
open Common (Bytes Vec scale)
open Refine.Mldsa (read)
open _root_.SeedEngine (signed)
open _root_.MoulinCores (Name View Place)
open _root_.MoulinCores.Wire (Table Setting Last Tested Label Rings)
open _root_.MoulinCores.Run (ownSend ownTerm)
variable {π : Model} {sh : key.Share} {M : Tools sh.group.profile π} {layer : List Bytes} {S : ℕ} {d : Bytes} {j : π.Party}
  {T : (z : Table (R sh M)) → z.Val} {C' : Finset π.Party} {σ : Setting (R sh M)} {a : attempts.Attempt} {x : Vec 6 Fq} {u : List Fp}
  {κ : items.Kit} {α : Name} {k : Shown} {μ : Vec 6 Fq} {v : View} {point : Fp} {rest : List Fq} {drawn : Secrets}
  {s : (R sh M).Secrets} {χ : (R sh M).Weights}

theorem wt_K (h : At π sh σ.crew S j) (b : (R sh M).Slot) : wt (R sh M) j (π.signers σ.crew) .top b = atSlot sh S b.val ∧
    wt (R sh M) j (π.signers σ.crew) .pass b = atSlot sh S b.val := by
  have := weightK M (is_signers h.share.group.row h.models h.crew) (slotE sh.group.profile.cores b.val) j
  rw [h.me] at this
  exact ⟨this, this⟩
theorem wt_F (h : At π sh σ.crew S j) : wt (R sh M) j (π.signers σ.crew) .low (0 : Fin _) = inF (weight pointQ 0 S sh.me.val) :=
  h.me ▸ weightF M (is_signers h.share.group.row h.models h.crew) j
theorem wt_Six (h : At π sh σ.crew S j) : wt (R sh M) j (π.signers σ.crew) .mask (0 : Fin _) = inSix (weight pointP 0 S sh.me.val) :=
  h.me ▸ weightSix M (is_signers h.share.group.row h.models h.crew) j

/-- The wire on the top, slot by slot. -/
theorem top_wire (hp : Row sh.group.profile) (hs : InSlots sh M elevens σ.holds κ) (hv : Views k σ.lead μ v) (β : (R sh M).Slot → K) :
    ∑ e, (R sh M).weighTop χ e * (β (σ.holds.top e).1 *
      ((points sh M elevens a x u κ).top e - (R sh M).upTop ((R sh M).digitsOf σ.lead v.top e))) =
    ∑ b, β b * dot (topGroups sh k a b.val)
      ((List.range (((lanes sh.group.profile b.val).length + 255) / 256)).map (entry₂ χ.1 b.val)) := by
  set w : ℕ → K := fun l => lane (deg sh.group.profile.cores) 24 (a.w.val[l / 1536]!).val (l % 1536) + (k.top.testBit l).toNat
  have e1 : ∀ e : Place × Fin 4, (points sh M elevens a x u κ).top e - (R sh M).upTop ((R sh M).digitsOf σ.lead v.top e) =
      w (1536 * e.2.val + e.1.val) := fun e => by
    have := e.1.2
    have b : ∀ z : Bool, (((z.toNat : ZMod 2).val : ℕ) : K) = z.toNat := fun z => by cases z <;> rfl
    change lane _ 24 _ _ - ((MoulinCores.Circuits.bitAt (v.top e.1 - σ.lead e.1).val e.2.val).val : K) = _
    rw [hv.2.2.2, b, sub_K]
    simp only [w, show (1536 * e.2.val + e.1.val) / 1536 = e.2.val by omega, show (1536 * e.2.val + e.1.val) % 1536 = e.1.val by omega]
  have e2 : ∀ (e : Place × Fin 4) (b : (R sh M).Slot) (g : Fin 24),
      χ.1 (b, g) * alongBits sh.group.profile b.val g.val e * (β (σ.holds.top e).1 * w (1536 * e.2.val + e.1.val)) =
      β b * (entry₂ χ.1 b.val g.val * alongBits sh.group.profile b.val g.val e * w (1536 * e.2.val + e.1.val)) := fun e b g => by
    rw [entry₂_of_lt _ b.2 g.2]
    by_cases z : alongBits sh.group.profile b.val g.val e = 0
    · rw [z]; ring
    · rw [show (σ.holds.top e).1 = b from Fin.ext ((hs.1 e).trans (along_slot hp z))]; ring
  simp only [e1, sum_mul, Fintype.sum_prod_type (f := fun g : (R sh M).Slot × Fin 24 => _ * _), e2]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [← mul_sum]
  exact congrArg _ (sum_along hp w _)

/-- The wire on the low part. -/
theorem low_wire (hv : Views k σ.lead μ v) (hr : rest.length = 1536) (hk : k.low.length = 1536) (o : (R sh M).Values)
    (hl : ∀ i : Place, o.low v.chal i = inF (rest[i.val]! + μ i)) :
    ∑ i, (R sh M).weighLow χ i * (o.low v.chal i - (R sh M).upLow (v.low i)) = dot (lowGroups k rest) (List.ofFn χ.2) := by
  rw [lowGroups, ← sum_elevens χ.2 _ (by simp [hr, hk])]
  refine sum_congr rfl fun i _ => congrArg _ ?_
  have := i.2
  change _ - inF _ = _
  rw [hl, hv.2.1, ← inF_sub, getElem!_pos (List.zipWith _ rest k.low) i.val (by simp [hr, hk]), List.getElem_zipWith,
    getElem!_pos rest i.val (by omega), getElem!_pos k.low i.val (by omega)]
  congr 1
  ring

/-- The terms toward the keepers. -/
theorem terms_eq (h : At π sh σ.crew S j) (hs : InSlots sh M elevens σ.holds κ) (hv : Views k σ.lead μ v) (y : Vec 5 Fq)
    (hm : (points sh M elevens a x u κ).masked v.chal = inSix point) (hr : rest.length = 1536) (hk : k.low.length = 1536)
    (one : (nats κ.products.val)[0]! = 1) (hl : ∀ i : Place, (points sh M elevens a x u κ).low v.chal i = inF (rest[i.val]! + μ i))
    (hd : Marked sh M j C' σ s κ drawn) (top : List K) (ht : top = (List.range (slots sh.group.profile)).map fun b =>
      dot (topGroups sh k a b) ((List.range (((lanes sh.group.profile b).length + 255) / 256)).map (entry₂ χ.1 b))) :
    let p := sh.group.profile
    let L := atSlot sh S
    ((List.range (f p + 1)).map fun i => ((∑ b ∈ range (slots p), drawn.top b i * (top[b]! * L b) + (drawn.keys i).1 * L 0,
      ((drawn.blinds i).1 * dot (lowGroups k rest) (List.ofFn χ.2) + (drawn.keys i).2.1) * inF (weight pointQ 0 S sh.me.val),
      ((drawn.blinds i).2.1 * inSix (point - k.d) + (drawn.keys i).2.2.1) * inSix (weight pointP 0 S sh.me.val),
      (drawn.blinds i).2.2 * (failing (deg p.cores) κ k.d * L κ.slot.val) + (drawn.keys i).2.2.2 * L 0) : Four)) =
    fours sh M (ownTerm C' σ (points sh M elevens a x u κ) y (s, χ) j (.release α v) (π.signers σ.crew)).1 := by
  intro p L
  have row := h.share.group.row
  have lie := lies_of hs
  rw [← h.models.sizes.2.1, fours]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]) fun i hi _ => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  replace hi : i < π.f + 1 := by rwa [List.length_map, List.length_range] at hi
  obtain ⟨m0, mk, mt, mb, -⟩ := hd ⟨i, hi⟩
  have mb := mb _ (hs.2.1 0)
  dsimp only at mk mt mb
  rw [mk, mb, four, four, term_top, term_low _ _ _ _ _ _ _ _ lie, term_mask _ _ _ _ _ _ _ _ lie, term_pass _ _ _ _ _ _ _ _ lie,
    top_wire (k := k) row hs hv, low_wire hv hr hk _ hl, hm]
  simp only [keyAt, blindAt, m0, (wt_K h _).1, (wt_K h _).2, wt_F h, wt_Six h, ← mt, hs.2.1 0]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only
  · have one : slots p - 1 + 1 = slots p := by have := row.cores.slots_le.1; simp only [slots, p]; omega
    rw [Fin.sum_univ_eq_sum_range (fun b => atSlot sh S b * drawn.top b i * dot (topGroups sh k a b)
      ((List.range (((lanes sh.group.profile b).length + 255) / 256)).map (entry₂ χ.1 b))), add_comm]
    refine congrArg₂ (· + ·) (mul_comm _ _) (sum_congr (congrArg range one.symm) fun b hb => ?_)
    rw [one] at hb
    rw [ht, getElem!_pos _ b (by simpa using hb), List.getElem_map, List.getElem_range]
    ring
  · ring
  · have : (R sh M).upMask v.mask = inSix k.d := by rw [← hv.2.2.1]; exact congrArg inSix (ZMod.natCast_zmod_val _).symm
    rw [this, Refine.SeedEngine.Proof.inSix_sub]
    ring
  · have := passes_cells h.models.ok.scale v.mask fun a => inE (deg p.cores) (nats κ.products.val)[a]!
    rw [one, show inE _ 1 = 1 from Refine.SeedEngine.Proof.digits_one _, hv.2.2.1] at this
    rw [failing, ← this]
    have z : atSlot sh S (0 : Fin (slots sh.group.profile - 1 + 1)).val = L 0 := rfl
    change _ = _ + _ * (1 - ∑ c : Fin 64 with _, cells _ c)
    rw [z]
    ring

theorem keeper_iff (h : At π sh σ.crew S j) : sh.me.val ∈ keepers sh S ↔ ∃ n, M.keeper σ.crew n = j := by
  have len := h.crew.1.length
  have z := h.share.group.row.sizes
  have e := h.models.sizes.2.1
  rw [keepers, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i, hi, e'⟩
    exact ⟨⟨i, by omega⟩, Fin.ext (by rw [M.keepers _ S h.crew, getElem!_pos _ i (by omega), e', h.me])⟩
  · rintro ⟨n, rfl⟩
    have := n.2
    exact ⟨n.val, by omega, by rw [← h.me, M.keepers _ S h.crew, getElem!_pos _ n.val (by omega)]⟩

@[reducible] def lastGroup (R : Rings π) : AddCommGroup (Last R) := inferInstance
local instance : AddCommGroup (Last (R sh M)) := lastGroup _
theorem fours_add (m z : Last (R sh M)) (c : ℤ) :
    List.zipWith (fun a b => a + c • b) (fours sh M m.1) (fours sh M z.1) = fours sh M (m + c • z).1 :=
  List.ext_getElem (by simp only [fours, List.length_zipWith, List.length_ofFn, min_self]) fun i _ _ => by
    simp only [fours, List.getElem_zipWith, List.getElem_ofFn]; rfl
theorem ofFn_add {n : ℕ} (m z : Fin n → Fq) (c : ℤ) : List.zipWith (fun a b => a + c • b) (List.ofFn m) (List.ofFn z) = List.ofFn (m + c • z) :=
  List.ext_getElem (by simp only [List.length_zipWith, List.length_ofFn, min_self]) fun i _ _ => by
    simp only [List.getElem_zipWith, List.getElem_ofFn]; rfl

/-- Both folds over the other signers add the signed pads. -/
theorem padded_eq (h : At π sh σ.crew S j) (y : Sym2 π.Party → Last (R sh M))
    (hp : Padded σ.crew j y (ReleasePad sh M layer S d)) (m : Last (R sh M)) :
    let P := padsOf sh layer S d
    let m' := m + ∑ l ∈ (π.signers σ.crew \ ∅).erase j, signed j l (y s(j, l))
    P.others.foldlM (fun x l => (x.mapM (padFour (P.tape "serac/release-pad" 0 l) (P.sign l))).run' 0) (fours sh M m.1) = some (fours sh M m'.1) ∧
    P.others.foldlM (fun z l => (padQ (P.tape "serac/response" 0 l) (P.sign l) z).run' 0) (List.ofFn m.2) = some (List.ofFn m'.2) := by
  intro P m'
  have is := is_signers h.share.group.row h.models h.crew
  have e : m' = m + (P.others.map (entry fun l => signed j l (y s(j, l)))).sum := by
    simp only [m', sdiff_empty, sum_others is, h.me]; rfl
  have each : ∀ l ∈ P.others, ∃ z, ReleasePad sh M layer S d l z ∧ entry (fun l => signed j l (y s(j, l))) l = P.sign l • z := fun l hl => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
    obtain ⟨lt, mem⟩ := lt_of_listed is h1
    refine ⟨_, hp ⟨l, lt⟩ mem fun e => of_decide_eq_true h2 ((congrArg Fin.val e).trans h.me), ?_⟩
    rw [entry_of_lt _ lt, signed_eq, h.me]; rfl
  rw [e]
  refine ⟨foldlM_via (fun m : Last (R sh M) => fours sh M m.1) _ _ _ (fun l hl m => ?_) m,
    foldlM_via (fun m : Last (R sh M) => List.ofFn m.2) _ _ _ (fun l hl m => ?_) m⟩ <;>
    obtain ⟨z, hz, e⟩ := each l hl
  · rw [e, pads_four _ _ _ (by rw [fours, List.length_ofFn]; exact hz.1), fours_add]
  · rw [e, pads_q _ _ _ (by rw [List.length_ofFn]; exact hz.2), ofFn_add]; rfl

theorem second_release (h : At π sh σ.crew S j) (ha : FitAttempt sh.group.profile a) (hs : InSlots sh M elevens σ.holds κ) (hv : Views k σ.lead μ v)
    (hm : (points sh M elevens a x u κ).masked v.chal = inSix point) (hr : rest.length = 1536) (hk : k.low.length = 1536)
    (one : (nats κ.products.val)[0]! = 1) (hl : ∀ i : Place, (points sh M elevens a x u κ).low v.chal i = inF (rest[i.val]! + μ i))
    (hp : Padded σ.crew j (T (.pads (.release α v))) (ReleasePad sh M layer S d)) (hw : Weights sh M d (T (.hash (.weights α v))))
    (hd : Marked sh M j C' σ (T (.secrets α v)) κ drawn) (hc : Covers sh M S d j T α v drawn) :
    ∃ m, Returns T (ownSend ∅ C' σ (points sh M elevens a x u κ) (fun i => (resQ a.y.val)[i.val]!) j (.release α v)) m ∧
      releaseMessage sh layer S d k a rest point κ drawn = some (writeRelease sh M m) := by
  have t := terms_eq (α := α) (χ := T (.hash (.weights α v))) h hs hv (fun i => (resQ a.y.val)[i.val]!) hm hr hk one hl hd _ rfl
  set m₀ : Last (R sh M) := ownTerm C' σ (points sh M elevens a x u κ) (fun i => (resQ a.y.val)[i.val]!) (T (.secrets α v), T (.hash (.weights α v))) j
    (.release α v) (π.signers σ.crew) with e₀
  have z : response sh S k.c a = List.ofFn m₀.2 := by
    rw [response_eq sh S k.c a ha.y.1 M.prF M.back.2.1, e₀, term_response _ _ _ _ _ _ _ _ (lies_of hs), wt_F h, hv.1]; rfl
  obtain ⟨p1, p2⟩ := padded_eq h _ hp m₀
  set m₁ : Last (R sh M) := m₀ + ∑ l ∈ (π.signers σ.crew \ ∅).erase j, signed (A := Last (R sh M)) j l (T (.pads (.release α v)) s(j, l))
  have send : ∀ m, Returns T (MoulinCores.Wire.cover C' σ (T (.secrets α v)) j (.release α v) m₁) m →
      Returns T (ownSend ∅ C' σ (points sh M elevens a x u κ) (fun i => (resQ a.y.val)[i.val]!) j (.release α v)) m := fun _ r H => r H
  dsimp only at t p1 p2
  simp only [releaseMessage, weighed_eq hw, Option.bind_eq_bind, Option.bind_some, t, z, p1, p2, Option.pure_def]
  by_cases hk : ∃ n, M.keeper σ.crew n = j
  · have own := (hd hk.choose).2.2.2.2 hk.choose_spec
    have mem := (keeper_iff h).2 hk
    refine ⟨_, send _ fun H => by rw [MoulinCores.Wire.cover, dif_pos hk]; rfl, ?_⟩
    have lock := hc.2 _ own.symm (h.me ▸ mem)
    have wrap := hc.1 (front drawn.own)
    rw [h.me] at lock wrap
    rw [if_pos mem, underLock, pads_q _ _ _ (by rw [List.length_ofFn]; exact lock), ofFn_add, one_smul, underWrap,
      show ∀ l : List Four, (l.flatMap fun y => kBytes y.2.2.2) = (l.map (·.2.2.2)).flatMap kBytes from fun l => by rw [List.flatMap_map],
      xor_kBytes, List.length_map, show (fours sh M m₁.1).length = π.f + 1 from List.length_ofFn, ← wrap]
    simp only [Option.map_eq_map, Option.map_some, Option.bind_some, writeRelease]
    refine congrArg some (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) rfl)
    · simp only [fours, List.flatMap_def, List.map_ofFn, Function.comp_def, four, front, ne_eq, reduceCtorEq, not_false_eq_true,
        Function.update_of_ne]
    · rw [own, List.flatMap_def, List.flatMap_def]
      refine congrArg _ (List.ext_getElem
        (by simp only [fours, List.length_map, List.length_zipWith, List.length_ofFn, min_self]) fun i _ _ => ?_)
      simp only [fours, List.getElem_map, List.getElem_zipWith, List.getElem_ofFn, four, Function.update_self]
      rfl
  · refine ⟨m₁, send _ fun H => by rw [MoulinCores.Wire.cover, dif_neg hk]; rfl, ?_⟩
    rw [if_neg fun e => hk ((keeper_iff h).1 e)]
    rfl

end Refine.Serac.Terms.Proof
