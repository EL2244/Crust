import Gyre.Band.Circuit.Proof.Run
import Gyre.Circuit.Proof.Encode
/-! # The hidden values of a prepared attempt are a fresh draw -/
noncomputable section
namespace Gyre.Band.Circuit
open Common Classical Finset
open Gyre.Circuit hiding Seg seg Fits Shape Ready Tape Draw prepare xL uL dL wireL readyL first second third openL moved Allowed
  Agree tapeOf prepareOn Encodes Prepares exists_encodes moved_fits moved_moved moved_self moved_open agree_seg tapeOf_seg
  prepare_run prepare_void
attribute [local irreducible] List.range places setAt

def Draw.M (δ : Draw) (c : ℕ) : ℕ := (nth δ.2.1.1 c).val
def Draw.M' (δ : Draw) (c : ℕ) : ℕ := (nth δ.2.1.2 c).val
def Draw.U (δ : Draw) (c : ℕ) : ℕ := (nth δ.2.2 c).val
def Draw.x (A : Mat) (δ : Draw) : Vec 6 Fq := Online.scaled A δ.1 0 δ.2.2
/-- The bits `β` write the draw `δ`, and the kept slots from 1,280 on write `R`. -/
structure Encodes (β : ℕ → Fq) (slot : ℕ → ℕ) (δ : Draw) (R : ℕ → Fq) : Prop where
  xi : ∀ c < 1280, ∀ j < 23, β (23 * slot c + j) = bitAt (nth δ.1 c).val j
  r : ∀ c < 1536, ∀ j < 23, β (23 * slot (1280 + c) + j) = bitAt (R c).val j
  m : ∀ c < 1280, ∀ j < 15, β (65090 + 15 * c + j) = bitAt (δ.M c) j
  m' : ∀ c < 1536, ∀ j < 13, β (84290 + 13 * c + j) = bitAt (δ.M' c) j
  u : ∀ c < 1536, ∀ i < 4, β (104258 + 4 * c + i) = bitAt (δ.U c) i

variable {A : Mat} {β β' : ℕ → Fq} {slot : ℕ → ℕ} {δ δ' : Draw} {R R' d d' : ℕ → Fq} {P : ℕ → Prop}
theorem Encodes.xi_eq (e : Encodes β slot δ R) (c : Fin (5 * 256)) : number β (23 * slot c) 23 = δ.1 c := by
  rw [number_eq (val_lt _) (e.xi c c.2), nth_val, ZMod.natCast_zmod_val]
theorem Encodes.m_eq (e : Encodes β slot δ R) (c : Fin (5 * 256)) : number β (65090 + 15 * c) 15 = (δ.2.1.1 c).val := by
  rw [number_eq (Fin.is_lt _) (e.m c c.2), nth_val]
theorem Encodes.m'_eq (e : Encodes β slot δ R) (c : Fin (6 * 256)) : number β (84290 + 13 * c) 13 = (δ.2.1.2 c).val := by
  rw [number_eq (Fin.is_lt _) (e.m' c c.2), nth_val]
theorem Encodes.u_eq (e : Encodes β slot δ R) (c : Fin (6 * 256)) : number β (104258 + 4 * c) 4 = (δ.2.2 c).val := by
  rw [number_eq (ZMod.val_lt _) (e.u c c.2), nth_val]
theorem Encodes.x_eq (e : Encodes β slot δ R) : xL A β slot = δ.x A := by
  funext c
  have hy : (fun i : Fin (5 * 256) => number β (23 * slot i + 3) 20 - const 523776) =
      fun i => (((δ.1 i).val / 8 : ℕ) : Fq) - 523776 := funext fun i => by
    have := val_lt (δ.1 i)
    rw [number_bits (V := (δ.1 i).val) (s := 3) fun j hj => by rw [add_assoc, e.xi i i.2 _ (by omega), nth_val],
      show (δ.1 i).val / 2 ^ 3 % 2 ^ 20 = (δ.1 i).val / 8 by omega, const_eq]
    push_cast; rfl
  rw [xL, hy, matAct_eq, e.u_eq, const_eq]
  simp only [Draw.x, Online.scaled, Pi.zero_apply, nsmul_eq_mul]
  push_cast; ring
theorem Encodes.d_eq (e : Encodes β slot δ R) {c : ℕ} (hc : c < 1536) : dL A β slot c = nth (δ.x A) c - R c := by
  rw [dL, e.x_eq, number_eq (val_lt (R c)) fun j hj => by rw [zero_add]; exact e.r c hc j hj, ZMod.natCast_zmod_val]
theorem Encodes.ready_eq (e : Encodes β slot δ R) : readyL A β slot = δ.ready A fun c => dL A β slot c := by
  have he : (fun c : Fin (6 * 256) => digit (dL A β slot c) (uL β · c) (bL β slot · c)) = fun k : Fin (6 * 256) =>
      (((Online.rounded (fun c => dL A β slot c) (δ.x A) δ.2.2 k + (dL A β slot k).val - 1).val + 1 : ℕ) : Fq) := by
    funext c
    have hU : δ.U c = (δ.2.2 c).val := congrArg ZMod.val (nth_val _ c)
    rw [digit_bits (R := R c) (U := δ.2.2 c) (u := (uL β · c)) (b := (bL β slot · c)) (fun i hi => hU ▸ e.u c c.2 i hi)
      (e.r c c.2), Online.rounded, show δ.x A c = dL A β slot c + R c by rw [e.d_eq c.2, nth_val, sub_add_cancel]]
  rw [readyL, funext e.xi_eq, funext e.m_eq, funext e.m'_eq, e.x_eq, he]
  rfl
theorem Encodes.unique (e : Encodes β slot δ R) (e' : Encodes β slot δ' R') : δ = δ' := by
  refine Prod.ext (funext fun c => (e.xi_eq c).symm.trans (e'.xi_eq c)) (Prod.ext (Prod.ext (funext fun c => Fin.ext ?_)
    (funext fun c => Fin.ext ?_)) (funext fun c => ZMod.val_injective _ ?_))
  · exact cast_inj ((Fin.is_lt _).trans (by norm_num)) ((Fin.is_lt _).trans (by norm_num)) ((e.m_eq c).symm.trans (e'.m_eq c))
  · exact cast_inj ((Fin.is_lt _).trans (by norm_num)) ((Fin.is_lt _).trans (by norm_num)) ((e.m'_eq c).symm.trans (e'.m'_eq c))
  · exact cast_inj ((ZMod.val_lt _).trans (by norm_num)) ((ZMod.val_lt _).trans (by norm_num))
      ((e.u_eq c).symm.trans (e'.u_eq c))
theorem exists_encodes (hβ : ∀ i < 110402, IsBit (β i)) (hs : ∀ c < 2816, slot c < 2830 ∧ ¬ IsSquare (slotX β (slot c))) :
    ∃ δ R, Encodes β slot δ R := by
  have h1 (c : ℕ) (hc : c < 2816) : ∃ V : Fq, ∀ j < 23, β (23 * slot c + j) = bitAt V.val j := by
    obtain ⟨V, hV, e⟩ := exists_number (β := fun j => β (23 * slot c + j)) (len := 23) fun j hj =>
      hβ _ (by have := (hs c hc).1; omega)
    exact ⟨V, by rwa [ZMod.val_cast_of_lt ((slotX_iff hV e).1 (hs c hc).2)]⟩
  have h2 (c : Fin (5 * 256)) : ∃ M : Fin 32768, ∀ j < 15, β (65090 + 15 * c + j) = bitAt M.val j := by
    have := c.2
    obtain ⟨W, hW, e⟩ := exists_number (β := fun j => β (65090 + 15 * c + j)) (len := 15) fun j hj => hβ _ (by omega)
    exact ⟨⟨W, hW⟩, e⟩
  have h3 (c : Fin (6 * 256)) : ∃ M : Fin 8192, ∀ j < 13, β (84290 + 13 * c + j) = bitAt M.val j := by
    have := c.2
    obtain ⟨W, hW, e⟩ := exists_number (β := fun j => β (84290 + 13 * c + j)) (len := 13) fun j hj => hβ _ (by omega)
    exact ⟨⟨W, hW⟩, e⟩
  have h4 (c : Fin (6 * 256)) : ∃ U : ZMod 16, ∀ i < 4, β (104258 + 4 * c + i) = bitAt U.val i := by
    have := c.2
    obtain ⟨W, hW, e⟩ := exists_number (β := fun j => β (104258 + 4 * c + j)) (len := 4) fun j hj => hβ _ (by omega)
    exact ⟨W, by rwa [ZMod.val_cast_of_lt hW]⟩
  choose! V hV using h1
  choose M hM using h2
  choose M' hM' using h3
  choose U hU using h4
  have eM (c : ℕ) (hc : c < 1280) : Draw.M (fun c => V c, (M, M'), U) c = M ⟨c, hc⟩ := congrArg Fin.val (nth_lt M hc)
  have eM' (c : ℕ) (hc : c < 1536) : Draw.M' (fun c => V c, (M, M'), U) c = M' ⟨c, hc⟩ := congrArg Fin.val (nth_lt M' hc)
  have eU (c : ℕ) (hc : c < 1536) : Draw.U (fun c => V c, (M, M'), U) c = (U ⟨c, hc⟩).val := congrArg ZMod.val (nth_lt U hc)
  refine ⟨(fun c => V c, (M, M'), U), fun c => V (1280 + c), fun c hc j hj => ?_, fun c hc => hV _ (by omega),
    fun c hc => eM c hc ▸ hM ⟨c, hc⟩, fun c hc => eM' c hc ▸ hM' ⟨c, hc⟩, fun c hc => eU c hc ▸ hU ⟨c, hc⟩⟩
  rw [hV c (by omega) j hj]
  exact congrArg (fun v : Fq => bitAt v.val j) (nth_fun (n := 5 * 256) V hc).symm

attribute [local irreducible] factor wireL slotX bitVal bitAt dL withBit
def slotVal (A : Mat) (δ : Draw) (d : ℕ → Fq) (c : ℕ) : Fq :=
  if c < 1280 then nth δ.1 c else nth (δ.x A) (c - 1280) - d (c - 1280)
/-- The bits that write `δ` under the opened value `d`. Slots that are not kept keep their bits `β`. -/
def newBit (A : Mat) (β : ℕ → Fq) (slot : ℕ → ℕ) (δ : Draw) (d : ℕ → Fq) (i : ℕ) : Fq :=
  if i < 65090 then setAt 2816 slot (fun c => bitAt (slotVal A δ d c).val (i % 23)) (fun _ => β i) (i / 23)
  else if i < 84290 then bitAt (δ.M ((i - 65090) / 15)) ((i - 65090) % 15)
  else if i < 104258 then bitAt (δ.M' ((i - 84290) / 13)) ((i - 84290) % 13)
  else bitAt (δ.U ((i - 104258) / 4)) ((i - 104258) % 4)
theorem newBit_kept (hs : places 2830 2816 P = some slot) {c j : ℕ} (hc : c < 2816) (hj : j < 23) :
    newBit A β slot δ d (23 * slot c + j) = bitAt (slotVal A δ d c).val j := by
  have := ((places_spec hs).1 c hc).1
  rw [newBit, if_pos (by omega), show (23 * slot c + j) / 23 = slot c by omega, setAt_place hs _ _ hc,
    show (23 * slot c + j) % 23 = j by omega]
theorem newBit_other {i : ℕ} (hi : i < 65090) (hn : ¬ ∃ c < 2816, slot c = i / 23) : newBit A β slot δ d i = β i := by
  rw [newBit, if_pos hi, setAt_other _ _ hn]
theorem newBit_m {c j : ℕ} (hc : c < 1280) (hj : j < 15) : newBit A β slot δ d (65090 + 15 * c + j) = bitAt (δ.M c) j := by
  rw [newBit, if_neg (by omega), if_pos (by omega), show (65090 + 15 * c + j - 65090) / 15 = c by omega,
    show (65090 + 15 * c + j - 65090) % 15 = j by omega]
theorem newBit_m' {c j : ℕ} (hc : c < 1536) (hj : j < 13) : newBit A β slot δ d (84290 + 13 * c + j) = bitAt (δ.M' c) j := by
  rw [newBit, if_neg (by omega), if_neg (by omega), if_pos (by omega), show (84290 + 13 * c + j - 84290) / 13 = c by omega,
    show (84290 + 13 * c + j - 84290) % 13 = j by omega]
theorem newBit_u {c j : ℕ} (hj : j < 4) : newBit A β slot δ d (104258 + 4 * c + j) = bitAt (δ.U c) j := by
  rw [newBit, if_neg (by omega), if_neg (by omega), if_neg (by omega), show (104258 + 4 * c + j - 104258) / 4 = c by omega,
    show (104258 + 4 * c + j - 104258) % 4 = j by omega]
theorem bit_cases (slot : ℕ → ℕ) {i : ℕ} (hi : i < 110402) : (∃ c < 2816, ∃ j < 23, i = 23 * slot c + j) ∨
    (i < 65090 ∧ ¬ ∃ c < 2816, slot c = i / 23) ∨ (∃ c < 1280, ∃ j < 15, i = 65090 + 15 * c + j) ∨
    (∃ c < 1536, ∃ j < 13, i = 84290 + 13 * c + j) ∨ ∃ c < 1536, ∃ j < 4, i = 104258 + 4 * c + j := by
  by_cases h1 : i < 65090
  · rcases place_cases 2816 slot (i / 23) with ⟨c, hc, e⟩ | hn
    exacts [.inl ⟨c, hc, i % 23, by omega, by omega⟩, .inr (.inl ⟨h1, hn⟩)]
  by_cases h2 : i < 84290
  · exact .inr (.inr (.inl ⟨(i - 65090) / 15, by omega, (i - 65090) % 15, by omega, by omega⟩))
  by_cases h3 : i < 104258
  · exact .inr (.inr (.inr (.inl ⟨(i - 84290) / 13, by omega, (i - 84290) % 13, by omega, by omega⟩)))
  exact .inr (.inr (.inr (.inr ⟨(i - 104258) / 4, by omega, (i - 104258) % 4, by omega, by omega⟩)))
theorem isBit_newBit (hs : places 2830 2816 P = some slot) (hβ : ∀ i < 110402, IsBit (β i)) {i : ℕ} (hi : i < 110402) :
    IsBit (newBit A β slot δ d i) := by
  rcases bit_cases slot hi with ⟨c, hc, j, hj, rfl⟩ | ⟨h, hn⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [newBit_kept hs hc hj]; exact isBit_bitAt _ _
  · rw [newBit_other h hn]; exact hβ i hi
  · rw [newBit_m hc hj]; exact isBit_bitAt _ _
  · rw [newBit_m' hc hj]; exact isBit_bitAt _ _
  · rw [newBit_u hj]; exact isBit_bitAt _ _
theorem encodes_new (hs : places 2830 2816 P = some slot) (hb : ∀ i < 110402, β' i = newBit A β slot δ d i) :
    Encodes β' slot δ fun c => nth (δ.x A) c - d c := by
  have hk (c j : ℕ) (hc : c < 2816) (hj : j < 23) : β' (23 * slot c + j) = bitAt (slotVal A δ d c).val j := by
    have := ((places_spec hs).1 c hc).1
    rw [hb _ (by omega), newBit_kept hs hc hj]
  refine ⟨fun c hc j hj => ?_, fun c hc j hj => ?_, fun c hc j hj => ?_, fun c hc j hj => ?_, fun c hc j hj => ?_⟩
  · rw [hk c j (by omega) hj, slotVal, if_pos hc]
  · rw [hk _ j (by omega) hj, slotVal, if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [hb _ (by omega), newBit_m hc hj]
  · rw [hb _ (by omega), newBit_m' hc hj]
  · rw [hb _ (by omega), newBit_u hj]
theorem Encodes.newBit_eq (e : Encodes β slot δ R) (hs : places 2830 2816 P = some slot) {i : ℕ} (hi : i < 110402) :
    newBit A β slot δ (dL A β slot) i = β i := by
  rcases bit_cases slot hi with ⟨c, hc, j, hj, rfl⟩ | ⟨h, hn⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [newBit_kept hs hc hj, slotVal]
    split_ifs with h
    · exact (e.xi c h j hj).symm
    · obtain ⟨c, rfl⟩ : ∃ c', c = 1280 + c' := ⟨c - 1280, by omega⟩
      rw [Nat.add_sub_cancel_left, e.d_eq (by omega), sub_sub_cancel, e.r c (by omega) j hj]
  · exact newBit_other h hn
  · rw [newBit_m hc hj, e.m c hc j hj]
  · rw [newBit_m' hc hj, e.m' c hc j hj]
  · rw [newBit_u hj, e.u c hc j hj]
theorem newBit_congr (hs : places 2830 2816 P = some slot) (hd : ∀ c < 1536, d' c = d c) {i : ℕ} (hi : i < 110402)
    (hb : i < 65090 → (¬ ∃ c < 2816, slot c = i / 23) → β' i = β i) : newBit A β' slot δ d' i = newBit A β slot δ d i := by
  rcases bit_cases slot hi with ⟨c, hc, j, hj, rfl⟩ | ⟨h, hn⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩ | ⟨c, hc, j, hj, rfl⟩
  · rw [newBit_kept hs hc hj, newBit_kept hs hc hj, slotVal, slotVal]
    split_ifs
    · rfl
    · rw [hd _ (by omega)]
  · rw [newBit_other h hn, newBit_other h hn, hb h hn]
  · rw [newBit_m hc hj, newBit_m hc hj]
  · rw [newBit_m' hc hj, newBit_m' hc hj]
  · rw [newBit_u hj, newBit_u hj]

attribute [local irreducible] newBit
def newA (A : Mat) (s : Seg) (h : Shape) (δ : Draw) : ℕ → Fq := setAt 110402 h.p (fun i => withBit (s.a (h.p i))
  (newBit A (s.bit h.p) h.slot δ (dL A (s.bit h.p) h.slot) i)) s.a
def redrawn (A : Mat) (s : Seg) (h : Shape) (δ : Draw) : Seg := moved A s h (newA A s h δ)
variable {s s' : Seg} {h h' : Shape}
theorem Fits.a_ne (hf : Fits s h) {i : ℕ} (hi : i < 110402) : s.a (h.p i) * s.a (h.p i) ≠ 0 := ((places_spec hf.bits).1 i hi).2
theorem Fits.isBit (hf : Fits s h) (i : ℕ) (hi : i < 110402) : IsBit (s.bit h.p i) := isBit_bitVal (hf.a_ne hi)
theorem Fits.unique (hf : Fits s h) (hf' : Fits s h') : h = h' := by
  obtain ⟨p, slot⟩ := h; obtain ⟨r, slot'⟩ := h'
  obtain rfl : p = r := Option.some.inj (hf.bits.symm.trans hf'.bits)
  obtain rfl : slot = slot' := Option.some.inj (hf.slots.symm.trans hf'.slots)
  rfl
theorem redrawn_bit (hf : Fits s h) (i : ℕ) (hi : i < 110402) : (redrawn A s h δ).bit h.p i =
    newBit A (s.bit h.p) h.slot δ (dL A (s.bit h.p) h.slot) i :=
  (congrArg bitVal (setAt_place hf.bits _ _ hi)).trans (bitVal_withBit (hf.a_ne hi) (isBit_newBit hf.slots hf.isBit hi))
theorem redrawn_encodes (hf : Fits s h) : Encodes ((redrawn A s h δ).bit h.p) h.slot δ
    fun c => nth (δ.x A) c - dL A (s.bit h.p) h.slot c := encodes_new hf.slots (redrawn_bit hf)
theorem redrawn_allowed (hf : Fits s h) : Allowed A s (redrawn A s h δ) h := by
  have e := redrawn_encodes (A := A) (δ := δ) hf
  refine ⟨fun j => ?_, fun k hk hn => slotX_congr fun j hj => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · show newA A s h δ j * newA A s h δ j = _
    rcases place_cases 110402 h.p j with ⟨i, hi, rfl⟩ | hn
    · rw [newA, setAt_place hf.bits _ _ hi, withBit_sq _ (isBit_newBit hf.slots hf.isBit hi)]
    · rw [newA, setAt_other _ _ hn]
  · rw [redrawn_bit hf _ (by omega), newBit_other (by omega) (by rwa [show (23 * k + j) / 23 = k by omega])]
  · by_cases h1 : c < 1280
    · exact (slotX_iff (val_lt _) (e.xi c h1)).2 (ZMod.val_lt _)
    · obtain ⟨c, rfl⟩ : ∃ c', c = 1280 + c' := ⟨c - 1280, by omega⟩
      exact (slotX_iff (val_lt _) (e.r c (by omega))).2 (ZMod.val_lt _)
  · rw [e.d_eq hc, sub_sub_cancel]
theorem redrawn_fits (hf : Fits s h) : Fits (redrawn A s h δ) h := moved_fits hf (redrawn_allowed hf)
theorem redrawn_ready (hf : Fits s h) :
    readyL A ((redrawn A s h δ).bit h.p) h.slot = δ.ready A (readyL A (s.bit h.p) h.slot).d :=
  (redrawn_encodes hf).ready_eq.trans (congrArg (δ.ready A) (funext fun c => (redrawn_allowed hf).opened c c.2))
theorem redrawn_redrawn (hf : Fits s h) : redrawn A (redrawn A s h δ) h δ' = redrawn A s h δ' := by
  have ea : newA A (redrawn A s h δ) h δ' = newA A s h δ' := funext fun j => by
    rcases place_cases 110402 h.p j with ⟨i, hi, rfl⟩ | hn
    · have e0 : (redrawn A s h δ).a (h.p i) = _ := setAt_place hf.bits _ _ hi
      rw [newA, newA, setAt_place hf.bits _ _ hi, setAt_place hf.bits _ _ hi, e0,
        withBit_withBit _ (isBit_newBit hf.slots hf.isBit hi),
        newBit_congr hf.slots (redrawn_allowed hf).opened hi fun h1 hn => by rw [redrawn_bit hf i hi, newBit_other h1 hn]]
    · rw [newA, newA, setAt_other _ _ hn, setAt_other _ _ hn]; exact setAt_other _ _ hn
  show moved A (redrawn A s h δ) h (newA A (redrawn A s h δ) h δ') = _
  rw [ea]
  exact moved_moved hf (redrawn_allowed hf)
theorem exists_redrawn (hf : Fits s h) : ∃ δ, redrawn A s h δ = s := by
  obtain ⟨δ, R, e⟩ := exists_encodes (slot := h.slot) hf.isBit fun c hc => ⟨((places_spec hf.slots).1 c hc).1, hf.kept hc⟩
  have ea : newA A s h δ = s.a := funext fun j => by
    rcases place_cases 110402 h.p j with ⟨i, hi, rfl⟩ | hn
    · rw [newA, setAt_place hf.bits _ _ hi]
      exact (congrArg _ (e.newBit_eq hf.slots hi)).trans (withBit_bitVal (hf.a_ne hi))
    · exact setAt_other _ _ hn
  exact ⟨δ, by rw [redrawn, ea, moved_self hf]⟩
theorem Agree.redrawn (e : Agree s s') (hf : Fits s h) : Agree (redrawn A s h δ) (redrawn A s' h δ) := by
  refine e.moved hf fun j hj => ?_
  rcases place_cases 110402 h.p j with ⟨i, hi, rfl⟩ | hn
  · rw [newA, newA, setAt_place hf.bits _ _ hi, setAt_place hf.bits _ _ hi, e.a _ hj, e.bit hf]
  · rw [newA, newA, setAt_other _ _ hn, setAt_other _ _ hn, e.a j hj]

instance : Nonempty Shape := ⟨⟨0, 0⟩⟩
def shapeOf (τ : Tape Fq) : Shape := epsilon (Fits (seg τ))
/-- The tape with the openings of `τ` and the hidden values `δ`. -/
def redraw (A : Mat) (τ : Tape Fq) (δ : Draw) : Tape Fq := tapeOf (redrawn A (seg τ) (shapeOf τ) δ)
attribute [local irreducible] redrawn seg tapeOf openL readyL prepare
theorem prepares : Prepares := fun A => by
  have hs (τ : Tape Fq) (g : ∃ h, Fits (seg τ) h) : Fits (seg τ) (shapeOf τ) := epsilon_spec g
  have hfit (τ δ) (g : ∃ h, Fits (seg τ) h) : Fits (seg (redraw A τ δ)) (shapeOf τ) :=
    (agree_seg _).fits (redrawn_fits (hs τ g))
  have hshape (τ δ) (g : ∃ h, Fits (seg τ) h) : shapeOf (redraw A τ δ) = shapeOf τ :=
    (hs _ ⟨_, hfit τ δ g⟩).unique (hfit τ δ g)
  obtain ⟨Φ, hΦ⟩ := exists_swap (fun τ => ∃ h, Fits (seg τ) h) (redraw A) (fun τ δ g => ⟨_, hfit τ δ g⟩)
    (fun τ δ δ' g => by
      rw [redraw, hshape τ δ g, redraw, ← ((agree_seg _).redrawn (redrawn_fits (hs τ g))).tape, redrawn_redrawn (hs τ g)]
      rfl)
    (fun τ g => by
      obtain ⟨δ, e⟩ := exists_redrawn (A := A) (hs τ g)
      exact ⟨δ, by rw [redraw, e, tapeOf_seg]⟩)
    (fun τ δ δ' g e => by
      have e1 := redrawn_encodes (A := A) (δ := δ) (hs τ g)
      have e2 := redrawn_encodes (A := A) (δ := δ') (hs τ g)
      rw [(agree_seg _).bit (redrawn_fits (hs τ g))] at e1 e2
      unfold redraw at e
      rw [e] at e1
      exact e1.unique e2)
  refine ⟨Φ, fun τ δ => ?_⟩
  rw [hΦ]
  split_ifs with g
  · have ag := agree_seg (redrawn A (seg τ) (shapeOf τ) δ)
    have hr := redrawn_fits (A := A) (δ := δ) (hs τ g)
    rw [prepare_run A (hfit τ δ g), prepare_run A (hs τ g), redraw, ← ag.opens hr, ← ag.bit hr, redrawn_ready (hs τ g)]
    refine Prod.ext ?_ rfl
    unfold redrawn
    exact moved_open (hs τ g) (by have := redrawn_allowed (A := A) (δ := δ) (hs τ g); unfold redrawn at this; exact this)
  · exact Prod.ext rfl (by rw [prepare_void A g]; rfl)
end Gyre.Band.Circuit
