import Gyre.Circuit.Proof.Swap
/-! # The hidden values of a prepared attempt are a fresh draw -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
attribute [local irreducible] List.range places setAt factor wireL slotX gauge bitVal tritVal bitAt tritAt dL newBit newTrit
  withBit withTrit

def newA (A : Mat) (s : Seg) (h : Shape) (δ : Draw) : ℕ → Fq := setAt 80450 h.p (fun i => withBit (s.a (h.p i))
  (newBit A (s.bit h.p) h.slot δ (dL A (s.bit h.p) (s.trit h.p') h.slot) i)) s.a
def newT (s : Seg) (h : Shape) (δ : Draw) : ℕ → Fq := setAt 5632 h.p' (fun i => withTrit (s.t (h.p' i)) (newTrit δ i)) s.t
/-- The parts of the tape with the openings of `s` and the hidden values `δ`. -/
def redrawn (A : Mat) (s : Seg) (h : Shape) (δ : Draw) : Seg := moved A s h (newA A s h δ) (newT s h δ)

variable {A : Mat} {s s' : Seg} {h h' : Shape} {δ δ' : Draw}
theorem Fits.a_ne (hf : Fits s h) {i : ℕ} (hi : i < 80450) : s.a (h.p i) * s.a (h.p i) ≠ 0 := ((places_spec hf.bits).1 i hi).2
theorem Fits.t_ne (hf : Fits s h) {i : ℕ} (hi : i < 5632) : s.t (h.p' i) * (s.t (h.p' i) * s.t (h.p' i)) ≠ 0 :=
  ((places_spec hf.trits).1 i hi).2
theorem Fits.isBit (hf : Fits s h) (i : ℕ) (hi : i < 80450) : IsBit (s.bit h.p i) := isBit_bitVal (hf.a_ne hi)
theorem Fits.unique (hf : Fits s h) (hf' : Fits s h') : h = h' := by
  obtain ⟨p, p', slot⟩ := h; obtain ⟨r, r', slot'⟩ := h'
  obtain rfl : p = r := Option.some.inj (hf.bits.symm.trans hf'.bits)
  obtain rfl : p' = r' := Option.some.inj (hf.trits.symm.trans hf'.trits)
  obtain rfl : slot = slot' := Option.some.inj (hf.slots.symm.trans hf'.slots)
  rfl
theorem isTrit_newTrit (δ : Draw) (i : ℕ) : IsTrit (newTrit δ i) := by unfold newTrit; exact isTrit_tritAt _ _
theorem redrawn_bit (hf : Fits s h) (i : ℕ) (hi : i < 80450) : (redrawn A s h δ).bit h.p i =
    newBit A (s.bit h.p) h.slot δ (dL A (s.bit h.p) (s.trit h.p') h.slot) i :=
  (congrArg bitVal (setAt_place hf.bits _ _ hi)).trans (bitVal_withBit (hf.a_ne hi) (isBit_newBit hf.slots hf.isBit hi))
theorem redrawn_trit (hf : Fits s h) (i : ℕ) (hi : i < 5632) : (redrawn A s h δ).trit h.p' i = newTrit δ i :=
  (congrArg tritVal (setAt_place hf.trits _ _ hi)).trans (tritVal_withTrit (hf.t_ne hi) (isTrit_newTrit δ i))
theorem redrawn_encodes (hf : Fits s h) : Encodes ((redrawn A s h δ).bit h.p) ((redrawn A s h δ).trit h.p') h.slot δ
    fun c => nth (δ.x A) c - dL A (s.bit h.p) (s.trit h.p') h.slot c :=
  encodes_new hf.slots (redrawn_bit hf) (redrawn_trit hf)
theorem redrawn_allowed (hf : Fits s h) : Allowed A s (redrawn A s h δ) h := by
  have e := redrawn_encodes (A := A) (δ := δ) hf
  refine ⟨fun j => ?_, fun j => ?_, fun k hk hn => slotX_congr fun j hj => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · show newA A s h δ j * newA A s h δ j = _
    rcases place_cases 80450 h.p j with ⟨i, hi, rfl⟩ | hn
    · rw [newA, setAt_place hf.bits _ _ hi, withBit_sq _ (isBit_newBit hf.slots hf.isBit hi)]
    · rw [newA, setAt_other _ _ hn]
  · show newT s h δ j * (newT s h δ j * newT s h δ j) = _
    rcases place_cases 5632 h.p' j with ⟨i, hi, rfl⟩ | hn
    · rw [newT, setAt_place hf.trits _ _ hi, withTrit_cube (hf.t_ne hi)]
    · rw [newT, setAt_other _ _ hn]
  · rw [redrawn_bit hf _ (by omega), newBit_other (by omega) (by rwa [show (23 * k + j) / 23 = k by omega])]
  · by_cases h1 : c < 1280
    · exact (slotX_iff (val_lt _) (e.xi c h1)).2 (ZMod.val_lt _)
    · obtain ⟨c, rfl⟩ : ∃ c', c = 1280 + c' := ⟨c - 1280, by omega⟩
      exact (slotX_iff (val_lt _) (e.r c (by omega))).2 (ZMod.val_lt _)
  · rw [e.d_eq hc, sub_sub_cancel]
theorem redrawn_fits (hf : Fits s h) : Fits (redrawn A s h δ) h := moved_fits hf (redrawn_allowed hf)
theorem redrawn_ready (hf : Fits s h) : readyL A ((redrawn A s h δ).bit h.p) ((redrawn A s h δ).trit h.p') h.slot =
    δ.ready A (readyL A (s.bit h.p) (s.trit h.p') h.slot).d :=
  (redrawn_encodes hf).ready_eq.trans (congrArg (δ.ready A) (funext fun c => (redrawn_allowed hf).opened c c.2))
theorem redrawn_redrawn (hf : Fits s h) : redrawn A (redrawn A s h δ) h δ' = redrawn A s h δ' := by
  have ea : newA A (redrawn A s h δ) h δ' = newA A s h δ' := funext fun j => by
    rcases place_cases 80450 h.p j with ⟨i, hi, rfl⟩ | hn
    · have e0 : (redrawn A s h δ).a (h.p i) = _ := setAt_place hf.bits _ _ hi
      rw [newA, newA, setAt_place hf.bits _ _ hi, setAt_place hf.bits _ _ hi, e0,
        withBit_withBit _ (isBit_newBit hf.slots hf.isBit hi),
        newBit_congr hf.slots (redrawn_allowed hf).opened hi fun h1 hn => by rw [redrawn_bit hf i hi, newBit_other h1 hn]]
    · rw [newA, newA, setAt_other _ _ hn, setAt_other _ _ hn]; exact setAt_other _ _ hn
  have et : newT (redrawn A s h δ) h δ' = newT s h δ' := funext fun j => by
    rcases place_cases 5632 h.p' j with ⟨i, hi, rfl⟩ | hn
    · have e0 : (redrawn A s h δ).t (h.p' i) = _ := setAt_place hf.trits _ _ hi
      rw [newT, newT, setAt_place hf.trits _ _ hi, setAt_place hf.trits _ _ hi, e0, withTrit_withTrit (hf.t_ne hi)]
    · rw [newT, newT, setAt_other _ _ hn, setAt_other _ _ hn]; exact setAt_other _ _ hn
  show moved A (redrawn A s h δ) h (newA A (redrawn A s h δ) h δ') (newT (redrawn A s h δ) h δ') = _
  rw [ea, et]
  exact moved_moved hf (redrawn_allowed hf)
theorem exists_redrawn (hf : Fits s h) : ∃ δ, redrawn A s h δ = s := by
  obtain ⟨δ, R, e⟩ := exists_encodes (slot := h.slot) hf.isBit (fun i hi => isTrit_tritVal (hf.t_ne hi))
    fun c hc => ⟨((places_spec hf.slots).1 c hc).1, hf.kept hc⟩
  have ea : newA A s h δ = s.a := funext fun j => by
    rcases place_cases 80450 h.p j with ⟨i, hi, rfl⟩ | hn
    · rw [newA, setAt_place hf.bits _ _ hi]
      exact (congrArg _ (e.newBit_eq hf.slots hi)).trans (withBit_bitVal (hf.a_ne hi))
    · exact setAt_other _ _ hn
  have et : newT s h δ = s.t := funext fun j => by
    rcases place_cases 5632 h.p' j with ⟨i, hi, rfl⟩ | hn
    · rw [newT, setAt_place hf.trits _ _ hi, e.newTrit_eq hi, withTrit_tritVal (hf.t_ne hi)]
    · exact setAt_other _ _ hn
  exact ⟨δ, by rw [redrawn, ea, et, moved_self hf]⟩
theorem Agree.redrawn (e : Agree s s') (hf : Fits s h) : Agree (redrawn A s h δ) (redrawn A s' h δ) := by
  refine e.moved hf (fun j hj => ?_) fun j hj => ?_
  · rcases place_cases 80450 h.p j with ⟨i, hi, rfl⟩ | hn
    · rw [newA, newA, setAt_place hf.bits _ _ hi, setAt_place hf.bits _ _ hi, e.a _ hj, e.bit hf, e.trit hf]
    · rw [newA, newA, setAt_other _ _ hn, setAt_other _ _ hn, e.a j hj]
  · rcases place_cases 5632 h.p' j with ⟨i, hi, rfl⟩ | hn
    · rw [newT, newT, setAt_place hf.trits _ _ hi, setAt_place hf.trits _ _ hi, e.t _ hj]
    · rw [newT, newT, setAt_other _ _ hn, setAt_other _ _ hn, e.t j hj]

instance : Nonempty Shape := ⟨⟨0, 0, 0⟩⟩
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
      rw [(agree_seg _).bit (redrawn_fits (hs τ g)), (agree_seg _).trit (redrawn_fits (hs τ g))] at e1 e2
      unfold redraw at e
      rw [e] at e1
      exact e1.unique e2)
  refine ⟨Φ, fun τ δ => ?_⟩
  rw [hΦ]
  split_ifs with g
  · have ag := agree_seg (redrawn A (seg τ) (shapeOf τ) δ)
    have hr := redrawn_fits (A := A) (δ := δ) (hs τ g)
    rw [prepare_run A (hfit τ δ g), prepare_run A (hs τ g), redraw, ← ag.opens hr, ← ag.bit hr, ← ag.trit hr,
      redrawn_ready (hs τ g)]
    refine Prod.ext ?_ rfl
    unfold redrawn
    exact moved_open (hs τ g) (by have := redrawn_allowed (A := A) (δ := δ) (hs τ g); unfold redrawn at this; exact this)
  · exact Prod.ext rfl (by rw [prepare_void A g]; rfl)
end Gyre.Circuit
