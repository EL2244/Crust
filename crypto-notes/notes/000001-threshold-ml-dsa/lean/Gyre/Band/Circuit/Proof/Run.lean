import Gyre.Band.Circuit.Statement
import Gyre.Circuit.Proof.Moved
/-! # The run of `prepare` in the clear, and new bits under the old openings -/
noncomputable section
namespace Gyre.Band.Circuit
open Common Classical Finset
open Gyre.Circuit hiding Seg seg Fits Shape Ready Tape Draw prepare xL uL bL dL wireL readyL first second third openL moved Allowed
  Agree tapeOf prepareOn

/-- The four parts of a tape. -/
structure Seg where (a sc ls l : ℕ → Fq)
def seg (τ : Tape Fq) : Seg := ⟨nth τ, fun i => nth τ (110405 + i), fun i => nth τ (113235 + i), fun i => nth τ (118895 + i)⟩
/-- The places of the bits and of the kept slots. -/
structure Shape where (p slot : ℕ → ℕ)
def Seg.bit (s : Seg) (p : ℕ → ℕ) (i : ℕ) : Fq := bitVal (s.a (p i))
structure Fits (s : Seg) (h : Shape) : Prop where
  bits : places 110405 110402 (fun i => s.a i * s.a i ≠ 0) = some h.p
  slots : places 2830 2816 (fun k => ¬ IsSquare (s.sc k ^ 2 * slotX (s.bit h.p) k)) = some h.slot

section Logic
variable (A : Mat) (β : ℕ → Fq) (slot : ℕ → ℕ)
def xL : Vec 6 Fq := fun c => 16 • (matAct A (fun c : Fin (5 * 256) => number β (23 * slot c + 3) 20 - const 523776) c +
  const 261880) + number β (104258 + 4 * c) 4
def uL (i c : ℕ) : Fq := β (104258 + 4 * c + i)
def dL (c : ℕ) : Fq := nth (xL A β slot) c - number (Gyre.Circuit.bL β slot · c) 0 23
def wireL (g c : ℕ) : Fq := wire (dL A β slot c) (uL β · c) (Gyre.Circuit.bL β slot · c) g
def readyL : Ready Fq := ⟨fun c => number β (23 * slot c) 23, fun c => number β (65090 + 15 * c) 15,
  fun c => number β (84290 + 13 * c) 13, xL A β slot,
  fun c => digit (dL A β slot c) (uL β · c) (Gyre.Circuit.bL β slot · c), fun c => dL A β slot c⟩
end Logic
def first (s : Seg) (i : ℕ) : Fq := s.a i * s.a i
def second (s : Seg) (β : ℕ → Fq) (i : ℕ) : Fq := s.sc (i / 2) * factor β i - s.ls i
def third (s : Seg) (β : ℕ → Fq) (k : ℕ) : Fq := s.sc k ^ 2 * slotX β k
def openL (A : Mat) (s : Seg) (h : Shape) : List (List Fq) :=
  (List.range 110405).map (first s) :: (List.range 5660).map (second s (s.bit h.p)) ::
    (List.range 2830).map (third s (s.bit h.p)) :: lateOpenings (wireL A (s.bit h.p) h.slot) s.l (dL A (s.bit h.p) h.slot)
theorem gate_first (s : Seg) (i : ℕ) : gate (s.a i, s.a i, 0) = first s i := sub_zero _
theorem bits_first {s : Seg} {o₁ : ℕ → Fq} (h : ∀ i < 110405, o₁ i = first s i) : bitsOf 110405 110402 s.a o₁ =
    (places 110405 110402 fun i => s.a i * s.a i ≠ 0).map s.bit := bitsOf_eq (by norm_num) h
theorem gate_third {s : Seg} {o₂ β : ℕ → Fq} (h₂ : ∀ i < 5660, o₂ i = second s β i) (k : ℕ) (hk : k < 2830) :
    gate (held (o₂ (2 * k)) (s.ls (2 * k)), held (o₂ (2 * k + 1)) (s.ls (2 * k + 1)), 0) = third s β k := by
  rw [h₂ _ (by omega), h₂ _ (by omega), second, second, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  simp only [gate, held, third, slotX, smul_eq_mul]; ring

/-- `prepare` on the four parts of a tape. -/
def prepareOn (A : Mat) (a scales ls l : ℕ → Fq) : Circ Fq (Option (Ready Fq)) := do
  let o₁ ← opens 110405 fun i => (a i, a i, 0)
  orVoid (bitsOf 110405 110402 a o₁) fun bit => do
  let o₂ ← opens 5660 fun i => (scales (i / 2), factor bit i, ls i)
  let o₃ ← opens 2830 fun s => (held (o₂ (2 * s)) (ls (2 * s)), held (o₂ (2 * s + 1)) (ls (2 * s + 1)), 0)
  orVoid (places 2830 2816 fun s => ¬ IsSquare (o₃ s)) fun slot => do
  let y : Vec 5 Fq := fun c => number bit (23 * slot c + 3) 20 - const 523776
  let x : Vec 6 Fq := fun c => 16 • (matAct A y c + const 261880) + number bit (104258 + 4 * c) 4
  let (e, d) ← rounding l (nth x) (fun i c => bit (104258 + 4 * c + i)) fun i c => bit (23 * slot (1280 + c) + i)
  pure (some ⟨fun c => number bit (23 * slot c) 23, fun c => number bit (65090 + 15 * c) 15,
    fun c => number bit (84290 + 13 * c) 13, x, fun c => e c, fun c => d c⟩)
section
attribute [local irreducible] List.range places bitsOf opens orVoid rounding
theorem prepare_on (A : Mat) (τ : Tape Fq) : prepare A τ = prepareOn A (seg τ).a (seg τ).sc (seg τ).ls (seg τ).l :=
  show prepare A τ = prepareOn A (nth τ) (fun i => nth τ (110405 + i)) (fun i => nth τ (113235 + i))
    (fun i => nth τ (118895 + i)) from rfl
theorem prepareOn_run (A : Mat) {s : Seg} {h : Shape} (hf : Fits s h) :
    (prepareOn A s.a s.sc s.ls s.l).run = (openL A s h, some (readyL A (s.bit h.p) h.slot)) := by
  suffices H : Gives (prepareOn A s.a s.sc s.ls s.l) (openL A s h) (· = some (readyL A (s.bit h.p) h.slot)) from
    Prod.ext H.1 H.2
  unfold prepareOn openL
  refine gives_opens _ (fun i _ => gate_first s i) fun o₁ h₁ => ?_
  refine gives_orVoid ((bits_first h₁).trans (congrArg _ hf.bits)) ?_
  refine gives_opens (second s (s.bit h.p)) (fun _ _ => rfl) fun o₂ h₂ => ?_
  refine gives_opens _ (gate_third h₂) fun o₃ h₃ => ?_
  refine gives_orVoid ((places_congr fun k hk => by rw [h₃ k hk]; rfl).trans hf.slots) ?_
  generalize s.bit h.p = β
  refine gives_bind (rounding_run s.l (nth (xL A β h.slot)) (uL β) (Gyre.Circuit.bL β h.slot) (dL A β h.slot) rfl) ?_
  rintro ⟨e, d⟩ ⟨he, hd⟩
  have he' : (fun c : Fin (6 * 256) => e c) = fun c : Fin (6 * 256) =>
    digit (dL A β h.slot c) (uL β · c) (Gyre.Circuit.bL β h.slot · c) := funext fun c => he c c.2
  have hd' : (fun c : Fin (6 * 256) => d c) = fun c : Fin (6 * 256) => dL A β h.slot c := funext fun c => hd c c.2
  refine ⟨rfl, ?_⟩
  show some (Ready.mk _ _ _ (xL A β h.slot) (fun c : Fin (6 * 256) => e c) fun c : Fin (6 * 256) => d c) = _
  rw [he', hd']
  rfl
theorem prepareOn_void (A : Mat) {s : Seg} (hf : ¬ ∃ h, Fits s h) : (prepareOn A s.a s.sc s.ls s.l).run.2 = none := by
  unfold prepareOn
  refine void_opens _ (fun i _ => gate_first s i) fun o₁ h₁ => void_orVoid fun β e₁ => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ((bits_first h₁).symm.trans e₁)
  refine void_opens (second s (s.bit p)) (fun _ _ => rfl) fun o₂ h₂ => ?_
  refine void_opens _ (gate_third h₂) fun o₃ h₃ => void_orVoid fun slot e₃ => ?_
  exact absurd ⟨⟨p, slot⟩, hp, (places_congr fun k hk => by rw [h₃ k hk]; rfl).trans e₃⟩ hf
theorem prepare_run (A : Mat) {τ : Tape Fq} {h : Shape} (hf : Fits (seg τ) h) :
    (prepare A τ).run = (openL A (seg τ) h, some (readyL A ((seg τ).bit h.p) h.slot)) := by
  rw [prepare_on, prepareOn_run A hf]
theorem prepare_void (A : Mat) {τ : Tape Fq} (hf : ¬ ∃ h, Fits (seg τ) h) : (prepare A τ).run.2 = none := by
  rw [prepare_on, prepareOn_void A hf]
end

attribute [local irreducible] List.range places setAt factor wireL slotX Gyre.Circuit.gauge bitVal
/-- The parts of a tape with new values `a'`, and with the masks and scales that keep all openings. -/
def moved (A : Mat) (s : Seg) (h : Shape) (a' : ℕ → Fq) : Seg :=
  let β := s.bit h.p
  let β' i := bitVal (a' (h.p i))
  let sc' := setAt 2816 h.slot
    (fun c => s.sc (h.slot c) * Gyre.Circuit.gauge (slotX β (h.slot c)) / Gyre.Circuit.gauge (slotX β' (h.slot c))) s.sc
  ⟨a', sc', fun i => s.ls i + sc' (i / 2) * factor β' i - s.sc (i / 2) * factor β i,
    fun j => s.l j + wireL A β' h.slot (j / 1536) (j % 1536) - wireL A β h.slot (j / 1536) (j % 1536)⟩
structure Allowed (A : Mat) (s s' : Seg) (h : Shape) : Prop where
  square : ∀ i, s'.a i * s'.a i = s.a i * s.a i
  other : ∀ k < 2830, (¬ ∃ c < 2816, h.slot c = k) → slotX (s'.bit h.p) k = slotX (s.bit h.p) k
  kept : ∀ c < 2816, ¬ IsSquare (slotX (s'.bit h.p) (h.slot c))
  opened : ∀ c < 1536, dL A (s'.bit h.p) h.slot c = dL A (s.bit h.p) h.slot c

variable {A : Mat} {s s' : Seg} {h : Shape} {a' a'' : ℕ → Fq}
theorem Fits.kept (hf : Fits s h) {c : ℕ} (hc : c < 2816) : ¬ IsSquare (slotX (s.bit h.p) (h.slot c)) :=
  not_isSquare_of_test ((places_spec hf.slots).1 c hc).2
theorem moved_third (hf : Fits s h) (ha : Allowed A s (moved A s h a') h) {k : ℕ} (hk : k < 2830) :
    third (moved A s h a') ((moved A s h a').bit h.p) k = third s (s.bit h.p) k := by
  unfold third
  rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
  · have e : (moved A s h a').sc (h.slot c) = _ := setAt_place hf.slots _ _ hc
    rw [e]
    exact rescale (hf.kept hc) (ha.kept c hc)
  · have e : (moved A s h a').sc k = _ := setAt_other _ _ hn
    rw [e, ha.other k hk hn]
theorem moved_fits (hf : Fits s h) (ha : Allowed A s (moved A s h a') h) : Fits (moved A s h a') h :=
  ⟨(places_congr fun i _ => by rw [ha.square]).trans hf.bits, (places_congr fun k hk => by
      have := moved_third hf ha hk
      unfold third at this
      rw [this]).trans hf.slots⟩
theorem moved_open (hf : Fits s h) (ha : Allowed A s (moved A s h a') h) : openL A (moved A s h a') h = openL A s h := by
  have e1 (i : ℕ) : first (moved A s h a') i = first s i := ha.square i
  have e2 (i : ℕ) : second (moved A s h a') ((moved A s h a').bit h.p) i = second s (s.bit h.p) i := by
    unfold second
    show (moved A s h a').sc (i / 2) * factor ((moved A s h a').bit h.p) i -
      (s.ls i + (moved A s h a').sc (i / 2) * factor ((moved A s h a').bit h.p) i - _) = _
    ring
  unfold openL
  rw [List.map_congr_left fun i _ => e1 i, List.map_congr_left fun i _ => e2 i,
    List.map_congr_left fun k hk => moved_third hf ha (List.mem_range.1 hk)]
  exact congrArg _ (congrArg _ (congrArg _ (late_shift _ _ _ _ _ ha.opened)))
theorem Seg.ext' {s s' : Seg} (h1 : ∀ i, s.a i = s'.a i) (h4 : ∀ i, s.sc i = s'.sc i) (h5 : ∀ i, s.ls i = s'.ls i)
    (h6 : ∀ i, s.l i = s'.l i) : s = s' := by
  cases s; cases s'
  simp only [Seg.mk.injEq]
  exact ⟨funext h1, funext h4, funext h5, funext h6⟩
theorem moved_moved (hf : Fits s h) (ha : Allowed A s (moved A s h a') h) :
    moved A (moved A s h a') h a'' = moved A s h a'' := by
  have e (k : ℕ) : (moved A (moved A s h a') h a'').sc k = (moved A s h a'').sc k := by
    rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
    · have e0 : (moved A s h a').sc (h.slot c) = _ := setAt_place hf.slots _ _ hc
      refine (setAt_place hf.slots _ _ hc).trans (Eq.trans ?_ (setAt_place hf.slots _ _ hc).symm)
      rw [e0]
      exact congrArg (· / _) (div_mul_cancel₀ _ (gauge_ne (ha.kept c hc)))
    · exact (setAt_other _ _ hn).trans ((setAt_other _ _ hn).trans (setAt_other _ _ hn).symm)
  refine Seg.ext' (fun _ => rfl) e (fun i => ?_) fun j => ?_
  · show s.ls i + (moved A s h a').sc (i / 2) * factor ((moved A s h a').bit h.p) i - s.sc (i / 2) * _ +
        (moved A (moved A s h a') h a'').sc (i / 2) * factor ((moved A s h a'').bit h.p) i -
        (moved A s h a').sc (i / 2) * factor ((moved A s h a').bit h.p) i =
      s.ls i + (moved A s h a'').sc (i / 2) * factor ((moved A s h a'').bit h.p) i - s.sc (i / 2) * _
    rw [e]; ring
  · show s.l j + wireL A ((moved A s h a').bit h.p) _ _ _ - _ + _ - wireL A ((moved A s h a').bit h.p) _ _ _ = s.l j + _ - _
    ring
theorem moved_self (hf : Fits s h) : moved A s h s.a = s := by
  have e (k : ℕ) : (moved A s h s.a).sc k = s.sc k := by
    rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
    · exact (setAt_place hf.slots _ _ hc).trans (mul_div_cancel_right₀ _ (gauge_ne (hf.kept hc)))
    · exact setAt_other _ _ hn
  refine Seg.ext' (fun _ => rfl) e (fun i => ?_) fun j => add_sub_cancel_right _ _
  show s.ls i + (moved A s h s.a).sc (i / 2) * factor (s.bit h.p) i - _ = _
  rw [e]; exact add_sub_cancel_right _ _

structure Agree (s s' : Seg) : Prop where
  a : ∀ i < 110405, s.a i = s'.a i
  sc : ∀ i < 2830, s.sc i = s'.sc i
  ls : ∀ i < 5660, s.ls i = s'.ls i
  l : ∀ i < 36864, s.l i = s'.l i
theorem Agree.bit (e : Agree s s') (hf : Fits s h) : s.bit h.p = s'.bit h.p :=
  funext fun i => congrArg bitVal (e.a _ (places_lt hf.bits (by norm_num) i))
theorem Agree.fits (e : Agree s s') (hf : Fits s h) : Fits s' h :=
  ⟨(places_congr fun i hi => by rw [e.a i hi]).trans hf.bits,
    (places_congr fun k hk => by rw [e.sc k hk, e.bit hf]).trans hf.slots⟩
theorem Agree.opens (e : Agree s s') (hf : Fits s h) : openL A s h = openL A s' h := by
  have e1 (i : ℕ) (hi : i < 110405) : first s i = first s' i := by rw [first, first, e.a i hi]
  have e2 (β) (i : ℕ) (hi : i < 5660) : second s β i = second s' β i := by rw [second, second, e.sc _ (by omega), e.ls i hi]
  have e3 (β) (k : ℕ) (hk : k < 2830) : third s β k = third s' β k := by rw [third, third, e.sc k hk]
  unfold openL lateOpenings
  rw [← e.bit hf, List.map_congr_left fun i hi => e1 i (List.mem_range.1 hi),
    List.map_congr_left fun i hi => e2 _ i (List.mem_range.1 hi), List.map_congr_left fun i hi => e3 _ i (List.mem_range.1 hi),
    block_congr _ e.l (g₀ := 0) (by omega), block_congr _ e.l (g₀ := 10) (by omega), block_congr _ e.l (g₀ := 16) (by omega),
    block_congr _ e.l (g₀ := 18) (by omega), block_congr _ e.l (g₀ := 20) (by omega), block_congr _ e.l (g₀ := 22) (by omega),
    block_congr _ e.l (g₀ := 23) (by omega)]
theorem Agree.moved {b' : ℕ → Fq} (e : Agree s s') (hf : Fits s h) (ea : ∀ i < 110405, a' i = b' i) :
    Agree (moved A s h a') (moved A s' h b') := by
  have eb : (fun i => bitVal (a' (h.p i))) = fun i => bitVal (b' (h.p i)) :=
    funext fun i => congrArg bitVal (ea _ (places_lt hf.bits (by norm_num) i))
  have es (k : ℕ) (hk : k < 2830) : (Circuit.moved A s h a').sc k = (Circuit.moved A s' h b').sc k := by
    rcases place_cases 2816 h.slot k with ⟨c, hc, rfl⟩ | hn
    · refine (setAt_place hf.slots _ _ hc).trans (Eq.trans ?_ (setAt_place hf.slots _ _ hc).symm)
      rw [e.sc _ hk, e.bit hf, eb]
    · exact (setAt_other _ _ hn).trans ((e.sc k hk).trans (setAt_other _ _ hn).symm)
  refine ⟨ea, es, fun i hi => ?_, fun j hj => ?_⟩
  · show s.ls i + (Circuit.moved A s h a').sc (i / 2) * factor (fun i => bitVal (a' (h.p i))) i - _ =
      s'.ls i + (Circuit.moved A s' h b').sc (i / 2) * factor (fun i => bitVal (b' (h.p i))) i - _
    rw [e.ls i hi, es _ (by omega), eb, e.sc _ (by omega), e.bit hf]
  · show s.l j + wireL A (fun i => bitVal (a' (h.p i))) _ _ _ - _ = s'.l j + wireL A (fun i => bitVal (b' (h.p i))) _ _ _ - _
    rw [e.l j hj, eb, e.bit hf]
def tapeOf (s : Seg) : Tape Fq := fun i => if i.val < 110405 then s.a i else if i.val < 113235 then s.sc (i - 110405)
  else if i.val < 118895 then s.ls (i - 113235) else s.l (i - 118895)
theorem agree_seg (s : Seg) : Agree s (seg (tapeOf s)) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    refine Eq.trans ?_ (nth_lt (tapeOf s) (by omega)).symm <;> unfold tapeOf <;> dsimp only <;>
    (repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> rw [Nat.add_sub_cancel_left]
theorem Agree.tape (e : Agree s s') : tapeOf s = tapeOf s' := by
  funext i
  have := i.2
  unfold tapeOf
  split_ifs
  exacts [e.a _ (by omega), e.sc _ (by omega), e.ls _ (by omega), e.l _ (by omega)]
theorem seg_sc (τ : Tape Fq) (i : ℕ) : (seg τ).sc i = nth τ (110405 + i) := rfl
theorem seg_ls (τ : Tape Fq) (i : ℕ) : (seg τ).ls i = nth τ (113235 + i) := rfl
theorem seg_l (τ : Tape Fq) (i : ℕ) : (seg τ).l i = nth τ (118895 + i) := rfl
theorem tapeOf_seg (τ : Tape Fq) : tapeOf (seg τ) = τ := by
  funext i
  have key (b : ℕ) (hb : b ≤ i.val) : nth τ (b + (i - b)) = τ i := by rw [Nat.add_sub_cancel' hb, nth_val]
  unfold tapeOf
  split_ifs
  exacts [nth_val τ i, (seg_sc τ _).trans (key 110405 (by omega)), (seg_ls τ _).trans (key 113235 (by omega)),
    (seg_l τ _).trans (key 118895 (by omega))]
end Gyre.Band.Circuit
