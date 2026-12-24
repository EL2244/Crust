import Gyre.Circuit.Proof.Slot
/-! # The run of `prepare` in the clear, written out -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset
variable {α β : Type}

theorem places_lt {n m : ℕ} {P : ℕ → Prop} {p : ℕ → ℕ} (h : places n m P = some p) (hn : 0 < n) (i : ℕ) : p i < n := by
  unfold places at h
  simp only at h
  split_ifs at h with hm
  obtain rfl := Option.some.inj h
  show List.getD _ i 0 < n
  by_cases hi : i < ((List.range n).filter fun i => decide (P i)).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem hi))
  · rwa [List.getD_eq_default _ _ (by omega)]
theorem bitsOf_eq {n m : ℕ} {a o : ℕ → Fq} (hn : 0 < n) (h : ∀ i < n, o i = a i * a i) :
    bitsOf n m a o = (places n m fun i => a i * a i ≠ 0).map fun p i => bitVal (a (p i)) := by
  rw [bitsOf, if_pos (show AllSquares n o from fun i hi => ⟨a i, h i hi⟩),
    places_congr (p' := fun i => a i * a i ≠ 0) fun i hi => by rw [h i hi]]
  cases e : places n m fun i => a i * a i ≠ 0 with
  | none => rfl
  | some p => exact congrArg some (funext fun i => by
      show (2 : Fq)⁻¹ • (1 + (root (o (p i)))⁻¹ • a (p i)) = _
      rw [h _ (places_lt e hn i)]; rfl)
theorem tritsOf_eq {n m : ℕ} {t sq o : ℕ → Fq} (hn : 0 < n) (hs : ∀ i < n, sq i = t i * t i)
    (h : ∀ i < n, o i = t i * (t i * t i)) :
    tritsOf n m t sq o = (places n m fun i => t i * (t i * t i) ≠ 0).map fun p i => tritVal (t (p i)) := by
  rw [tritsOf, if_pos (show AllCubes n o from fun i hi => ⟨t i, by rw [h i hi]; ring⟩),
    places_congr (p' := fun i => t i * (t i * t i) ≠ 0) fun i hi => by rw [h i hi]]
  cases e : places n m fun i => t i * (t i * t i) ≠ 0 with
  | none => rw [Option.map_none, Option.map_none]
  | some p =>
    refine congrArg some (funext fun i => ?_)
    show (1898495 : Fq)⁻¹ • ((o (p i) ^ 1862315)⁻¹ • t (p i) - (o (p i) ^ 1862315)⁻¹ ^ 2 • sq (p i)) = tritVal (t (p i))
    rw [h _ (places_lt e hn i), hs _ (places_lt e hn i), tritVal]

theorem gives_opens {n : ℕ} {g : ℕ → Fq × Fq × Fq} {v : ℕ → Fq} {f : (ℕ → Fq) → Circ Fq α} {os post} (w : ℕ → Fq)
    (hw : ∀ i < n, gate (g i) = w i) (h : ∀ o, (∀ i < n, o i = w i) → Gives (f o) os post) :
    Gives (opens n g 0 v >>= f) ((List.range n).map w :: os) post := by
  unfold Gives
  rw [run_opens]
  refine (h _ fun i hi => (seen_gate hi).trans (hw i hi)).imp_left fun e => ?_
  rw [e, shown, List.range_zero, List.map_nil, List.append_nil, List.map_congr_left fun i hi => hw i (List.mem_range.1 hi)]
theorem gives_orVoid {o : Option α} {f : α → Circ Fq (Option β)} {os post} {a : α} (e : o = some a) (h : Gives (f a) os post) :
    Gives (orVoid o f) os post := by subst e; exact h
theorem gives_bind {c : Circ Fq α} {f : α → Circ Fq β} {os} {post : α → Prop} {post' : β → Prop} (h : Gives c os post)
    (h' : ∀ a, post a → Gives (f a) [] post') : Gives (c >>= f) os post' := by
  unfold Gives
  rw [run_bind, (h' _ h.2).1]
  exact ⟨(List.append_nil _).trans h.1, (h' _ h.2).2⟩
theorem void_opens {n : ℕ} {g : ℕ → Fq × Fq × Fq} {v : ℕ → Fq} {f : (ℕ → Fq) → Circ Fq (Option α)} (w : ℕ → Fq)
    (hw : ∀ i < n, gate (g i) = w i) (h : ∀ o, (∀ i < n, o i = w i) → (f o).run.2 = none) :
    (opens n g 0 v >>= f).run.2 = none := by
  rw [run_opens]
  exact h _ fun i hi => (seen_gate hi).trans (hw i hi)
theorem void_orVoid {o : Option α} {f : α → Circ Fq (Option β)} (h : ∀ a, o = some a → (f a).run.2 = none) :
    (orVoid o f).run.2 = none := by
  cases o with
  | none => rfl
  | some a => exact h a rfl

/-- The six parts of a tape. -/
structure Seg where (a t lt sc ls l : ℕ → Fq)
def seg (τ : Tape Fq) : Seg := ⟨nth τ, fun i => nth τ (80453 + i), fun i => nth τ (86088 + i), fun i => nth τ (91723 + i),
  fun i => nth τ (94553 + i), fun i => nth τ (100213 + i)⟩
/-- The places of the bits, of the trits and of the kept slots. -/
structure Shape where (p p' slot : ℕ → ℕ)
def Seg.bit (s : Seg) (p : ℕ → ℕ) (i : ℕ) : Fq := bitVal (s.a (p i))
def Seg.trit (s : Seg) (p' : ℕ → ℕ) (i : ℕ) : Fq := tritVal (s.t (p' i))
structure Fits (s : Seg) (h : Shape) : Prop where
  bits : places 80453 80450 (fun i => s.a i * s.a i ≠ 0) = some h.p
  trits : places 5635 5632 (fun i => s.t i * (s.t i * s.t i) ≠ 0) = some h.p'
  slots : places 2830 2816 (fun k => ¬ IsSquare (s.sc k ^ 2 * slotX (s.bit h.p) k)) = some h.slot

section Logic
variable (A : Mat) (β θ : ℕ → Fq) (slot : ℕ → ℕ)
def maskL : Vec 5 Fq := fun c => small θ c + 9 • number β (65090 + 6 * c) 6 - const 284
def xL : Vec 6 Fq := fun c => 16 • (matAct A ((fun c : Fin (5 * 256) => number β (23 * slot c + 3) 20 - const 523776) - maskL β θ) c +
  (small θ (1280 + c) + 9 • β (72770 + c) - const 5) + const 261880) + number β (74306 + 4 * c) 4
def uL (i c : ℕ) : Fq := β (74306 + 4 * c + i)
def bL (i c : ℕ) : Fq := β (23 * slot (1280 + c) + i)
def dL (c : ℕ) : Fq := nth (xL A β θ slot) c - number (bL β slot · c) 0 23
def wireL (g c : ℕ) : Fq := wire (dL A β θ slot c) (uL β · c) (bL β slot · c) g
def readyL : Ready Fq := ⟨fun c => number β (23 * slot c) 23, maskL β θ, xL A β θ slot,
  fun c => digit (dL A β θ slot c) (uL β · c) (bL β slot · c), fun c => dL A β θ slot c⟩
end Logic
def first (s : Seg) (i : ℕ) : Fq := if i < 80453 then s.a i * s.a i else s.t (i - 80453) * s.t (i - 80453) - s.lt (i - 80453)
def second (s : Seg) (β : ℕ → Fq) (i : ℕ) : Fq :=
  if i < 5660 then s.sc (i / 2) * factor β i - s.ls i else s.t (i - 5660) * (s.t (i - 5660) * s.t (i - 5660))
def third (s : Seg) (β : ℕ → Fq) (k : ℕ) : Fq := s.sc k ^ 2 * slotX β k
def openL (A : Mat) (s : Seg) (h : Shape) : List (List Fq) :=
  (List.range 86088).map (first s) :: (List.range 11295).map (second s (s.bit h.p)) ::
    (List.range 2830).map (third s (s.bit h.p)) ::
      lateOpenings (wireL A (s.bit h.p) (s.trit h.p') h.slot) s.l (dL A (s.bit h.p) (s.trit h.p') h.slot)

section Steps
variable {s : Seg} {o₁ o₂ : ℕ → Fq} {β : ℕ → Fq}
theorem gate_first (s : Seg) (i : ℕ) : gate (if i < 80453 then (s.a i, s.a i, 0)
    else (s.t (i - 80453), s.t (i - 80453), s.lt (i - 80453))) = first s i := by
  unfold first; split_ifs <;> simp [gate]
theorem bits_first (h : ∀ i < 86088, o₁ i = first s i) : bitsOf 80453 80450 s.a o₁ =
    (places 80453 80450 fun i => s.a i * s.a i ≠ 0).map s.bit :=
  bitsOf_eq (by norm_num) fun i hi => by rw [h i (by omega), first, if_pos hi]
theorem square_first (h : ∀ i < 86088, o₁ i = first s i) {i : ℕ} (hi : i < 5635) :
    held (o₁ (80453 + i)) (s.lt i) = s.t i * s.t i := by
  rw [h _ (by omega), first, if_neg (by omega), Nat.add_sub_cancel_left]; simp [held]
theorem gate_second (h : ∀ i < 86088, o₁ i = first s i) (β : ℕ → Fq) (i : ℕ) (hi : i < 11295) :
    gate (if i < 5660 then (s.sc (i / 2), factor β i, s.ls i)
      else (s.t (i - 5660), held (o₁ (80453 + (i - 5660))) (s.lt (i - 5660)), 0)) = second s β i := by
  unfold second; split_ifs
  · rfl
  · rw [square_first h (by omega)]; simp [gate]
theorem trits_second (h : ∀ i < 86088, o₁ i = first s i) (h₂ : ∀ i < 11295, o₂ i = second s β i) :
    tritsOf 5635 5632 s.t (fun i => held (o₁ (80453 + i)) (s.lt i)) (fun i => o₂ (5660 + i)) =
      (places 5635 5632 fun i => s.t i * (s.t i * s.t i) ≠ 0).map s.trit :=
  tritsOf_eq (by norm_num) (fun _ hi => square_first h hi) fun i hi => by
    rw [h₂ _ (by omega), second, if_neg (by omega), Nat.add_sub_cancel_left]
theorem gate_third (h₂ : ∀ i < 11295, o₂ i = second s β i) (k : ℕ) (hk : k < 2830) :
    gate (held (o₂ (2 * k)) (s.ls (2 * k)), held (o₂ (2 * k + 1)) (s.ls (2 * k + 1)), 0) = third s β k := by
  rw [h₂ _ (by omega), h₂ _ (by omega), second, second, if_pos (by omega), if_pos (by omega), show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega]
  simp only [gate, held, third, slotX, smul_eq_mul]; ring
end Steps

/-- `prepare` on the six parts of a tape. -/
def prepareOn (A : Mat) (a t lt scales ls l : ℕ → Fq) : Circ Fq (Option (Ready Fq)) := do
  let o₁ ← opens 86088 fun i => if i < 80453 then (a i, a i, 0) else (t (i - 80453), t (i - 80453), lt (i - 80453))
  orVoid (bitsOf 80453 80450 a o₁) fun bit => do
  let sq i := held (o₁ (80453 + i)) (lt i)
  let o₂ ← opens 11295 fun i => if i < 5660 then (scales (i / 2), factor bit i, ls i) else (t (i - 5660), sq (i - 5660), 0)
  orVoid (tritsOf 5635 5632 t sq fun i => o₂ (5660 + i)) fun trit => do
  let o₃ ← opens 2830 fun s => (held (o₂ (2 * s)) (ls (2 * s)), held (o₂ (2 * s + 1)) (ls (2 * s + 1)), 0)
  orVoid (places 2830 2816 fun s => ¬ IsSquare (o₃ s)) fun slot => do
  let y : Vec 5 Fq := fun c => number bit (23 * slot c + 3) 20 - const 523776
  let m : Vec 5 Fq := fun c => small trit c + 9 • number bit (65090 + 6 * c) 6 - const 284
  let m' : Vec 6 Fq := fun c => small trit (1280 + c) + 9 • bit (72770 + c) - const 5
  let x : Vec 6 Fq := fun c => 16 • (matAct A (y - m) c + m' c + const 261880) + number bit (74306 + 4 * c) 4
  let (e, d) ← rounding l (nth x) (fun i c => bit (74306 + 4 * c + i)) fun i c => bit (23 * slot (1280 + c) + i)
  pure (some ⟨fun c => number bit (23 * slot c) 23, m, x, fun c => e c, fun c => d c⟩)
attribute [local irreducible] List.range places bitsOf tritsOf opens orVoid rounding
theorem prepare_on (A : Mat) (τ : Tape Fq) :
    prepare A τ = prepareOn A (seg τ).a (seg τ).t (seg τ).lt (seg τ).sc (seg τ).ls (seg τ).l :=
  show prepare A τ = prepareOn A (nth τ) (fun i => nth τ (80453 + i)) (fun i => nth τ (86088 + i))
    (fun i => nth τ (91723 + i)) (fun i => nth τ (94553 + i)) (fun i => nth τ (100213 + i)) from rfl
theorem prepareOn_run (A : Mat) {s : Seg} {h : Shape} (hf : Fits s h) :
    (prepareOn A s.a s.t s.lt s.sc s.ls s.l).run = (openL A s h, some (readyL A (s.bit h.p) (s.trit h.p') h.slot)) := by
  suffices H : Gives (prepareOn A s.a s.t s.lt s.sc s.ls s.l) (openL A s h)
      (· = some (readyL A (s.bit h.p) (s.trit h.p') h.slot)) from Prod.ext H.1 H.2
  unfold prepareOn openL
  refine gives_opens _ (fun i _ => gate_first s i) fun o₁ h₁ => ?_
  refine gives_orVoid ((bits_first h₁).trans (congrArg _ hf.bits)) ?_
  refine gives_opens _ (gate_second h₁ _) fun o₂ h₂ => ?_
  refine gives_orVoid ((trits_second h₁ h₂).trans (congrArg _ hf.trits)) ?_
  refine gives_opens _ (gate_third h₂) fun o₃ h₃ => ?_
  refine gives_orVoid ((places_congr fun k hk => by rw [h₃ k hk]; rfl).trans hf.slots) ?_
  generalize s.bit h.p = β
  generalize s.trit h.p' = θ
  refine gives_bind (rounding_run s.l (nth (xL A β θ h.slot)) (uL β) (bL β h.slot) (dL A β θ h.slot) rfl) ?_
  rintro ⟨e, d⟩ ⟨he, hd⟩
  have he' : (fun c : Fin (6 * 256) => e c) = fun c : Fin (6 * 256) =>
    digit (dL A β θ h.slot c) (uL β · c) (bL β h.slot · c) := funext fun c => he c c.2
  have hd' : (fun c : Fin (6 * 256) => d c) = fun c : Fin (6 * 256) => dL A β θ h.slot c := funext fun c => hd c c.2
  refine ⟨rfl, ?_⟩
  show some (Ready.mk _ (maskL β θ) (xL A β θ h.slot) (fun c : Fin (6 * 256) => e c) fun c : Fin (6 * 256) => d c) = _
  rw [he', hd']
  rfl
theorem prepareOn_void (A : Mat) {s : Seg} (hf : ¬ ∃ h, Fits s h) :
    (prepareOn A s.a s.t s.lt s.sc s.ls s.l).run.2 = none := by
  unfold prepareOn
  refine void_opens _ (fun i _ => gate_first s i) fun o₁ h₁ => void_orVoid fun β e₁ => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ((bits_first h₁).symm.trans e₁)
  refine void_opens _ (gate_second h₁ _) fun o₂ h₂ => void_orVoid fun θ e₂ => ?_
  obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 ((trits_second h₁ h₂).symm.trans e₂)
  refine void_opens _ (gate_third h₂) fun o₃ h₃ => void_orVoid fun slot e₃ => ?_
  exact absurd ⟨⟨p, p', slot⟩, hp, hp', (places_congr fun k hk => by rw [h₃ k hk]; rfl).trans e₃⟩ hf
theorem prepare_run (A : Mat) {τ : Tape Fq} {h : Shape} (hf : Fits (seg τ) h) :
    (prepare A τ).run = (openL A (seg τ) h, some (readyL A ((seg τ).bit h.p) ((seg τ).trit h.p') h.slot)) := by
  rw [prepare_on, prepareOn_run A hf]
theorem prepare_void (A : Mat) {τ : Tape Fq} (hf : ¬ ∃ h, Fits (seg τ) h) : (prepare A τ).run.2 = none := by
  rw [prepare_on, prepareOn_void A hf]
end Gyre.Circuit
