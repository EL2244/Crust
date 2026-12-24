import Gyre.Circuit.Proof.Encode
/-! # Key generation gives the key distribution of ML-DSA-65 and a uniform seed -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset

/-- `keyPrepare` on the three parts of its tape. -/
def keyOn (a t l : ℕ → Fq) : Circ Fq (Option (Material Fq)) := do
  let o₁ ← opens 5904 fun i => if i < 264 then (a i, a i, 0) else (t (i - 264), t (i - 264), l (i - 264))
  orVoid (bitsOf 264 256 a o₁) fun bit => do
  let sq i := held (o₁ (264 + i)) (l i)
  let o₂ ← opens 5640 fun i => (t i, sq i, 0)
  orVoid (tritsOf 5640 5632 t sq o₂) fun trit =>
  pure (some ⟨fun c => small trit c, fun c => small trit (1280 + c), fun j => number bit (16 * j) 16⟩)
attribute [local irreducible] List.range places bitsOf tritsOf opens orVoid setAt bitVal tritVal
def kA (κ : KeyTape Fq) (i : ℕ) : Fq := nth κ i
def kT (κ : KeyTape Fq) (i : ℕ) : Fq := nth κ (264 + i)
def kL (κ : KeyTape Fq) (i : ℕ) : Fq := nth κ (5904 + i)
theorem keyPrepare_on (κ : KeyTape Fq) : keyPrepare κ = keyOn (kA κ) (kT κ) (kL κ) :=
  show keyPrepare κ = keyOn (nth κ) (fun i => nth κ (264 + i)) (fun i => nth κ (5904 + i)) from rfl
structure KeyFits (a t : ℕ → Fq) (p p' : ℕ → ℕ) : Prop where
  bits : places 264 256 (fun i => a i * a i ≠ 0) = some p
  trits : places 5640 5632 (fun i => t i * (t i * t i) ≠ 0) = some p'
def keyFirst (a t l : ℕ → Fq) (i : ℕ) : Fq := if i < 264 then a i * a i else t (i - 264) * t (i - 264) - l (i - 264)
def keyOpen (a t l : ℕ → Fq) : List (List Fq) :=
  [(List.range 5904).map (keyFirst a t l), (List.range 5640).map fun i => t i * (t i * t i)]
def materialL (β θ : ℕ → Fq) : Material Fq := ⟨fun c => small θ c, fun c => small θ (1280 + c), fun j => number β (16 * j) 16⟩

variable {a t l a' t' l' o₁ o₂ β θ : ℕ → Fq} {p p' : ℕ → ℕ} {k k' : KeyDraw}
theorem gate_key (a t l : ℕ → Fq) (i : ℕ) :
    gate (if i < 264 then (a i, a i, 0) else (t (i - 264), t (i - 264), l (i - 264))) = keyFirst a t l i := by
  unfold keyFirst; split_ifs <;> simp [gate]
theorem bits_key (h : ∀ i < 5904, o₁ i = keyFirst a t l i) :
    bitsOf 264 256 a o₁ = (places 264 256 fun i => a i * a i ≠ 0).map fun p i => bitVal (a (p i)) :=
  bitsOf_eq (by norm_num) fun i hi => by rw [h i (by omega), keyFirst, if_pos hi]
theorem square_key (h : ∀ i < 5904, o₁ i = keyFirst a t l i) (i : ℕ) (hi : i < 5640) : held (o₁ (264 + i)) (l i) = t i * t i := by
  rw [h _ (by omega), keyFirst, if_neg (by omega), Nat.add_sub_cancel_left]; simp [held]
theorem cube_key (h : ∀ i < 5904, o₁ i = keyFirst a t l i) (i : ℕ) (hi : i < 5640) :
    gate (t i, held (o₁ (264 + i)) (l i), 0) = t i * (t i * t i) := by rw [square_key h i hi]; simp [gate]
theorem keyOn_run (hf : KeyFits a t p p') : (keyOn a t l).run =
    (keyOpen a t l, some (materialL (fun i => bitVal (a (p i))) fun i => tritVal (t (p' i)))) := by
  suffices H : Gives (keyOn a t l) (keyOpen a t l)
      (· = some (materialL (fun i => bitVal (a (p i))) fun i => tritVal (t (p' i)))) from Prod.ext H.1 H.2
  unfold keyOn keyOpen
  refine gives_opens _ (fun i _ => gate_key a t l i) fun o₁ h₁ => ?_
  refine gives_orVoid ((bits_key h₁).trans (congrArg _ hf.bits)) ?_
  refine gives_opens _ (cube_key h₁) fun o₂ h₂ => ?_
  exact gives_orVoid ((tritsOf_eq (by norm_num) (square_key h₁) h₂).trans (congrArg _ hf.trits)) ⟨rfl, rfl⟩
theorem keyOn_void (hf : ¬ ∃ x : (ℕ → ℕ) × (ℕ → ℕ), KeyFits a t x.1 x.2) : (keyOn a t l).run.2 = none := by
  unfold keyOn
  refine void_opens _ (fun i _ => gate_key a t l i) fun o₁ h₁ => void_orVoid fun β e₁ => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ((bits_key h₁).symm.trans e₁)
  refine void_opens _ (cube_key h₁) fun o₂ h₂ => void_orVoid fun θ e₂ => ?_
  obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 ((tritsOf_eq (by norm_num) (square_key h₁) h₂).symm.trans e₂)
  exact absurd ⟨(p, p'), hp, hp'⟩ hf

/-- The value of 16 bits that bytes `2 j` and `2 j + 1` of the seed write, and the digit of coefficient `c` of the key. -/
def KeyDraw.word (k : KeyDraw) (j : ℕ) : ℕ := (nth k.2.2 (2 * j)).val + 256 * (nth k.2.2 (2 * j + 1)).val
def KeyDraw.digit (k : KeyDraw) (c : ℕ) : ℕ := if c < 1280 then (nth k.1 c).val else (nth k.2.1 (c - 1280)).val
def keyBit (k : KeyDraw) (i : ℕ) : Fq := bitAt (k.word (i / 16)) (i % 16)
def keyTrit (k : KeyDraw) (i : ℕ) : Fq := tritAt (k.digit (i / 2)) (i % 2)
theorem word_lt (k : KeyDraw) (j : ℕ) : k.word j < 2 ^ 16 := by
  have := (nth k.2.2 (2 * j)).2; have := (nth k.2.2 (2 * j + 1)).2
  unfold KeyDraw.word; omega
theorem digit_lt (k : KeyDraw) (c : ℕ) : k.digit c < 9 := by
  unfold KeyDraw.digit; split_ifs; exacts [Fin.is_lt _, Fin.is_lt _]
theorem number_key (hb : ∀ i < 256, β i = keyBit k i) {j : ℕ} (hj : j < 16) : number β (16 * j) 16 = k.word j :=
  number_eq (word_lt k j) fun i hi => by
    rw [hb _ (by omega), keyBit, show (16 * j + i) / 16 = j by omega, show (16 * j + i) % 16 = i by omega]
theorem small_key (ht : ∀ i < 5632, θ i = keyTrit k i) {c : ℕ} (hc : c < 2816) : small θ c = (k.digit c : Fq) - 4 := by
  rw [small_trits (M := k.digit c) (by rw [ht _ (by omega), keyTrit, show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega])
    (by rw [ht _ (by omega), keyTrit, show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]),
    Nat.mod_eq_of_lt (digit_lt k c)]
theorem digit_left (k : KeyDraw) (c : Fin (5 * 256)) : k.digit c = (k.1 c).val := by
  rw [KeyDraw.digit, if_pos (show (c : ℕ) < 1280 from c.2), nth_val]
theorem digit_right (k : KeyDraw) (c : Fin (6 * 256)) : k.digit (1280 + c) = (k.2.1 c).val := by
  rw [KeyDraw.digit, if_neg (by omega), Nat.add_sub_cancel_left, nth_val]
theorem material_eq (hb : ∀ i < 256, β i = keyBit k i) (ht : ∀ i < 5632, θ i = keyTrit k i) : materialL β θ = k.material := by
  have e1 : (fun c : Fin (5 * 256) => small θ c) = modq k.key.1 := funext fun c => by
    rw [small_key ht (by have := c.2; omega), digit_left]
    show _ = ((-4 + (k.1 c).val : ℤ) : Fq)
    push_cast; ring
  have e2 : (fun c : Fin (6 * 256) => small θ (1280 + c)) = modq k.key.2 := funext fun c => by
    rw [small_key ht (by have := c.2; omega), digit_right]
    show _ = ((-4 + (k.2.1 c).val : ℤ) : Fq)
    push_cast; ring
  rw [materialL, e1, e2, funext fun j : Fin 16 => number_key hb j.2]
  rfl
theorem byte_eq (k : KeyDraw) (j : Fin 32) : k.word (j / 2) / 256 ^ (j % 2 : ℕ) % 256 = (k.2.2 j).val := by
  have h0 := (nth k.2.2 (2 * (j / 2))).2; have h1 := (nth k.2.2 (2 * (j / 2) + 1)).2
  rw [← nth_val k.2.2 j]
  unfold KeyDraw.word
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h]
  · rw [show 2 * ((j : ℕ) / 2) = j by omega] at *; omega
  · rw [show 2 * ((j : ℕ) / 2) + 1 = j by omega] at *; omega
theorem key_unique (hb : ∀ i < 256, keyBit k i = keyBit k' i) (ht : ∀ i < 5632, keyTrit k i = keyTrit k' i) : k = k' := by
  have hd (c : ℕ) (hc : c < 2816) : k.digit c = k'.digit c := by
    have := digit_lt k c; have := digit_lt k' c
    exact cast_inj (by unfold q; omega) (by unfold q; omega)
      (sub_left_inj.1 ((small_key (fun _ _ => rfl) hc).symm.trans (small_key ht hc)))
  refine Prod.ext (funext fun c => Fin.ext ?_) (Prod.ext (funext fun c => Fin.ext ?_) (funext fun j => Fin.ext ?_))
  · rw [← digit_left, ← digit_left, hd _ (by have := c.2; omega)]
  · rw [← digit_right, ← digit_right, hd _ (by have := c.2; omega)]
  · have := word_lt k (j / 2); have := word_lt k' (j / 2)
    rw [← byte_eq, ← byte_eq, cast_inj (by unfold q; omega) (by unfold q; omega)
      ((number_key (fun _ _ => rfl) (by omega)).symm.trans (number_key hb (j := j / 2) (by omega)))]
theorem exists_key (hβ : ∀ i < 256, IsBit (β i)) (hθ : ∀ i < 5632, IsTrit (θ i)) :
    ∃ k : KeyDraw, (∀ i < 256, β i = keyBit k i) ∧ ∀ i < 5632, θ i = keyTrit k i := by
  have h1 (j : ℕ) (hj : j < 16) : ∃ W < 2 ^ 16, ∀ i < 16, β (16 * j + i) = bitAt W i :=
    exists_number (β := fun i => β (16 * j + i)) fun i hi => hβ _ (by omega)
  have h2 (c : ℕ) (hc : c < 2816) : ∃ M : Fin 9, θ (2 * c) = tritAt M 0 ∧ θ (2 * c + 1) = tritAt M 1 := by
    obtain ⟨M, hM, e⟩ := exists_digit (hθ (2 * c) (by omega)) (hθ (2 * c + 1) (by omega))
    exact ⟨⟨M, hM⟩, e⟩
  choose! W hW eW using h1
  choose! M eM using h2
  let byte (j : ℕ) : Fin 256 := .ofNat 256 (W (j / 2) / 256 ^ (j % 2))
  refine ⟨(fun c => M c, fun c => M (1280 + c), fun j => byte j), fun i hi => ?_, fun i hi => ?_⟩
  · have := hW (i / 16) (by omega)
    have e : KeyDraw.word (fun c => M c, fun c => M (1280 + c), fun j => byte j) (i / 16) = W (i / 16) := by
      show (nth (fun j : Fin 32 => byte j) _).val + 256 * (nth (fun j : Fin 32 => byte j) _).val = _
      rw [nth_fun byte (by omega), nth_fun byte (by omega)]
      show W (2 * (i / 16) / 2) / 256 ^ (2 * (i / 16) % 2) % 256 +
        256 * (W ((2 * (i / 16) + 1) / 2) / 256 ^ ((2 * (i / 16) + 1) % 2) % 256) = _
      rw [show 2 * (i / 16) / 2 = i / 16 by omega, show 2 * (i / 16) % 2 = 0 by omega,
        show (2 * (i / 16) + 1) / 2 = i / 16 by omega, show (2 * (i / 16) + 1) % 2 = 1 by omega]
      omega
    rw [keyBit, e, ← eW _ (by omega) _ (by omega), Nat.div_add_mod]
  · have e : KeyDraw.digit (fun c => M c, fun c => M (1280 + c), fun j => byte j) (i / 2) = M (i / 2) := by
      unfold KeyDraw.digit; split_ifs with h
      · exact congrArg Fin.val (nth_fun (n := 5 * 256) M h)
      · exact congrArg Fin.val ((nth_fun (n := 6 * 256) (fun c => M (1280 + c)) (by omega)).trans
          (congrArg M (by omega)))
    rw [keyTrit, e]
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [show 2 * c / 2 = c by omega, show 2 * c % 2 = 0 by omega, (eM c (by omega)).1]
    · rw [show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega, (eM c (by omega)).2]
theorem keyFinish_run (E : Rho → Mat) (k : KeyDraw) : (keyFinish E k.material).run.2 = (k.2.2, image (E k.2.2) k.key) := by
  have e : (fun j : Fin 32 => Fin.ofNat 256 (unpack 2 256 (seen 0 0 16 (nth k.material.rho)) j)) = k.2.2 := funext fun j => by
    have h : seen 0 0 16 (nth k.material.rho) (j / 2) = (k.word (j / 2) : ℕ) :=
      (congrArg _ (zero_add _).symm).trans ((seen_plain (by omega)).trans (nth_lt _ (by omega)))
    have := word_lt k (j / 2)
    refine Fin.ext ?_
    show unpack _ _ _ _ % 256 = _
    rw [unpack, h, ZMod.val_cast_of_lt (by unfold q; omega), byte_eq, Nat.mod_eq_of_lt (k.2.2 j).2]
  unfold keyFinish
  rw [run_opens]
  dsimp only
  rw [run_opens, e]
  refine Prod.ext rfl (funext fun c => ?_)
  have h (v : Vec 6 Fq) : seen 0 0 1536 (nth v) c = v c := by
    have := seen_plain (n := 0) (g := 0) (v := nth v) (show (c : ℕ) < 1536 from c.2)
    rwa [zero_add, nth_val] at this
  exact h _

def keyA (a : ℕ → Fq) (p : ℕ → ℕ) (k : KeyDraw) : ℕ → Fq := setAt 256 p (fun i => withBit (a (p i)) (keyBit k i)) a
def keyT (t : ℕ → Fq) (p' : ℕ → ℕ) (k : KeyDraw) : ℕ → Fq := setAt 5632 p' (fun i => withTrit (t (p' i)) (keyTrit k i)) t
def keyTape (a t l : ℕ → Fq) : KeyTape Fq := fun i =>
  if i.val < 264 then a i else if i.val < 5904 then t (i - 264) else l (i - 5904)
def keyShape (κ : KeyTape Fq) : (ℕ → ℕ) × (ℕ → ℕ) := epsilon fun x => KeyFits (kA κ) (kT κ) x.1 x.2
/-- The tape with the openings of `κ` and the hidden values `k`. -/
def rekey (κ : KeyTape Fq) (k : KeyDraw) : KeyTape Fq :=
  keyTape (keyA (kA κ) (keyShape κ).1 k) (keyT (kT κ) (keyShape κ).2 k) fun i =>
    kL κ i + keyT (kT κ) (keyShape κ).2 k i * keyT (kT κ) (keyShape κ).2 k i - kT κ i * kT κ i
theorem kA_tape {i : ℕ} (hi : i < 264) : kA (keyTape a t l) i = a i := by
  rw [kA, nth_lt _ (by omega), keyTape, if_pos hi]
theorem kT_tape {i : ℕ} (hi : i < 5640) : kT (keyTape a t l) i = t i := by
  rw [kT, nth_lt _ (by omega), keyTape]; dsimp only
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem kL_tape {i : ℕ} (hi : i < 5640) : kL (keyTape a t l) i = l i := by
  rw [kL, nth_lt _ (by omega), keyTape]; dsimp only
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
theorem keyTape_ext {κ κ' : KeyTape Fq} (ha : ∀ i < 264, kA κ i = kA κ' i) (ht : ∀ i < 5640, kT κ i = kT κ' i)
    (hl : ∀ i < 5640, kL κ i = kL κ' i) : κ = κ' := by
  funext i
  have := i.2
  rw [← nth_val κ, ← nth_val κ']
  by_cases h1 : i.val < 264
  · exact ha i h1
  by_cases h2 : i.val < 5904
  · have := ht (i - 264) (by omega)
    rwa [kT, kT, Nat.add_sub_cancel' (by omega)] at this
  · have := hl (i - 5904) (by omega)
    rwa [kL, kL, Nat.add_sub_cancel' (by omega)] at this
theorem KeyFits.a_ne (hf : KeyFits a t p p') {i : ℕ} (hi : i < 256) : a (p i) * a (p i) ≠ 0 := ((places_spec hf.bits).1 i hi).2
theorem KeyFits.t_ne (hf : KeyFits a t p p') {i : ℕ} (hi : i < 5632) : t (p' i) * (t (p' i) * t (p' i)) ≠ 0 :=
  ((places_spec hf.trits).1 i hi).2
theorem keyA_sq (hf : KeyFits a t p p') (j : ℕ) : keyA a p k j * keyA a p k j = a j * a j := by
  rcases place_cases 256 p j with ⟨i, hi, rfl⟩ | hn
  · rw [keyA, setAt_place hf.bits _ _ hi, keyBit, withBit_sq _ (isBit_bitAt _ _)]
  · rw [keyA, setAt_other _ _ hn]
theorem keyT_cube (hf : KeyFits a t p p') (j : ℕ) : keyT t p' k j * (keyT t p' k j * keyT t p' k j) = t j * (t j * t j) := by
  rcases place_cases 5632 p' j with ⟨i, hi, rfl⟩ | hn
  · rw [keyT, setAt_place hf.trits _ _ hi, withTrit_cube (hf.t_ne hi)]
  · rw [keyT, setAt_other _ _ hn]

attribute [local irreducible] keyOn keyPrepare keyTape kA kT kL withBit withTrit keyBit keyTrit
theorem generates : Generates := by
  refine ⟨?_, keyFinish_run⟩
  let good (κ : KeyTape Fq) : Prop := ∃ x : (ℕ → ℕ) × (ℕ → ℕ), KeyFits (kA κ) (kT κ) x.1 x.2
  have hs (κ) (g : good κ) : KeyFits (kA κ) (kT κ) (keyShape κ).1 (keyShape κ).2 := epsilon_spec g
  have hfit (κ k) (g : good κ) : KeyFits (kA (rekey κ k)) (kT (rekey κ k)) (keyShape κ).1 (keyShape κ).2 :=
    ⟨(places_congr fun i hi => by rw [rekey, kA_tape hi, keyA_sq (hs κ g)]).trans (hs κ g).bits,
      (places_congr fun i hi => by rw [rekey, kT_tape hi, keyT_cube (hs κ g)]).trans (hs κ g).trits⟩
  have hshape (κ k) (g : good κ) : keyShape (rekey κ k) = keyShape κ :=
    Prod.ext (Option.some.inj ((hs _ ⟨_, hfit κ k g⟩).bits.symm.trans (hfit κ k g).bits))
      (Option.some.inj ((hs _ ⟨_, hfit κ k g⟩).trits.symm.trans (hfit κ k g).trits))
  have pa (κ) (g : good κ) (i) : (keyShape κ).1 i < 264 := places_lt (hs κ g).bits (by norm_num) i
  have pt (κ) (g : good κ) (i) : (keyShape κ).2 i < 5640 := places_lt (hs κ g).trits (by norm_num) i
  have hb (κ k) (g : good κ) (i) (hi : i < 256) : bitVal (kA (rekey κ k) ((keyShape κ).1 i)) = keyBit k i := by
    rw [rekey, kA_tape (pa κ g i), keyA, setAt_place (hs κ g).bits _ _ hi,
      bitVal_withBit ((hs κ g).a_ne hi) (by unfold keyBit; exact isBit_bitAt _ _)]
  have ht (κ k) (g : good κ) (i) (hi : i < 5632) : tritVal (kT (rekey κ k) ((keyShape κ).2 i)) = keyTrit k i := by
    rw [rekey, kT_tape (pt κ g i), keyT, setAt_place (hs κ g).trits _ _ hi,
      tritVal_withTrit ((hs κ g).t_ne hi) (by unfold keyTrit; exact isTrit_tritAt _ _)]
  obtain ⟨Ψ, hΨ⟩ := exists_swap good rekey (fun κ k g => ⟨_, hfit κ k g⟩)
    (fun κ k k' g => by
      have eT (j) (hj : j < 5640) : keyT (kT (rekey κ k)) (keyShape κ).2 k' j = keyT (kT κ) (keyShape κ).2 k' j := by
        rcases place_cases 5632 (keyShape κ).2 j with ⟨i, hi, rfl⟩ | hn
        · rw [keyT, keyT, setAt_place (hs κ g).trits _ _ hi, setAt_place (hs κ g).trits _ _ hi, rekey, kT_tape hj, keyT,
            setAt_place (hs κ g).trits _ _ hi, withTrit_withTrit ((hs κ g).t_ne hi)]
        · rw [keyT, keyT, setAt_other _ _ hn, setAt_other _ _ hn, rekey, kT_tape hj, keyT, setAt_other _ _ hn]
      refine keyTape_ext (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
      · rw [rekey, hshape κ k g, kA_tape hj, rekey, rekey, kA_tape hj]
        rcases place_cases 256 (keyShape κ).1 j with ⟨i, hi, rfl⟩ | hn
        · rw [keyA, keyA, keyA, setAt_place (hs κ g).bits _ _ hi, setAt_place (hs κ g).bits _ _ hi, kA_tape hj,
            setAt_place (hs κ g).bits _ _ hi, withBit_withBit _ (by unfold keyBit; exact isBit_bitAt _ _)]
        · rw [keyA, keyA, keyA, setAt_other _ _ hn, setAt_other _ _ hn, kA_tape hj, setAt_other _ _ hn]
      · rw [rekey, hshape κ k g, kT_tape hj, eT j hj, rekey, kT_tape hj]
      · rw [rekey, hshape κ k g, kL_tape hj, eT j hj, rekey, rekey, kL_tape hj, kL_tape hj, kT_tape hj]
        ring)
    (fun κ g => by
      obtain ⟨k, e1, e2⟩ := exists_key (β := fun i => bitVal (kA κ ((keyShape κ).1 i)))
        (θ := fun i => tritVal (kT κ ((keyShape κ).2 i))) (fun i hi => isBit_bitVal ((hs κ g).a_ne hi))
        fun i hi => isTrit_tritVal ((hs κ g).t_ne hi)
      have eT (j) : keyT (kT κ) (keyShape κ).2 k j = kT κ j := by
        rcases place_cases 5632 (keyShape κ).2 j with ⟨i, hi, rfl⟩ | hn
        · rw [keyT, setAt_place (hs κ g).trits _ _ hi, ← e2 i hi, withTrit_tritVal ((hs κ g).t_ne hi)]
        · exact setAt_other _ _ hn
      refine ⟨k, keyTape_ext (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_⟩
      · rw [rekey, kA_tape hj]
        rcases place_cases 256 (keyShape κ).1 j with ⟨i, hi, rfl⟩ | hn
        · rw [keyA, setAt_place (hs κ g).bits _ _ hi, ← e1 i hi, withBit_bitVal ((hs κ g).a_ne hi)]
        · exact setAt_other _ _ hn
      · rw [rekey, kT_tape hj, eT]
      · rw [rekey, kL_tape hj, eT, add_sub_cancel_right])
    (fun κ k k' g e => key_unique (fun i hi => by rw [← hb κ k g i hi, ← hb κ k' g i hi, e])
      fun i hi => by rw [← ht κ k g i hi, ← ht κ k' g i hi, e])
  refine ⟨Ψ, fun κ k => ?_⟩
  rw [hΨ]
  split_ifs with g
  · rw [keyPrepare_on, keyPrepare_on, keyOn_run (hfit κ k g), keyOn_run (hs κ g), material_eq (hb κ k g) (ht κ k g)]
    refine Prod.ext ?_ rfl
    have e1 (i) (hi : i < 5904) : keyFirst (kA (rekey κ k)) (kT (rekey κ k)) (kL (rekey κ k)) i = keyFirst (kA κ) (kT κ) (kL κ) i := by
      unfold keyFirst; split_ifs with h
      · rw [rekey, kA_tape h, keyA_sq (hs κ g)]
      · rw [rekey, kT_tape (by omega), kL_tape (by omega)]; ring
    have e2 (i) (hi : i < 5640) : kT (rekey κ k) i * (kT (rekey κ k) i * kT (rekey κ k) i) = kT κ i * (kT κ i * kT κ i) := by
      rw [rekey, kT_tape hi, keyT_cube (hs κ g)]
    show keyOpen _ _ _ = keyOpen _ _ _
    rw [keyOpen, keyOpen, List.map_congr_left fun i hi => e1 i (List.mem_range.1 hi),
      List.map_congr_left fun i hi => e2 i (List.mem_range.1 hi)]
  · exact Prod.ext rfl (by rw [keyPrepare_on, keyOn_void g]; rfl)
end Gyre.Circuit
