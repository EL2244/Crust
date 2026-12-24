import GyreHelped.Engine.Proof.Carry.Key.Lift
import GyreHelped.Engine.Proof.Deal.Forms
/-! # The move of the keys, of one blind and of the masks, as shifts of the table

The first take of key generation carries the forms of the keys and blinds, to the helpers, and in setting B the masks, to the
holders. A shift of its streams, keys and blinds (`shiftZero`) moves each stream of that take between honest parties and no other
take. To move the honest holders' keys by `eK`, each honest dealer's forms move by the polynomials that are zero on `C'` with its
values' change at the lanes, and one honest helper's blind takes minus their combination at the coin of the test of form, so that
both combinations stay (`exists_forms_shift`). To move the helpers' kept values by `Z_{C'}` times `Δ`, each mask moves by that
times `Z` on the holders (`exists_mask_shift`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## Shifts of the first take -/

/-- The shift of run `r`'s first take of key generation by the streams `σ`, of its holders' keys by `κ` and of its blinds by `β`. -/
def shiftZero (r : Run p) (σ : Role p → Role p → ℕ → Fq) (κ : Fin p.N → Fin L.ℓ → L.F) (β : Fin p.M → Ext Fq) : Table p L :=
  (fun s => if s.1 = r ∧ s.2.1 = .inr () ∧ s.2.2.1.val = 0 then σ s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.val else 0,
    fun y => if y.1 = r then κ y.2.1 y.2.2 else 0, fun y => if y.1 = r then β y.2.1 y.2.2 else 0)

section Shift
variable (ω : Table p L) {r : Run p} {σ : Role p → Role p → ℕ → Fq} (κ : Fin p.N → Fin L.ℓ → L.F) (β : Fin p.M → Ext Fq)
theorem stream_shiftZero (hσ : ∀ a b y, a.Bad ∨ b.Bad ∨ p.len ≤ y → σ a b y = 0) (x : Proc p 1) (hx : x.run = r) (a b : Role p) :
    x.stream (ω + shiftZero r σ κ β) (.inr ()) 0 a b = x.stream ω (.inr ()) 0 a b + σ a b := by
  unfold Proc.stream
  split_ifs with h1 h2
  · rw [show σ a b = 0 from funext fun y => hσ a b y (.inl h1.2), add_zero]
  · rw [show σ a b = 0 from funext fun y => hσ a b y (.inr (.inl h2.2)), add_zero]
  · funext y
    simp only [Table.streams, Pi.add_apply, hx]
    split_ifs with h
    · simp [shiftZero]
    · rw [hσ a b y (.inr (.inr (by omega))), add_zero]
theorem stream_shiftZero_ne (x : Proc p 1) {k : ℕ} (hk : k ≠ 0) :
    x.stream (ω + shiftZero r σ κ β) (.inr ()) k = x.stream ω (.inr ()) k := by
  funext a b
  unfold Proc.stream
  split_ifs
  · rfl
  · rfl
  · funext y
    simp only [Table.streams]
    split_ifs
    · simp [shiftZero, hk]
    · rfl
theorem key_shiftZero (i : Fin p.N) : (ω + shiftZero r σ κ β).key r i = ω.key r i + κ i := by
  funext e; simp [Table.key, shiftZero]
theorem blind_shiftZero (a : Fin p.M) : (ω + shiftZero r σ κ β).blind r a = ω.blind r a + β a := by
  funext e; simp [Table.blind, shiftZero]
theorem keyOff_shiftZero : KeyOff r (ω + shiftZero r σ κ β) ω :=
  ⟨fun s hs => by
    rw [Prod.fst_add, Pi.add_apply, show (shiftZero r σ κ β).1 s = 0 from if_neg fun h => hs ⟨h.1, h.2.1⟩, add_zero],
    fun r' i e h => by simp [shiftZero, h], fun r' a e h => by simp [shiftZero, h]⟩
end Shift

theorem pair_lt {t y : ℕ} (ht : t < 2 ^ 30) (hy : y < 2 ^ 30) : Nat.pair t y < 2 ^ 60 :=
  (Nat.pair_lt_max_add_one_sq t y).trans_le ((Nat.pow_le_pow_left (show max t y + 1 ≤ 2 ^ 30 by omega) 2).trans (by norm_num))

theorem levels_length (hp : p.Ok) : p.levels.length ≤ 1025 := by
  obtain ⟨⟨-, -, -, hM⟩, -, -, -, -, -, hlv, hnd, -⟩ := hp
  rw [← List.toFinset_card_of_nodup hnd, ← card_range 1025]
  exact card_le_card fun l hl => mem_range.2 (by have := (hlv l (List.mem_toFinset.1 hl)).2; omega)

/-! ## The keys and one blind -/

section Forms
variable (sl : Key.Slots L) (eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq) (a₀ : Fin p.M) (δ : Ext Fq)
/-- The change of the blind that absorbs the change `eK` of the keys at the coin `δ`. -/
def blindGap : Ext Fq := -combine 0 (Key.flat eK) (p.N * L.ℓ * sl.d) δ
/-- The change of the values that a party deals: its key's, and for the helper `a₀` its blind's. -/
def valueGap : Role p → ℕ → Fq
  | .inr i => Key.flat (N := 1) fun _ => eK i
  | .inl a => fun c =>
    let off := if p.settingA then L.ℓ * sl.d else 0
    if c < off then (if h : a.val < p.N then Key.flat (N := 1) (fun _ => eK ⟨a.val, h⟩) c else 0)
    else if h : c - off < 16 then (if a = a₀ then blindGap sl eK δ ⟨c - off, h⟩ else 0) else 0

theorem flat_one (x : Fin L.ℓ → Fin sl.d → Fq) (e : Fin L.ℓ) (c : Fin sl.d) :
    Key.flat (N := 1) (fun _ => x) (e.val * sl.d + c.val) = x e c := by
  have hlt : e.val * sl.d + c.val < 1 * L.ℓ * sl.d := by
    have : (e.val + 1) * sl.d ≤ L.ℓ * sl.d := Nat.mul_le_mul_right _ e.2
    have := c.2
    rw [one_mul]; rw [Nat.succ_mul] at *; omega
  unfold Key.flat
  rw [dif_pos hlt]
  have e1 : finProdFinEquiv.symm (⟨_, hlt⟩ : Fin (1 * L.ℓ * sl.d)) = (finProdFinEquiv ((0 : Fin 1), e), c) := by
    rw [Equiv.symm_apply_eq]
    ext
    simp [finProdFinEquiv, mul_comm, add_comm]
  simp only [e1, Equiv.symm_apply_apply]

theorem dealtValues_shift (ω : Table p L) (r : Run p) (σ : Role p → Role p → ℕ → Fq) (a : Role p) :
    dealtValues sl (ω + shiftZero r σ (fun i e => sl.elt (eK i e)) fun a => if a = a₀ then blindGap sl eK δ else 0) r a =
      dealtValues sl ω r a + valueGap sl eK a₀ δ a := by
  have hk : ∀ i, keyValues sl (ω.key r i + fun e => sl.elt (eK i e)) =
      keyValues sl (ω.key r i) + Key.flat (N := 1) fun _ => eK i := fun i => by
    funext u
    unfold keyValues
    rw [Pi.add_apply, ← Key.flat_add]
    congr 1
    funext _ e c
    simp only [Key.Slots.coords, Key.Slots.elt, Pi.add_apply, map_add, LinearEquiv.apply_symm_apply]
  rcases a with a | i
  · funext c
    simp only [dealtValues, valueGap, key_shiftZero, blind_shiftZero, Pi.add_apply, hk]
    by_cases ha : a = a₀ <;> simp only [ha, if_true, if_false] <;> split_ifs <;> simp
  · simp only [dealtValues, valueGap, key_shiftZero, hk]

theorem valueGap_key (hp : p.Ok) (i : Fin p.N) (e : Fin L.ℓ) (c : Fin sl.d) :
    valueGap sl eK a₀ δ (keyDealer i) (e.val * sl.d + c.val) = eK i e c ∧ e.val * sl.d + c.val < dealtCount sl (keyDealer i) := by
  have hlt : e.val * sl.d + c.val < L.ℓ * sl.d := by
    have : (e.val + 1) * sl.d ≤ L.ℓ * sl.d := Nat.mul_le_mul_right _ e.2
    have := c.2
    rw [Nat.succ_mul] at *; omega
  unfold keyDealer
  split_ifs with h
  · simp only [valueGap, dealtCount, h.1, if_true, if_pos hlt, dif_pos i.2, flat_one]
    exact ⟨trivial, by omega⟩
  · simp only [valueGap, dealtCount, flat_one]
    exact ⟨trivial, hlt⟩
theorem valueGap_blind (a : Fin p.M) (e : Fin 16) :
    valueGap sl eK a₀ δ (.inl a) ((if p.settingA then L.ℓ * sl.d else 0) + e.val) =
      (if a = a₀ then blindGap sl eK δ e else 0) ∧
    (if p.settingA then L.ℓ * sl.d else 0) + e.val < dealtCount (p := p) sl (.inl a) := by
  refine ⟨?_, by have := e.2; simp only [dealtCount]; omega⟩
  simp only [valueGap, Nat.add_sub_cancel_left, dif_pos e.2]
  rw [if_neg (by omega)]
theorem valueGap_bad (hp : p.Ok) (hK : ∀ i ∈ p.Cs, eK i = 0) (ha₀ : a₀ ∉ p.Ch) {a : Role p} (ha : a.Bad) :
    valueGap sl eK a₀ δ a = 0 := by
  have z : Key.flat (N := 1) (fun _ => (0 : Fin L.ℓ → Fin sl.d → Fq)) = 0 := by
    funext u; unfold Key.flat; split_ifs <;> rfl
  rcases a with a | i
  · funext c
    simp only [valueGap]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals first | rfl | omega | (subst_vars; exact absurd ha ha₀) | skip
    rw [hK _ (((hp.2.2.2.2.2.2.2.2.1 h1).2.2 a ⟨a.val, h3⟩ rfl).1 ha), z]
  · simp only [valueGap]
    rw [hK i ha, z]

/-- The weight at helper `b` of the move of a form: the value there of the polynomial that is zero on `C'` and one at the form's
lanes. -/
def formWeight (p : Setup) (b : Fin p.M) : Deal.Form → Fq
  | .share => zAt p b
  | .level l => (Deal.lift p.C' fun _ : Fin l => (1 : Fq)).eval (helperPt b)
theorem lift_const {M : ℕ} (C' : Finset (Fin M)) (l : ℕ) (v y : Fq) :
    (Deal.lift C' fun _ : Fin l => v).eval y = (Deal.lift C' fun _ : Fin l => (1 : Fq)).eval y * v := by
  have e : (Sum.elim 0 fun _ : Fin l => v : Fin M ⊕ Fin l → Fq) =
      v • (Sum.elim 0 fun _ : Fin l => (1 : Fq) : Fin M ⊕ Fin l → Fq) := by
    funext o; rcases o with o | o <;> simp
  unfold Deal.lift
  rw [e, map_smul, eval_smul, smul_eq_mul, mul_comm]
theorem combine_smul {N ℓ d : ℕ} (w : Fq) (x : Fin N → Fin ℓ → Fin d → Fq) (n : ℕ) (δ : Ext Fq) :
    combine 0 (Key.flat (w • x)) n δ = w • combine 0 (Key.flat x) n δ := by
  have hf : ∀ u, Key.flat (w • x) u = w * Key.flat x u := fun u => by unfold Key.flat; split_ifs <;> simp
  funext k
  simp only [combine, zero_add, Finset.sum_apply, Pi.smul_apply, Ext.scale, hf, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun u _ => by ring

/-- **The move of the honest holders' keys by `eK`**, with one honest helper's blind absorbing it at the coin `δ`: a shift of the
table in run `r`'s key generation that keeps its later takes, its masks and every dealing of forms, moves each honest helper's
points of the keys by the form's weight times `eK`, and keeps both combinations of the test of form at `δ`. -/
theorem exists_forms_shift (hp : p.Ok) (hld : L.ℓ * sl.d ≤ 3124) (r : Run p) (hK : ∀ i ∈ p.Cs, eK i = 0) (ha₀ : a₀ ∉ p.Ch) :
    ∃ θ : Table p L, ∀ ω : Table p L, KeyOff r (ω + θ) ω ∧
      (∀ (x : Proc p 1) k, k ≠ 0 → x.stream (ω + θ) (.inr ()) k = x.stream ω (.inr ()) k) ∧
      (∀ x : Proc p 1, x.run = r → x.maskStreams (ω + θ) = x.maskStreams ω) ∧
      (∀ i, (ω + θ).key r i = ω.key r i + fun e => sl.elt (eK i e)) ∧
      (∀ x : Proc p 1, x.run = r → ¬ x.party.Bad → formsSent sl (ω + θ) x = formsSent sl ω x) ∧
      ∀ (π : State p L) b, b ∉ p.Ch →
        (cellForms sl (ω + θ) π r b).key = (cellForms sl ω π r b).key + zAt p b • eK ∧
        (∀ l ∈ p.levels, (cellForms sl (ω + θ) π r b).keyAt l =
          (cellForms sl ω π r b).keyAt l + formWeight p b (.level l) • eK) ∧
        (cellForms sl (ω + θ) π r b).shareComb δ = (cellForms sl ω π r b).shareComb δ ∧
        ∀ l ∈ p.levels, (cellForms sl (ω + θ) π r b).levelComb l δ = (cellForms sl ω π r b).levelComb l δ := by
  have hp' := hp
  obtain ⟨⟨hκ, -, hD, hM⟩, -, -, hN, -, -, hlv, -, -, hlen⟩ := hp
  have hhM : p.h ≤ p.M := by unfold Geometry.D₀ at hD; omega
  have hC := Key.card_C' p hp'
  have hl : ∀ κ' ∈ p.levels, 1 ≤ κ' ∧ κ' ≤ p.M := fun l h => ⟨hκ.trans (hlv l h).1, by have := (hlv l h).2; omega⟩
  have hS : ∀ a : Role p, #(formSeedsOf a) = p.h := fun a => by
    rcases a with a | a <;> exact Deal.card_within hhM
  have lift := fun (k : ℕ) (hk : k ≤ 1024) (ℓ : Fin k → Fq) => Deal.lift_holds p.M k p.C' ℓ hM hk
  choose σ hσ0 hσ using fun a : Role p => Deal.formMoves p.M p.h (dealtCount sl a) p.levels (formSeedsOf a) a.helper p.Ch
    (valueGap sl eK a₀ δ a) (fun c => Deal.lift p.C' fun _ : Fin 1 => valueGap sl eK a₀ δ a c)
    (fun κ' c => Deal.lift p.C' fun _ : Fin κ' => valueGap sl eK a₀ δ a c) hM (hS a) hl
    (fun c => ⟨(lift 1 (by omega) _).1.trans (by omega),
      by simpa [lanePt] using (lift 1 (by omega) fun _ => valueGap sl eK a₀ δ a c).2.2 0,
      fun b hb => (lift 1 (by omega) _).2.1 b (mem_union_left _ hb)⟩)
    (fun κ' hκ' c => ⟨(lift κ' (by have := hl κ' hκ'; omega) _).1.trans (by omega),
      fun s => (lift κ' (by have := hl κ' hκ'; omega) _).2.2 s,
      fun b hb => (lift κ' (by have := hl κ' hκ'; omega) _).2.1 b (mem_union_left _ hb)⟩)
  let σ' : Role p → Role p → ℕ → Fq := fun a b => match b with | .inl b => if a.Bad then 0 else σ a b | .inr _ => 0
  have hlev := levels_length hp'
  have hσ' : ∀ a b y, a.Bad ∨ b.Bad ∨ p.len ≤ y → σ' a b y = 0 := by
    rintro a (b | b) y h
    · simp only [σ']
      split_ifs with ha
      · rfl
      refine hσ0 a b y ((h.resolve_left ha).imp id fun hy hm => ?_)
      have hn : dealtCount sl a ≤ 3140 := by rcases a with a | a <;> simp only [dealtCount] <;> (try split_ifs) <;> omega
      have : y < 2 ^ 60 := by
        simp only [Deal.formPlaces, mem_union, mem_image, mem_product, mem_range, List.mem_toFinset] at hm
        rcases hm with ⟨⟨c, f⟩, ⟨hc, hf⟩, rfl⟩ | ⟨c, hc, rfl⟩
        · refine pair_lt ?_ (by simp only at hc; omega)
          cases f with
          | share => simp [Deal.Form.use, Deal.Use.tag]
          | level l => have := hl l (Deal.Forms.level_mem hf); simp only [Deal.Form.use, Deal.Use.tag]; omega
        · have := Nat.mul_le_mul hn (show p.levels.length + 1 ≤ 1026 by omega)
          exact pair_lt (by simp [Deal.Use.tag]) (by omega)
      omega
    · rfl
  refine ⟨shiftZero r σ' (fun i e => sl.elt (eK i e)) fun a => if a = a₀ then blindGap sl eK δ else 0, fun ω =>
    ⟨keyOff_shiftZero ω _ _, fun x k hk => stream_shiftZero_ne ω _ _ x hk, fun x hx => ?_, key_shiftZero ω _ _,
      fun x hx hb => ?_, fun π b hb => ?_⟩⟩
  · funext j
    simp only [Proc.maskStreams, stream_shiftZero ω _ _ hσ' x hx, σ', add_zero]
  · funext b
    unfold formsSent
    rw [hx, dealtValues_shift, ← (hσ x.party (dealtValues sl ω r x.party)
      fun b' => x.stream ω (.inr ()) 0 x.party (.inl b')).1 b]
    congr 1
    funext b'
    simp only [stream_shiftZero ω _ _ hσ' x hx, σ', if_neg hb, Pi.add_apply]
  have hx := cellProc_party sl π r b
  have form : ∀ (a : Role p) (c : ℕ) (f : Deal.Form) (got : List Fq), c < dealtCount sl a → f ∈ Deal.forms p.levels →
      Deal.formTaken p.levels (formSeedsOf a) a.helper
        (dealtValues sl (ω + shiftZero r σ' (fun i e => sl.elt (eK i e)) fun a => if a = a₀ then blindGap sl eK δ else 0) r a)
        (fun b' => (cellProc sl π r b).stream (ω + shiftZero r σ' (fun i e => sl.elt (eK i e))
          fun a => if a = a₀ then blindGap sl eK δ else 0) (.inr ()) 0 a (.inl b')) b got c f =
      Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω r a)
        (fun b' => (cellProc sl π r b).stream ω (.inr ()) 0 a (.inl b')) b got c f +
          formWeight p b f * valueGap sl eK a₀ δ a c := by
    intro a c f got hc hf
    simp only [dealtValues_shift, stream_shiftZero ω _ _ hσ' _ hx.2, σ']
    by_cases ha : a.Bad
    · simp only [if_pos ha, valueGap_bad sl eK a₀ δ hp' hK ha₀ ha, add_zero, Pi.zero_apply, mul_zero]
    · simp only [if_neg ha]
      refine ((hσ a _ _).2 b hb got c hc f hf).trans ?_
      congr 1
      cases f with
      | share => exact Key.liftOne p hp' _ _
      | level l => exact lift_const _ _ _ _
  have t5 : 0 < takesIn fiveTakes := by decide
  have mem : ∀ l ∈ p.levels, Deal.Form.level l ∈ Deal.forms p.levels := fun l h => by simp [Deal.forms, h]
  have share : Deal.Form.share ∈ Deal.forms p.levels := by simp [Deal.forms]
  have k1 : (cellForms sl (ω + shiftZero r σ' (fun i e => sl.elt (eK i e)) fun a => if a = a₀ then blindGap sl eK δ else 0)
      π r b).key = (cellForms sl ω π r b).key + zAt p b • eK := by
    funext i e c
    simp only [cellForms, Proc.forms, hx.1, hx.2, if_pos t5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [form _ _ _ _ (valueGap_key sl eK a₀ δ hp' i e c).2 share, (valueGap_key sl eK a₀ δ hp' i e c).1]; rfl
  have k2 : ∀ l ∈ p.levels, (cellForms sl (ω + shiftZero r σ' (fun i e => sl.elt (eK i e))
      fun a => if a = a₀ then blindGap sl eK δ else 0) π r b).keyAt l =
        (cellForms sl ω π r b).keyAt l + formWeight p b (.level l) • eK := fun l hl => by
    funext i e c
    simp only [cellForms, Proc.forms, hx.1, hx.2, if_pos t5, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [form _ _ _ _ (valueGap_key sl eK a₀ δ hp' i e c).2 (mem l hl), (valueGap_key sl eK a₀ δ hp' i e c).1]
  have b1 : ∀ a e, (cellForms sl (ω + shiftZero r σ' (fun i e => sl.elt (eK i e)) fun a => if a = a₀ then blindGap sl eK δ else 0)
      π r b).blind a e = (cellForms sl ω π r b).blind a e + zAt p b * if a = a₀ then blindGap sl eK δ e else 0 := fun a e => by
    simp only [cellForms, Proc.forms, hx.1, hx.2, if_pos t5]
    rw [form _ _ _ _ (valueGap_blind sl eK a₀ δ a e).2 share, (valueGap_blind sl eK a₀ δ a e).1]; rfl
  have b2 : ∀ l ∈ p.levels, ∀ a e, (cellForms sl (ω + shiftZero r σ' (fun i e => sl.elt (eK i e))
      fun a => if a = a₀ then blindGap sl eK δ else 0) π r b).blindAt l a e =
        (cellForms sl ω π r b).blindAt l a e + formWeight p b (.level l) * if a = a₀ then blindGap sl eK δ e else 0 :=
    fun l hl a e => by
      simp only [cellForms, Proc.forms, hx.1, hx.2, if_pos t5]
      rw [form _ _ _ _ (valueGap_blind sl eK a₀ δ a e).2 (mem l hl), (valueGap_blind sl eK a₀ δ a e).1]
  refine ⟨k1, k2, Key.absorbs _ _ a₀ δ p.levels _ (fun l => formWeight p b (.level l) • eK) k1 k2
    (fun a ha => ⟨funext fun e => by rw [b1, if_neg ha, mul_zero, add_zero],
      fun l hl => funext fun e => by rw [b2 l hl, if_neg ha, mul_zero, add_zero]⟩) (funext fun e => ?_) fun l hl => funext fun e => ?_⟩
  · rw [b1, if_pos rfl, combine_smul]; simp [blindGap, sub_eq_add_neg]
  · rw [b2 l hl, if_pos rfl, combine_smul]; simp [blindGap, sub_eq_add_neg]
end Forms

/-! ## The masks -/

/-- **The move of the masks** for a move of the helpers' kept values by `Z_{C'}` times `Δ`: a shift of the table in run `r`'s key
generation that keeps its later takes, its keys, blinds and forms, and under which each honest helper sends the holders the same
with its values moved, and each holder's point of its mask of value `v` moves by `Z_{C'} Δ_v Z`. -/
theorem exists_mask_shift (hp : p.Ok) (sl : Key.Slots L) (hld : L.ℓ * sl.d ≤ 3124) (r : Run p) (Δ : ℕ → Fq) :
    ∃ θ : Table p L, ∀ ω : Table p L, KeyOff r (ω + θ) ω ∧ (ω + θ).2 = ω.2 ∧
      (∀ (x : Proc p 1) k, k ≠ 0 → x.stream (ω + θ) (.inr ()) k = x.stream ω (.inr ()) k) ∧
      (∀ (x : Proc p 1) a b, x.run = r → x.stream (ω + θ) (.inr ()) 0 a (.inl b) = x.stream ω (.inr ()) 0 a (.inl b)) ∧
      ∀ (x : Proc p 1) a, x.run = r → x.party = .inl a → a ∉ p.Ch →
        let S := Deal.maskSeeds p.N p.T a.val
        let n := heldCount p.N sl.d
        (∀ (w w' : ℕ → Fq), (∀ v < n, w' v = w v + zAt p a * Δ v) →
          ∀ v < n, Deal.masked S (x.maskStreams (ω + θ)) w' v = Deal.masked S (x.maskStreams ω) w v) ∧
        (∀ j, Deal.maskSent S (x.maskStreams (ω + θ)) n j = Deal.maskSent S (x.maskStreams ω) n j) ∧
        ∀ j got, ∀ v < n, Deal.maskTaken S (x.maskStreams (ω + θ)) j got v =
          Deal.maskTaken S (x.maskStreams ω) j got v + zAt p a * Δ v * Bare.vanishing p.Cs' (Layer.point j) := by
  obtain ⟨⟨Z, hZ, hZ0, hZC, hZj⟩, -⟩ := Key.offsetB p hp
  have hp' := hp
  obtain ⟨-, -, hTN, hN, -, -, -, -, -, hlen⟩ := hp
  choose σ hσ0 hσ using fun a : Fin p.M => Deal.maskMoves p.N p.T (heldCount p.N sl.d) (Deal.maskSeeds p.N p.T a.val) p.Cs
    (fun v => C (zAt p a * Δ v) * Z) hN (Deal.card_within hTN)
    fun v => ⟨(natDegree_C_mul_le _ _).trans_lt hZ, fun j hj => by rw [eval_mul, hZC j (mem_union_left _ hj), mul_zero]⟩
  let σ' : Role p → Role p → ℕ → Fq := fun a b => match a, b with
    | .inl a, .inr j => if a ∈ p.Ch then 0 else σ a j
    | _, _ => 0
  have hd : sl.d ≤ 3124 := by
    have : 1 ≤ L.ℓ := (sl.slot 0).pos
    exact (Nat.le_mul_of_pos_left _ this).trans hld
  have hσ' : ∀ a b y, a.Bad ∨ b.Bad ∨ p.len ≤ y → σ' a b y = 0 := by
    rintro (a | a) (b | j) y h
    · rfl
    · simp only [σ']
      split_ifs with ha
      · rfl
      refine hσ0 a j y ((h.resolve_left ha).imp id fun hy hm => ?_)
      have hn : heldCount p.N sl.d < 2 ^ 30 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul_right 256 hN) hd
        unfold heldCount; omega
      have : y < 2 ^ 60 := by
        simp only [Deal.maskPlaces, mem_union, mem_image, mem_range] at hm
        rcases hm with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> exact pair_lt (by simp [Deal.Use.tag]) (by omega)
      omega
    · rfl
    · rfl
  refine ⟨shiftZero r σ' 0 0, fun ω => ⟨keyOff_shiftZero ω _ _, ?_, fun x k hk => stream_shiftZero_ne ω _ _ x hk,
    fun x a b hx => ?_, fun x a hx ha hb => ?_⟩⟩
  · refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> simp [shiftZero]
  · rw [stream_shiftZero ω _ _ hσ' x hx]
    rcases a with a | a <;> exact add_zero _
  have e : x.maskStreams (ω + shiftZero r σ' 0 0) = x.maskStreams ω + σ a := by
    funext j
    simp only [Proc.maskStreams, stream_shiftZero ω _ _ hσ' x hx, ha, σ', if_neg hb, Pi.add_apply]
  intro S n
  rw [e]
  refine ⟨fun w w' hw v hv => ?_, (hσ a _ 0).2.1, fun j got v hv => ?_⟩
  · rw [← (hσ a (x.maskStreams ω) w).1 v hv]
    simp only [Deal.masked, hw v hv, Pi.add_apply, eval_mul, eval_C, hZ0, mul_one, S]
  · by_cases hj : j ∈ p.Cs
    · simp only [Deal.maskTaken, Pi.add_apply, fun y => hσ0 a j y (.inl hj), add_zero, ← hZj, hZC j (mem_union_left _ hj), mul_zero]
    · rw [(hσ a _ 0).2.2 j hj got v hv, eval_mul, eval_C, hZj]
end GyreHelped.Engine.KeyLink
