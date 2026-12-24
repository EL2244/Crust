import Refine.GraupelKeygen.Witness.Calls
/-! # Calls whose rows add the error, and whose pull is their adjoint -/
noncomputable section
namespace Refine.GraupelKeygen.Witness.Able
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes roundedQuotient)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs coefficient ofFirst)

/-- With zero halves, only the signing-key row reads the secrets. -/
def errors : Errors := ⟨0, fun i b j => match i with
  | .inl i => if b.val = 0 ∧ j.val < 1280 ∧ i.val = At.s + j then roundedQuotient q else 0
  | .inr _ => 0⟩
def residues (ps : List ℕ) (n : ℕ) (e : List ℤ) : List ℕ :=
  (upTo ps.length fun i => upTo n fun k => ((e.getD k 0 : ℤ) : ZMod (ps.getD i 0)).val).flatten
def pulled (p : ℕ) (η : Fin 61440 → ZMod p) (α : Fin 55 → ZMod p) : Pulled p :=
  ⟨fun i => -∑ b : Fin 54 with ∃ l, prime l = p ∧ l ∈ holds b.castSucc, α b.castSucc * ∑ j, η j * errors.lin (.inl i) b j, 0, 0⟩
def adding (π : ℕ → Stream) (κ : (c p : ℕ) → ℕ → ZMod p) : Outside :=
  { quiet π κ with mainRow := fun _ _ _ _ _ s _ e => residues s.primes s.count e, pull := fun p η _ α => pulled p η α }
def wanted (p : ℕ) (η α : List ℕ) : List ℕ :=
  List.ofFn fun i => ((pulled p (fun j => (η.getD j 0 : ℕ)) fun b => (α.getD b 0 : ℕ)).secrets i).val
def Pulls (L : List ℕ) (w : graupel_fhe.adjoint.Weights) : Prop :=
  let parts := [w.main, w.square, w.opening, w.lock_keys, w.lock_products, w.signing].map (·.val)
  parts.map List.length = [61440, 61440, 15360, 4800, 76800, 2816] ∧ nats parts.flatten = L ∧
    nats w.gamma.val = List.replicate 128 0 ∧ w.constant.val = 0
@[reducible] def hollow : moulin_unaided.Ext where
  hash _ := 0
  g _ _ := 0
  prf _ _ _ := 0
  shake256 _ := 0
  shake128 _ := 0
  ext_kem_public _ := fail .panic
  ext_encapsulate _ _ := fail .panic
  ext_decapsulate _ _ := fail .panic
@[reducible] def adder (π : ℕ → Stream) (κ : (c p : ℕ) → ℕ → ZMod p) : graupel_keygen.Ext :=
  { calm π κ with
    toMoulinUnaided := hollow
    ext_main_row := fun _ r _ e => words .U32 (residues (nats r.primes.val) r.count.val (ints e.val))
    ext_pull_back := fun _ p η _ _ _ α => pick (Pulls (wanted p.val (nats η.val) (nats α.val))) }

theorem exists_words {l : List ℕ} (h : l.length < 2 ^ 32) (hx : ∀ x ∈ l, x < 2 ^ 64) : ∃ v : alloc.vec.Vec U64, nats v.val = l :=
  let ⟨v, _, hv⟩ := spec_imp_exists (words_spec .U64 l (small_fits h) hx); ⟨v, hv⟩
theorem exists_pulls {L : List ℕ} (h : L.length = 222656) (hx : ∀ x ∈ L, x < 2 ^ 64) : ∃ w, Pulls L w := by
  have piece (a n) (hn : a + n ≤ 222656) : ∃ v : alloc.vec.Vec U64, nats v.val = (L.drop a).take n ∧ v.val.length = n := by
    have e : ((L.drop a).take n).length = n := by rw [List.length_take, List.length_drop]; omega
    obtain ⟨v, hv⟩ := exists_words (l := (L.drop a).take n) (by omega) fun x hx' => hx x (List.mem_of_mem_drop (List.mem_of_mem_take hx'))
    exact ⟨v, hv, by rw [← nats_length, hv, e]⟩
  obtain ⟨a, ha, la⟩ := piece 0 61440 (by norm_num)
  obtain ⟨b, hb, lb⟩ := piece 61440 61440 (by norm_num)
  obtain ⟨c, hc, lc⟩ := piece 122880 15360 (by norm_num)
  obtain ⟨d, hd, ld⟩ := piece 138240 4800 (by norm_num)
  obtain ⟨e, he, le⟩ := piece 143040 76800 (by norm_num)
  obtain ⟨f, hf, lf⟩ := piece 219840 2816 (by norm_num)
  obtain ⟨g, hg⟩ := exists_words (l := List.replicate 128 0) (by simp) fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num
  refine ⟨⟨a, b, c, d, e, f, g, 0#u64⟩, by simp only [List.map_cons, List.map_nil, la, lb, lc, ld, le, lf], ?_, hg, rfl⟩
  have join (a n m k) (hk : k = a + n) : (L.drop a).take n ++ (L.drop k).take m = (L.drop a).take (n + m) := by
    rw [hk, List.take_add, List.drop_drop]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, nats_append, ha, hb, hc, hd, he, hf, List.append_nil]
  rw [join _ _ _ _ (by norm_num), join _ _ _ _ (by norm_num), join _ _ _ _ (by norm_num), join _ _ _ _ (by norm_num), join _ _ _ _ (by norm_num),
    List.drop_zero, List.take_of_length_le (by omega)]
theorem cast_below {ty m n} [NeZero m] {l : List (UScalar ty)} {v : Fin n → ZMod m} (h : Below m l v) :
    (fun j : Fin n => (((nats l).getD j 0 : ℕ) : ZMod m)) = v := funext fun j => by
  rw [show nats l = _ from h, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, ZMod.natCast_zmod_val]
theorem residues_formed {r} (hr : r < 72) (e) : Formed (shape r) (residues (shape r).primes (shape r).count e) :=
  ⟨grid_length _ _ _, fun i hi k hk => by
    have : NeZero ((shape r).primes.getD i 0) := ⟨by have := (prime_pos hr hi).1; omega⟩
    rw [residues, grid_get 0 _ hi hk]; exact ZMod.val_lt _⟩

variable (π : ℕ → Stream) (κ : (c p : ℕ) → ℕ → ZMod p)
theorem lawful (w : Wide) : @Lawful (adder π κ) (adding π κ) := by
  obtain ⟨-, ⟨k1, k2, k3, k4, k5⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, pt, f1, f2, f3, -, -, f6⟩ := Witness.lawful π κ w
  letI := adder π κ
  refine ⟨w, ⟨k1, k2, k3, k4, k5⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, pt, ⟨f1, f2, f3,
    fun _ _ _ _ _ _ _ _ _ _ => (spec_ok _).2 fun row s c e hrow hs _ _ => ?_,
    (spec_ok _).2 fun l p η α _ _ _ η' α' hp hη hα _ _ _ => ?_, f6⟩⟩
  · obtain ⟨r, hr, rfl⟩ := shape_of (List.mem_of_mem_drop hs)
    have fo := residues_formed hr (ints e.val)
    obtain ⟨-, a, -, b, c, -⟩ := shape_fine r hr
    have d : (shape r).count ≤ 61440 := by rw [c]; split <;> omega
    show words .U32 (residues (nats row.primes.val) row.count.val (ints e.val)) ⦃ _ ⦄
    rw [hrow.2.2.1, hrow.2.2.2]
    refine spec_mono (words_spec _ _ (small_fits (by rw [fo.1]; nlinarith)) fun x hx => ?_) fun v hv => ⟨hv, hv ▸ fo⟩
    obtain ⟨y, hy, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    have : NeZero ((shape r).primes.getD i 0) := ⟨by have := (prime_pos hr hi).1; omega⟩
    refine (ZMod.val_lt _).trans ?_
    rw [List.getD_eq_getElem _ _ hi]
    exact (chain_fine _ (List.mem_cons_of_mem _ (b _ (List.getElem_mem hi)))).2.2.trans (by decide)
  · have m : prime l ∈ q :: chainPrimes := List.mem_cons_of_mem _ (prime_chain ▸ List.mem_ofFn.2 ⟨l, rfl⟩)
    have : NeZero (prime l) := ⟨(chain_fine _ m).1.pos.ne'⟩
    show pick (Pulls (wanted p.val (nats η.val) (nats α.val))) ⦃ _ ⦄
    rw [hp, wanted, cast_below hη, cast_below hα]
    refine spec_mono (pick_spec (exists_pulls (List.length_ofFn ..) fun x hx => ?_)) fun v ⟨a, b, c, d⟩ => ⟨a, b, below_zero c, d.trans ZMod.val_zero.symm⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (ZMod.val_lt _).trans ((chain_fine _ m).2.2.trans (by norm_num))
theorem prime_inj : Function.Injective prime := by decide +kernel
theorem weighs (v : Public) : Weighs (adding π κ) v errors := fun l η α => by
  refine ⟨fun i => congrArg Neg.neg (sum_congr (filter_congr fun b _ => ⟨fun ⟨l', e, h⟩ => prime_inj e ▸ h, fun h => ⟨l, rfl, h⟩⟩) fun _ _ => rfl),
    fun k => ?_, ?_⟩ <;> simp [adding, pulled, errors]
theorem answers (c : Coins') (v : Public) : Answers (adding (rowsOf c) (weightsOf c)) v c := Witness.answers c v

/-! ## The zero table -/
theorem offset_far : ∀ r < 72, r ≠ 0 → 15360 ≤ Join.offset' r := by decide +kernel
/-- The error that makes row r zero on the values ξ. -/
theorem error_at (ξ γ : ℕ → ℤ) {r k} (hr : r < 72) (hk : k < (shape r).count) :
    let b := Fin.ofNat 54 ((offset r + k) / 61440); let j := Fin.ofNat 61440 (offset r + k)
    errors.ct b j - ∑ i, errors.lin i b j * i.elim (fun i => ξ i.val) (fun k => γ k.val) =
      if r = 0 ∧ k < 1280 then -(roundedQuotient q * ξ (At.s + k)) else 0 := by
  intro b j
  have fit := (shape_fine r hr).2.2.2.2.2.1
  have hb : b.val = (offset r + k) / 61440 := Nat.mod_eq_of_lt (by omega)
  have hj : j.val = (offset r + k) % 61440 := rfl
  rw [Fintype.sum_sum_type]
  simp only [errors, Pi.zero_apply, Sum.elim_inl, zero_mul, sum_const_zero, add_zero, zero_sub]
  split_ifs with h
  · obtain ⟨rfl, h⟩ := h
    have o : offset 0 = 0 := by rw [Join.offset_is]; decide +kernel
    rw [Fintype.sum_eq_single (⟨At.s + k, by simp only [At.s, At.a]; omega⟩ : Fin At.a) fun i hi =>
      by rw [if_neg fun e => hi (Fin.ext (by simp only; omega)), zero_mul], if_pos ⟨by omega, by omega, by simp only; omega⟩]
  · rw [sum_eq_zero fun i _ => ?_, neg_zero]
    rw [if_neg fun e => h ?_, zero_mul]
    by_cases r0 : r = 0
    · subst r0
      have o : offset 0 = 0 := by rw [Join.offset_is]; decide +kernel
      exact ⟨rfl, by omega⟩
    · have := offset_far r hr r0
      rw [← Join.offset_is] at this; omega
theorem ofFirst_zero (n) : ofFirst n (fun _ => 0) = 0 := by
  unfold ofFirst; simp only [ite_self]; exact map_zero _
theorem small_zero (seed) (ξ e : ℕ → ℤ) {r} (hr : r < 4)
    (he : ∀ k < 15360, e k = if r = 0 ∧ k < 1280 then -(roundedQuotient q * ξ (At.s + k)) else 0) : smallRow (adding π κ) seed ξ (shape r) e = 0 := by
  have u (n) : (uniform (adding π κ) seed (shape r)).getD n 0 = 0 := by
    by_cases h : n < (uniform (adding π κ) seed (shape r)).length
    · have := List.getElem_mem h
      rw [List.getD_eq_getElem _ _ h]
      generalize (uniform (adding π κ) seed (shape r))[n] = x at this ⊢
      obtain ⟨p, -, hx⟩ := List.mem_flatMap.1 this
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact ZMod.val_zero
    · exact List.getD_eq_default _ _ (by omega)
  have kind : (shape r).kind = .SigningKey ↔ r = 0 := by interval_cases r <;> decide +kernel
  unfold smallRow
  simp only [u, ofLimbs, mul_zero, Nat.cast_zero, sum_const_zero, ofFirst_zero, zero_mul, sub_zero, kind]
  split_ifs with h
  · unfold ofFirst
    rw [← map_smul, ← map_add, ← map_zero (Graupel.coefficients).symm]
    refine congrArg _ (funext fun k => ?_)
    have := k.2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, if_pos (show k.val < 15360 by omega), he k (by omega), h, true_and, smul_eq_mul]
    split_ifs <;> simp
  · rw [add_zero, ← ofFirst_zero 15360]
    unfold ofFirst
    refine congrArg _ (funext fun k => ?_)
    split_ifs with hk
    · show ((e k : ℤ) : ZQ) = 0
      rw [he k hk, if_neg fun x => h x.1, Int.cast_zero]
    · rfl
theorem row_zero (seed) (ξ γ e : ℕ → ℤ) {r} (hr : r < 72)
    (he : ∀ k < (shape r).count, e k = if r = 0 ∧ k < 1280 then -(roundedQuotient q * ξ (At.s + k)) else 0) :
    formRow (adding π κ) seed ξ γ (shape r) e = formRow (adding π κ) seed 0 0 (shape r) 0 := by
  have so := (shape_sort r hr).1
  have c := (shape_fine r hr).2.2.2.2.1
  by_cases h4 : r < 4
  · rw [if_pos h4] at so
    rw [formRow_small _ _ _ _ so, formRow_small _ _ _ _ so, small_zero π κ _ _ _ h4 fun k hk => he k (by rw [c, if_pos (by omega)]; exact hk),
      small_zero π κ _ _ _ h4 fun k _ => by simp]
  have z (k) (hk : k < (shape r).count) : e k = 0 := by rw [he k hk, if_neg fun x => h4 (by omega)]
  rw [if_neg h4] at so
  by_cases h24 : r < 24
  · rw [if_pos h24] at so
    rw [formRow_lock _ _ _ _ so, formRow_lock _ _ _ _ so]
    unfold cutRow
    exact upTo_congr fun i _ => upTo_congr fun k hk => by rw [z k hk]; rfl
  · rw [if_neg h24] at so
    rw [formRow_main _ _ _ _ so, formRow_main _ _ _ _ so, upTo_congr (g := 0) z]
    rfl
/-- The table of zeros, which holds the rows on zero values with no error. -/
def blank (seed : Bytes) : List (List ℕ) := (List.range 72).flatMap fun r => formRow (adding 0 0) seed 0 0 (shape r) 0
theorem adds : Adds (adding π κ) := fun _ _ _ _ _ _ a b n hn i hi k hk => by
  have : NeZero ((shape n).primes.getD i 0) := ⟨by have := (prime_pos hn hi).1; omega⟩
  have e (x : ℕ → ℤ) : (((residues (shape n).primes (shape n).count (upTo (shape n).count x)).getD ((shape n).count * i + k) 0 : ℕ) :
      ZMod ((shape n).primes.getD i 0)) = x k := by
    rw [residues, grid_get 0 _ hi hk, ZMod.natCast_zmod_val, List.getD_eq_getElem (upTo _ x) _ (by rw [upTo_length]; exact hk), upTo_getElem]
  exact (congrArg₂ (· + ·) (e _) (e _)).trans (Eq.trans (by simp) (congrArg₂ (· + ·) (e a) (e b)).symm)
theorem explains {v : Public} (h : v.limbs = blank v.seed) : Explains (adding π κ) v errors := ⟨adds π κ, fun ξ γ => by
  refine ⟨fun r k => _, ?_, fun _ _ _ _ => rfl⟩
  rw [h, formAll_eq, List.dropLast_concat]
  exact List.flatMap_congr fun r hr => (row_zero π κ _ ξ γ _ (List.mem_range.1 hr) fun k hk => error_at ξ γ (List.mem_range.1 hr) hk).symm⟩
theorem blank_fine (seed) : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < f.modulus) limbForms (blank seed) := by
  rw [limbForms_eq]
  refine forall₂_flatMap _ _ _ fun r hr => ?_
  rw [List.forall₂_map_left_iff]
  exact formRow_fine' _ _ _ _ (List.mem_range.1 hr)
end Refine.GraupelKeygen.Witness.Able
