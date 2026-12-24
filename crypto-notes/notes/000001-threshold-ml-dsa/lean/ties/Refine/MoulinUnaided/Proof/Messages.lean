import Refine.MoulinUnaided.Proof.Hand
import Refine.MoulinUnaided.Proof.Load
import Refine.MoulinUnaided.Proof.Convert
import Refine.MoulinUnaided.Proof.KeyEnd
import Refine.MoulinUnaided.Proof.Dealing
/-! # The messages of key generation, resharing and loading on code are the model's -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

theorem must_of {α : Type} [Inhabited α] {r : Result α} {p : α → Prop} (h : r ⦃ x => p x ⦄) : p (must r) := by
  obtain ⟨x, hx, hp⟩ := spec_imp_exists h
  have e : ∃ a, r = ok a := ⟨x, hx⟩
  rw [must, dif_pos e, Result.ok_injective (e.choose_spec.symm.trans hx)]
  exact hp
theorem must_eq {α : Type} [Inhabited α] {r : Result α} {a : α} (h : r ⦃ x => x = a ⦄) : must r = a := must_of h

/-! ## Reading results back -/
theorem group_congr {m m' : ℕ} {x : Fin m → Fp} {y : Fin m' → Fp} {g : ℕ} (hm : 3 * g + 2 < m) (hm' : 3 * g + 2 < m')
    (h : ∀ (a : ℕ) (_ : a < 3) h h', x ⟨3 * g + a, h⟩ = y ⟨3 * g + a, h'⟩) : group x g = group y g := by
  unfold group
  congr 1
  funext a
  have := a.isLt
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact h a a.isLt _ _
theorem group_ungroup {n m : ℕ} (v : Fin n → F) (r : Fin n) (hm : 3 * r.val + 2 < m) : group (ungroup (m := m) v) r = v r := by
  apply coords.injective
  funext c
  have := c.isLt
  rw [coords_group _ c (by omega), ungroup_at v r.isLt c]
/-- Words that hold, from place o on, the coordinates of v. -/
theorem readF_drop {n m o : ℕ} {l : List U64} {x : Fin m → Fp} (h : Below P l x) (v : Fin n → F) (hm : o + 3 * n ≤ m)
    (e : ∀ (r : Fin n) (c : Fin 3) h, x ⟨o + (3 * r + c), h⟩ = coords (v r) c) : readF (l.drop o) = v := by
  funext r
  apply coords.injective
  funext c
  have := c.isLt; have := r.isLt
  have lt : o + (3 * r.val + c.val) < m := by omega
  rw [readF, coords_group _ c (by omega), ← e r c lt, ← (h.at ⟨_, lt⟩).cast, readAs]
  simp [List.getElem!_eq_getElem?_getD]
theorem readF_eq {n : ℕ} {l : List U64} {v : Fin n → F} (h : Below P l (n := 3 * n) (ungroup v)) : readF l = v :=
  readF_drop (o := 0) h v (by omega) fun r c _ => by simpa using ungroup_at v r.isLt c _
theorem readF_one {a : Array U64 3#usize} {y : F} (h : Elt a y) : readF (n := 1) a.val 0 = y :=
  congrFun (readF_drop (o := 0) h (fun _ : Fin 1 => y) (by omega) fun r c _ => by simp [Fin.eq_zero r]) 0
theorem append_left' {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) {i : ℕ} (h : i < m) (h') :
    Fin.append u v ⟨i, h'⟩ = u ⟨i, h⟩ := Fin.append_left u v ⟨i, h⟩
theorem append_right' {α : Type} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) {i : ℕ} (h : i < n) (h') :
    Fin.append u v ⟨m + i, h'⟩ = v ⟨i, h⟩ := Fin.append_right u v ⟨i, h⟩
theorem readAuth_eq {l : List U64} {M : Auth} (h : Below P l (authValues M)) : readAuth l = M := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine readF_drop (o := 0) h M.1 (by omega) fun r c _ => ?_
    have := r.isLt; have := c.isLt
    simp only [Nat.zero_add, authValues]
    rw [append_left' _ _ (by omega), append_left' _ _ (by omega), ungroup_at _ r.isLt c]
  · refine congrFun (readF_drop (o := 2946) h (fun _ : Fin 1 => M.2.1) (by omega) fun r c _ => ?_) 0
    have := c.isLt
    simp only [authValues, Fin.val_eq_zero r, Nat.mul_zero, Nat.zero_add]
    rw [append_left' _ _ (by omega), append_right' _ _ c.isLt]
  · refine readF_drop (o := 2949) h M.2.2 (by omega) fun r c _ => ?_
    have := r.isLt; have := c.isLt
    exact (append_right' (m := 2946 + 3) _ _ (by omega) _).trans (ungroup_at _ r.isLt c _)
theorem readWide_eq {l : List U64} {x : Wide Fp} (h : Below P l (wideValues x)) : readWide l = x := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (h.at (Fin.castAdd 21 i)).cast.trans (Fin.append_left _ _ i)
  · refine Eq.trans ?_ ((h.at (Fin.natAdd _ i)).cast.trans (Fin.append_right _ _ i))
    simp [readWide, readAs, List.getElem!_eq_getElem?_getD]
theorem authValues_add (a b : Auth) : authValues a + authValues b = authValues (a + b) := by
  have u (x y : KeyVec) : (ungroup x : Fin 2946 → Fp) + ungroup y = ungroup (x + y) := by
    funext i; simp only [ungroup, Pi.add_apply]; split_ifs <;> simp
  funext i
  simp only [authValues, Prod.fst_add, Prod.snd_add, ← u, map_add]
  refine Fin.addCases (fun j => Fin.addCases (fun k => ?_) (fun k => ?_) j) (fun j => ?_) i <;> simp

theorem slotsAt_injective : Function.Injective slotsAt := fun t t' h => funext fun p => by
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨u, a⟩, rfl⟩ := (finProdFinEquiv (m := 2) (n := 3)).surjective j
  refine congrFun (Finite.injective_iff_surjective.2 KeyEnd.slot_surjective (a₁ := fun i => t (finProdFinEquiv (finProdFinEquiv (u, a), i)))
    (a₂ := fun i => t' (finProdFinEquiv (finProdFinEquiv (u, a), i))) (funext fun k => ?_)) i
  exact congrFun (coords.symm.injective (congrFun h (k, u))) a

namespace Code
variable (σ : Setup) (me : Fetched) (first : Bool)
theorem sliceP {n : ℕ} (x : Fin n → Fp) (h : n ≤ 2 ^ 31 := by norm_num) : Below P (slice (ty := .U64) σ x).val x :=
  σ.holds _ (exists_sliceP x h)
theorem sliceQ {n : ℕ} (x : Fin n → Fq) (h : n ≤ 2 ^ 31 := by norm_num) : Below q (slice (ty := .U32) σ x).val x :=
  σ.holds _ (exists_sliceQ x h)
theorem vecP {n : ℕ} (x : Fin n → Fp) (h : n ≤ 2 ^ 31 := by norm_num) : Below P (vec σ x).val x := σ.holds _ (exists_vecP x h)
theorem wordP (x : Fp) : Word (word (ty := .U64) σ x) x := σ.holds _ (exists_word p_fits x)
theorem wordQ (x : Fq) : Word (word (ty := .U32) σ x) x := σ.holds _ (exists_word q_fits x)
theorem weights_are (sid : Dig) (sd : LateSeed) (g : Weights) : WeightsAre (weights σ sid sd g) g := by
  have e := σ.weighs sid sd g
  have := must_of (@Wire.weighs (σ.weighing sid sd g) (arr 64#usize sid) _ sd (sliceP σ sd))
  rwa [show bytes (arr 64#usize sid).val = List.ofFn sid from bytes_arr 64#usize sid, e] at this
theorem matrix_is (rho : Rho) (A : Mat) : MatrixIs (matrix σ rho A) rho A :=
  must_of (@expand_spec (σ.expanding rho A) rho A (σ.expands rho A))
theorem take_all {ty : UScalarTy} {m n : ℕ} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) :
    Below m (l.take n) x := by rwa [List.take_of_length_le h.upto.1.le]
variable [X : Ext]

theorem checked_eq {sets δ} (h : List.Forall₂ (SetChecks first) sets δ) (len : sets.length ≤ 3) :
    checked σ sets ⦃ r => r = δ.sum ⦄ := by
  have e : (σ.hand fun v : alloc.vec.Vec _ => v.val = sets).val = sets :=
    σ.holds _ (to_vec (p := (· = sets)) ⟨_, rfl⟩ fun _ hl => hl ▸ small_le (by omega))
  exact spec_bind (checkShare first _ δ (e.symm ▸ h)) fun r hr => spec.ret (readF_one hr)
theorem keyClaims_eq {kept M rows} (h : KeptIs kept first M rows) (D : Auth) :
    keyClaims σ kept D ⦃ s => SetChecks first s (checks rows (keyRowClaim D)) ⦄ := by
  refine spec_bind (loads.2.2 kept first M rows _ D h (take_all (sliceP σ (authValues D)))) fun o ho => spec.ret ?_
  simpa using (shown _ _ _ o first _ rows _ _ ho (small_le (by norm_num))).2.2
theorem load_eq {kept M rows} (h : KeptIs kept first M rows) (l : Fp) (dealt D₀ : Auth) :
    load σ kept l dealt D₀ ⦃ v => v = Field.load.of (l • (dealt + D₀) - M) ⦄ := by
  refine spec_bind (sharings.1.1 _ _ _ _ _ (take_all (sliceP σ (authValues dealt))) (sliceP σ (authValues D₀))) fun sh hs => ?_
  rw [authValues_add] at hs
  exact spec_bind (loads.1 _ l sh.deref _ kept first M rows (wordP σ l) (by simpa using hs) h) fun v hv =>
    spec.ret (by rw [readAuth_eq hv])

/-! ## Key generation and resharing -/
variable {me} (fit : KeyingFits me) (gen : Bool)
include fit
omit X in
theorem made_is : AfterSeedIs ⟨(made σ me first).conversion, (made σ me first).test_bits, (made σ me first).t⟩ first me.keying ∧
    Carries (made σ me first).seed first (.refl _) (.refl _) me.keying.2.2.2.1 := by
  obtain ⟨c, hc⟩ := exists_carries first (.refl _) finSumFinEquiv _ fit.2.1 (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ := exists_carries first (.refl _) (.refl _) _ fit.2.2.1 (by norm_num) (by norm_num)
  obtain ⟨b, hb⟩ := exists_carries first (.refl (Fin 1)) (.refl _) _ (fun _ => fit.2.2.2.1) (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := exists_carries first finProdFinEquiv finSumFinEquiv _ fit.2.2.2.2 (by norm_num) (by norm_num)
  exact σ.holds (fun k : keygen.program.Kept => AfterSeedIs ⟨k.conversion, k.test_bits, k.t⟩ first me.keying ∧
    Carries k.seed first (.refl _) (.refl _) me.keying.2.2.2.1) ⟨⟨c, s, b, t, default⟩, ⟨hc, hb, ht⟩, hs⟩
omit X in
theorem moved_is : ConversionIs (moved σ me first).conversion first me.keying ∧
    Carries (moved σ me first).seed first (.refl _) (.refl _) me.keying.2.2.2.1 ∧
    KeptIs (moved σ me first).loaded first me.keying.1 me.keying.2.1 := by
  obtain ⟨c, hc⟩ := exists_carries first (.refl _) finSumFinEquiv _ fit.2.1 (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ := exists_carries first (.refl _) (.refl _) _ fit.2.2.1 (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := exists_kept first me.keying.1 me.keying.2.1
  exact σ.holds (fun k : reshare.program.Kept => ConversionIs k.conversion first me.keying ∧
    Carries k.seed first (.refl _) (.refl _) me.keying.2.2.2.1 ∧ KeptIs k.loaded first me.keying.1 me.keying.2.1)
    ⟨⟨c, s, k⟩, hc, hs, hk⟩
omit X in
theorem wide_are : IntsAre (ints (ty := .I128) σ (wideValues me.wide)).val (wideValues me.wide) :=
  have small (x : Fin (5 * 256 + 21) → ℤ) (h : size x ≤ 2 ^ 61) : IntsAre (ints (ty := .I128) σ x).val x :=
    σ.holds (fun s : Slice I128 => IntsAre s.val x) (exists_intSlice x (h.trans_lt (by decide)) (by norm_num))
  small _ fit.1
theorem firstMessage_eq (l : Fp) (dealt D₀ : Auth) :
    firstMessage σ me first gen l dealt D₀ ⦃ v => v = me.keying.first gen me.wide (l • (dealt + D₀)) ⦄ := by
  have conv {R} (h : ConversionIs R first me.keying) := converts.1 R first me.keying gen (l • (dealt + D₀)) _ me.wide h
    (wide_are σ fit) fit.1
  cases gen
  · refine spec_bind (load_eq σ first (moved_is σ first fit).2.2 l dealt D₀) ?_
    rintro _ rfl
    refine spec_bind (conv (moved_is σ first fit).1) fun v hv => spec.ret ?_
    rw [readWide_eq hv]; simp [KeyingShare.first, Field.of]
  · simp only [firstMessage, if_true, keyEnd.1]
    refine spec_bind (conv (made_is σ first fit).1.conversion) fun v hv => spec.ret ?_
    rw [readWide_eq hv]; simp [KeyingShare.first, Field.of]
theorem seedOpening_is :
    seedOpening σ me first gen ⦃ o => OpensAs o first (.refl _) me.keying.2.2.2.1 (fun _ => bare 0) 0 ⦄ := by
  cases gen
  · obtain ⟨S, hS, e⟩ := (moved_is σ first fit).2.1
    have zero : Elts (σ.hand fun c : Slice _ => Elts c.val (0 : Fin 4 → F)).val (0 : Fin 4 → F) :=
      σ.holds (fun c : Slice _ => Elts c.val (0 : Fin 4 → F)) (let ⟨v, hv⟩ := exists_elts (0 : Fin 4 → F) (by norm_num); ⟨v.deref, by simpa using hv⟩)
    refine spec_mono ((combine 4 3 _ first S 0 _ hS zero).2 le_rfl) fun o ho => ⟨3, S, _, ho, fun i y => ?_⟩
    rw [e i]; exact ⟨rfl, rfl⟩
  · exact spec_bind (keyEnd.2.1 _ first _ (made_is σ first fit).1 (made_is σ first fit).2) fun r hr => spec.ret hr.1
theorem seed_eq : seed σ me first gen ⦃ v => v = me.keying.seed ⦄ :=
  spec_bind (seedOpening_is σ first fit gen) fun o ho =>
    spec_bind (shown _ _ _ o first _ _ _ _ ho (small_le (by norm_num))).1 fun s hs => spec.ret (by
      rw [readF_eq hs]; simp [KeyingShare.seed])
theorem seedCheck_eq (sd : LateSeed) (D : Auth) : seedCheck σ me first gen sd D ⦃ δ => δ = me.keying.seedCheck gen sd D ⦄ := by
  refine spec_bind (seedOpening_is σ first fit gen) fun o ho => ?_
  have one := (shown _ _ _ o first _ _ _ _ ho (small_le (by norm_num))).2.1 _ sd (vecP σ sd)
  cases gen
  · refine spec_bind (keyClaims_eq σ first (moved_is σ first fit).2.2 D) fun x hx => ?_
    exact spec_mono (checked_eq σ first (.cons one (.cons hx .nil)) (by simp)) fun _ e => by simpa [KeyingShare.seedCheck, bare] using e
  · exact spec_mono (checked_eq σ first (.cons one .nil) (by simp)) fun _ e => by simpa [KeyingShare.seedCheck, bare] using e
variable {w : alloc.vec.Vec (Array I16 1280#usize)} {g : Weights} (hw : WeightsAre w g) (rho : Rho) (A : Mat) (D : Auth) (a : Vec 5 Fp) (db Xi : Fin 21 → Fp) (b : F) (t : Vec 6 Fp)
include hw
theorem genClaims_are : genClaims σ me first w rho A a db ⦃ o =>
    OpensAs o[0]! first (.refl (Fin 1)) (fun _ => me.keying.2.2.2.2.1) (fun _ => bitsClaim 0) 0 ∧
    OpensAs o[1]! first (.refl _) me.keying.2.2.1 (convClaim g 0) (fun ι => group (shift g 0 db) ι) ∧
    OpensAs o[2]! first finProdFinEquiv me.keying.2.2.2.2.2 (tildeClaim A 0) 0 ⦄ := by
  refine spec_bind (keyEnd.2.1 _ first _ (made_is σ first fit).1 (made_is σ first fit).2) fun r hr => ?_
  refine spec_bind (keyEnd.2.2.1 _ first _ _ rho A _ g _ a db hr.2.1 (matrix_is σ rho A) hw
    (sliceP σ _)) ?_
  rintro o ⟨o₀, o₁, o₂, e, h⟩
  exact spec.ret (by rw [e]; exact h)
theorem moveClaims_are : moveClaims σ me first w D a db ⦃ o =>
    OpensAs o first (.refl _) me.keying.2.2.1 (convClaim g 0) fun ι => group (shift g D db) ι ⦄ :=
  (converts.2.2.1 _ _ D a db (sliceP σ _) (sliceP σ _)).2 _ first _ _ g (moved_is σ first fit).1 hw
theorem opened_eq : opened σ me first gen w rho A D a db ⦃ v => v = me.keying.opened gen g A +
    if first then Field.opened.of (fun ι => group (shift g (if gen then 0 else D) db) ι, 0) else 0 ⦄ := by
  cases gen
  · refine spec_bind (moveClaims_are σ first fit hw D a db) fun o ho => ?_
    refine spec_bind (shown _ _ _ o first _ _ _ _ ho (small_le (by norm_num))).1 fun s hs => spec.ret ?_
    rw [readF_eq hs]
    cases first <;> simp [KeyingShare.opened, Field.of, ← Pi.single_add] <;> rfl
  · refine spec_bind (genClaims_are σ first fit hw rho A a db) fun o ho => ?_
    refine spec_bind (shown _ _ _ _ first _ _ _ _ ho.1 (small_le (by norm_num))).1 fun s₀ h₀ => ?_
    refine spec_bind (shown _ _ _ _ first _ _ _ _ ho.2.1 (small_le (by norm_num))).1 fun s₁ h₁ => ?_
    refine spec_bind (shown _ _ _ _ first _ _ _ _ ho.2.2 (small_le (by norm_num))).1 fun s₂ h₂ => spec.ret ?_
    rw [readF_eq h₀, readF_eq h₁, readF_eq h₂]
    cases first <;> simp [KeyingShare.opened, Field.of, ← Pi.single_add, openings] <;> rfl
omit X fit hw in
theorem group_shift (ι : Fin 7) : group (m := 3 * 7) Xi ι - group (shift g D db) ι = group (Xi - shift g D db) ι := by
  apply coords.injective
  funext c
  have := c.isLt; have := ι.isLt
  rw [map_sub, Pi.sub_apply, coords_group _ c (by omega), coords_group _ c (by omega), coords_group _ c (by omega)]
  rfl
theorem openedCheck_eq : openedCheck σ me first gen w rho A D a db Xi b t ⦃ δ =>
    δ = me.keying.openedCheck gen g A (Xi - shift g (if gen then 0 else D) db) b t ⦄ := by
  cases gen
  · refine spec_bind (moveClaims_are σ first fit hw D a db) fun o ho => ?_
    have one := (shown _ _ _ o first _ _ _ _ ho (small_le (by norm_num))).2.1 _ Xi (vecP σ Xi)
    refine spec_mono (checked_eq σ first (.cons one .nil) (by simp)) fun _ e => ?_
    simp only [List.sum_cons, List.sum_nil, Equiv.refl_apply, group_shift, add_zero] at e
    rw [e]; exact (add_zero _).symm
  · refine spec_bind (genClaims_are σ first fit hw rho A a db) fun o ho => ?_
    have h₀ := (shown _ _ _ _ first _ _ _ _ ho.1 (small_le (by norm_num))).2.1 _ (coords b) (vecP σ (coords b))
    have h₁ := (shown _ _ _ _ first _ _ _ _ ho.2.1 (small_le (by norm_num))).2.1 _ Xi (vecP σ Xi)
    have h₂ := (shown _ _ _ _ first _ _ _ _ ho.2.2 (small_le (by norm_num))).2.1 _ (slotValues t) (vecP σ (slotValues t))
    refine spec_mono (checked_eq σ first (.cons h₀ (.cons h₁ (.cons h₂ .nil))) (by simp)) fun _ e => ?_
    have eb : group (m := 3 * 1) (coords b) 0 = b := coords.injective (funext fun c => by
      rw [coords_group _ c (by have := c.isLt; omega)]; simp)
    have et (r : Fin 256 × Fin 2) : group (m := 3 * (256 * 2)) (slotValues t) (finProdFinEquiv r) = slotsAt t r := by
      rw [slotValues, group_ungroup _ _ (by have := (finProdFinEquiv r).isLt; omega), Equiv.symm_apply_apply]
    rw [e]
    simp only [KeyingShare.openedCheck, checks, convClaim, bitsClaim, tildeClaim, List.sum_cons, List.sum_nil, Equiv.refl_apply,
      group_shift, et, if_true, Pi.zero_apply, sub_zero, Fin.sum_univ_one, Fin.val_zero, eb, add_zero]
    ring
omit fit
omit hw in
theorem rhoOf_eq (sd : LateSeed) : rhoOf σ sd ⦃ r => r = sd.rho ⦄ :=
  spec_bind (converts.2.1 _ sd (sliceP σ sd)) fun _ h => spec.ret h
theorem listing_eq (me : Fetched) : listing σ me w ⦃ r => r = MoulinUnaided.listing g me.dealt.2 ⦄ :=
  spec_bind (converts.2.2.2.1 _ g _ _ hw (sliceQ σ _)) fun _ h => spec.ret (readAs_eq h)
omit X hw in
theorem tests_iff {r a p} (h : Tests r a p) : (r = .Ok ()) = p := by
  unfold Tests at h
  split_ifs at h with hp <;> simp [h, hp]
omit hw in
theorem accepted_eq : accepted σ b t ⦃ r => r = Accepted b t ⦄ := by
  refine spec_bind (keyEnd.2.2.2.1 _ _ (sliceP σ (slotValues t))) ?_
  rintro r ⟨t', hr, e⟩
  have same : t' = t := slotsAt_injective (funext fun g => by
    rw [e g, slotValues, group_ungroup _ _ (by have := (finProdFinEquiv g).isLt; omega), Equiv.symm_apply_apply])
  exact spec_bind (keyEnd.2.2.2.2 _ r.deref b t (sliceP σ _) (by simpa [same] using hr)) fun _ h => spec.ret (tests_iff h)
theorem conforms_eq {c : Committee τ} (hc : Sized c) (l : Fin 128 → Fin 21 → Fq) :
    conforms σ w D a db Xi c l ⦃ r => r = Conforms c g Xi (dqOf D a) l ⦄ := by
  refine spec_bind (converts.2.2.1 _ _ D a db (sliceP σ _) (sliceP σ _)).1 fun d hd => ?_
  exact spec_bind (converts.2.2.2.2 c _ g _ Xi d.deref _ _ l _ hw (sliceP σ _) (by simpa using hd)
    (σ.holds _ (exists_listed c hc.2 l)) (σ.holds _ (exists_usize (hc.1.trans hc.2))) hc.1 hc.2) fun _ h => spec.ret (tests_iff h)
omit hw
omit X in
theorem kept_is (me : Fetched) : KeptIs (kept σ me first) first me.batch.1 me.batch.2.1 :=
  σ.holds (fun x => KeptIs x first me.batch.1 me.batch.2.1) (exists_kept first me.batch.1 me.batch.2.1)
theorem batchCheck_eq (me : Fetched) : batchCheck σ me first D ⦃ δ => δ = me.batch.check D ⦄ :=
  spec_bind (keyClaims_eq σ first (kept_is σ first me) D) fun _ hx =>
    spec_mono (checked_eq σ first (.cons hx .nil) (by simp)) fun _ e => e.trans (add_zero _)
end Code
end Refine.MoulinUnaided
