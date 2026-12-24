import Proof.Twin.DsaParts

/-!
ML-DSA on lists is that of note 000014, for every parameter set and round function and for inputs of the lengths in the text. Both sides
return `none` where a loop does not end.
-/
namespace Agree.MlDsa
open Standards Standards.Fips204
open PQ.Spec hiding Byte

/-! ## 7.3 -/

section
variable {α : Type} (φ : α → Int)

def found (s : Vector α 256 × Nat) : List Int := (s.1.toList.take s.2).map φ

theorem found_push (s : Vector α 256 × Nat) (o) (h : s.2 ≤ 256) : (push s o).2 ≤ 256 ∧ (found φ s).length = s.2 ∧
    found φ (push s o) = if s.2 < 256 then found φ s ++ (o.map φ).toList else found φ s := by
  refine ⟨?_, by simp [found, h], ?_⟩ <;> cases o <;> by_cases c : s.2 < 256 <;>
    simp [push, found, c, h, Vector.toList_set, List.take_set_of_le, List.take_succ_eq_append_getElem, Nat.succ_le_of_lt]

/-- A loop `L` of the note that extends a list, against the library's loop that fills an array. -/
theorem collects {c : Nat → List (Option α)} {L : Nat → List Int → Option R} {step : Nat → List Int → List Int}
    (hstep : ∀ t s, s.2 < 256 → ((c t).foldl push s).2 ≤ 256 ∧ step t (found φ s) = found φ ((c t).foldl push s))
    (unfold : ∀ t a, L t a = if a.length < 256 then L (t + 1) (step t a) else some (Dsa.Poly.ofList a))
    (least : ∀ M : Nat → List Int → R → Prop, (∀ t a y, a.length < 256 → M (t + 1) (step t a) y → M t a y) →
      (∀ t a, ¬ a.length < 256 → M t a (Dsa.Poly.ofList a)) → ∀ t a y, L t a = some y → M t a y)
    {X : Option (Vector α 256)} (hX : ∀ r, X = some r ↔ ∃ t, r.toList <+: accepted c t) (z : Vector α 256) :
    L 0 [] = X.map (·.map φ) := by
  have len (s : Vector α 256 × Nat) (h) := (found_push φ s none h).2.1
  have whole (r : Vector α 256) : Dsa.Poly.ofList (found φ (r, 256)) = r.map φ := by
    ext1 i hi
    rw [found, List.take_of_length_le (by simp), ← Vector.toList_map]
    simp [Dsa.Poly.ofList, Dsa.poly, hi]
  refine Option.ext fun y => ?_
  simp only [Option.map_eq_some_iff, hX, ← collects_iff c _ z]
  constructor
  · refine fun h => least (fun t a y => ∀ s, s.2 ≤ 256 → a = found φ s → ∃ r, Collects c r t s ∧ r.map φ = y)
      ?_ ?_ _ _ _ h (z, 0) (by simp) rfl
    · rintro t _ y h ih s hs rfl
      rw [len s hs] at h
      obtain ⟨r, hr⟩ := ih _ (hstep t s h).1 (hstep t s h).2
      exact ⟨r, .turn h hr.1, hr.2⟩
    · rintro t _ h ⟨r, j⟩ hs rfl
      rw [len _ hs] at h
      obtain rfl : j = 256 := by omega
      exact ⟨r, .done h, (whole r).symm⟩
  · rintro ⟨r, h, rfl⟩
    suffices ∀ t s, Collects c r t s → s.2 ≤ 256 → L t (found φ s) = some (r.map φ) from this _ _ h (by simp)
    intro t s h hs
    induction h with
    | @done t j h =>
      obtain rfl : j = 256 := by omega
      rw [unfold, len _ hs, if_neg h, whole]
    | @turn t s h _ ih => rw [unfold, len _ hs, if_pos h, (hstep t s h).2, ih (hstep t s h).1]
end

variable [PQ.Perm]

theorem rejNTTPoly_eq (ρ : 𝔹 34) : Dsa.rejNTTPoly ρ.toList = (RejNTTPoly ρ).map up := by
  let x := Dsa.Xof.G ρ.toList
  refine collects (·.val) (L := fun t => Dsa.rejNTTLoop x (3 * t)) (step := fun t a =>
    a ++ (Dsa.coeffFromThreeBytes (x.nat (3 * t)) (x.nat (3 * t + 1)) (x.nat (3 * t + 2))).toList)
    (fun t s h => ?_) (fun t a => by rw [Dsa.rejNTTLoop]; rfl) (fun M turn done t a y h => ?_) (RejNTTPoly_iff ρ) 0
  · have e (a b c : Byte) : Dsa.coeffFromThreeBytes a.toNat b.toNat c.toNat =
        (CoeffFromThreeBytes a b c).map fun z => (z.val : Int) := by
      simp only [Dsa.coeffFromThreeBytes, CoeffFromThreeBytes, Dsa.q, q]
      split <;> split <;> simp [*]
    have := found_push (·.val) s ((threeBytes ρ.toList t).headD none) (by omega)
    refine ⟨this.1, Eq.trans ?_ this.2.2.symm⟩
    simp only [x, Dsa.Xof.nat, streamG_eq, e, if_pos h]; rfl
  · refine Dsa.rejNTTLoop.partial_correctness x (fun p a y => ∀ t, p = 3 * t → M t a y) ?_ _ _ _ h t rfl
    rintro f ih _ a y h t rfl
    split at h
    · exact turn _ _ _ ‹_› (ih _ _ _ h (t + 1) rfl)
    · exact Option.some.inj h ▸ done _ _ ‹_›

theorem mapM_iff {α β} (f : α → Option β) (l : List α) (r : List β) : l.mapM f = some r ↔ l.map f = r.map some := by
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons a l ih => cases r <;> cases h : f a <;> simp [h, Option.bind_eq_some_iff, ih] <;> grind

/-- A loop of the note over `0, …, n - 1`, against an array `X` whose entries are what `g` returns. -/
theorem mapM_eq {α β n} (f : Nat → Option β) {g : Fin n → Option α} {φ : α → β} (h : ∀ i : Fin n, f i = (g i).map φ)
    (r : List β) : (List.range n).mapM f = some r ↔
      ∃ v : Vector α n, (∀ i : Fin n, g i = some v[i]) ∧ v.toList.map φ = r := by
  rw [mapM_iff, range_eq, List.map_map]
  constructor
  · intro e
    have len : r.length = n := by simpa using (congrArg List.length e).symm
    have e (i : Fin n) : ∃ a, g i = some a ∧ φ a = r[i] := by
      simpa [h] using List.getElem_of_eq e (i := i) (by simp)
    refine ⟨.ofFn fun i => Classical.choose (e i), fun i => by simpa using (Classical.choose_spec (e i)).1,
      List.ext_getElem (by simp [len]) fun i hi _ => ?_⟩
    simpa using (Classical.choose_spec (e ⟨i, by simpa using hi⟩)).2
  · rintro ⟨v, e, rfl⟩
    exact List.ext_getElem (by simp) fun i hi _ => by
      simpa [e] using h ⟨i, by simpa using hi⟩

variable [P : ParameterSet]

theorem rejBoundedPoly_eq (ρ : 𝔹 66) :
    Dsa.rejBoundedPoly (params P) ρ.toList = (RejBoundedPoly ρ).map (·.map (·.val)) := by
  let x := Dsa.Xof.H ρ.toList
  refine collects (·.val) (L := Dsa.rejBoundedLoop η x) (step := fun t a =>
    let a := a ++ (Dsa.coeffFromHalfByte η (x.nat t % 16)).toList
    if a.length < 256 then a ++ (Dsa.coeffFromHalfByte η (x.nat t / 16)).toList else a)
    (fun t s h => ?_) (fun t a => by rw [Dsa.rejBoundedLoop]) (fun M turn done t a y h => ?_) (RejBoundedPoly_iff ρ) 0
  · have e (b : Fin 16) : Dsa.coeffFromHalfByte η b = (CoeffFromHalfByte b).map (·.val) := by
      have : (b < 15) = (b.val < 15) ∧ (b < 9) = (b.val < 9) := ⟨rfl, rfl⟩
      simp only [Dsa.coeffFromHalfByte, CoeffFromHalfByte, this]
      split <;> (try split) <;> simp
    have e₀ := e ((stream H ρ.toList t).toNat mod 16)
    rw [show ((stream H ρ.toList t).toNat mod 16 : Fin 16).val = (stream H ρ.toList t).toNat % 16 by
      rw [val_mod]; omega] at e₀
    have p₀ := found_push (·.val) s (CoeffFromHalfByte ((stream H ρ.toList t).toNat mod 16)) (by omega)
    have p₁ := found_push (·.val) _ (CoeffFromHalfByte ⟨(stream H ρ.toList t).toNat / 16, by omega⟩) p₀.1
    refine ⟨p₁.1, Eq.trans ?_ p₁.2.2.symm⟩
    rw [← p₁.2.1, p₀.2.2, if_pos h, ← e₀, ← e]
    simp only [x, Dsa.Xof.nat, streamH_eq]
  · refine Dsa.rejBoundedLoop.partial_correctness η x M ?_ _ _ _ h
    intro f ih t a y h
    split at h
    · exact turn _ _ _ ‹_› (ih _ _ _ h)
    · exact Option.some.inj h ▸ done _ _ ‹_›

theorem expandA_eq (ρ : 𝔹 32) : Dsa.expandA (params P) ρ.toList = (ExpandA ρ).map matrix := by
  have e (r s : Nat) : Dsa.rejNTTPoly (ρ.toList ++ Dsa.integerToBytes s 1 ++ Dsa.integerToBytes r 1) =
      (RejNTTPoly (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1)).map up := by
    rw [← rejNTTPoly_eq, Vector.toList_append, Vector.toList_append, integerToBytes_eq, integerToBytes_eq]
  have row (r : Nat) (y) := mapM_eq (n := ℓ) (fun s => Dsa.rejNTTPoly
    (ρ.toList ++ Dsa.integerToBytes s 1 ++ Dsa.integerToBytes r 1)) (fun s => e r s) y
  refine Option.ext fun y => ?_
  rw [Dsa.expandA, mapM_eq _ (φ := id) fun _ => Option.map_id_apply.symm]
  simp only [row, Option.map_eq_some_iff, ExpandA_iff, List.map_id]
  constructor
  · rintro ⟨v, h, rfl⟩
    refine ⟨.ofFn fun i => Classical.choose (h i), fun r s => by simpa using (Classical.choose_spec (h r)).1 s,
      List.ext_getElem (by simp [matrix]) fun i _ hi => ?_⟩
    simpa [matrix] using (Classical.choose_spec (h ⟨i, by simpa using hi⟩)).2
  · rintro ⟨A, h, rfl⟩
    exact ⟨A.map (·.toList.map up), fun i => ⟨A[i], h i, by simp⟩, Vector.toList_map⟩

theorem expandS_eq (ρ : 𝔹 64) : Dsa.expandS (params P) ρ.toList =
    (ExpandS ρ).map fun s => ((Bounded.val s.1).toList, (Bounded.val s.2).toList) := by
  have e (r : Nat) : Dsa.rejBoundedPoly (params P) (ρ.toList ++ Dsa.integerToBytes r 2) =
      (RejBoundedPoly (ρ ++ IntegerToBytes r 2)).map (·.map (·.val)) := by
    rw [← rejBoundedPoly_eq, Vector.toList_append, integerToBytes_eq]
  refine Option.ext fun y => ?_
  simp only [Dsa.expandS, Option.bind_eq_bind, Option.bind_eq_some_iff, 
    mapM_eq (n := ℓ) (fun r => Dsa.rejBoundedPoly (params P) (ρ.toList ++ Dsa.integerToBytes r 2)) fun r => e r,
    mapM_eq (n := k) (fun r => Dsa.rejBoundedPoly (params P) (ρ.toList ++ Dsa.integerToBytes (r + ℓ) 2)) fun r => e (r + ℓ),
    Option.map_eq_some_iff, Prod.exists, ExpandS_iff, Option.pure_def,
    Option.some.injEq, Bounded.val, Vector.toList_map]
  exact ⟨fun ⟨_, ⟨a, ha, ea⟩, _, ⟨b, hb, eb⟩, e⟩ => ⟨a, b, ⟨ha, hb⟩, ea ▸ eb ▸ e⟩,
    fun ⟨a, b, h, e⟩ => ⟨_, ⟨a, h.1, rfl⟩, _, ⟨b, h.2, rfl⟩, e⟩⟩

omit P in
theorem nextAtMost_eq (M : Bytes) (i p : Nat) : SampleInBall.while i ⟨⟨M⟩, p + 1⟩ #v[stream H M p] =
    (Dsa.nextAtMost (.H M) i p).map fun p => (⟨⟨M⟩, p + 1⟩, #v[stream H M p]) := by
  have one (p) : H.Squeeze ⟨⟨M⟩, p⟩ 1 = (⟨⟨M⟩, p + 1⟩, #v[stream H M p]) := squeeze_H ..
  have nat (p) : (Dsa.Xof.H M).nat p = (stream H M p).toNat := by rw [Dsa.Xof.nat, streamH_eq]
  refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl, h₁, h₂⟩ := (next_iff ..).1 h
    suffices Dsa.nextAtMost (.H M) i p = some (p + n) by rw [this]; rfl
    clear h
    induction n generalizing p with
    | zero => rw [Dsa.nextAtMost, nat]; exact if_neg (Nat.not_lt.2 h₁)
    | succ n ih =>
      rw [Dsa.nextAtMost, nat, if_pos (show (stream H M p).toNat > i from h₂ 0 (by omega)), ih (p + 1) (by rwa [Nat.add_right_comm]) fun u hu => by
        rw [Nat.add_right_comm]; exact h₂ (u + 1) (by omega), Nat.add_right_comm]; rfl
  · obtain ⟨p', h', rfl⟩ := Option.map_eq_some_iff.1 h
    refine Dsa.nextAtMost.partial_correctness (.H M) i (fun p p' =>
      SampleInBall.while i ⟨⟨M⟩, p + 1⟩ #v[stream H M p] = some (⟨⟨M⟩, p' + 1⟩, #v[stream H M p'])) ?_ _ _ h'
    intro f ih p p' h
    rw [SampleInBall.while, one]
    rw [nat] at h
    split at h
    · exact (if_pos ‹_›).trans (ih _ _ h)
    · cases h; exact if_neg ‹_›

theorem sampleInBall_eq (ρ : 𝔹 (lam / 4)) : Dsa.sampleInBall (params P) ρ.toList = SampleInBall ρ := by
  have := P.range
  have one (p) : H.Squeeze ⟨⟨ρ.toList⟩, p⟩ 1 = (⟨⟨ρ.toList⟩, p + 1⟩, #v[stream H ρ.toList p]) := squeeze_H ..
  have fold {p : Nat → Prop} (f : R × Squeezing H → Subtype p → Option (R × Squeezing H)) (g : R × Nat → Nat → Option (R × Nat))
      (h : ∀ t x, f (t.1, ⟨⟨ρ.toList⟩, t.2⟩) x = (g t x.val).map fun t => (t.1, ⟨⟨ρ.toList⟩, t.2⟩)) (l : List (Subtype p)) (t) :
      l.foldlM f (t.1, ⟨⟨ρ.toList⟩, t.2⟩) = ((l.map (·.val)).foldlM g t).map fun t => (t.1, ⟨⟨ρ.toList⟩, t.2⟩) := by
    induction l generalizing t with
    | nil => rfl
    | cons x l ih => rw [List.foldlM_cons, List.map_cons, List.foldlM_cons, h]; cases g t x.val <;> simp [ih]
  have r : (between (256 - τ) 255).map (·.val) = List.range' (256 - τ) τ :=
    List.ext_getElem (by simp [between]; omega) (by simp [between])
  simp only [SampleInBall, Dsa.sampleInBall, H.Init, H.Absorb, Init, Absorb, List.nil_append]
  rw [forIn_eq_foldlM (fun s x => (SampleInBall.while x.val (H.Squeeze s.2 1).1 (H.Squeeze s.2 1).2).map fun y => (_, y.1))
    fun _ _ => by rw [Option.map_map]; exact (Option.map_eq_bind ..).symm, ← r]
  refine (?_ : ∀ x x', x' = Option.map (fun t : R × Nat => (t.1, (⟨⟨ρ.toList⟩, t.2⟩ : Squeezing H))) x →
    x >>= _ = x' >>= _) _ _ (fold _ _ (fun t x => ?_) _ (0, 8))
  · rintro (_ | _) _ rfl <;> rfl
  · have e : take (Dsa.Xof.H ρ.toList).byte 8 = (H.Squeeze ⟨⟨ρ.toList⟩, 0⟩ 8).2.toList := by
      rw [streamH_eq, squeeze_H]; exact map_eq fun i => by rw [Nat.zero_add]
    simp only [one, nextAtMost_eq]
    cases Dsa.nextAtMost .. with
    | none => rfl
    | some p =>
      have := x.2
      rw [e]
      simp [Dsa.Xof.nat, streamH_eq, put_eq, at_eq, (stream H ρ.toList p).isLt, show x.val < 256 by omega,
        bytesToBits_eq, ← toList_BytesToBits, show x.val + τ - 256 < 64 by omega]
      rfl

/-! ## 6 -/

/-- Algorithm 6. -/
theorem keyGenInternal_eq (ξ : 𝔹 32) : Dsa.keyGenInternal (params P) ξ.toList =
    (ML_DSA.KeyGen_internal ξ).map fun r => (r.1.toList, r.2.toList) := by
  simp only [Dsa.keyGenInternal, ML_DSA.KeyGen_internal, integerToBytes_eq, ← Vector.toList_append, H_eq]
  generalize H _ 128 = x
  rw [← (toList_split 32 96 x rfl).1, show (x.toList.drop 32).take 64 = (split 64 32 (split 32 96 x).2).1.toList by
    simp only [toList_split], show x.toList.drop 96 = (split 64 32 (split 32 96 x).2).2.toList by
    simp only [toList_split, List.drop_drop], expandA_eq, expandS_eq]
  cases ExpandA _ with
  | none => rfl
  | some A =>
    cases ExpandS _ with
    | none => rfl
    | some s =>
      have t := (((reduces (Bounded.val s.1)).ntt.matrix A).nttInv.add (reduces (Bounded.val s.2)))
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Power2Round.vec,
        (Under.each (c := id) (f := (Dsa.power2Round · |>.1)) (g := (Power2Round · |>.1)) t fun x =>
          congrArg Prod.fst (power2Round_eq x)).eq,
        (Under.each (c := id) (f := (Dsa.power2Round · |>.2)) (g := (Power2Round · |>.2)) t fun x =>
          congrArg Prod.snd (power2Round_eq x)).eq]
      rw [pkEncode_eq, skEncode_eq]

/-- Step 33 of Algorithm 7. -/
def encode (a : Accepted) : Bytes := Dsa.sigEncode (params P) a.ctilde.toList
  (a.z.map (·.map fun x => (x.val : Int) mod± q)).toList (a.h.toList.map hint)

section
variable (s : Dsa.SecretKey) {s₁ : Vector Rq ℓ} {s₂ t₀ : Vector Rq k} (h₁ : Reduces s.s1 s₁) (h₂ : Reduces s.s2 s₂)
  (h₀ : Reduces s.t0 t₀) (A : Vector (Vector Tq ℓ) k) (μ ρ : 𝔹 64)
include h₁ h₂ h₀

theorem attempt_eq (κ : Nat) : Dsa.attempt (params P) s (matrix A) μ.toList ρ.toList κ =
    (ML_DSA.Sign_internal.attempt (s₁.map NTT) (s₂.map NTT) (t₀.map NTT) A μ ρ κ).map (·.map encode) := by
  have pos := bounds_pos
  have y := reduces (ExpandMask ρ κ)
  have w := (y.ntt.matrix A).nttInv
  simp only [Dsa.attempt, ML_DSA.Sign_internal.attempt, expandMask_eq,
    show Dsa.each (Dsa.highBits γ₂) _ = (HighBits.vec _).toList from (Under.each (c := id) w highBits_eq).eq]
  rw [w1Encode_eq _ fun i j => by simpa [HighBits.vec] using HighBits_range _, H_eq, sampleInBall_eq]
  cases SampleInBall _ with
  | none => rfl
  | some c =>
    have z := y.add (h₁.ntt.scalar c).nttInv
    have r := w.sub (h₂.ntt.scalar c).nttInv
    have ct := (h₀.ntt.scalar c).nttInv
    have h {u v U V} (hu : Reduces u U) (hv : Reduces v V) :
        Dsa.each2 (Dsa.makeHint γ₂) u v = (MakeHint.vec U V).toList.map hint := by
      rw [(Under.each2 (c := id) (f := Dsa.makeHint γ₂) (g := fun z r => if MakeHint z r then 1 else 0) hu hv makeHint_eq).eq, ← Vector.toList_map]
      congr 1; ext; simp [MakeHint.vec, hint]
    have low (U) := normGe_small (LowBits.vec U) (fun i j => by simpa [LowBits.vec] using LowBits_small _) pos.2.1
    simp only [Option.bind_eq_bind, Option.bind_some, show (params P).β = β from rfl, z.normGe pos.1,
      show Dsa.each (Dsa.lowBits γ₂) _ = (LowBits.vec _).toList from (Under.each (c := id) r lowBits_eq).eq, low,
      ct.normGe pos.2.2, h ct.neg (r.add ct), ones_eq, Bool.or_eq_true, decide_eq_true_eq,
      (Under.each (c := id) (f := (Dsa.modPM · Dsa.q)) (g := fun x => (x.val : Int) mod± q) z modPM_cast).eq]
    split
    · rfl
    · split
      · rfl
      · refine congrArg (fun z => some (some (Dsa.sigEncode _ _ (Vector.toList z) _))) ?_
        ext; simp

theorem signLoop_eq (κ : Nat) : Dsa.signLoop (params P) s (matrix A) μ.toList ρ.toList κ =
    (ML_DSA.Sign_internal.while (s₁.map NTT) (s₂.map NTT) (t₀.map NTT) A μ ρ κ none).map encode := by
  refine Option.ext fun σ => ⟨fun h => ?_, fun h => ?_⟩
  · refine Dsa.signLoop.partial_correctness _ s _ _ _ (fun κ σ =>
      (ML_DSA.Sign_internal.while (s₁.map NTT) (s₂.map NTT) (t₀.map NTT) A μ ρ κ none).map encode = some σ) ?_ _ _ h
    intro f ih κ σ h
    rw [attempt_eq s h₁ h₂ h₀] at h
    rw [ML_DSA.Sign_internal.while]
    rcases e : ML_DSA.Sign_internal.attempt .. with _ | _ | a <;> rw [e] at h
    · cases h
    · exact ih _ _ h
    · exact (congrArg _ (ML_DSA.Sign_internal.while.eq_def ..)).trans h
  · obtain ⟨a, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨n, h₃, h₄⟩ := (while_iff ..).1 h'
    clear h h'
    induction n generalizing κ with
    | zero => rw [Dsa.signLoop, attempt_eq s h₁ h₂ h₀, show ML_DSA.Sign_internal.attempt _ _ _ _ _ _ κ = _ from h₄]; rfl
    | succ n ih =>
      rw [Dsa.signLoop, attempt_eq s h₁ h₂ h₀, 
        show ML_DSA.Sign_internal.attempt _ _ _ _ _ _ κ = _ from h₃ 0 (by omega)]
      exact ih _ (fun j hj => by rw [Nat.add_assoc, Nat.add_comm ℓ, ← Nat.mul_succ]; exact h₃ _ (by omega))
        (by rwa [Nat.add_assoc, Nat.add_comm ℓ, ← Nat.mul_succ])
end

/-- Algorithm 7 on `μ`. -/
theorem signMu_eq (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) :
    Dsa.signMu (params P) sk.toList μ.toList rnd.toList = (ML_DSA.Sign_μ sk μ rnd).map (·.toList) := by
  simp only [Dsa.signMu, ML_DSA.Sign_μ, skDecode_eq', expandA_eq, ← Vector.toList_append, H_eq]
  cases ExpandA _ with
  | none => rfl
  | some A =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    rw [signLoop_eq _ (reduces _) (reduces _) (reduces _)]
    cases ML_DSA.Sign_internal.while .. with
    | none => rfl
    | some a => exact congrArg some (sigEncode_eq ..)

/-- Algorithm 7, for messages of whole bytes. -/
theorem signInternal_eq (sk : PrivateKey) (M : Bytes) (rnd : 𝔹 32) : Dsa.signInternal (params P) sk.toList M rnd.toList =
    (ML_DSA.Sign_internal sk (bitsOfBytesLsb M) rnd).map (·.toList) := by
  simp only [Dsa.signInternal, ML_DSA.Sign_internal, skDecode_eq', H_eq, bits_eq, signMu_eq]

/-- Algorithm 8 on `μ`. -/
theorem verifyMu_eq (pk : PublicKey) (μ : 𝔹 64) (σ : Signature) :
    Dsa.verifyMu (params P) pk.toList μ.toList σ.toList = ML_DSA.Verify_μ pk μ σ := by
  simp only [Dsa.verifyMu, ML_DSA.Verify_μ, pkDecode_eq', sigDecode_eq', expandA_eq, sampleInBall_eq,
    show (params P).β = β from rfl, normGe_small _ (sigDecode_small σ) bounds_pos.1]
  cases (sigDecode σ).2.2 with
  | none => rfl
  | some h =>
  cases ExpandA _ with
  | none => rfl
  | some A =>
  cases SampleInBall _ with
  | none => rfl
  | some c =>
    have t : Reduces (Dsa.each (· * 2 ^ Dsa.d) (pkDecode pk).2.toList) (cast ((pkDecode pk).2.map (·.map (· * 2 ^ d)))) := by
      rw [Dsa.each, ← Vector.toList_map]; exact reduces _
    have w := (((reduces (sigDecode σ).2.1).ntt.matrix A).sub (t.ntt.scalar c)).nttInv
    have u : Under (fun x => decide (x = 1)) (h.toList.map hint) h := by
      rw [Under, List.map_map]
      exact (List.map_congr_left fun r _ => by ext1; simp [hint]).trans (List.map_id _)
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some,
      show Dsa.each2 (Dsa.useHint γ₂) _ _ = (UseHint.vec ..).toList from (Under.each2 (c := id) u w useHint_eq).eq]
    rw [w1Encode_eq _ fun i j => by simpa [UseHint.vec] using UseHint_range .., H_eq]
    refine congrArg some (Bool.eq_iff_iff.2 ?_)
    simp [Vector.toList_inj, Nat.lt_sub_iff_add_lt]

/-- Algorithm 8, for messages of whole bytes. -/
theorem verifyInternal_eq (pk : PublicKey) (M : Bytes) (σ : Signature) :
    Dsa.verifyInternal (params P) pk.toList M σ.toList = ML_DSA.Verify_internal pk (bitsOfBytesLsb M) σ := by
  simp only [Dsa.verifyInternal, ML_DSA.Verify_internal, H_eq, bits_eq, verifyMu_eq]

/-! ## 5 -/

omit P in
theorem formatted_eq (ctx M : Bytes) : bitsOfBytesLsb (Dsa.formatted ctx M) = (BytesToBits
    ((IntegerToBytes 0 1).toList ++ (IntegerToBytes ctx.length 1).toList ++ ctx)).toList ++ bitsOfBytesLsb M := by
  rw [toList_BytesToBits, ← Keccak.bits_append, Dsa.formatted, integerToBytes_eq, integerToBytes_eq]

/-- Algorithm 2, for contexts of at most 255 bytes and messages of whole bytes. -/
theorem sign_eq (sk : PrivateKey) (M ctx : Bytes) (rnd : 𝔹 32) (h : ctx.length ≤ 255) :
    (Dsa.sign (params P) sk.toList M ctx rnd.toList).map some =
      (ML_DSA.Sign sk (bitsOfBytesLsb M) ctx (some rnd)).map (·.map (·.toList)) := by
  simp only [Dsa.sign, ML_DSA.Sign, signInternal_eq, formatted_eq, if_neg (Nat.not_lt.2 h)]
  cases ML_DSA.Sign_internal .. <;> rfl

/-- Algorithm 3, under the same conditions. -/
theorem verify_eq (pk : PublicKey) (M ctx : Bytes) (σ : Signature) (h : ctx.length ≤ 255) :
    Dsa.verify (params P) pk.toList M σ.toList ctx = ML_DSA.Verify pk (bitsOfBytesLsb M) σ ctx := by
  simp only [Dsa.verify, ML_DSA.Verify, verifyInternal_eq, formatted_eq, if_neg (Nat.not_lt.2 h)]

end Agree.MlDsa
