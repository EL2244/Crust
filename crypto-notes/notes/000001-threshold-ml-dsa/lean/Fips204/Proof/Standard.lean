import Fips204.Statement.Standard
import Fips204.Proof.Forms
import Forms.MlDsaLoops
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
/-! # The algorithms with hashes and loops agree with those of note 000014

The prefix N marks a definition of this note. -/
namespace Agree.Threshold
open Standards Standards.Fips204 MlDsa
open _root_.Fips204 (Gives AsStandard Serves integerToBytes_std bytesToBits_std bitsToBytes_std ones_std bitUnpack_std cast_std modpm_std)
open _root_.Fips204.Adapt
namespace N
export _root_.Fips204 (Params Rq Bound Secret Xof real part bitlen toRq modq centre norm add sub neg integerToBits
  bitsToInteger integerToBytes bitsToBytes bytesToBits coeffFromThreeBytes coeffFromHalfByte simpleBitPack bitPack
  simpleBitUnpack bitUnpack hintBitPack hintBitUnpack pkEncode pkDecode skEncode skDecode sigEncode sigDecode w1Encode
  sampleInBall first256 rejNTTPoly rejBoundedPoly every expandA expandS expandMask power2Round decompose highBits
  lowBits makeHint useHint bitRev8 zetas at' ntt intt addNTT multiplyNTT scalarVectorNTT matrixVectorNTT
  keyGenInternal attempt attempts signMu signInternal verifyMu verifyInternal keyGen sign verify hashOid hashSign
  hashVerify ml44 ml65 ml87)
end N


variable [F : Fips202.Functions] {X : N.Xof} [S : Fact (Serves F X)]

theorem real_H (M : Bytes) (i : ℕ) : X.H (bytesIn M) i = (stream H M i).toFin := by
  rw [(S.out _ i).1, bits, bytesOut_bytesIn, last, Seal.wrap_eq]; rfl
theorem real_G (M : Bytes) (i : ℕ) : X.G (bytesIn M) i = (stream G M i).toFin := by
  rw [(S.out _ i).2, bits, bytesOut_bytesIn, last, Seal.wrap_eq]; rfl
theorem real_h (M : Bytes) (n : ℕ) : X.h (bytesIn M) n = bytesIn (H M n).toList :=
  List.ext_getElem (by simp [_root_.Fips204.Xof.h]) fun i h _ => by
    simp only [_root_.Fips204.Xof.h, List.getElem_ofFn, real_H]
    simp only [bytesIn, List.getElem_map, Vector.getElem_toList, getElem_H]

theorem toRq_eq (w : R) : N.toRq w = w.cast := congrArg (w.map ·) (funext cast_std)
theorem modq_eq {n} (v : Vector R n) : N.modq v = Standards.Fips204.cast v := congrArg (v.map ·) (funext toRq_eq)
theorem add_eq {n} (v w : Vector Rq n) : N.add v w = v + w := rfl
theorem sub_eq {n} (v w : Vector Rq n) : N.sub v w = v - w := rfl
theorem neg_eq {n} (v : Vector Rq n) : N.neg v = -v := rfl

theorem centre_eq {n} (v : Vector Rq n) : N.centre v = v.map (·.map (·.val mod± q)) :=
  congrArg (v.map ·) (funext fun w => congrArg (w.map ·) (funext fun x => modpm_std ..))

theorem norm_eq {n} (v : Vector R n) : N.norm v = ‖v‖∞ := by
  have one (l : List ℕ) (a) : l.foldl max a = max a (l.foldl max 0) := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (max 0 x)]; omega
  have (w : R) (m) : w.foldl (fun m x => max m x.natAbs) m = max m ‖w‖∞ := by
    rw [← Vector.foldl_map (f := Int.natAbs) (g := max), ← Vector.foldl_toList, one, Vector.foldl_toList]; rfl
  simp only [N.norm, this]; exact (Vector.foldl_map ..).symm

theorem norm_centre {n} (v : Vector Rq n) : N.norm (N.centre v) = ‖v‖∞ := by
  rw [norm_eq, centre_eq]; simp only [InfinityNorm.norm, Vector.map_map, Function.comp_def]


theorem map_map_eq {α β m n} (f : α → β) (a : Vector (Vector α m) n) :
    a.map (·.map f) = .ofFn fun i => .ofFn fun j => f a[i][j] := by ext; simp

theorem zip_zip_eq {α β γ m n} (f : α → β → γ) (a : Vector (Vector α m) n) (b : Vector (Vector β m) n) :
    Vector.zipWith (Vector.zipWith f) a b = .ofFn fun i => .ofFn fun j => f a[i][j] b[i][j] := by ext; simp


theorem ntt_eq (w : Rq) : N.ntt w = NTT w := by unfold N.ntt; refine (Seal.wrap_eq _).trans ?_; rfl
theorem intt_eq (w : Tq) : N.intt w = NTTinv w := by unfold N.intt; refine (Seal.wrap_eq _).trans ?_; rfl
theorem scalarVectorNTT_eq {n} (c : Tq) (v : Vector Tq n) : N.scalarVectorNTT c v = ScalarVectorNTT c v := by
  unfold N.scalarVectorNTT; refine (Seal.wrap_eq _).trans ?_; rfl
theorem matrixVectorNTT_eq {k ℓ} (M : Vector (Vector Tq ℓ) k) (v : Vector Tq ℓ) :
    N.matrixVectorNTT M v = MatrixVectorNTT M v := by unfold N.matrixVectorNTT; refine (Seal.wrap_eq _).trans ?_; rfl
theorem power2Round_eq (r : Z q) : N.power2Round r = Power2Round r := by unfold N.power2Round; rfl

section
variable [P : ParameterSet]
theorem highBits_eq (r : Z q) : N.highBits ofSet r = HighBits r := by unfold N.highBits; rfl
theorem lowBits_eq (r : Z q) : N.lowBits ofSet r = LowBits r := by unfold N.lowBits; rfl
theorem makeHint_eq (z r : Z q) : N.makeHint ofSet z r = MakeHint z r := by unfold N.makeHint; rfl
theorem useHint_eq (h : Bool) (r : Z q) : N.useHint ofSet h r = UseHint h r := by unfold N.useHint; rfl
theorem pkEncode_eq (ρ : 𝔹 32) (t₁ h) : N.pkEncode ofSet (bytesIn ρ.toList) t₁ = bytesIn (pkEncode ρ t₁ h).toList :=
  _root_.Fips204.pkEncode_std ofSet ..
theorem skEncode_eq (ρ K : 𝔹 32) (tr : 𝔹 64) (s₁ s₂ t₀ h) :
    N.skEncode ofSet ⟨bytesIn ρ.toList, bytesIn K.toList, bytesIn tr.toList, s₁, s₂, t₀⟩ =
      bytesIn (skEncode ρ K tr s₁ s₂ t₀ h).toList := _root_.Fips204.skEncode_std ofSet ..
theorem sigEncode_eq (c : 𝔹 (lam / 4)) (z h hz) :
    N.sigEncode ofSet (bytesIn c.toList) z h = bytesIn (sigEncode c z h hz).toList := _root_.Fips204.sigEncode_std ofSet ..
theorem w1Encode_eq (w h) : N.w1Encode ofSet w = bytesIn (w1Encode w h).toList := _root_.Fips204.w1Encode_std ofSet ..
theorem pkDecode_eq (pk : PublicKey) :
    N.pkDecode ofSet (bytesIn pk.toList) = (bytesIn (pkDecode pk).1.toList, (pkDecode pk).2) := by
  rw [_root_.Fips204.pkDecode_cut]; erw [fit_bytesIn]; dsimp only; rw [take_str _ (by simp)]
theorem skDecode_eq (sk : PrivateKey) : let s := skDecode sk
    N.skDecode ofSet (bytesIn sk.toList) =
      ⟨bytesIn s.1.toList, bytesIn s.2.1.toList, bytesIn s.2.2.1.toList, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩ := by
  rw [_root_.Fips204.skDecode_cut]; erw [fit_bytesIn]; dsimp only
  rw [take_str _ (by simp; omega), take_str _ (by simp; omega), take_str _ (by simp; omega)]
theorem sigDecode_eq (σ : Signature) : let s := sigDecode σ
    N.sigDecode ofSet (bytesIn σ.toList) = (bytesIn s.1.toList, s.2.1, s.2.2) := by
  rw [_root_.Fips204.sigDecode_cut]; erw [fit_bytesIn]; dsimp only; rw [take_str _ (by simp; omega)]
theorem sizes : N.bitlen (Common.q - 1) = 23 ∧ N.bitlen (γ₁ - 1) = bitlen (γ₁ - 1) ∧
    N.bitlen (γ₁ - 1 + γ₁) = bitlen (γ₁ - 1 + γ₁) :=
  have s := _root_.Fips204.Adapt.sizes ofSet
  ⟨s.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1⟩
theorem expandMask_eq (ρ : 𝔹 64) (μ) : N.expandMask ofSet X (bytesIn ρ.toList) μ = ExpandMask ρ μ := by
  simp only [N.expandMask, ExpandMask_eq, integerToBytes_std, ← bytesIn_append, real_h, bitUnpack_std, sizes, bitlen_γ₁,
    bytesOut_bytesIn]
end

section
variable {α β α' β' : Type} {f : N.Bound → Option α} {g : IfEnds β} {c : β → α} {c' : β' → α'}

theorem _root_.Fips204.Gives.pure {x : α} {y : β} (h : x = c y) : Gives (fun _ => some x) (some y) c :=
  ⟨fun _ _ e => (congrArg some h).symm.trans e, fun _ e => ⟨0, fun _ _ _ _ _ => Option.some.inj e ▸ congrArg some h⟩⟩

theorem _root_.Fips204.Gives.congr {f' c'} (h : Gives f g c) (hf : ∀ b, f' b = f b) (hc : ∀ y, c' y = c y) : Gives f' g c' :=
  funext hf ▸ funext hc ▸ h

theorem _root_.Fips204.Gives.ite {p : Prop} {i i' : Decidable p} {f f' : N.Bound → Option α} {g : p → IfEnds β} {g'}
    (h : ∀ h, Gives f (g h) c) (h' : ∀ h, Gives f' (g' h) c) :
    Gives (fun b => @ite _ p i (f b) (f' b)) (@dite _ p i' g g') c := by
  by_cases e : p <;> simp only [e, dite_true, dite_false, if_true, if_false] <;> apply_assumption

theorem _root_.Fips204.Gives.bind {f' : N.Bound → α → Option α'} {g' : β → IfEnds β'} (h : Gives f g c)
    (h' : ∀ y, Gives (f' · (c y)) (g' y) c') : Gives (fun b => f b >>= f' b) (g >>= g') c' := by
  refine ⟨fun b x e => ?_, fun y e => ?_⟩
  · obtain ⟨a, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 (h.sound b a e1)
    exact (h' y).sound b x e2
  · obtain ⟨a, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨n, hn⟩ := h.complete a e1
    obtain ⟨m, hm⟩ := (h' a).complete y e2
    exact ⟨n + m, fun b _ _ _ _ => Option.bind_eq_some_iff.2
      ⟨_, hn b (by omega) (by omega) (by omega) (by omega), hm b (by omega) (by omega) (by omega) (by omega)⟩⟩

theorem _root_.Fips204.Gives.every [Inhabited α] {n} {f : N.Bound → Fin n → Option α} {g : Fin n → IfEnds β} {G : IfEnds (Vector β n)}
    (h : ∀ i, Gives (f · i) (g i) c) (hG : ∀ v, G = some v ↔ ∀ i, g i = some v[i]) :
    Gives (fun b => N.every (f b)) G (·.map c) := by
  have e (f : Fin n → Option α) (v) : N.every f = some v ↔ ∀ i, f i = some v[i] := by
    simp only [N.every, Vector.all_eq_true, Vector.getElem_ofFn, Option.ite_none_right_eq_some, Option.some.injEq]
    refine ⟨fun ⟨h1, h2⟩ i => ?_, fun h => ⟨fun i hi => by simp [h], by ext; simp [h]⟩⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h1 i i.isLt)
    simp [← h2, hx]
  refine ⟨fun b x hx => ?_, fun y hy => ?_⟩
  · choose y h1 h2 using fun i => Option.map_eq_some_iff.1 ((h i).sound b _ ((e ..).1 hx i))
    rw [(hG (.ofFn y)).2 (by simpa using h1)]
    exact congrArg some (Vector.ext fun i hi => by simpa using h2 ⟨i, hi⟩)
  · choose m hm using fun i => (h i).complete _ ((hG y).1 hy i)
    have le (i) : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
    exact ⟨_, fun b h1 h2 h3 h4 => (e ..).2 fun i => by
      simpa using hm i b ((le i).trans h1) ((le i).trans h2) ((le i).trans h3) ((le i).trans h4)⟩

/-- The first 256 values among those of the first `t b` turns, where `t` is one of the bounds. -/
theorem _root_.Fips204.Gives.first256 [Inhabited α] {L : ℕ → List (Option β)} {G : IfEnds (Vector β 256)} (t : N.Bound → ℕ)
    (ht : ∀ n b, n ≤ b.bounded → n ≤ b.ntt → n ≤ t b) (hG : ∀ r, G = some r ↔ ∃ t, r.toList <+: accepted L t) :
    Gives (fun b => N.first256 ((accepted L (t b)).map c)) G (·.map c) := by
  have e (a : List α) (r) : N.first256 a = some r ↔ r.toList <+: a := by
    rw [N.first256, List.prefix_iff_eq_take, Vector.length_toList]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨l, rfl⟩ := Option.ite_none_right_eq_some.1 h |>.imp_right Option.some.inj
      exact List.ext_getElem (by simp [l]) fun i hi _ => by simp at hi; simp [show i < a.length by omega]
    · have := congrArg List.length h
      simp only [Vector.length_toList, List.length_take] at this
      rw [if_pos (by omega)]
      exact congrArg some (Vector.ext fun i hi => by
        simpa [show i < a.length by omega] using
          ((Vector.getElem_toList _).symm.trans (List.getElem_of_eq h (i := i) (by simpa))).symm)
  refine ⟨fun b x h => ?_, fun y h => ?_⟩
  · obtain ⟨l, hl, e⟩ := List.prefix_map_iff.1 ((e ..).1 h)
    have len : l.length = 256 := by simpa using congrArg List.length e.symm
    rw [(hG ⟨l.toArray, len⟩).2 ⟨_, hl⟩]
    exact congrArg some (Vector.toList_inj.1 (Vector.toList_map.trans e.symm))
  · obtain ⟨n, h⟩ := (hG y).1 h
    refine ⟨n, fun b _ h1 h2 _ => (e ..).2 (Vector.toList_map ▸ (h.trans ?_).map c)⟩
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (ht n b h1 h2)
    simp [accepted, hu, List.range_add]
end

/-! ## Sampling -/

theorem rejNTTPoly_eq (ρ : 𝔹 34) : Gives (N.rejNTTPoly X · (bytesIn ρ.toList)) (RejNTTPoly ρ) id := by
  have e (x y z : Byte) : N.coeffFromThreeBytes x.toFin y.toFin z.toFin = CoeffFromThreeBytes x y z := by
    have (n : ℕ) : (if n < q then some (n : Common.Fq) else none) = if h : n < q then some ⟨n, h⟩ else none := by
      split
      · exact congrArg some (Fin.ext (ZMod.val_cast_of_lt (n := q) ‹_›))
      · rfl
    simp only [N.coeffFromThreeBytes, CoeffFromThreeBytes, this, show ∀ x : Byte, x.toFin.val = x.toNat from fun _ => rfl]
    split <;> rfl
  refine (Gives.first256 (α := Common.Fq) (c := id) (·.ntt) (fun _ _ _ h => h) (RejNTTPoly_iff ρ)).congr
    (fun b => congrArg N.first256 ?_) fun _ => (Vector.map_id _).symm
  simp only [real_G, e, accepted, threeBytes]
  exact (List.filterMap_eq_flatMap_toList ..).trans
    ((List.flatMap_congr fun t _ => by cases CoeffFromThreeBytes .. <;> rfl).trans (List.map_id _).symm)

variable [P : ParameterSet]

theorem rejBoundedPoly_eq (ρ : 𝔹 66) :
    Gives (N.rejBoundedPoly ofSet X · (bytesIn ρ.toList)) (RejBoundedPoly ρ) (·.map (·.val)) := by
  have e (x : Fin 16) : N.coeffFromHalfByte ofSet x = (CoeffFromHalfByte x).map (·.val) := by
    simp only [N.coeffFromHalfByte, CoeffFromHalfByte, Fin.lt_def, show (15 : Fin 16).val = 15 from rfl,
      show (9 : Fin 16).val = 9 from rfl]
    split_ifs <;> simp
  convert Gives.first256 (c := Subtype.val) (·.bounded) (fun _ _ h _ => h) (RejBoundedPoly_iff ρ) using 2 with b
  rw [N.rejBoundedPoly, real_h, ← MlKem.map_range_eq fun i hi => (getElem_H _ _ i hi).symm, accepted, bytesIn,
    List.map_map, List.flatMap_map, List.map_flatMap]
  refine congrArg _ (List.flatMap_congr fun t _ => ?_)
  rw [halfBytes, List.map_filterMap]
  simp only [List.filterMap_cons, id, ← e]; rfl

theorem sampleInBall_eq (ρ : 𝔹 (lam / 4)) :
    Gives (N.sampleInBall ofSet X · (bytesIn ρ.toList)) (SampleInBall ρ) id := by
  have e (b : N.Bound) (c) : N.sampleInBall ofSet X b (bytesIn ρ.toList) = some c ↔
      ((List.range (b.ball - 8)).map fun t => stream H ρ (8 + t)).foldl (place (BytesToBits (H ρ 8)).toList)
        (0, 256 - τ) = (c, 256) := by
    simp only [N.sampleInBall, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
      real_h, bytesToBits_std, ← toList_BytesToBits]
    rw [show (bytesIn (H ρ b.ball).toList).drop 8 = ((List.range (b.ball - 8)).map fun t => stream H ρ (8 + t)).map
      BitVec.toFin from List.ext_getElem (by simp) (by simp [bytesIn, getElem_H]), List.foldl_map,
      show (fun (s : R × ℕ) (j : Byte) => _) = place (BytesToBits (H ρ 8)).toList from funext fun s => funext fun j => ?_]
    · simp [Prod.ext_iff, and_comm]; rfl
    · rw [place]
      split
      next c =>
        refine Eq.trans ?_ (dif_pos c).symm
        cases List.getD .. <;> simp [Vector.setIfInBounds, Array.setIfInBounds, Vector.set, c.1] <;> rfl
      next c => exact (show _ = s from dif_neg c).symm
  refine ⟨fun b x h => by rw [(SampleInBall_iff ..).2 ⟨_, (e ..).1 h⟩]; rfl, fun y h => ?_⟩
  obtain ⟨n, h⟩ := (SampleInBall_iff ..).1 h
  refine ⟨n + 8, fun b hb _ _ _ => (e ..).2 ?_⟩
  rw [show b.ball - 8 = n + (b.ball - 8 - n) by omega, List.range_add, List.map_append, List.foldl_append, h]
  induction (List.map _ _ : Bytes) with
  | nil => rfl
  | cons _ _ ih => rwa [List.foldl_cons, place, dif_neg (by omega)]

theorem expandA_eq (ρ : 𝔹 32) : Gives (N.expandA ofSet X · (bytesIn ρ.toList)) (ExpandA ρ) id := by
  have row (r : Fin k) := Gives.every (fun s : Fin ℓ => rejNTTPoly_eq (X := X) (ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1))
    fun v => fill_iff (fun s _ => _) 0 v
  have := Gives.every row fun A => (ExpandA_iff ρ A).trans (forall_congr' fun r => (fill_iff (fun s _ => _) 0 _).symm)
  simp only [Vector.toList_append, bytesIn_append, ← integerToBytes_std] at this
  exact this.congr (fun _ => rfl) fun A => ((congrArg (A.map ·) (funext Vector.map_id)).trans (Vector.map_id' _)).symm

theorem expandS_eq (ρ : 𝔹 64) :
    Gives (N.expandS ofSet X · (bytesIn ρ.toList)) (ExpandS ρ) fun s => (Bounded.val s.1, Bounded.val s.2) := by
  simp only [N.expandS, integerToBytes_std, ← bytesIn_append, ← Vector.toList_append]
  exact (Gives.every (fun _ => rejBoundedPoly_eq _) fun v => fill_iff (fun s _ => _) 0 v).bind fun s₁ =>
    (Gives.every (fun _ => rejBoundedPoly_eq _) fun v => fill_iff (fun s _ => _) 0 v).bind fun s₂ => .pure rfl

/-! ## The internal functions -/

theorem keyGenInternal_eq (ξ : 𝔹 32) : Gives (N.keyGenInternal ofSet X · (bytesIn ξ.toList))
    (ML_DSA.KeyGen_internal ξ) fun x => (bytesIn x.1.toList, bytesIn x.2.toList) := by
  simp only [N.keyGenInternal, ML_DSA.KeyGen_internal, integerToBytes_std, ← bytesIn_append, ← Vector.toList_append, real_h,
    part_bytesIn]
  generalize H _ 128 = x
  rw [show part x.toList 0 32 = (split 32 96 x).1.toList from (toList_split ..).1.symm,
    show part x.toList 32 64 = (split 64 32 (split 32 96 x).2).1.toList by simp only [toList_split, part],
    show part x.toList 96 32 = (split 64 32 (split 32 96 x).2).2.toList by
      simp [toList_split, part, List.take_of_length_le]]
  refine (expandA_eq _).bind fun A => (expandS_eq _).bind fun s => .pure ?_
  have r (t : Vector Rq k) : t.map (·.map fun r => (N.power2Round r).1) = (Power2Round.vec t).1 ∧
      t.map (·.map fun r => (N.power2Round r).2) = (Power2Round.vec t).2 := by
    rw [show N.power2Round = Power2Round from funext power2Round_eq]; exact ⟨map_map_eq .., map_map_eq ..⟩
  have pair {a a' b b' : Common.Bytes} (h : a = a') (h' : a = a' → b = b') : (a, b) = (a', b') := Prod.ext h (h' h)
  simp only [id, modq_eq, funext ntt_eq, funext intt_eq]
  erw [matrixVectorNTT_eq, add_eq, (r _).1, (r _).2]
  refine pair (pkEncode_eq ..) fun e => ?_
  erw [e, real_h]; exact skEncode_eq ..

theorem attempt_eq (ŝ₁ ŝ₂ th₀ Â) (μ ρ'' : 𝔹 64) (κ) :
    Gives (N.attempt ofSet X · Â ŝ₁ ŝ₂ th₀ (bytesIn μ.toList) (bytesIn ρ''.toList) κ)
      (ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' κ) (·.map fun a => (bytesIn a.ctilde.toList, a.z, a.h)) := by
  have high (w : Vector Rq k) : w.map (·.map (N.highBits ofSet)) = HighBits.vec w := by
    rw [show N.highBits ofSet = HighBits from funext highBits_eq]; exact map_map_eq ..
  have low (w : Vector Rq k) : w.map (·.map (N.lowBits ofSet)) = LowBits.vec w := by
    rw [show N.lowBits ofSet = LowBits from funext lowBits_eq]; exact map_map_eq ..
  have hint (z r : Vector Rq k) : Vector.zipWith (Vector.zipWith (N.makeHint ofSet)) z r = MakeHint.vec z r := by
    rw [show N.makeHint ofSet = MakeHint from funext₂ makeHint_eq]; exact zip_zip_eq ..
  simp only [N.attempt, ML_DSA.Sign_internal.attempt, expandMask_eq, modq_eq, funext ntt_eq, funext intt_eq, toRq_eq]
  erw [matrixVectorNTT_eq, high, w1Encode_eq _ fun i j => by simpa [HighBits.vec] using HighBits_range _,
    ← bytesIn_append, ← Vector.toList_append, real_h]
  refine (sampleInBall_eq _).bind fun c => ?_
  erw [scalarVectorNTT_eq, scalarVectorNTT_eq, scalarVectorNTT_eq, add_eq, sub_eq, add_eq, neg_eq, low, hint,
    norm_centre, norm_centre, norm_eq, ones_std]
  exact .ite (fun _ => .pure rfl) fun _ => .ite (fun _ => .pure rfl) fun _ => .pure rfl

theorem attempts_eq {α β} {f : N.Bound → ℕ → Option (Option α)} {g : ℕ → IfEnds (Option β)} {G : IfEnds β} {c : β → α}
    (h : ∀ κ, Gives (f · κ) (g κ) (·.map c))
    (hG : ∀ a, G = some a ↔ ∃ n, (∀ j < n, g (0 + ℓ * j) = some none) ∧ g (0 + ℓ * n) = some (some a)) :
    Gives (fun b => N.attempts ofSet (f b) b.tries 0) G c := by
  have e (f : ℕ → Option (Option α)) (t κ x) : N.attempts ofSet f t κ = some x ↔
      ∃ n < t, (∀ j < n, f (κ + ℓ * j) = some none) ∧ f (κ + ℓ * n) = some (some x) := by
    induction t generalizing κ with
    | zero => simp [N.attempts]
    | succ t ih =>
      simp only [N.attempts, Nat.exists_lt_succ_left, Nat.forall_lt_succ_left, Nat.mul_succ, Nat.add_comm (ℓ * _) ℓ,
        ← Nat.add_assoc, Nat.mul_zero, Nat.add_zero]
      obtain _ | _ | _ := f κ <;> simp [ih]
  refine ⟨fun b x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨n, -, h1, h2⟩ := (e ..).1 hx
    obtain ⟨_ | a, h3, h4⟩ := Option.map_eq_some_iff.1 ((h _).sound b _ h2)
    · cases h4
    · rw [(hG a).2 ⟨n, fun j hj => by simpa using (h _).sound b _ (h1 j hj), h3⟩]; exact h4
  · obtain ⟨n, h1, h2⟩ := (hG y).1 hy
    choose! m hm using fun j hj => (h _).complete _ (h1 j hj)
    obtain ⟨m', hm'⟩ := (h _).complete _ h2
    have le (j) (hj : j < n) : m j ≤ (Finset.range n).sup m := Finset.le_sup (Finset.mem_range.2 hj)
    exact ⟨(Finset.range n).sup m + m' + n + 1, fun b _ _ _ _ => (e ..).2 ⟨n, by omega, fun j hj => by
      have := le j hj; exact hm j hj b (by omega) (by omega) (by omega) (by omega),
      hm' b (by omega) (by omega) (by omega) (by omega)⟩⟩

theorem signMu_eq (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) :
    Gives (N.signMu ofSet X · (bytesIn sk.toList) (bytesIn μ.toList) (bytesIn rnd.toList)) (ML_DSA.Sign_μ sk μ rnd)
      (bytesIn ·.toList) := by
  simp only [N.signMu, ML_DSA.Sign_μ, skDecode_eq, modq_eq, funext ntt_eq, ← bytesIn_append, ← Vector.toList_append, real_h]
  refine (expandA_eq _).bind fun A => (attempts_eq (attempt_eq _ _ _ _ _ _) (while_iff _ _ _ _ _ _ 0)).bind
    fun a => .pure ?_
  erw [centre_eq, sigEncode_eq]

omit P in
theorem mu_eq (tr : 𝔹 64) (M : Bytes) : X.h (bytesIn tr.toList ++ bytesIn M) 64 =
    bytesIn (H.bits ((BytesToBits tr).toList ++ bitsOfBytesLsb M) 64).toList := by
  rw [← bytesIn_append, real_h, toList_BytesToBits, ← Agree.Keccak.bits_append]; rfl

/-- For messages of whole bytes. -/
theorem signInternal_eq (sk : PrivateKey) (M : Bytes) (rnd : 𝔹 32) :
    Gives (N.signInternal ofSet X · (bytesIn sk.toList) (bytesIn M) (bytesIn rnd.toList))
      (ML_DSA.Sign_internal sk (bitsOfBytesLsb M) rnd) (bytesIn ·.toList) := by
  simp only [N.signInternal, skDecode_eq, mu_eq]
  exact signMu_eq ..

theorem lengths : ofSet.pkLen = 32 + 32 * k * (bitlen (q - 1) - d) ∧
    ofSet.sigLen = lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k := by
  simp only [_root_.Fips204.Params.pkLen, _root_.Fips204.Params.sigLen, sizes]; exact ⟨rfl, trivial⟩

/-- For keys and signatures of any length. The value of `μ` may depend on the key, as it does in Algorithm 8. -/
theorem verifyMu_eq (pk σ : Bytes) (μ : PublicKey → 𝔹 64) (m) (hm : ∀ k : PublicKey, k.toList = pk → m = bytesIn (μ k).toList) :
    Gives (N.verifyMu ofSet X · (bytesIn pk) m (bytesIn σ))
      (LengthChecked (fun pk σ => ML_DSA.Verify_μ pk (μ pk) σ) pk σ) id := by
  simp only [N.verifyMu, LengthChecked, lengths, length_bytesIn]
  split
  next h => rw [dif_neg (by omega)]; exact .pure rfl
  next h =>
    rw [dif_pos (by omega)]
    generalize hk : first _ pk _ = pk'
    generalize hs : first _ σ _ = σ'
    obtain rfl : pk'.toList = pk := by rw [← hk, toList_first, List.take_of_length_le (by omega)]
    obtain rfl : σ'.toList = σ := by rw [← hs, toList_first, List.take_of_length_le (by omega)]
    have use (h : Vector R₂ k) (w : Vector Rq k) :
        Vector.zipWith (Vector.zipWith (N.useHint ofSet)) h w = UseHint.vec h w := by
      rw [show N.useHint ofSet = UseHint from funext₂ useHint_eq]; exact zip_zip_eq ..
    simp only [ML_DSA.Verify_μ, pkDecode_eq, sigDecode_eq, hm pk' rfl]
    cases (sigDecode σ').2.2 with
    | none => exact .pure rfl
    | some h =>
      refine (expandA_eq _).bind fun A => (sampleInBall_eq _).bind fun c => .pure ?_
      simp only [id, modq_eq, funext ntt_eq, funext intt_eq, toRq_eq]
      erw [matrixVectorNTT_eq, scalarVectorNTT_eq, sub_eq, use,
        w1Encode_eq _ fun i j => by simpa [UseHint.vec] using UseHint_range .., ← bytesIn_append, ← Vector.toList_append,
        real_h]
      simp only [norm_eq, bytesIn_inj, Vector.toList_inj]; rfl

/-- For messages of whole bytes, and keys and signatures of any length. -/
theorem verifyInternal_eq (pk M σ : Bytes) : Gives (N.verifyInternal ofSet X · (bytesIn pk) (bytesIn M) (bytesIn σ))
    (LengthChecked (ML_DSA.Verify_internal · (bitsOfBytesLsb M)) pk σ) id :=
  verifyMu_eq pk σ _ _ fun _ e => by rw [real_h, mu_eq, e]

/-! ## The external functions -/

theorem keyGen_eq (ξ : 𝔹 32) : Gives (some <$> N.keyGen ofSet X · (bytesIn ξ.toList)) (ML_DSA.KeyGen (some ξ))
    (·.map fun x => (bytesIn x.1.toList, bytesIn x.2.toList)) := by
  simp only [map_eq_pure_bind]
  exact (keyGenInternal_eq ξ).bind fun _ => .pure rfl

theorem sign_eq (sk : PrivateKey) (M ctx : Bytes) (rnd : 𝔹 32) :
    Gives (N.sign ofSet X · (bytesIn sk.toList) (bytesIn M) (bytesIn ctx) (bytesIn rnd.toList))
      (ML_DSA.Sign sk (bitsOfBytesLsb M) ctx (some rnd)) (·.map (bytesIn ·.toList)) := by
  simp only [N.sign, ML_DSA.Sign, integerToBytes_std, ← bytesIn_append, length_bytesIn, map_eq_pure_bind, toList_BytesToBits, ← Agree.Keccak.bits_append]
  split
  · exact .pure rfl
  · exact (signInternal_eq ..).bind fun _ => .pure rfl

/-- For a context of more than 255 bytes the note gives ⊥, as the text does, and the library gives false. -/
theorem verify_eq (pk M σ ctx : Bytes) :
    Gives (N.verify ofSet X · (bytesIn pk) (bytesIn M) (bytesIn σ) (bytesIn ctx))
      (LengthChecked (ML_DSA.Verify · (bitsOfBytesLsb M) · ctx) pk σ) fun v => if ctx.length > 255 then none else some v := by
  simp only [N.verify, ML_DSA.Verify, integerToBytes_std, ← bytesIn_append, length_bytesIn, map_eq_pure_bind, toList_BytesToBits, ← Agree.Keccak.bits_append]
  split
  · unfold LengthChecked; split <;> exact .pure rfl
  · simpa only [bind_pure] using (verifyInternal_eq pk _ σ).bind (f' := fun _ x => pure (some x)) (g' := pure) (c' := some)
      fun _ => .pure rfl

/-- The note starts from the identifier and the digest of the pre-hash function. -/
theorem hashSign_eq (sk : PrivateKey) (M : Bits) (ctx : Bytes) (PH : PreHash) (rnd : 𝔹 32) (h) :
    Gives (N.hashSign ofSet X · (bytesIn sk.toList) (bytesIn ctx) (bytesIn (PH.switch M h).1) (bytesIn (PH.switch M h).2)
      (bytesIn rnd.toList)) (HashML_DSA.Sign sk M ctx PH (some rnd) h) (·.map (bytesIn ·.toList)) := by
  simp only [N.hashSign, HashML_DSA.Sign, integerToBytes_std, ← bytesIn_append, length_bytesIn, map_eq_pure_bind, toList_BytesToBits]
  split
  · exact .pure rfl
  · exact (signInternal_eq ..).bind fun _ => .pure rfl

theorem hashVerify_eq (pk σ : Bytes) (M : Bits) (ctx : Bytes) (PH : PreHash) (h) :
    Gives (N.hashVerify ofSet X · (bytesIn pk) (bytesIn σ) (bytesIn ctx) (bytesIn (PH.switch M h).1) (bytesIn (PH.switch M h).2))
      (LengthChecked (HashML_DSA.Verify · M · ctx PH h) pk σ) some := by
  simp only [N.hashVerify, HashML_DSA.Verify, integerToBytes_std, ← bytesIn_append, length_bytesIn, map_eq_pure_bind, toList_BytesToBits]
  split
  · unfold LengthChecked; split <;> exact .pure rfl
  · simpa only [bind_pure] using (verifyInternal_eq pk _ σ).bind (f' := fun _ x => pure (some x)) (g' := pure) (c' := some)
      fun _ => .pure rfl


omit P F S

theorem serves_real : Serves .text N.real := fun M i => by
  simp only [N.real]; unfold _root_.Fips204.Keccak.shake256 _root_.Fips204.Keccak.shake128; exact ⟨rfl, rfl⟩
theorem serves (X : N.Xof) : ∃ F, Serves F X := by
  let f (s : Common.Bytes → ℕ → Fin 256) (M : Bits) (d : ℕ) : Vector Bool d :=
    .ofFn fun i => (BitVec.ofFin (w := 8) (s (ofBits M) (i / 8))).getLsbD (i % 8)
  have e (s M i) : s M i = last i (f s (bits M) _) := (last_eq fun j hj => by
    simp only [f, Vector.getElem_ofFn, ofBits_bits, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]).symm
  exact ⟨{ Fips202.Functions.text with SHAKE128 := f X.G, SHAKE256 := f X.H, extend := by simp [f] }, fun _ _ => ⟨e .., e ..⟩⟩

theorem asStandard : AsStandard := ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, integerToBytes_std, serves_real, serves, fun p X F h => by
  haveI := Fact.mk h
  obtain ⟨P, rfl⟩ := exists_ofSet p
  exact ⟨⟨sampleInBall_eq, rejNTTPoly_eq, rejBoundedPoly_eq, expandA_eq, expandS_eq, expandMask_eq⟩,
    ⟨keyGenInternal_eq, signMu_eq, signInternal_eq, fun pk μ σ => verifyMu_eq pk σ (fun _ => μ) _ fun _ _ => rfl, verifyInternal_eq⟩,
    keyGen_eq, sign_eq, verify_eq, hashSign_eq, hashVerify_eq⟩⟩

end Agree.Threshold
