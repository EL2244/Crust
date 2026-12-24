import Refine.Nilas.Statement.Stock
import Refine.Nilas.Witness.Calls
import Refine.Nilas.Proof.Stock.Calls
import Refine.Nilas.Witness.Programs
/-! # Outside calls and identity keys that are FIPS 204 exist -/
noncomputable section
namespace Refine.Nilas.Code
open Common Fips204 Fips204.Derived Rust Classical Function
set_option maxRecDepth 10000

/-! ## A layout -/
def mark : Bytes := .replicate 1953 1
theorem mark_length : mark.length = 1953 := List.length_replicate
def Numbered (t : Bytes) : Prop := ∃ b ∈ (t.dropWhile (· = 0)).head?, b.val ≤ 3
def Moved (x : Bytes) : Prop := mark <+: x ∧ Numbered (x.drop 1953)
theorem placed_eq (x : Bytes) (j : Fin 4) : placed x j = if j ≠ 0 then mark ++ j.castLE (by decide) :: x
    else if Moved x then mark ++ 0 :: x.drop 1953 else x := by
  unfold placed Moved Numbered mark; dsimp only; congr
theorem moved_mark (t : Bytes) : Moved (mark ++ t) ↔ Numbered t := by
  rw [Moved, List.drop_left' mark_length]; exact and_iff_right (List.prefix_append _ _)
theorem numbered_zero (t : Bytes) : Numbered (0 :: t) ↔ Numbered t := by simp [Numbered]
theorem numbered_cons {b : Fin 256} (h : b ≠ 0) (t : Bytes) : Numbered (b :: t) ↔ b.val ≤ 3 := by simp [Numbered, h]
/-- The input and the block that lie at a point. -/
def found (y : Bytes) : Bytes × Fin 4 := if Moved y then match y.drop 1953 with
  | b :: t => if b = 0 then (mark ++ t, 0) else (t, .ofNat 4 b.val)
  | [] => (y, 0) else (y, 0)
theorem found_mark {b : Fin 256} {t : Bytes} (h : Numbered (b :: t)) :
    found (mark ++ b :: t) = if b = 0 then (mark ++ t, 0) else (t, .ofNat 4 b.val) := by
  rw [found, if_pos ((moved_mark _).2 h), List.drop_left' mark_length]
def written : Layout where
  e := {
    toFun u := placed u.1 u.2
    invFun := found
    left_inv := fun ⟨x, j⟩ => by
      show found (placed x j) = _
      rw [placed_eq]
      split_ifs with h m
      · have z : (j.castLE (by decide) : Fin 256) ≠ 0 := fun e => h (Fin.ext (congrArg (Fin.val (n := 256)) e))
        rw [found_mark ((numbered_cons z _).2 (Nat.le_of_lt_succ j.isLt)), if_neg z]
        exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      · obtain ⟨⟨t, rfl⟩, -⟩ := id m
        rw [List.drop_left' mark_length, found_mark ((numbered_zero t).2 ((moved_mark t).1 m)), if_pos rfl, not_not.1 h]
      · rw [found, if_neg m, not_not.1 h]
    right_inv := fun y => by
      show placed (found y).1 (found y).2 = y
      by_cases m : Moved y
      · obtain ⟨⟨t, rfl⟩, -⟩ := id m
        have n := (moved_mark t).1 m
        rcases t with _ | ⟨b, t⟩
        · simp [Numbered] at n
        rw [found_mark n, placed_eq]
        by_cases z : b = 0
        · subst z
          rw [if_pos rfl, if_neg (not_not.2 rfl), if_pos ((moved_mark t).2 ((numbered_zero t).1 n)), List.drop_left' mark_length]
        · have l := (numbered_cons z t).1 n
          have e : (Fin.ofNat 4 b.val).val = b.val := Nat.mod_eq_of_lt (by omega)
          rw [if_neg z, if_pos fun c => z (Fin.ext (e.symm.trans (congrArg Fin.val c)))]
          exact congrArg (fun c => mark ++ c :: t) (Fin.ext e)
      · rw [found, if_neg m, placed_eq, if_neg (not_not.2 rfl), if_neg m] }
  own x hx := by
    show placed x 0 = x
    rw [placed_eq, if_neg (not_not.2 rfl), if_neg]
    rintro ⟨⟨t, rfl⟩, -⟩
    rcases hx with h | h
    · rw [List.length_append, mark_length] at h; omega
    · rw [List.getElem?_append_left (by rw [mark_length]; decide), mark, List.getElem?_replicate, if_pos (by decide)] at h
      cases h

/-! ## G set at a seed -/
/-- The stream whose triples of bytes are the values of `w`. -/
def triples (w : Rq) (i : ℕ) : Fin 256 := .ofNat 256 ((w[i / 3 % 256]'(Nat.mod_lt _ (by decide))).val / 256 ^ (i % 3))
theorem coeff_bytes (v : Fq) : coeffFromThreeBytes (.ofNat 256 (v.val / 256 ^ 0)) (.ofNat 256 (v.val / 256 ^ 1))
    (.ofNat 256 (v.val / 256 ^ 2)) = some v := by
  have h : v.val < 8380417 := ZMod.val_lt v
  have e : 2 ^ 16 * (if v.val / 256 ^ 2 % 256 > 127 then v.val / 256 ^ 2 % 256 - 128 else v.val / 256 ^ 2 % 256) +
      2 ^ 8 * (v.val / 256 ^ 1 % 256) + v.val / 256 ^ 0 % 256 = v.val := by rw [if_neg (by omega)]; omega
  simp only [coeffFromThreeBytes, Fin.val_ofNat, e]
  rw [if_pos (ZMod.val_lt v), ZMod.natCast_zmod_val]
theorem rej_triples {X : Xof} {y : Bytes} {w : Rq} (h : X.G y = triples w) : rejNTTPoly X Mldsa.used y = some w := by
  have e (t : ℕ) : coeffFromThreeBytes (X.G y (3 * t)) (X.G y (3 * t + 1)) (X.G y (3 * t + 2)) =
      some (w[t % 256]'(Nat.mod_lt _ (by decide))) := by
    simp only [h, triples, show 3 * t / 3 = t by omega, show (3 * t + 1) / 3 = t by omega, show (3 * t + 2) / 3 = t by omega,
      show 3 * t % 3 = 0 by omega, show (3 * t + 1) % 3 = 1 by omega, show (3 * t + 2) % 3 = 2 by omega]
    exact coeff_bytes _
  simp only [rejNTTPoly, e]
  rw [List.filterMap_eq_map', first256_eq_some]
  refine ⟨by rw [List.length_map, List.length_range]; decide, fun j => ?_⟩
  have hj : j.val < Mldsa.used.ntt := j.isLt.trans (by decide)
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
  simp only [Nat.mod_eq_of_lt j.isLt, Fin.getElem_fin]
def AtSeed (ρ : Rho) (x : Bytes) : Prop := ∃ s r : Fin 256, s.val < 5 ∧ r.val < 6 ∧ x = List.ofFn ρ ++ [s, r]
def setG (G : Stream) (a : Rho × Mat) (x : Bytes) : ℕ → Fin 256 :=
  if AtSeed a.1 x then triples (Witness.entry a.2 (.ofNat 6 (x.getD 33 0).val) (.ofNat 5 (x.getD 32 0).val)) else G x
theorem setAt_setG (G : Stream) (a : Rho × Mat) : SetAt G (setG G a) a := by
  refine ⟨⟨Vector.ofFn fun r => Vector.ofFn fun s => Witness.entry a.2 r s, ?_, ?_⟩, fun x hx => if_neg fun ⟨s, r, h1, h2, e⟩ => hx s r h1 h2 e⟩
  · refine (every_eq_some _ _).2 fun r => (every_eq_some _ _).2 fun s => rej_triples ?_
    have l : (List.ofFn a.1).length = 32 := List.length_ofFn
    have hr := r.isLt
    have hs := s.isLt
    show setG G a _ = _
    rw [setG, if_pos (show AtSeed a.1 _ from ⟨.ofNat 256 s.val, .ofNat 256 r.val, by simp only [ml65] at hs; simp; omega, by simp only [ml65] at hr; simp; omega,
      by rw [List.append_assoc, integerToBytes_one, integerToBytes_one]; rfl⟩), List.append_assoc, List.getD_append_right (List.ofFn a.1) _ _ 33 (by omega),
      List.getD_append_right (List.ofFn a.1) _ _ 32 (by omega), l, integerToBytes_one, integerToBytes_one]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    congr 2 <;> refine Fin.ext ?_ <;> simp only [ml65] at hr hs <;> simp <;> omega
  · funext r s k
    simp only [toMat, Fin.getElem_fin, Vector.getElem_ofFn, Witness.entry, Fips204.intt_ntt]

/-! ## The programs -/
variable (G : Stream) (Λ : Layout)
/-- Four calls give one long answer. -/
def readLong (x : Bytes) : Common.P Long :=
  (fun (v : Fin 4 → Out) (i : Fin (4 * 256)) => v i.divNat i.modNat) <$> each 4 fun j => call (Λ.e (x, j))
theorem fixed_readLong (h : Bytes → Out) (x : Bytes) : Common.fixed h (readLong Λ x) = PMF.pure (Λ.long h x) := by
  refine congrArg PMF.pure (funext fun (i : Fin (4 * 256)) => ?_)
  unfold Layout.long
  beta_reduce
  generalize i.divNat = j
  fin_cases j <;> rfl
theorem calls_readLong (x : Bytes) : (readLong Λ x).Calls (fun _ => true) 4 :=
  (Prog.Calls.each (n := 4) (a := 1) fun j => Prog.Calls.call_one (Λ.e (x, j))).map
def programs (p : Fips204.Params) : Keys where
  keygen seed := screened p <$> Programs.keyGenP p G Mldsa.used (readLong Λ) (List.ofFn seed)
  sign sk m rnd := Programs.signP p G Mldsa.used (readLong Λ) sk m (List.ofFn rnd)
  verify pk m σ := (· = some true) <$> Programs.verifyP p G Mldsa.used (readLong Λ) pk m σ
theorem programs_standard (p : Fips204.Params) : (programs G Λ p).Standard G Λ p := fun h =>
  ⟨fun _ => by rw [programs, Threshold.Witness.fixed_map, Programs.keyGenP_val (fixed_readLong Λ h), PMF.pure_map], fun _ _ _ => Programs.signP_val (fixed_readLong Λ h) _ _ _,
    fun pk m σ => by rw [programs, Threshold.Witness.fixed_map, Programs.verifyP_val (fixed_readLong Λ h), PMF.pure_map]⟩

/-! ## The calls -/
def setFrom : ℕ → mldsa.params.Set | 44 => .MlDsa44 | 65 => .MlDsa65 | _ => .MlDsa87
theorem setFrom_setNo (s : mldsa.params.Set) : setFrom (setNo s) = s := by cases s <;> rfl
theorem not_zero (s : mldsa.params.Set) : setNo s ≠ 0 := by cases s <;> decide
theorem sign_length {p : Fips204.Params} (hp : Fips204.Stock p) {X b sk M rnd s} (e : signInternal p X b sk M rnd = some s) :
    s.length = p.sigLen := by
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, ea, e⟩ := Option.bind_eq_some_iff.1 e
  obtain rfl := Option.some.inj e
  obtain ⟨u, -, ea, -⟩ := (attempts_eq_some _ _ _ _).1 ea
  obtain ⟨a, ec, ea⟩ := Option.bind_eq_some_iff.1 ea
  dsimp only at ea
  split_ifs at ea with c1 c2
  · cases ea
  · cases ea
  obtain ⟨ect, ez, eh⟩ : _ ∧ _ ∧ _ := by simpa only [pure, Option.some.injEq, Prod.mk.injEq] using ea
  rw [not_or, not_le, not_le] at c1
  rw [not_or, not_le, not_lt] at c2
  exact (sig_trip hp ct (Fips204.centre z) h (ect ▸ h_length _ _) (ez ▸ lt_of_lt_of_le c1.1 (Nat.sub_le _ _)) (eh ▸ c2.2)).1
/-- The standard's functions on `X`. -/
def standardAnswers (X : Xof) : Answers where
  h := X.out
  mat := matrixOf X.G Mldsa.used
  keygen n seed := screened (Mldsa.par (setFrom n)) (keyGen (Mldsa.par (setFrom n)) X Mldsa.used (List.ofFn seed))
  sign n sk M' rnd := if sk.length = (Mldsa.par (setFrom n)).skLen then
    signInternal (Mldsa.par (setFrom n)) X Mldsa.used sk M' (List.ofFn rnd) else none
  verify n pk M' σ := if n = 0 then decide (verifyInternal ml65 X Mldsa.used pk M' σ = some true) else
    decide (Mldsa.Filled (Mldsa.par (setFrom n)) pk ∧ verifyInternal (Mldsa.par (setFrom n)) X Mldsa.used pk M' σ = some true)
theorem standard_short (Y : Setting) (g a) (X : Xof) : Refine.Nilas.Short (oraclesWith Y g a (standardAnswers X)) := by
  have big := Witness.max_ge
  have lens (s) : (Mldsa.par s).pkLen ≤ 2 ^ 32 - 1 ∧ (Mldsa.par s).skLen ≤ 2 ^ 32 - 1 ∧ (Mldsa.par s).sigLen ≤ 2 ^ 32 - 1 := by
    cases s <;> decide
  refine ⟨fun s seed k hk => ?_, fun s sk m rnd σ hσ => ?_⟩
  · obtain ⟨l1, l2, -⟩ := (Fips204.correct _ (stock_par _) _ _ k.1 k.2).1 _ (Option.filter_eq_some_iff.1 hk).1
    have := lens (setFrom s)
    omega
  · have hσ : (if _ then _ else none) = some σ := hσ
    split at hσ
    · have := sign_length (stock_par _) hσ
      have := lens (setFrom s)
      omega
    · cases hσ
theorem standard_is (Y : Setting) (g a) (X : Xof) : IsStandard X (oraclesWith Y g a (standardAnswers X)) where
  h _ _ := rfl
  mat ρ A h := by
    show matrixOf X.G _ ρ = _
    rw [matrixOf, expandA_congr (X := ⟨fun _ _ => 0, X.G⟩) (X' := X) rfl, Option.mem_def.1 h]; rfl
  keygen s _ := by simp only [oraclesWith, standardAnswers, setFrom_setNo]
  sign s _ _ _ := by simp only [oraclesWith, standardAnswers, setFrom_setNo]
  verify s _ _ _ := by simp only [oraclesWith, standardAnswers, if_neg (not_zero s), setFrom_setNo, decide_eq_true_eq]
  stock _ _ _ := by simp only [oraclesWith, standardAnswers, if_true, decide_eq_true_eq]

theorem stockLive : StockLive := ⟨⟨written, fun _ _ => rfl⟩, fun Λ T row s G => by
  refine ⟨programs G Λ _, programs_standard G Λ _, ⟨?_, fun k m => ?_, fun pk m σ => ?_⟩,
    ⟨⟨outsideWith _ (fun g a => standardAnswers (xofOf (Λ.long fun x => g (.h x)) (setG G a))) (fun g a x hx => out_long _ (setG G a) hx)
      (fun g a => ?_) (fun g a => standard_short _ g a _), setG G, setAt_setG G, fun g a => standard_is _ g a _⟩⟩⟩
  · exact Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (b := 0)
      (Programs.calls_keyGenP (calls_readLong Λ) _).map (fun _ => trivial) (by cases s <;> decide)
  · refine Prog.Calls.sample_bind fun _ => ?_
    cases k.secret
    exacts [trivial, (Programs.calls_signP (calls_readLong Λ) _ _ _).map.mono (by cases s <;> decide)]
  · exact (Programs.calls_verifyP (calls_readLong Λ) _ _ _).map.mono (by decide)
  · obtain ⟨A, hA, e⟩ := (setAt_setG G a).1
    show matrixOf (setG G a) _ _ = _
    rw [matrixOf, Option.mem_def.1 hA]; exact e⟩
end Refine.Nilas.Code
