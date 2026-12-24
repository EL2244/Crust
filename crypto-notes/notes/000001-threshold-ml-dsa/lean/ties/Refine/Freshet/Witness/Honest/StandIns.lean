import Refine.Freshet.Witness.Honest.Played
import Refine.Freshet.Witness.Calls.Bodies
import Refine.Freshet.Witness.Honest.Groups
import Refine.Freshet.Proof.Members
import Refine.Freshet.Proof.Setting
/-! # Stand-ins beside the standards' hashes -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.RangeKeys (A32 A64 Wide candidate)
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Nilas (first label)
open Fips204.Keccak (cshake256)
open freshet.prepare

def filled (n : ℕ) (x : Bytes) : Bytes := .ofFn (fix n x)
theorem filled_length (n : ℕ) (x : Bytes) : (filled n x).length = n := List.length_ofFn
theorem filled_twice {m n : ℕ} (h : m ≤ n) (x : Bytes) : filled m (filled n x) = filled m x :=
  congrArg List.ofFn (funext fun j => by
    rw [fix, filled, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]; rfl)
theorem filled_prefix {n : ℕ} {x : Bytes} (h : x.length ≤ n) : x <+: filled n x :=
  List.prefix_iff_eq_take.2 (List.ext_getElem (by rw [List.length_take, filled_length]; omega) fun i h1 _ => by
    simp [filled, fix, List.getElem?_eq_getElem h1])
def mark (set : ℕ) (k m : Bytes) : Bytes := first (cshake256 (label "stand-in") (k ++ m)) (if set = 65 then 3309 else 4627)
theorem mark_length (set : ℕ) (k m : Bytes) : (mark set k m).length = if set = 65 then 3309 else 4627 := List.length_ofFn
attribute [irreducible] filled mark
/-- The standards' hashes, with G for the bytes under a label, and the stand-ins. -/
def oracles (G : Bytes → Bytes → ℕ → Fin 256) : Oracles where
  g := G
  gq l x := Refine.Nilas.padOfStream (cshake256 l x)
  h := Fips204.real.out
  mat ρ := ((Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ)).map Fips204.toMat).getD 0
  keygen _ s := some (filled 2592 (.ofFn s), filled 2592 (.ofFn s))
  sign set k m _ := some (mark set k m)
  verify set k m σ := decide (σ = mark set k m)
  domain := 0
  values l x head k := candidate (cshake256 l x) head (Nat.nth (candidate (cshake256 l x) head · < q) k)
  kemKey := filled 1568
  kemValid _ := true
  encaps _ r := some (filled 1568 r, filled 32 r)
  decaps _ := filled 32
  score := rowScore
variable {G : Bytes → Bytes → ℕ → Fin 256}
theorem oracles_lengths : Refine.RangeKeys.Code.Lengths (oracles G).toRange := by
  have m (set k m) : (mark set k m).length ≤ 4627 := by rw [mark_length]; split <;> omega
  refine ⟨fun _ => filled_length .., fun _ _ y h => ?_, fun _ _ => filled_length .., fun _ _ k h => ?_, fun _ k h => ?_,
    fun _ _ _ _ σ h => Option.some.inj h ▸ m .., fun _ _ _ _ σ h => Option.some.inj h ▸ mark_length .., fun _ _ _ _ h =>
      of_decide_eq_true h ▸ m ..⟩ <;> rw [← Option.some.inj h] <;> simp [filled_length]
theorem score_lt (w t : List ℕ) : rowScore w t < 2 ^ 32 := by
  refine (Finset.sum_le_card_nsmul _ _ (737 ^ 2) fun j _ => Nat.pow_le_pow_left ?_ 2).trans_lt (by norm_num)
  omega
theorem verify_iff {set : ℕ} {k m σ : Bytes} : (oracles G).verify set k m σ = true ↔ σ = mark set k m := decide_eq_true_iff
theorem mark_eq (set : ℕ) (k m : Bytes) :
    mark set k m = first (cshake256 (label "stand-in") (k ++ m)) (if set = 65 then 3309 else 4627) := by rw [mark]
theorem real_mat {ρ : Rho} {A} (h : Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ) = some A) :
    (oracles G).mat ρ = Fips204.toMat A := by
  show ((Fips204.expandA Fips204.ml65 _ _ (List.ofFn ρ)).map Fips204.toMat).getD 0 = _
  rw [h]; rfl
theorem kem_prefix (s : Fin 64 → Fin 256) : .ofFn s <+: (oracles G).kemKey (.ofFn s) := filled_prefix (n := 1568) (by simp)
theorem once_prefix (s : Fin 32 → Fin 256) : ∃ k ∈ (oracles G).keygen 87 s, .ofFn s <+: k.1 :=
  ⟨(filled 2592 (.ofFn s), filled 2592 (.ofFn s)), rfl, filled_prefix (n := 2592) (by simp)⟩
theorem hashed {off : List String} (h : ∀ l ∉ off.map label, G l = cshake256 l) : Hashed off (oracles G) :=
  ⟨⟨h, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl, kem_prefix, once_prefix, fun _ _ _ _ => by rw [verify_iff, mark_eq]⟩
theorem once_ok (s : Fin 32 → Fin 256) : ∀ k ∈ (oracles G).keygen 87 s, ∀ m r, ∀ σ ∈ (oracles G).sign 87 k.2 m r, (oracles G).verify 87 k.1 m σ = true :=
  fun k hk m r σ hσ => by
    have hk : some (filled 2592 (.ofFn s), filled 2592 (.ofFn s)) = some k := hk
    have hσ : some (mark 87 k.2 m) = some σ := hσ
    rw [verify_iff, ← Option.some.inj hσ, ← Option.some.inj hk]
theorem not_empty (k m : Bytes) : (oracles G).verify 65 k m [] = false := Bool.eq_false_iff.2 fun c => by
  have := mark_length 65 k m
  rw [← verify_iff.1 c, if_pos rfl, List.length_nil] at this
  omega
theorem kem_ok (s r : Bytes) : (oracles G).kemValid ((oracles G).kemKey s) = true ∧ ((oracles G).encaps ((oracles G).kemKey s) r).isSome := ⟨rfl, rfl⟩
theorem standard {g : Group} (h : (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn g.a.1)).isSome) :
    Lawful (oracles G) g := ⟨oracles_lengths, kem_ok, once_ok, not_empty, h⟩
/-- What the identity key of party l gives. -/
def signs (m : Members) (l : ℕ) (body : Bytes) : Bytes := mark 65 (keyAt m.keys (l - 1)) (Nilas.formatted [] (m.message l body))
theorem vouches {g : Group} {u : Inputs} (hs : Lawful (oracles G) g) (hf : Fair g u) (e : u.sign = signs g.m)
    (l : g.m.keys.length = 1952 * g.s.n) : (runOf (oracles G) g u).Vouches := by
  have signed (body : ℕ → Bytes) : (runOf (oracles G) g u).Signed body := fun i hi => by
    have := hf.rising.2 i hi
    rw [show (runOf (oracles G) g u).sign = signs g.m from e]
    exact ⟨mark_length .., this.1, by rw [show (runOf (oracles G) g u).g.m.keys.length = _ from l]; omega, verify_iff.2 rfl⟩
  refine ⟨⟨⟨fair_of hs hf, fun _ _ => rfl, signed _⟩, fun _ _ => rfl, fun i _ j hj => ?_⟩, signed _⟩
  rw [Run.secret, if_pos hj]
  exact filled_twice (by norm_num) _

/-- One key for each party, no two alike. -/
def distinct (n : ℕ) : Bytes := (List.range n).flatMap fun k => .replicate 1952 (Fin.ofNat 256 k)
theorem distinct_facts {n : ℕ} (h : n ≤ 128) : (distinct n).length = 1952 * n ∧ ((List.range n).map (keyAt (distinct n))).Nodup := by
  refine ⟨Sharing.flat_length fun _ _ => List.length_replicate, List.nodup_range.map_on fun i hi j hj e => ?_⟩
  have hi := List.mem_range.1 hi; have hj := List.mem_range.1 hj
  rw [keyAt, keyAt, distinct, Sharing.flat_cut (fun _ _ => List.length_replicate) hi,
    Sharing.flat_cut (fun _ _ => List.length_replicate) hj] at e
  have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num))
  simp only [Fin.val_ofNat] at this
  omega

/-- All parties, with constant seeds, and a message for the first view. -/
theorem fair_all {g : Group} (ok : g.s.Ok) (sign : ℕ → Bytes → Bytes) {views span : ℕ} (h : views ≤ 2 ^ 14 ∧ span ≤ 2 ^ 14)
    (fits : Shape.Fits ⟨[1], 0, views, span, 48, 15, 0⟩ g) : ∃ u, ∃ v : View, u.sign = sign ∧ Fair g u ∧ v.Fair g u ∧
      u.S = g.s.parties ∧ shapeOf u.sh = ⟨[1], 0, views, span, 48, 15, 0⟩ ∧ u.shifts.val = 16 ∧ bytes v.M.val = zeros 8 ++ [1, 1] := by
  have big := usize_big
  have n128 := ok.2
  obtain ⟨f1, -, f3, -, ft, -⟩ := ok.sizes
  have es : shapeOf ⟨vector [1#u8], 0#u64, word views, word span, 48#usize, 15#usize, 0#u8⟩ = ⟨[1], 0, views, span, 48, 15, 0⟩ := by
    rw [shapeOf, vector_val (by simp; omega), word_val (by omega), word_val (by omega)]; rfl
  have et : (word g.s.t).val = g.s.t := word_val (by omega)
  obtain ⟨M, em⟩ : ∃ M : Slice U8, bytes M.val = zeros 8 ++ [1, 1] := ⟨(vector (unbytes (zeros 8 ++ [1, 1]))).deref, by
    rw [deref_val, vector_val (by simp [zeros]; omega), bytes_unbytes]⟩
  have v0 : 0 < views := by
    obtain ⟨k, e⟩ := fits.1
    exact Nat.pos_of_ne_zero fun c => by rw [keyCount, if_pos (.inl c)] at e; cases e
  refine ⟨⟨g.s.parties, _, fun _ => arr 32#usize 0, fun _ _ => arr 64#usize 0, arr 32#usize 0, _, 16#u16, word g.s.t⟩,
    ⟨M, arr 32#usize 0, g.s.parties.take g.s.t⟩, rfl, ⟨ok, parties_rising _, by rw [parties_length]; omega, es ▸ fits, by simp, ?_⟩,
    ⟨short_of em (by simp [zeros]), ⟨0, ?_, ?_⟩, (rising_nodup (parties_rising _)).sublist (List.take_sublist ..),
      List.take_subset .., by rw [List.length_take, parties_length]; omega⟩, rfl, es, by simp, em⟩
  · dsimp only
    rw [et, parties_length]; omega
  · dsimp only
    rw [es, parties_length]
    have k : 1 ≤ Shape.kept ⟨[1], 0, views, span, 48, 15, 0⟩ g := (Nat.le_div_iff_mul_le (by omega)).2 (by
      have : 0 < views * (g.s.f + 1) := Nat.mul_pos v0 (Nat.succ_pos _); dsimp only; omega)
    exact lt_min v0 (Nat.div_pos (le_trans (by omega) (Nat.le_mul_of_pos_right _ k)) (Nat.succ_pos _))
  · dsimp only
    rw [es, em, show Terms.viewOf (Shape.terms ⟨[1], 0, views, span, 48, 15, 0⟩ []) (zeros 8 ++ [1, 1]) = .ok 0 from
      (if_neg (by simp [Shape.terms, zeros, cut])).trans (by decide)]
    exact if_neg (by simp [Shape.terms]; omega)
/-- The crate makes a group on distinct keys, from the domain of sevens. -/
theorem made (hw : Wide) {n : Usize} (ok : (⟨n.val⟩ : Setting).Ok) {ρ : Rho}
    (e : fix 32 (bytesG (oracles G) "freshet/rho" (.replicate 32 7) 32) = ρ)
    (ex : (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome) :
    ∃ grp g, Made (calls (oracles G)) (oracles G) n grp g ∧ g.a.1 = ρ ∧ g.m.keys.length = 1952 * g.s.n := by
  have R := calls_run (oracles G) oracles_lengths score_lt
  have big := usize_big
  obtain ⟨r, e₁, hr⟩ := spec_imp_exists (settings.1 n)
  obtain ⟨x, rfl, hx⟩ := (if_pos ok).mp hr
  have n128 : n.val ≤ 128 := ok.2
  obtain ⟨l, nd⟩ := distinct_facts n128
  have ek : bytes (vector (unbytes (distinct n.val))).deref.val = distinct n.val := by
    rw [deref_val, vector_val (by rw [unbytes_length]; omega), bytes_unbytes]
  obtain ⟨r, e₂, hm⟩ := spec_imp_exists ((@lists (oracles G) ⟨n.val⟩ (calls _) x ⟨hw, R, hx⟩).1 (arr 61#usize 0)
    (vector (unbytes (distinct n.val))).deref)
  rw [ek, newMembers, if_neg (not_not.2 l), if_pos nd] at hm
  rcases r with m | _
  swap; · cases hm
  obtain ⟨grp, e₃, hg, -⟩ := spec_imp_exists ((groups (oracles G)).1 (X := calls _) x _ m (arr 32#usize fun _ => 7) ⟨hw, R, hx⟩)
  rw [show bytes (arr 32#usize fun _ => 7).val = .replicate 32 7 from (bytes_arr 32#usize _).trans (List.ofFn_const ..), e] at hg
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 ex
  have fit := (congrArg (·.keys.length) (Except.ok.inj hm.1)).symm.trans l
  exact ⟨grp, _, ⟨x, _, _, m, _, e₁, e₂, e₃, ⟨hw, R, hg, fit⟩, rfl, standard ex, fun _ _ => rfl, A, hA, real_mat (G := G) hA⟩, rfl, fit⟩

end Refine.Freshet.Prepare.Honest
