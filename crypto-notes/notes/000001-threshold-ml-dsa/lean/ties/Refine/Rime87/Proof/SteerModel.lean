import Common.Tools.Encoding
import Refine.Rime87.Proof.Eval
import Common.Tools.Challenge
/-! # Steer in the model: its two searches as plain sums and first least places -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
namespace Steer
open Finset Common

/-! ## The first entry of least value -/
theorem least_first {α : Type} [LinearOrder α] (f : α → ℤ) (l : List α) (hl : l.Pairwise (· < ·)) (hn : l ≠ []) :
    ∃ k ∈ l, least l f = some k ∧ (∀ j ∈ l, f k ≤ f j) ∧ ∀ j ∈ l, j < k → f k < f j := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hn
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hl
    have ha : ∀ j ∈ l, j < a := fun j hj => hl.2.2 j hj a (by simp)
    by_cases e : l = []
    · subst e; exact ⟨a, by simp, rfl, by simp, by simp⟩
    obtain ⟨k, hk, h1, h2, h3⟩ := ih hl.1 e
    have : least (l ++ [a]) f = some (if f a < f k then a else k) := by
      unfold least at h1 ⊢; rw [List.foldl_append, h1]; rfl
    rw [this]
    simp only [List.mem_append, List.mem_singleton]
    split_ifs with c
    · refine ⟨a, .inr rfl, rfl, ?_, ?_⟩
      · rintro j (hj | rfl)
        · exact (c.trans_le (h2 j hj)).le
        · exact le_rfl
      · rintro j (hj | rfl) h
        · exact c.trans_le (h2 j hj)
        · exact absurd h (lt_irrefl _)
    · refine ⟨k, .inl hk, rfl, ?_, ?_⟩
      · rintro j (hj | rfl)
        · exact h2 j hj
        · exact not_lt.1 c
      · rintro j (hj | rfl) h
        · exact h3 j hj h
        · exact absurd (ha k hk) (not_lt.2 h.le)
/-- k is the first place below n at which f is least. -/
def FirstLeast (f : ℕ → ℕ) (n k : ℕ) : Prop := k < n ∧ (∀ j < n, f k ≤ f j) ∧ ∀ j < k, f k < f j
theorem FirstLeast.least {f : ℕ → ℕ} {n k : ℕ} (h : FirstLeast f (n + 1) k) (g : Fin (n + 1) → ℤ) (hg : ∀ κ, g κ = f κ) :
    ((least (List.finRange (n + 1)) g).getD 0).val = k := by
  obtain ⟨κ, -, e, h1, h2⟩ := least_first g (List.finRange (n + 1)) (List.pairwise_lt_finRange _) (by simp)
  obtain ⟨g0, g1, g2⟩ := h
  have a1 := h1 ⟨k, g0⟩ (List.mem_finRange _)
  have a2 := h2 ⟨k, g0⟩ (List.mem_finRange _)
  have a3 := g1 κ κ.isLt
  have a4 := g2 κ
  simp only [hg, Fin.lt_def] at a1 a2
  rw [e]; show κ.val = k; omega
theorem least_take (adm : Fin 8 → Bool) (f : Fin 8 → ℤ) (m : Fin 8) :
    least (((List.finRange 8).take (m.val + 1)).filter adm) f = if adm m then
      some ((least (((List.finRange 8).take m.val).filter adm) f).elim m fun b => if f m < f b then m else b)
      else least (((List.finRange 8).take m.val).filter adm) f := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp), List.getElem_finRange, List.filter_append]
  by_cases h : adm m <;> simp [h, least]

/-! ## The offset -/
/-- How far the byte g, read in -128..127, lies inside the reach r. -/
def inside (r g : ℕ) : ℕ := r - min g (256 - g)
/-- The score of the offset κ at the reach r. -/
def offsetScore (A : Mat) (W : Vec 8 Fq) (r κ : ℕ) : ℕ := ∑ p : Fin (8 * 256), inside r
  (((co (phase W p + turn (phase fun p => A p.divNat 1 p.modNat) (κ / 512) p) ^^^ 128) +
    co (turn (phase fun p => A p.divNat 0 p.modNat) (κ % 512) p)) % 256) ^ 2
theorem sum_rows {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∑ l ∈ range 8, ∑ i ∈ range 256, F l i = ∑ p : Fin (8 * 256), F p.divNat p.modNat := by
  simp only [sum_range]
  rw [← Fintype.sum_prod_type' (fun (l : Fin 8) (i : Fin 256) => F l i)]
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl).symm
theorem inside_eq (r g : ℕ) (h : g < 256) :
    max ((r : ℤ) - |if (g : ℤ) < 128 then (g : ℤ) else g - 256|) 0 ^ 2 = (inside r g ^ 2 : ℕ) := by
  rw [Nat.cast_pow]; refine congrArg (· ^ 2) ?_; unfold inside
  split_ifs
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega
theorem ofFn_get {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f)[i] = f i := by simp
theorem best_of {A : Mat} {W : Vec 8 Fq} {hidden k : ℕ}
    (h : FirstLeast (offsetScore A W (((hidden ^ 2 + 60 * 2 ^ 26 / 12).sqrt * 24 / 10 * 4096 + q / 2) / q)) 4096 k) :
    ((phases A W).best hidden).val = k := by
  unfold Phases.best
  refine FirstLeast.least (n := 4095) h _ fun κ => ?_
  refine (ofFn_get _ κ).trans ?_
  unfold offsetScore
  rw [Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  have e0 : ((phases A W).a0[·]) = phase fun p => A p.divNat 0 p.modNat := funext (ofFn_get _)
  have e1 : ((phases A W).a1[·]) = phase fun p => A p.divNat 1 p.modNat := funext (ofFn_get _)
  have e2 : (phases A W).w[p] = phase W p := ofFn_get _ p
  unfold Phases.a Phases.b
  rw [e0, e1, e2]
  exact inside_eq _ _ (Nat.mod_lt _ (by norm_num))
/-- The lesser of u and what top exceeds u by. -/
def tent (top u : ℕ) : ℕ := min u (top - u)
theorem tent_le {cut h g : ℕ} (hc : cut ≤ 127) (hg : g < 256) : tent (2 * cut) ((g + cut) % 256) ≤ inside (cut + h) g - h := by
  unfold tent inside; omega
theorem floor_le {x y h : ℕ} (hy : y ≤ x - h) : 4 * h * y ≤ x ^ 2 := by
  by_cases c : x ≤ h
  · rw [show y = 0 by omega]; simp
  · obtain ⟨z, rfl⟩ : ∃ z, x = z + h := ⟨x - h, by omega⟩
    have : y ≤ z := by omega
    zify at *; nlinarith [sq_nonneg ((z : ℤ) - h), Int.natCast_nonneg h]
theorem closer_le {x y h : ℕ} (hy : y ≤ x - h) : 4 * h * (y + (y - 2 * h)) ≤ x ^ 2 := by
  by_cases c : y ≤ 2 * h
  · rw [show y - 2 * h = 0 by omega]; exact floor_le hy
  · obtain ⟨z, rfl⟩ : ∃ z, y = z + 2 * h := ⟨y - 2 * h, by omega⟩
    have : z + 3 * h ≤ x := by omega
    rw [Nat.add_sub_cancel]
    refine le_trans ?_ (Nat.pow_le_pow_left this 2)
    zify; nlinarith [sq_nonneg ((z : ℤ) - h)]

/-! ## The cells and the places nearest an edge -/
/-- The value (v_p + 2048) mod 2^16 of cells. -/
def cellV (P : Phases) (κ : Fin 4096) (p : Fin (8 * 256)) : ℕ := (P.a κ p + P.b κ p + 2048).val
theorem cells_eq (A : Mat) (hidden : ℕ) (W : Vec 8 Fq) (w off : Vec 8 ℤ)
    (hw : ∀ p, w p = (cellV (phases A W) ((phases A W).best hidden) p / 4096 : ℕ))
    (ho : ∀ p, off p = 8 * ((cellV (phases A W) ((phases A W).best hidden) p % 4096 : ℕ) - 2048)) :
    cells A hidden W = ⟨(phases A W).best hidden, fun m p => (w p : ZMod 16) + flip (nearest off) off m p,
      fun m p => off p - 32768 * flip (nearest off) off m p⟩ := by
  rw [funext hw, funext ho]
  simp only [cells, cellV, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Int.cast_natCast]
/-- In a sorted list of all values, the entry after pre is the least value outside pre. -/
theorem next_least {α : Type} {R : α → α → Prop} (anti : ∀ a b, R a b → R b a → a = b) {pre post : List α} {x y : α}
    (hs : (pre ++ x :: post).Pairwise R) (hn : (pre ++ x :: post).Nodup) (hy : y ∈ pre ++ x :: post) (h0 : y ∉ pre)
    (h : ∀ p ∉ pre, R y p) : x = y := by
  have hx : x ∉ pre := fun m => (List.nodup_append.1 hn).2.2 x m x (by simp) rfl
  rcases List.mem_cons.1 ((List.mem_append.1 hy).resolve_left h0) with e | m
  · exact e.symm
  · exact anti _ _ ((List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 y m) (h x hx)
/-- The place p comes first among those other than a, b and c. -/
def Nearest (off : Vec 8 ℤ) (a b c : ℕ) (p : Fin (8 * 256)) : Prop := p.val ≠ a ∧ p.val ≠ b ∧ p.val ≠ c ∧
  ∀ p' : Fin (8 * 256), p'.val ≠ a → p'.val ≠ b → p'.val ≠ c → |off p'| < |off p| ∨ |off p'| = |off p| ∧ p.val ≤ p'.val
theorem nearest_eq {off : Vec 8 ℤ} {a b c : Fin (8 * 256)} (ha : Nearest off 2048 2048 2048 a) (hb : Nearest off a a a b)
    (hc : Nearest off a b b c) : nearest off = [a, b, c] := by
  let R (p p' : Fin (8 * 256)) : Prop := 16384 - |off p| < 16384 - |off p'| ∨ 16384 - |off p| = 16384 - |off p'| ∧ p ≤ p'
  have anti : ∀ p p', R p p' → R p' p → p = p' := fun p p' h h' => Fin.ext (by simp only [R, Fin.le_def] at h h'; omega)
  have hs := List.pairwise_mergeSort (le := fun p p' => decide (R p p'))
    (fun p p' p'' h h' => by simp only [R, Fin.le_def, decide_eq_true_eq] at h h' ⊢; omega)
    (fun p p' => by simp only [R, Fin.le_def, Bool.or_eq_true, decide_eq_true_eq]; omega) (List.finRange (8 * 256))
  have hp := List.mergeSort_perm (List.finRange (8 * 256)) fun p p' => decide (R p p')
  show ((List.finRange (8 * 256)).mergeSort fun p p' => decide (R p p')).take 3 = _
  generalize ((List.finRange (8 * 256)).mergeSort fun p p' => decide (R p p')) = L at hs hp
  have hn : L.Nodup := hp.nodup_iff.2 (List.nodup_finRange _)
  have hm (p) : p ∈ L := hp.mem_iff.2 (List.mem_finRange p)
  have hl : L.length = 8 * 256 := hp.length_eq.trans List.length_finRange
  clear hp
  replace hs : L.Pairwise R := hs.imp of_decide_eq_true
  have use {u v w : ℕ} {p p' : Fin (8 * 256)} (h : Nearest off u v w p) (h1 : p'.val ≠ u) (h2 : p'.val ≠ v) (h3 : p'.val ≠ w) :
      R p p' := by
    have := h.2.2.2 p' h1 h2 h3; simp only [R, Fin.le_def]; omega
  match L, hs, hn, hm, hl with
  | x :: y :: z :: l, hs, hn, hm, _ =>
    obtain rfl : x = a := next_least (pre := []) anti hs hn (hm _) (by simp) fun p _ => use ha (by omega) (by omega) (by omega)
    obtain rfl : y = b := next_least (pre := [x]) anti hs hn (hm _) (by simpa [Fin.ext_iff] using hb.1) fun p h =>
      have h' : p.val ≠ x.val := by simpa [Fin.ext_iff] using h
      use hb h' h' h'
    obtain rfl : z = c := next_least (pre := [x, y]) anti hs hn (hm _) (by simpa [Fin.ext_iff] using ⟨hc.1, hc.2.1⟩) fun p h =>
      have h' : p.val ≠ x.val ∧ p.val ≠ y.val := by simpa [Fin.ext_iff] using h
      use hc h'.1 h'.2 h'.2
    rfl
  | [], _, _, _, hl | [_], _, _, _, hl | [_, _], _, _, _, hl => exact absurd hl (by simp)

/-! ## The choice -/
/-- The low part of the key t in units of q / 2^19. -/
def fine (t : Vec 8 Fq) (p : Fin (8 * 256)) : ℤ := (modpm (t p).val 8192 * 2 ^ 19 + q / 2) / q
/-- The score of one value. -/
def hintTerm (r2 x : ℤ) : ℤ :=
  let d := 16384 - min |x| 32767
  let g := max (r2 - |d|) 0 / 4
  if 0 ≤ d then g ^ 2 else 2 * (r2 / 4) ^ 2 - g ^ 2
/-- The same in the model's words, which do not cut the size at 32,767. -/
def plainTerm (r2 x : ℤ) : ℤ :=
  let d := 16384 - |x|
  let g := max (r2 - |d|) 0 / 4
  if 0 ≤ d then g ^ 2 else 2 * (r2 / 4) ^ 2 - g ^ 2
theorem plainTerm_eq {r2 x : ℤ} (h : r2 < 2 ^ 14) (hx : -32768 ≤ x ∧ x < 32768) : plainTerm r2 x = hintTerm r2 x := by
  unfold plainTerm hintTerm
  by_cases c : x = -32768
  · subst c
    have a : max (r2 - 16384) 0 = 0 := by omega
    have b : max (r2 - 16383) 0 = 0 := by omega
    norm_num [a, b]
  · rw [min_eq_left (abs_le.2 ⟨by omega, by omega⟩)]
/-- The score that choose gives a candidate with the distances o and the challenge c. -/
def hintScore (hidden : ℕ) (t : Vec 8 Fq) (o : Vec 8 ℤ) (c : Challenge) : ℤ :=
  ∑ p, plainTerm (hidden * 24 / 10 * 2 ^ 19 / q : ℕ) ((o p + scale (n := 8) c (fine t) p + 32768) % 2 ^ 16 - 32768)
theorem choose_score (hidden : ℕ) (t : Vec 8 Fq) (C : Cells) (c : Fin 8 → Challenge) : choose hidden t C c =
    least ((List.finRange 8).filter fun m => admissible (c m)) fun m => hintScore hidden t (C.o m) (c m) := by
  have get {n : ℕ} (f : Fin n → ℤ) : (fun p : Fin n => (Vector.ofFn f)[p]) = f := funext fun p => by simp
  unfold choose hintScore plainTerm fine
  simp only [get, Common.Standard.power2Round_eq]
theorem hintTerm_mem {r2 : ℤ} (h0 : 0 ≤ r2) (h1 : r2 < 2 ^ 14) (x : ℤ) : 0 ≤ hintTerm r2 x ∧ hintTerm r2 x ≤ 2 ^ 25 := by
  unfold hintTerm; dsimp only
  have := abs_nonneg (16384 - min |x| 32767)
  generalize |16384 - min |x| 32767| = a at *
  have g0 : 0 ≤ max (r2 - a) 0 / 4 := by omega
  have g1 : max (r2 - a) 0 / 4 ≤ r2 / 4 := by omega
  have r1 : r2 / 4 ≤ 4096 := by omega
  generalize max (r2 - a) 0 / 4 = g at *
  generalize r2 / 4 = r at *
  have : g ^ 2 ≤ r ^ 2 := by gcongr
  have : r ^ 2 ≤ 4096 ^ 2 := by have : 0 ≤ r := g0.trans g1; gcongr
  have := sq_nonneg g
  split_ifs <;> constructor <;> omega
end Steer
open Common
omit [Form] in
theorem _root_.Rime.Mldsa87.PK.length_encode (k : PK) : k.encode.length = 2592 := by
  rw [PK.encode_form, List.length_append, List.length_ofFn, bitPack_length]
omit [Form] in
theorem w1Encode_injective : Function.Injective w1Encode := fun w w' h => by
  have := bitPack_inj (b := 4) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) ((w1Encode_form _).symm.trans (h.trans (w1Encode_form _)))
  exact funext fun i => ZMod.val_injective _ (congrFun this i)

/-- The candidate that Steer takes when FIPS 204's hash is F, and its pick. -/
def chosen (F : Bytes → Out) (A : Mat) (t : Vec 8 Fq) (hidden : ℕ) (mu : Bytes) (W : Vec 8 Fq) : Option (Fin 8) :=
  choose hidden t (cells A hidden W) fun j => sampleInBall (F (take 64 (F (mu ++ w1Encode ((cells A hidden W).w1 j)))))
def pickOf (F : Bytes → Out) (mu : Bytes) (w1 : Vec 8 (ZMod 16)) : Pick :=
  ⟨mu ++ w1Encode w1, take 64 (F (mu ++ w1Encode w1)), sampleInBall (F (take 64 (F (mu ++ w1Encode w1))))⟩
def steerAt (F : Bytes → Out) (A : Mat) (t : Vec 8 Fq) (hidden : ℕ) (mu : Bytes) (W : Vec 8 Fq) : Option Pick :=
  (chosen F A t hidden mu W).map fun j => pickOf F mu ((cells A hidden W).w1 j)
theorem steerAt_eq (F : Bytes → Out) (A : Mat) (t : Vec 8 Fq) (hidden : ℕ) (mu : Bytes) (W : Vec 8 Fq) :
    steerAt F A t hidden mu W = (least ((List.finRange 8).filter fun m => admissible (pickOf F mu ((cells A hidden W).w1 m)).c)
      fun m => Steer.hintScore hidden t ((cells A hidden W).o m) (pickOf F mu ((cells A hidden W).w1 m)).c).map
        fun j => pickOf F mu ((cells A hidden W).w1 j) := by
  rw [steerAt, chosen, Steer.choose_score]; simp only [pickOf]
theorem value_steer {Z δ : Type} {V : Z → Type} (g : (z : Z) → V z) (v : δ) (hash : Bytes → Prog Z V Out) (A : Mat)
    (t : Vec 8 Fq) (hidden : ℕ) (mu : Bytes) (W : Vec 8 Fq) :
    value g v (steer hash A t hidden mu W) = steerAt (fun y => value g v (hash y)) A t hidden mu W := by
  simp [steer, steerAt, chosen, pickOf]
end Rime.Mldsa87.MaskedForm.Tie
