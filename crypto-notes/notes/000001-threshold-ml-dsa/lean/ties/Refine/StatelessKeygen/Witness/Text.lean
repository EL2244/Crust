import Refine.StatelessKeygen.Witness.Calls
import Refine.Mldsa.Witness
import Refine.Mldsa.Proof.Listed
/-! # The specification under these calls: tests that pass and tests that fail -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Common Rust Classical

/-- Four distinct identity keys under version 1 of the rules. -/
def purpose : Purpose := ⟨[], four fun i => .replicate 1952 (.ofNat _ (i + 1)), 1⟩
abbrev env : Setting := calls.env purpose

@[simp] theorem ofFn_zero (n : ℕ) : List.ofFn (0 : Fin n → Fin 256) = zeros n :=
  List.ext_getElem (by simp [zeros]) (by simp [zeros])
@[simp] theorem zeros_length (n : ℕ) : (zeros n).length = n := List.length_replicate
@[simp] theorem xor_length (x f) : (Stateless.xor x f).length = x.length := by simp [Stateless.xor]
@[simp] theorem Gat_eq (v p x) : calls.Gat v p x = zeros 64 := ofFn_zero 64
@[simp] theorem G_eq (p x) : calls.G p x = zeros 64 := ofFn_zero 64
@[simp] theorem env_calls : env.toCalls = calls := rfl
@[simp] theorem signed_iff (i k x s) : env.Signed i k x s ↔ i < 4 := by simp [Setting.Signed, calls]
@[simp] theorem sig_eq (sk i k x) : env.sig sk i k x = .ok (zeros 3309) := rfl
@[simp] theorem lambda_eq (L) : env.lambda L = zeros 64 := ofFn_zero 64
@[simp] theorem entry_eq (i l b) : env.entry i l b = zeros 64 := ofFn_zero 64
@[simp] theorem itemHash_eq (x) : calls.itemHash x = zeros 64 := ofFn_zero 64
@[simp] theorem keyHash_eq (x) : calls.keyHash x = zeros 64 := ofFn_zero 64
theorem serves_purpose : calls.Serves purpose := by
  have ne (a b : Fin 256) (h : a ≠ b) : List.replicate 1952 a ≠ List.replicate 1952 b := fun e =>
    h ((List.replicate_right_inj (by norm_num)).1 e)
  refine ⟨rfl, Nat.zero_le _, fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hi
    exact (Mldsa.filled_fill .MlDsa65 _).2 (by interval_cases i <;> decide)
  · refine (List.nodup_range.map_on fun a ha b hb e => ?_)
    have := (List.replicate_right_inj (by norm_num)).1 e
    rw [List.mem_range] at ha hb
    have := congrArg Fin.val this
    simp only [Fin.val_ofNat] at this; omega

theorem blank_refused (C : Calls) (u : Purpose) (b : Fin 256) (hb : b = 0 ∨ b = 255) (h : .replicate 1952 b ∈ u.ids) :
    ¬ C.Serves u := fun s => by
  have := (Mldsa.filled_fill .MlDsa65 b).1 (s.2.2.1 _ h)
  exact hb.elim this.1 this.2

/-! ## A list, a dealt item, and complaints -/

def header (i : ℕ) : Header := ⟨i, 0, four fun _ => zeros 64, [zeros 64], zeros 3309⟩
def list : Listed := [header 0, header 1]
/-- An item for party 0 with a body of n bytes. -/
def item (n : ℕ) : Item := ⟨0, zeros 64, zeros 1568, zeros n⟩
theorem table_at (i : ℕ) {l : ℕ} (h : l < 4) : (header i).table[l]! = zeros 64 := by interval_cases l <;> rfl
theorem valid_header {i : ℕ} (h : i < 4) : env.ValidHeader (header i) :=
  ⟨Nat.zero_lt_succ _, table_at i h, (by decide : 1 < 4), (signed_iff ..).2 h⟩
theorem valid_list : env.ValidList list := by
  refine ⟨le_rfl, by decide, fun h m => ?_, by simp [list, header]⟩
  simp only [list, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact valid_header (by decide)
theorem true_deal (b : Bytes) : env.TrueDeal (header 1) 0 b ↔ b.length = 96 := by
  refine and_iff_left fun x m => ?_
  have : x.1 < 4 := by
    have := List.fst_mem_of_mem_zipIdx m
    simp only [others, List.mem_filter, List.mem_range] at this; exact this.1
  rw [entry_eq, table_at _ this]
def hello : Hello := ⟨0, 0, [[], zeros 1568, zeros 1568, zeros 1568], zeros 3309⟩
def complaint (n : ℕ) : Complaint := ⟨0, 1, .inl (header 1), item n, zeros 64⟩
theorem proves_iff (n : ℕ) : env.Proves hello list (complaint n) ↔ n ≠ 96 := by
  have : ∃ b, env.decrypt (zeros 64) (item n) "deal" 1 (env.tableHash 1 (header 1).table) = some b ∧ b.length = n :=
    ⟨_, rfl, by simp [item]⟩
  obtain ⟨b, e, l⟩ := this
  have key : (∀ x ∈ env.decrypt (zeros 64) (item n) "deal" 1 (env.tableHash 1 (header 1).table), ¬ env.TrueDeal (header 1) 0 x) ↔
      n ≠ 96 := by simp [e, true_deal, l]
  rw [← key]
  refine ⟨fun h => h.2.2.2.2.2.2.2.2.2.2.2.2, fun h => ⟨(by decide : 1 < 4), (by decide : 1 ≠ 0), rfl,
    ⟨fun _ _ => rfl, Nat.zero_lt_succ _, (signed_iff ..).2 (Nat.zero_lt_succ _)⟩, rfl, rfl, (keyHash_eq _).symm, valid_list, rfl,
    ⟨header 1, by simp [list], rfl, rfl⟩, valid_header (by decide), by simp [complaint, header], h⟩⟩

/-! ## The check -/

def whole (r : ℕ) : Window := ⟨r, 0, 5635, [0, 1, 2]⟩
theorem cover : Cover [whole 0, whole 1] := by
  refine ⟨fun w m => ?_, by simp [whole, Window.places, first, List.range_eq_range']⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact ⟨(by decide : 0 < 5635), by simp [whole], by simp [whole]⟩
theorem provers_whole : provers [whole 0, whole 1] = [0, 1, 2] := by
  simp [provers, whole, List.range_succ]
theorem line_zero (a b n x) : line a (.replicate n 0) b (.replicate n 0) x = .replicate n 0 := by simp [line]
theorem one_ne : (1 : K) ≠ 0 := fun e => by
  have a := K.coeff_mk (fun i => if i = 0 then 1 else 0) 0 (by norm_num)
  have b : K.mk (fun i => if i = 0 then 1 else 0) = 1 := by simp [K.mk, Fin.sum_univ_succ]
  rw [b, e] at a
  simp [K.coeff] at a
/-- On replies and ends of zeros the check passes exactly if the sums of the three provers add up to zero. -/
theorem passes_iff (γ nu : K) : Passes 0 γ [whole 0, whole 1] [⟨nu, []⟩, ⟨0, []⟩, ⟨0, []⟩]
    (fun _ => some (.replicate 144 0)) (fun _ => []) ↔ nu = 0 := by
  have on (a b i : ℕ) : OnLine (fun _ => some (.replicate 144 0)) a b i := ⟨_, rfl, _, rfl, _, rfl, rfl, line_zero ..⟩
  have fit : fitted (fun _ => some (.replicate 144 0)) = some (0, 1) := by
    rw [fitted, List.find?_cons_of_pos]
    rw [List.countP_eq_length.2 fun i _ => decide_eq_true (on ..)]; decide
  have el (k : ℕ) : element ((List.replicate 144 (0 : Fq))[·]!) k = 0 := by
    rw [element, K.mk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (List.replicate 144 (0 : Fq))[16 * k + i.val]! = 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    simp only [this, map_zero, zero_mul]
  have z (l : List ((Window × ℕ) × ℕ)) : (l.map fun p => γ ^ p.2 * K.of (([] : List Fq))[p.1.2]!).sum = 0 :=
    List.sum_eq_zero fun x m => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 m
      exact mul_eq_zero_of_right _ (map_zero _)
  rw [Passes, z, provers_whole]
  refine ⟨fun h => by simpa using h.2.2.2, fun h => ⟨cover, rfl, ⟨_, fit, on .., _, rfl, _, rfl, List.length_replicate,
    fun x _ => ?_⟩, by simp [h]⟩⟩
  simp only [line_zero, el, mul_zero]

/-! ## A published key -/

def sigs (l : List ℕ) : Sigs := l.map (·, zeros 3309)
theorem enough {n : ℕ} {l : List ℕ} (k x) (h : ∀ i ∈ l, i < 4) (d : l.Nodup) (hn : n ≤ l.length) : env.Enough n k x (sigs l) := by
  refine ⟨⟨fun y m => ?_, by simpa [sigs, Function.comp_def] using d⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; exact h i hi
  · rw [List.countP_eq_length.2 fun y m => ?_]
    · simpa [sigs] using hn
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; simpa using h i hi
theorem shows_some (kd ρ) : calls.shows purpose 3 ⟨kd, ρ, .replicate 1536 0, sigs [0, 1, 2]⟩ =
    some (publicKey ρ (.replicate 1536 0)) :=
  if_pos ⟨serves_purpose, List.length_replicate, enough _ _ (by simp) (by simp) le_rfl⟩
theorem shows_none (kd ρ t) : calls.shows purpose 3 ⟨kd, ρ, t, sigs [0, 1]⟩ = none :=
  if_neg fun h => by have := h.2.2.2.trans List.countP_le_length; simp [sigs] at this

theorem le_number : ∀ x : Bytes, le x.length (number x) = x
  | [] => rfl
  | a :: x => by
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, le_number x]
    exact congrArg (· :: x) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
/-- Twenty values give a seed on which ExpandA ends. -/
theorem expands : ∃ v : List Fq, v.length = 20 ∧ Expands (rhoOf v) := by
  obtain ⟨⟨set, a, t, tr⟩, -, pk, -, e, -, ⟨l, ⟨A, hA, -⟩, -⟩, -⟩ := Mldsa.Witness.keys_exist .MlDsa65
  obtain rfl : set = .MlDsa65 := e
  dsimp only at l hA
  set ρ := (Fips204.pkDecode (Mldsa.par .MlDsa65) pk).1 with hρ
  have lρ : ρ.length = 32 := by
    simp only [hρ, Fips204.pkDecode, Fips204.part, List.drop_zero, List.length_take, l, Fips204.Params.pkLen]; omega
  have lt : number ρ < q ^ 20 := (number_lt ρ).trans_le (by rw [lρ]; norm_num [q])
  let d := Nat.digits q (number ρ)
  have ld : d.length ≤ 20 := (Nat.digits_length_le_iff (by norm_num [q]) _).2 lt
  refine ⟨(d ++ List.replicate (20 - d.length) 0).map (Nat.cast : ℕ → Fq), by simp; omega, ?_⟩
  have : ((d ++ List.replicate (20 - d.length) 0).map (Nat.cast : ℕ → Fq)).map (fun x : Fq => x.val) = d ++ List.replicate (20 - d.length) 0 := by
    rw [List.map_map]
    refine (List.map_congr_left fun x m => ?_).trans (List.map_id _)
    refine ZMod.val_cast_of_lt ((List.mem_append.1 m).elim (Nat.digits_lt_base (by norm_num [q])) fun m => ?_)
    rw [List.eq_of_mem_replicate m]; norm_num [q]
  rw [rhoOf, this, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, ← lρ, le_number]
  exact Option.isSome_iff_exists.2 ⟨A, hA⟩

end Refine.StatelessKeygen.Witness
