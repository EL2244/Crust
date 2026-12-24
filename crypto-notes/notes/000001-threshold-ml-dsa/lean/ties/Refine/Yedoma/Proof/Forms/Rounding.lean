import Refine.Yedoma.Statement.BatchForms
import Refine.Yedoma.Proof.Batch.Loops
import Refine.Yedoma.Proof.Layout.Facts
import Fips204.Proof.Model
/-! # The forms of the rounding -/
namespace Refine.Yedoma.Proof.Forms
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Points Classical
open Common (q Fq)
open Sign (vector)
open Batch (given_eq)

theorem flatten_length {α : Type} {n : ℕ} {l : List (List α)} (h : ∀ x ∈ l, x.length = n) : l.flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.forall_mem_cons] at h; simp [h.1, ih h.2, Nat.succ_mul, Nat.add_comm]
theorem flatten_get {α : Type} [Inhabited α] {n : ℕ} {l : List (List α)} (h : ∀ x ∈ l, x.length = n) {i j : ℕ} (hi : i < l.length) (hj : j < n) :
    l.flatten[i * n + j]! = (l[i]!)[j]! := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.flatten_cons, List.getElem!_eq_getElem?_getD] at ih ⊢
    cases i with
    | zero => simp [List.getElem?_append_left (h.1 ▸ hj)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [h.1, Nat.succ_mul]; omega), h.1, show (i + 1) * n + j - n = i * n + j by rw [Nat.succ_mul]; omega]
      simpa using ih h.2 (by simpa using hi)

theorem times_form (A kept fresh) (x) (e : x ∈ times A kept fresh) :
    x.length = 1536 ∧ vector q 6 x = -16 • (Fips204.toMat A).app (vector q 5 (kept ++ fresh)) := by
  obtain ⟨-, rfl⟩ := given_eq.1 e
  have ev : Fips204.toVec (polys 5 (kept ++ fresh)) = vector q 5 (kept ++ fresh) := funext fun k => by
    simp only [Fips204.toVec, polys, vector, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat, Nat.div_add_mod,
      List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  have app (v : Vector Fips204.Rq 5) : (Fips204.toMat A).app (Fips204.toVec v) =
      Fips204.toVec ((Fips204.matrixVectorNTT A (v.map Fips204.ntt)).map Fips204.intt) := funext fun k => by
    rw [Fips204.toVec_eq, Fips204.toVec_eq, congrFun (Fips204.applied A v) k, Common.Mat.app]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun i => ?_)
    exact congrFun (Fips204.intt_get _) i
  rw [← ev, app]
  generalize (Fips204.matrixVectorNTT A _).map Fips204.intt = W
  have len : ∀ y ∈ W.toList.map fun w => w.toList.map fun x : Fq => (-16 * x).val, y.length = 256 := by simp
  rw [List.flatMap_def]
  refine ⟨by rw [flatten_length len]; simp, funext fun k => ?_⟩
  have hk := k.isLt
  have := flatten_get len (i := k.val / 256) (j := k.val % 256) (by simp; omega) (Nat.mod_lt _ (by omega))
  rw [Nat.div_add_mod', List.getElem!_eq_getElem?_getD] at this
  simp only [vector, List.getD_eq_getElem?_getD]
  rw [show (0 : ℕ) = default from rfl, this, getElem!_pos _ (k.val / 256) (by simp; omega), getElem!_pos _ (k.val % 256) (by simp; omega)]
  simp [Fips204.toVec]

theorem rounded_inj {p : Profile} {count a a' n n' : ℕ} (hp : p.Valid) (ha : a < count) (ha' : a' < count) (hn : n < 1536) (hn' : n' < 1536)
    (e : rounded p count a n = rounded p count a' n') : a = a' ∧ n = n' := by
  have key : ∀ {a a' n n' : ℕ}, a < count → n < 1536 → n' < 1536 → n / upTo 1536 p.slots < n' / upTo 1536 p.slots →
      rounded p count a n < rounded p count a' n' := fun {a a' n n'} ha hn hn' lt => by
    obtain ⟨-, h2, h3⟩ := top_of hp hn
    obtain ⟨-, h5, -⟩ := top_of hp hn'
    have step : (p.top (n / upTo 1536 p.slots)).1 + (p.top (n / upTo 1536 p.slots)).2 ≤ (p.top (n' / upTo 1536 p.slots)).1 := by
      have := Nat.mul_le_mul_left (upTo 1536 p.slots) (Nat.succ_le_of_lt lt)
      simp only [Profile.top, Nat.mul_succ, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this ⊢
      split <;> omega
    have h4 := Nat.mul_le_mul_left count step
    have h6 := Nat.mul_le_mul_right (p.top (n / upTo 1536 p.slots)).2 (show a + 1 ≤ count from ha)
    simp only [rounded]
    rw [Nat.mul_add] at h4; rw [Nat.add_mul] at h6; omega
  rcases lt_trichotomy (n / upTo 1536 p.slots) (n' / upTo 1536 p.slots) with h | h | h
  · exact absurd e (key ha hn hn' h).ne
  · obtain ⟨-, h2, h3⟩ := top_of hp hn
    obtain ⟨-, h5, h6⟩ := top_of hp hn'
    simp only [rounded] at e
    rw [← h] at e h5 h6
    generalize p.top _ = x at *
    rcases lt_trichotomy a a' with g | g | g
    · have := Nat.mul_le_mul_right x.2 (Nat.succ_le_of_lt g); rw [Nat.succ_mul] at this; omega
    · subst g; omega
    · have := Nat.mul_le_mul_right x.2 (Nat.succ_le_of_lt g); rw [Nat.succ_mul] at this; omega
  · exact absurd e (key ha' hn' hn h).ne'

/-- A pass that changes distinct places, each from its old value. -/
theorem set_each (place : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (form : List ℕ) (k : ℕ) (inj : ∀ n < k, ∀ n' < k, place n = place n' → n = n')
    (lt : ∀ n < k, place n < form.length) : let out := (List.range k).foldl (fun out n => out.set (place n) (g n out[place n]!)) form
    out.length = form.length ∧ (∀ n < k, out[place n]! = g n form[place n]!) ∧ ∀ i, (∀ n < k, place n ≠ i) → out[i]! = form[i]! := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun n a n' b => inj n (by omega) n' (by omega)) fun n a => lt n (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl _ form = out at *
    have other : ∀ i v, place k ≠ i → (out.set (place k) v)[i]! = out[i]! := fun i v c => by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne c]
    refine ⟨by simpa using h1, fun n hn => ?_, fun i hi => by rw [other _ _ (hi k (by omega)), h3 i fun n a => hi n (by omega)]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with c | rfl
    · rw [other _ _ fun e => by have := inj _ (by omega) _ hn e; omega, h2 n c]
    · rw [h3 _ fun m a e => by have := inj _ (by omega) _ hn e; omega]
      simp [h1, lt n hn]

theorem cast_less {a c : ℕ} (h : c ≤ a + q) : (((a + q - c) % q : ℕ) : Fq) = a - c := by
  rw [ZMod.natCast_mod, Nat.cast_sub h]; simp
theorem under_get {m : ℕ} {l : List ℕ} (h : Under m l) {i : ℕ} (hi : i < l.length) : l[i]! < m := by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem _)
end Forms

open Forms Points Batch in
open Common (q Fq) in
theorem roundingForms : RoundingForms := by
  have half : ((q / 2 : ℕ) : Fq) = 4190208 := by norm_num [q]
  refine ⟨times_form, fun p count a a' n n' hp ha ha' hn hn' => ⟨rounded_lt hp ha hn, rounded_inj hp ha ha' hn hn'⟩,
    fun x place form inj out e => ?_, fun k => ⟨fun x y e => ?_, fun own y e => ?_⟩⟩
  · obtain ⟨⟨-, h2, h3⟩, rfl⟩ := given_eq.1 e
    obtain ⟨a, b, c⟩ := set_each place (fun n v => (x[n]! + q / 2 + q - v) % q) form 1536 inj h3
    refine ⟨a, fun n hn => ?_, c⟩
    have := under_get h2 (h3 n hn)
    rw [b n hn, cast_less (by omega), Nat.cast_add, half]; ring
  · obtain ⟨⟨-, h2⟩, rfl⟩ := given_eq.1 e
    refine ⟨by simp, fun i hi => ?_⟩
    rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, cast_less (by omega), getElem!_pos x i hi]
    simp [Code.roundingConstant]
  · obtain ⟨-, rfl⟩ := given_eq.1 e
    refine ⟨by simp, fun i hi => ⟨(own[i]! + q / 2 + q - k.roundingConstant) % q, Nat.mod_lt _ (by decide), ?_, ?_⟩⟩
    · rw [getElem!_pos _ i (by simpa using hi), List.getElem_map, getElem!_pos own i hi]; rfl
    · have : k.roundingConstant < q := Nat.mod_lt _ (by decide)
      rw [cast_less (by omega), Nat.cast_add, half]
      simp [Code.roundingConstant]; ring

end Refine.Yedoma.Proof
