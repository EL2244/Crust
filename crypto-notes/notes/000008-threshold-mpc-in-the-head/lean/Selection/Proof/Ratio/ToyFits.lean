import Selection.Proof.Ratio.Toy
/-! The signer with seeds as keys meets the suppositions, and its clash probability is small. -/
namespace Selection.Ratio
open Faest HiddenToy
open Faest.Prog hiding pure bind
variable {α : Type} {κ n : Nat}

namespace Toy

abbrev calls (k : BitVec κ) (xs ys : List (BitVec n)) : List (Call κ n) := List.zipWith (⟨k, ·, ·⟩) xs ys

theorem holds_calls {E : Cipher κ n} {k} {xs ys : List (BitVec n)} (hl : ys.length = xs.length)
    (h : E.Holds (calls k xs ys)) : ys = xs.map (E.enc k) := by
  induction xs generalizing ys with
  | nil => simpa using hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [List.map_cons, ← ih (by simpa using hl) fun c hc => h c (List.mem_cons_of_mem _ hc)]
      exact congrArg (· :: ys) (h ⟨k, x, y⟩ List.mem_cons_self).symm

theorem withFns_encs (E : Cipher n n) (k) (xs : List (BitVec n)) :
    withFns ((cipher n).fns E) (mapList (enc k) xs) = .pure (xs.map (E.enc k)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapList, withFns_enc, ih]

theorem two_pow_pos (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)

theorem inv_pow_mul (n m : Nat) : (1 / 2 ^ n : Rat) ^ m * 2 ^ (n * m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := two_pow_pos n
    rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add, Rat.pow_succ]; grind

theorem keyed_fit (labels : List (BitVec n)) :
    (keyedT labels).Fit (cipher n) (simOf (HiddenToy.blocks n labels.length)) := by
  intro E pk w ch _ _
  have key : ∀ {v k}, (keyedT labels).Holds E pk w ch v k → v = labels.map (E.enc k) := fun ⟨h, _, h'⟩ =>
    holds_calls (All.of_mass (all_blocks n _) h) h'
  refine ⟨fun g => ?_, fun g => ?_, fun v k h g => ?_, fun v k v' k' h h' (e : k = k') => ?_, fun v k h => ?_⟩
  · cases ch <;> simp [Scheme.realTriple, keyedT, keyed, triple, Scheme.phi]
    all_goals rfl
  · simp [simOf, keyedT]
  · rw [key h]
    exact congrArg (expect · g) ((withFns_bind ..).trans (congrArg (Prog.bind · _) (withFns_encs ..)))
  · rw [key h, key h', e]
  · have hv := mass_blocks h.1
    have hl := All.of_mass (all_blocks n _) h.1
    change mass (HiddenToy.blocks n _) v * mass (bits n) k * 2 ^ (n * (calls k labels v).length) ≤ mass (bits n) k
    erw [List.length_zipWith, hv, hl, Nat.min_self, Rat.mul_comm _ (mass _ _), Rat.mul_assoc, inv_pow_mul, Rat.mul_one]
    exact Rat.le_refl

theorem clash_comm (c c' : Call κ n) : c.clash c' = c'.clash c := by
  simp only [Call.clash, BEq.comm (a := c.key), BEq.comm (a := c.inp), BEq.comm (a := c.out)]

theorem clashes_false {H Q : List (Call κ n)} : clashes H Q = false ↔
    H.Pairwise (fun c c' => c.clash c' = false) ∧ ∀ c ∈ H, ∀ c' ∈ Q, c.clash c' = false := by
  induction H with
  | nil => simp [clashes]
  | cons c H ih => simp [clashes, ih]; grind

theorem mem_calls {k : BitVec κ} {xs ys : List (BitVec n)} {c} (h : c ∈ calls k xs ys) :
    c.key = k ∧ c.inp ∈ xs ∧ c.out ∈ ys := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp

theorem pairwise_calls (k : BitVec κ) {xs ys : List (BitVec n)} (hx : xs.Nodup) (hy : ys.Nodup) :
    (calls k xs ys).Pairwise fun c c' => c.clash c' = false := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      rw [List.nodup_cons] at hx hy
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih hx.2 hy.2⟩
      have := mem_calls hc
      simp [Call.clash]; grind

theorem clashes_calls {k : BitVec κ} {xs ys : List (BitVec n)} {K : List (BitVec κ)} {H Q} (hx : xs.Nodup) (hK : ∀ c ∈ Q, c.key ∈ K)
    (h : clashes (calls k xs ys ++ H) Q = true) :
    ¬ys.Nodup ∨ k ∈ K ∨ clashes H (calls k xs ys ++ Q) = true := by
  refine Classical.byContradiction fun hn => ?_
  simp only [not_or, Classical.not_not, Bool.not_eq_true, clashes_false, List.mem_append] at hn
  obtain ⟨hy, hk, h1, h2⟩ := hn
  rw [clashes_false.2 ⟨List.pairwise_append.2 ⟨pairwise_calls k hx hy, h1, fun a ha b hb =>
    clash_comm .. ▸ h2 b hb a (.inl ha)⟩, fun c hc c' hc' => ?_⟩] at h
  · cases h
  · rcases List.mem_append.1 hc with hc | hc
    · have := (mem_calls hc).1
      have := hK c' hc'
      simp [Call.clash]; grind
    · exact h2 c hc c' (.inr hc')

theorem avg_mem_le (K : List (BitVec n)) : avg (fun k => ind (k ∈ K)) ≤ K.length / 2 ^ n := by
  simpa using avg_ind_le_length (p := (· ∈ K)) K fun _ h => h

theorem hidden_bound {labels : List (BitVec n)} (hx : labels.Nodup) (pk w) (vs : List (List (BitVec n)))
    (K : List (BitVec n)) (Q) (hK : ∀ c ∈ Q, c.key ∈ K) :
    ((keyedT labels).allHidden pk w vs).expect (fun H => ind (clashes H Q = true)) ≤
      lsum vs (fun v => ind ¬v.Nodup) + vs.length * (K.length + vs.length) / 2 ^ n := by
  induction vs generalizing K Q with
  | nil => simp [Transcripts.allHidden, mapList, clashes, ind_false, Rat.div_def]
  | cons v vs ih =>
    have e : ∀ g, ((keyedT labels).allHidden pk w (v :: vs)).expect g =
        avg fun k => ((keyedT labels).allHidden pk w vs).expect fun H => g (calls k labels v ++ H) := fun g => by
      simp [Transcripts.allHidden, mapList, keyedT, expect_bind, expect_bits]
    refine e _ ▸ ?_
    refine Rat.le_trans (avg_mono (g := fun k => ind (k ∈ K) + (ind (¬v.Nodup) + (lsum vs (fun v => ind ¬v.Nodup) +
      vs.length * (K.length + 1 + vs.length) / 2 ^ n))) fun k => ?_) ?_
    · have h := ih (k :: K) (calls k labels v ++ Q) fun c hc => by
        rcases List.mem_append.1 hc with hc | hc
        · simp [(mem_calls hc).1]
        · simp [hK c hc]
      refine Rat.le_trans (expect_mono _ (g := fun H => ind (k ∈ K) + (ind (¬v.Nodup) +
        ind (clashes H (calls k labels v ++ Q) = true))) fun H => ?_) ?_
      · have h1 := ind_mono (clashes_calls (k := k) (ys := v) (H := H) hx hK)
        have h2 := ind_or_le (¬v.Nodup) (k ∈ K ∨ clashes H (calls k labels v ++ Q) = true)
        have h3 := ind_or_le (k ∈ K) (clashes H (calls k labels v ++ Q) = true)
        grind
      · simp only [expect_add, expect_const]
        simp only [List.length_cons] at h; push_cast at h
        grind
    · have h := avg_mem_le K
      have h2 : (0 : Rat) ≤ (vs.length + 1) / 2 ^ n :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := vs.length); grind)
          (Rat.le_of_lt (Rat.inv_pos.2 (two_pow_pos n)))
      simp only [avg_add, avg_const, lsum_cons, List.length_cons]; push_cast
      simp only [Rat.div_def] at *
      grind

theorem expect_vec_lsum (p : P0 α) (g : α → Rat) (m : Nat) :
    (vec p m).expect (fun v => lsum v.toList g) = m * p.expect g := by
  induction m with
  | zero => simp [vec]
  | succ m ih => simp only [vec, expect_bind, expect_pure, Vector.toList_push]; simp [lsum_append, expect_add, ih]; grind

theorem birthday (n m : Nat) : (HiddenToy.blocks n m).expect (fun v => ind ¬v.Nodup) ≤ m ^ 2 / 2 ^ n := by
  simp only [HiddenToy.blocks, bind_eq, pure_eq, expect_bind, expect_pure]
  induction m with
  | zero => simp [vec, ind_false, Rat.div_def, Rat.pow_succ]
  | succ m ih =>
    simp only [vec, expect_bind, expect_pure, expect_bits, Vector.toList_push]
    refine Rat.le_trans (expect_mono _ (g := fun v => ind (¬v.toList.Nodup) + m / 2 ^ n) fun v => ?_) ?_
    · refine Rat.le_trans (avg_mono (g := fun a => ind (¬v.toList.Nodup) + ind (a ∈ v.toList)) fun a =>
        Rat.le_trans (ind_mono ?_) (ind_or_le ..)) ?_
      · simp only [List.nodup_append]; grind
      · have := avg_mem_le v.toList
        rw [v.length_toList] at this
        simp only [avg_add, avg_const]; grind
    · have h2 : (0 : Rat) ≤ (m + 1) / 2 ^ n :=
        Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := m); grind) (Rat.le_of_lt (Rat.inv_pos.2 (two_pow_pos n)))
      simp only [expect_add, expect_const]; push_cast
      simp only [Rat.div_def] at *
      grind

theorem log_length {O : Sig} (C : CipherIn O κ n) (f) {p : Prog O α} {q : Nat} (h : p.AtMost (fun _ => true) q) (s) :
    All (fun r => r.2.length ≤ s.length + q) (withFns f (p.simulate
      (fun q log => .query q fun a => .pure (a, ((C.asks q).map (·.call (C.block q a))).toList ++ log)) s)) := by
  induction p generalizing q s with
  | pure a => exact Nat.le_add_right ..
  | unif n k ih => exact fun i => ih i (h i) s
  | query x k ih =>
    simp only [AtMost, ite_true] at h
    refine (ih (f x) (h.2 _) _).mono fun r hr => ?_
    have := h.1
    cases hc : C.asks x <;> simp [hc] at hr <;> omega

end Toy
open Toy

theorem keyedFits : KeyedFits := by
  refine fun n labels => ⟨keyed_fit labels, fun hx qp q D hD => ?_⟩
  refine expect_le _ fun E => ?_
  have hs : ∀ (h : Handler (O n) (O n) (List (Call n n))) pk w s, ((keyedT labels).idealSession pk w).simulate h s =
      ((coinsOnly (HiddenToy.blocks n labels.length)).bind fun v => .pure ((#v[], triple v), v)).bind
        fun a => .pure (a, s) := fun h pk w s => by
    simp [Transcripts.idealSession, keyedT, vec, simulate_coinsOnly]
  simp only [Transcripts.clashProb, Transcripts.idealWorld, CipherIn.logged, prob_eq, bind_eq, pure_eq, pure_bind',
    simulate_bind, simulate_vec (hs _ _ _ _), withFns_bind, withFns_pure, simulate_pure,
    expect_bind, expect_pure]
  refine Rat.le_trans (expect_mono _ (g := fun ss => lsum ss.toList (fun s => ind ¬s.2.Nodup) +
    qp * (q + qp) / 2 ^ n) fun ss => ?_) ?_
  · refine expect_le_on (log_length (cipher n) _ (hD _) []) fun r hr => ?_
    refine Rat.le_trans (hidden_bound hx _ _ _ (r.2.map (·.key)) r.2 fun c hc => List.mem_map_of_mem hc) ?_
    erw [lsum_map, List.length_map, List.length_map, ss.length_toList]
    refine Rat.add_le_add_left.2 (div_le_div_right' (Rat.le_of_lt (two_pow_pos n))
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (Rat.natCast_le_natCast.2 ?_)) Rat.natCast_nonneg))
    simpa using hr
  · have h := Rat.mul_le_mul_of_nonneg_left (birthday n labels.length) (Rat.natCast_nonneg (a := qp))
    erw [expect_add, expect_const, withFns_vec, expect_vec_lsum, withFns_bind, withFns_coinsOnly, expect_bind]
    refine Rat.le_trans (Rat.add_le_add_right.2 h) ?_
    simp only [Rat.div_def]; grind

end Selection.Ratio
