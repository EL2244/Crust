import Refine.Serac.Proof.TablesTrue.Forms
import Refine.NunatakCores.Proof.Circuit.Values.Add
/-! # Algorithm 1 on true values -/
noncomputable section
namespace Refine.Serac.Proof.OnBits
open Aeneas Aeneas.Std Result Finset serac
open _root_.MoulinCores.Circuits (Bit bitAt number pad Table number_lt bitAt_number)
open Refine.NunatakCores (Lawful Script item)
open Refine.NunatakCores.Proof (run_bind_ok item_ok vec_val bind_ok run_map)
open Refine.NunatakCores.Proof.Values (pure_ok mapM_ok foldlM_ok keep_ok)
variable {C B P α β : Type}

theorem map_ok {g : α → β} {x : Script C α} {c d : C} {b} (h : (g <$> x) c = ok (b, d)) : ∃ a, x c = ok (a, d) ∧ b = g a := by
  obtain ⟨⟨a, e⟩, h1, h2⟩ := bind_ok (run_map g x c ▸ h)
  obtain ⟨rfl, rfl⟩ : g a = b ∧ e = d := by simpa using h2
  exact ⟨a, h1, rfl⟩
theorem some_ok {o : Option α} {c d : C} {x} (h : Draw.some' o c = ok (x, d)) : o = some x ∧ d = c := by
  obtain ⟨a, b⟩ := item_ok h
  cases o <;> simp_all
theorem at_pre {l pre post : List α} {a : α} (h : l = pre ++ a :: post) : l[pre.length]? = some a := by simp [h]
theorem map_at {v : B → Bit} {l : List B} {i : ℕ} {x} (h : l[i]? = some x) : (l.map v)[i]! = v x := by simp [h]

/-- The entries hold the products of the n bits of j. -/
def All (v : B → Bit) (all : List B) (n j : ℕ) : Prop := max 1 all.length = 2 ^ n ∧ ∀ a x, 0 < a → all[a]? = some x → v x = inside a j

theorem products_ok {G : nunatak_cores.circuit.Gates C B P} {Good : C → Prop} {v : B → Bit} {u : P → Bit} (L : Lawful G Good v u)
    {bits out : List B} {j c c'} (hj : j < 64) (e : Draw.products G bits c = ok (out, c')) (g : Good c') : Good c ∧ (bits.length ≤ 6 →
      (∀ i x, bits[i]? = some x → v x = bitAt j i) → out.length = 2 ^ bits.length ∧ All v out bits.length j) := by
  unfold Draw.products at e
  obtain ⟨x, c1, e1, k_1⟩ := run_bind_ok e
  obtain ⟨-, rfl⟩ := item_ok e1
  have pos := Nat.two_pow_pos bits.length
  have H := foldlM_ok Good (fun (pre : List ℕ) (s : List B) => bits.length ≤ 6 → (∀ i x, bits[i]? = some x → v x = bitAt j i) →
    s.length = pre.length + 1 ∧ ∀ a x, 0 < a → s[a]? = some x → v x = inside a j) _ ?_ k_1 g
  · refine ⟨H.1, fun hn hb => ?_⟩
    obtain ⟨h1, h2⟩ := H.2 (fun _ _ => ⟨rfl, fun a y ha e => by cases a <;> simp_all⟩) hn hb
    rw [List.length_range'] at h1
    exact ⟨by omega, by omega, h2⟩
  · intro pre a post s c s' c' el e g
    obtain ⟨lt, ea⟩ := List.getElem?_eq_some_iff.1 (at_pre el)
    simp only [List.length_range', List.getElem_range', one_mul] at lt ea
    obtain ⟨y, c2, e2, k_2⟩ := run_bind_ok e
    obtain ⟨rfl, rfl⟩ := pure_ok k_2
    have fin (hy : (∀ a x, 0 < a → s[a]? = some x → v x = inside a j) → v y = inside a j) : (s.length = pre.length + 1 ∧
        ∀ a x, 0 < a → s[a]? = some x → v x = inside a j) → (s ++ [y]).length = (pre ++ [a]).length + 1 ∧
        ∀ a x, 0 < a → (s ++ [y])[a]? = some x → v x = inside a j := by
      rintro ⟨h1, h2⟩
      refine ⟨by simp [h1], fun b z hb' e => ?_⟩
      by_cases q : b < s.length
      · exact h2 b z hb' (by rwa [List.getElem?_append_left q] at e)
      · obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 e
        obtain rfl : b = a := by simp at lt'; omega
        rw [← hy h2, List.getElem_append_right (by omega)]; simp
    split at e2
    · obtain ⟨hy, rfl⟩ := item_ok e2
      refine ⟨g, fun h hn hb => fin (fun _ => ?_) (h hn hb)⟩
      have top := two_pow_le hn
      exact (hb _ _ hy).trans (inside_one a (by omega) ‹_› j hj).symm
    · obtain ⟨p, c3, e3, k_3⟩ := run_bind_ok e2
      obtain ⟨q, c4, e4, k_4⟩ := run_bind_ok k_3
      obtain ⟨hp, rfl⟩ := item_ok e3
      obtain ⟨hq, rfl⟩ := item_ok e4
      obtain ⟨g1, d⟩ := keep_ok L k_4 g
      refine ⟨g1, fun h hn hb => fin (fun h => ?_) (h hn hb)⟩
      have top := two_pow_le hn
      obtain ⟨s1, s2, s3⟩ := inside_split a (by omega) (by omega) ‹_›
      rw [d (by simp), s3 j hj, ← h _ _ s1 hp, ← h _ _ s2 hq]; simp

variable {S : tables.Sums C B P} {Good : C → Prop} {v : B → Bit} {u : P → Bit} (L : Summing S Good v u)
include L

theorem terms_ok {all further : List B} {n j form o c c'} (hn : n ≤ 6) (hf : further.length ≤ 1)
    (e : Draw.terms S all form further c = ok (o, c')) (g : Good c') : Good c ∧ (All v all n j →
      (∀ t, o = some t → v t = (further.map v).sum + ev n form j) ∧ (o = none → further = [] ∧ ∀ a, 0 < a → a < 2 ^ n → ¬ form.testBit a)) := by
  unfold Draw.terms at e
  have top := two_pow_le hn
  split at e
  · rename_i h
    obtain ⟨rfl, rfl⟩ := pure_ok e
    simp only [List.isEmpty_iff, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    refine ⟨g, fun A => ⟨by simp, fun _ => ⟨h.1, fun a h0 h1 h2 => ?_⟩⟩⟩
    have hl := A.1
    exact h.2 (all[a]'(by omega), a) (by simp [List.mem_zipIdx_iff_getElem?]) (by simp [h0, h2])
  · obtain ⟨t, e', rfl⟩ := map_ok e
    obtain ⟨g0, d⟩ := L.sum _ _ _ _ _ e' g
    refine ⟨g0, fun A => ⟨fun t' h => ?_, by simp⟩⟩
    have hl := A.1
    obtain rfl := Option.some.inj h
    have small : (further ++ (all.zipIdx.filter fun x => decide (0 < x.2 ∧ form.testBit x.2)).map (·.1)).length < 2 ^ 32 := by
      have := List.length_filter_le (fun x : B × ℕ => decide (0 < x.2 ∧ form.testBit x.2)) all.zipIdx
      simp only [List.length_append, List.length_map, List.length_zipIdx] at this ⊢
      omega
    have := vec_val small
    rw [d, ← ev_parts hl, ← sum_pick v (fun a => decide (0 < a ∧ form.testBit a)) _ all fun a x p e => A.2 a x (of_decide_eq_true p).1 e,
      ← add_assoc, ← List.sum_append, ← List.map_append]
    congr 3

theorem below_ok {cells : List Cell} {all fair : List B} {n j out c c'} (hn : n ≤ 6) (hc : cells.length = 2 ^ n) (hj : j < 2 ^ n)
    (e : Draw.below S cells all fair c = ok (out, c')) (g : Good c') : Good c ∧ (All v all n j →
      v out = MoulinCores.Circuits.below (fun i => 1 + (fair.map v)[i]!) (bitAt cells[j]!.1) fair.length) := by
  unfold Draw.below at e
  obtain ⟨o, c1, k, e1⟩ := run_bind_ok e
  obtain ⟨rfl, rfl⟩ := some_ok e1
  have hl : (cells.map (·.1)).length = 2 ^ n := by simpa using hc
  have τ (k) : ev n (column (cells.map (·.1)) k) j = bitAt cells[j]!.1 k := by
    rw [ev_column hn hl k hj]; simp [hc, hj]
  have H := foldlM_ok Good (fun (pre : List (B × ℕ)) (s : Option B) => All v all n j →
    s.elim 0 v = MoulinCores.Circuits.below (fun i => 1 + (fair.map v)[i]!) (bitAt cells[j]!.1) pre.length) _ ?_ k g
  · exact ⟨H.1, by simpa using H.2 fun _ => rfl⟩
  · rintro pre ⟨y, i⟩ post s c s' c' el e g
    have hy := at_pre el
    rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hy
    obtain ⟨_, hy, ey⟩ := hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ey
    simp only [List.length_append, List.length_singleton, MoulinCores.Circuits.below, map_at hy, zero_add] at e ⊢
    cases s with
    | some x =>
      obtain ⟨left, c2, e2, k_5⟩ := run_bind_ok e
      obtain ⟨o, c3, e3, k_6⟩ := run_bind_ok k_5
      obtain ⟨w, e4, rfl⟩ := map_ok k_6
      obtain ⟨g3, d⟩ := keep_ok L.toLawful e4 g
      obtain ⟨g2, t⟩ := terms_ok (j := j) L hn (by simp) e3 g3
      obtain ⟨g1, d1⟩ := L.xor _ _ _ _ _ e2 g2
      refine ⟨g1, fun h A => ?_⟩
      obtain ⟨t1, t2⟩ := t A
      replace h := h A
      cases o with
      | none => simpa using (t2 rfl).1
      | some z =>
        have key : ∀ y x τ : Bit, (y + x) * (x + τ) + x = x + (1 + y + τ) * (τ + x) := by decide
        rw [← h, Option.elim_some, Option.elim_some, d (by simp), ← key, ← τ]
        simp [d1, t1 z rfl]
    | none =>
      obtain ⟨o, c3, e3, k_7⟩ := run_bind_ok e
      have key : ∀ y τ : Bit, y * τ = 0 + (1 + y + τ) * (τ + 0) := by decide
      cases o with
      | some t =>
        obtain ⟨w, e4, rfl⟩ := map_ok k_7
        obtain ⟨g3, d⟩ := keep_ok L.toLawful e4 g
        obtain ⟨g2, t0⟩ := terms_ok (j := j) L hn (by simp) e3 g3
        refine ⟨g2, fun h A => ?_⟩
        obtain ⟨t1, -⟩ := t0 A
        replace h := h A
        rw [← h, Option.elim_some, Option.elim_none, d (by simp), ← key, ← τ]
        simp [t1 t rfl]
      | none =>
        obtain ⟨rfl, rfl⟩ := pure_ok k_7
        obtain ⟨g2, t0⟩ := terms_ok (j := j) L hn (by simp) e3 g
        refine ⟨g2, fun h A => ?_⟩
        obtain ⟨-, t2⟩ := t0 A
        replace h := h A
        rw [← h, Option.elim_none, ← key, ← τ, ev_const (t2 rfl).2]
        split
        · next q => simp [q, val2]
        · next q =>
          have : ¬ (column (cells.map (·.1)) pre.length).testBit 0 := fun z => q (Nat.eq_of_testBit_eq fun a => by
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · simpa using z
            · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow ha.ne'), ← Bool.not_eq_true]
              by_cases b : a < 2 ^ n
              · exact (t2 rfl).2 a ha b
              · exact column_high hl _ (by omega))
          simp [val2, this]

theorem choice_ok {cells : List Cell} {all further : List B} {n j keep out c c'} (hn : n ≤ 6) (hc : cells.length = 2 ^ n) (hj : j < 2 ^ n)
    (hf : further.length ≤ 1) (h0 : further ≠ [] ∨ cells[0]!.2 = 0)
    (e : Draw.choice S cells all keep further c = ok (out, c')) (g : Good c') : Good c ∧ List.Forall₂ (fun i x => All v all n j → v x.1 * v x.2.1 + x.2.2.elim 0 v =
      bitAt cells[j]!.2 i + v keep * (bitAt j i + bitAt cells[j]!.2 i) + (further.map v).sum) (List.range n) out := by
  unfold Draw.choice at e
  rw [hc, Nat.log_pow (by norm_num)] at e
  have top := two_pow_le hn
  have hl : (cells.map (·.2)).length = 2 ^ n := by simpa using hc
  have τ (k) {j} (hj : j < 2 ^ n) : ev n (column (cells.map (·.2)) k) j = bitAt cells[j]!.2 k := by
    rw [ev_column hn hl k hj]; simp [hc, hj]
  refine mapM_ok Good _ _ (fun i hi c x c' e g => ?_) _ _ _ e g
  have hi := List.mem_range.1 hi
  obtain ⟨o, c1, e1, k_8⟩ := run_bind_ok e
  obtain ⟨both, c2, e2, k_9⟩ := run_bind_ok k_8
  obtain ⟨o', c3, e3, k_10⟩ := run_bind_ok k_9
  obtain ⟨rfl, rfl⟩ := pure_ok k_10
  obtain ⟨rfl, rfl⟩ := some_ok e2
  obtain ⟨g2, t⟩ := terms_ok (j := j) L hn hf e3 g
  obtain ⟨g1, t'⟩ := terms_ok (j := j) L hn (by simp) e1 g2
  refine ⟨g1, fun A => ?_⟩
  obtain ⟨t1, t2⟩ := t A
  obtain ⟨t3, -⟩ := t' A
  have last : o'.elim 0 v = (further.map v).sum + bitAt cells[j]!.2 i := by
    cases o' with
    | some z => rw [Option.elim_some, t1 z rfl, τ i hj]
    | none =>
      obtain ⟨rfl, z⟩ := t2 rfl
      rw [← τ i hj, ev_const z, ← ev_const z 0, τ i (Nat.two_pow_pos n), h0.resolve_left (by simp)]
      simp [bitAt]
  dsimp only
  rw [last, t3 _ rfl, ev_flip (Nat.pow_lt_pow_right (by norm_num) hi), τ i hj, inside_pow i (by omega) j (by omega)]
  simp only [List.map_nil, List.sum_nil]
  ring

theorem draw_ok {cells : List Cell} {bits further : List B} {m n t a out c c'} {y : ℕ → Bit} (hn : n ≤ 6) (hm : m + 1 = 2 ^ n)
    (hc : cells.length = 2 ^ n) (hr : ∀ x ∈ cells, x.1 < 2 ^ t ∧ x.2 < 2 ^ n) (hb : bits.length = n + t)
    (hy : ∀ i < n + t, (bits.map v)[i]! = y (a + i)) (hf : further.length ≤ 1) (h0 : further ≠ [] ∨ cells[0]!.2 = 0)
    (e : Draw.draw S cells n bits further c = ok (out, c')) (g : Good c') : Good c ∧ out.length = n ∧ ∀ i : Fin n, ∀ x ∈ out[i.val]?,
      v x.1 * v x.2.1 + x.2.2.elim 0 v = (tableOf m t cells).chosen (pickAt y n t a) i + (further.map v).sum := by
  unfold Draw.draw at e
  obtain ⟨all, c1, e1, k_11⟩ := run_bind_ok e
  obtain ⟨keep, c2, e2, e3⟩ := run_bind_ok k_11
  have top := two_pow_le hn
  generalize hω : pickAt y n t a = ω
  have hj := number_lt ω.1
  have lt : (bits.take n).length = n := by simp [hb]
  obtain ⟨g2, h3⟩ := choice_ok L hn hc hj hf h0 e3 g
  obtain ⟨g1, h2⟩ := below_ok L hn hc hj e2 g2
  obtain ⟨g0, h1⟩ := products_ok L.toLawful (j := number ω.1) (by omega) e1 g1
  obtain ⟨-, A⟩ := h1 (by omega) fun i x h => by
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
    rw [lt] at hi
    rw [List.getElem?_take, if_pos hi] at h
    rw [bitAt_number ω.1 ⟨i, hi⟩, ← map_at (v := v) h, hy i (by omega), ← hω]; rfl
  rw [lt] at A
  have ln : out.length = n := by simpa using h3.length_eq.symm
  refine ⟨g0, ln, fun i x hx => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have := h3.get (i := i.val) (by simp) hi A
  simp only [List.get_eq_getElem, List.getElem_range] at this
  have cell := hr _ (List.getElem_mem (show number ω.1 < cells.length by omega))
  have ej : (Fin.ofNat (m + 1) (number ω.1)).val = number ω.1 := Nat.mod_eq_of_lt (by omega)
  have at' : cells[number ω.1]! = cells[number ω.1]'(by omega) := getElem!_pos ..
  rw [this, h2 A, bitAt_number, Table.chosen, Table.carries, show (bits.drop n).length = t by simp [hb]]
  simp only [tableOf, ej, Fin.val_ofNat, at', Nat.mod_eq_of_lt cell.1, hm, Nat.mod_eq_of_lt cell.2]
  congr 3
  refine below_congr fun k hk => ?_
  rw [pad, dif_pos hk, ← hω]
  show _ = 1 + y (a + n + k)
  rw [add_assoc a, ← hy _ (by omega)]
  simp

end Refine.Serac.Proof.OnBits
