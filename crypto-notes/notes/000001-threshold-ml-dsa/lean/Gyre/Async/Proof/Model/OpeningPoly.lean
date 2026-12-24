import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem isPoly_mulLeft {f : ℕ} {F : ℕ → A} (a : A) (hF : IsPoly K f F) : IsPoly K f (fun x => a * F x) := by
  simpa using hF.map (LinearMap.mulLeft K a)

theorem isPoly_apply {ι : Type} {f : ℕ} {X : ℕ → ι → A} (h : IsPoly K f X) (w : ι) :
    IsPoly K f (fun x => X x w) := by
  simpa using h.map (LinearMap.proj (R := K) (φ := fun _ : ι => A) w)

theorem isPoly_pi {ι : Type} {f : ℕ} {X : ℕ → ι → A} (h : ∀ w, IsPoly K f (fun x => X x w)) :
    IsPoly K f X := by
  choose a ha using h
  refine ⟨fun k w => a w k, fun x => ?_⟩
  funext w
  have e := ha w x
  simp only at e
  rw [e]
  simp only [Finset.sum_apply, Pi.smul_apply]

theorem isPoly_ite {f : ℕ} (p : Prop) [Decidable p] {F G : ℕ → A} (hF : IsPoly K f F) (hG : IsPoly K f G) :
    IsPoly K f (fun x => if p then F x else G x) := by
  by_cases hp : p
  · simpa [hp] using hF
  · simpa [hp] using hG

theorem isPoly_mul {d e : ℕ} {F G : ℕ → A} (hF : IsPoly K d F) (hG : IsPoly K e G) :
    IsPoly K (d + e) (fun x => F x * G x) := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  have h : (fun x : ℕ => F x * G x) = fun x : ℕ => ∑ k ∈ Finset.range (d + 1),
      ∑ l ∈ Finset.range (e + 1), ((x : K) ^ (k + l)) • (a k * b l) := by
    funext x
    rw [ha x, hb x, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, pow_add]
  rw [h]
  refine isPoly_finset_sum _ (fun k (x : ℕ) => ∑ l ∈ Finset.range (e + 1), ((x : K) ^ (k + l)) • (a k * b l))
    fun k hk => isPoly_finset_sum _ (fun l (x : ℕ) => ((x : K) ^ (k + l)) • (a k * b l)) fun l hl => ?_
  have h1 := Finset.mem_range.1 hk
  have h2 := Finset.mem_range.1 hl
  exact Alg.isPoly_monomial (by omega) _

theorem isPoly_positionPow_mul {d : ℕ} {F : ℕ → A} (hF : IsPoly K d F) (i : ℕ) :
    IsPoly K (d + i) (fun x => (x : A) ^ i * F x) := by
  induction i with
  | zero => simpa using hF
  | succ i ih =>
    have e : (fun x : ℕ => (x : A) ^ (i + 1) * F x) = fun x : ℕ => (x : K) • ((x : A) ^ i * F x) := by
      funext x
      rw [pow_succ', mul_assoc, Algebra.smul_def, map_natCast]
    rw [e, ← Nat.add_assoc]
    exact Alg.isPoly_mulX ih

theorem coef_eq_zero (I : Nodes K) : ∀ {d : ℕ} {a : ℕ → A}, d ≤ I.N →
    (∀ x : ℕ, ∑ k ∈ Finset.range (d + 1), ((x : K) ^ k) • a k = 0) → ∀ k ≤ d, a k = 0 := by
  intro d
  induction d with
  | zero =>
    intro a _ h k hk
    obtain rfl : k = 0 := by omega
    simpa using h 0
  | succ d ih =>
    intro a hd h k hk
    have h0 : a 0 = 0 := by simpa [Finset.sum_range_succ'] using h 0
    rcases k with _ | k
    · exact h0
    refine ih (a := fun k => a (k + 1)) (by omega) (fun x => ?_) k (by omega)
    refine Alg.isPoly_eq_zero I (d := d) (nodes := List.range' 1 (d + 1))
      (F := fun x => ∑ k ∈ Finset.range (d + 1), ((x : K) ^ k) • a (k + 1)) ⟨_, fun _ => rfl⟩
      (List.nodup_range' (step := 1)) (fun l hl => ?_) (by simp) (fun j hj => ?_) x
    · have := List.mem_range'_1.1 hl
      omega
    · have hj' := List.mem_range'_1.1 hj
      have h1 := h j
      rw [Finset.sum_range_succ', h0, smul_zero, add_zero] at h1
      have h2 : (j : K) • ∑ k ∈ Finset.range (d + 1), ((j : K) ^ k) • a (k + 1) = 0 := by
        simpa only [Finset.smul_sum, smul_smul, ← pow_succ'] using h1
      have h3 := I.inv_spec j (by omega) (by omega)
      have h4 := congrArg (fun z => I.inv j • z) h2
      simpa only [smul_smul, mul_comm (I.inv j), h3, one_smul, smul_zero] using h4

def PolyList (K : Type) [CommRing K] [Algebra K A] (f : ℕ) (L : ℕ → List A) : Prop :=
  ∃ l : List (ℕ → A), (∀ F ∈ l, IsPoly K f F) ∧ ∀ x, L x = l.map fun F => F x

theorem polyList_nil (f : ℕ) : PolyList K f (fun _ => ([] : List A)) := ⟨[], by simp, by simp⟩

theorem polyList_ofMap {α : Type} {f : ℕ} (xs : List α) {G : α → ℕ → A} (h : ∀ a ∈ xs, IsPoly K f (G a)) :
    PolyList K f (fun x => xs.map fun a => G a x) :=
  ⟨xs.map G, by simpa using h, fun x => by simp⟩

theorem polyList_pair {f : ℕ} {F G : ℕ → A} (hF : IsPoly K f F) (hG : IsPoly K f G) :
    PolyList K f (fun x => [F x, G x]) :=
  ⟨[F, G], by simp [hF, hG], fun _ => rfl⟩

theorem polyList_append {f : ℕ} {L M : ℕ → List A} (hL : PolyList K f L) (hM : PolyList K f M) :
    PolyList K f (fun x => L x ++ M x) := by
  obtain ⟨l, hl, hL⟩ := hL
  obtain ⟨m, hm, hM⟩ := hM
  exact ⟨l ++ m, fun F hF => (List.mem_append.1 hF).elim (hl F) (hm F), fun x => by simp [hL, hM]⟩

theorem polyList_flatMap {α : Type} {f : ℕ} (xs : List α) {M : α → ℕ → List A}
    (h : ∀ a ∈ xs, PolyList K f (M a)) : PolyList K f (fun x => xs.flatMap fun a => M a x) := by
  induction xs with
  | nil => simpa using polyList_nil (K := K) (A := A) f
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    exact polyList_append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem polyList_getD {f : ℕ} {L : ℕ → List A} (hL : PolyList K f L) (k : ℕ) :
    IsPoly K f (fun x => (L x).getD k 0) := by
  obtain ⟨l, hl, hL⟩ := hL
  by_cases hk : k < l.length
  · have e : (fun x => (L x).getD k 0) = l[k] := by
      funext x
      rw [hL x]
      simp [List.getD_eq_getElem?_getD, hk]
    rw [e]
    exact hl _ (List.getElem_mem hk)
  · have e : (fun x => (L x).getD k 0) = fun _ => 0 := by
      funext x
      rw [hL x]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    rw [e]
    exact isPoly_zero f

theorem polyList_mono {d e : ℕ} {L : ℕ → List A} (hL : PolyList K d L) (hde : d ≤ e) : PolyList K e L := by
  obtain ⟨l, hl, hL⟩ := hL
  exact ⟨l, fun F hF => (hl F hF).mono hde, hL⟩

theorem polyList_length {f : ℕ} {L : ℕ → List A} (hL : PolyList K f L) (x y : ℕ) :
    (L x).length = (L y).length := by
  obtain ⟨l, _, hL⟩ := hL
  simp [hL]

theorem evalCol_aux (k : ℕ) : ∀ (col : List A) (n : ℕ),
    ((col.zipIdx n).map fun x => (k : A) ^ x.2 * x.1).sum =
      ∑ g ∈ Finset.range col.length, (k : A) ^ (n + g) * col.getD g 0
  | [], n => by simp
  | a :: col, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, evalCol_aux k col (n + 1), List.length_cons,
      Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [show n + 1 + g = n + (g + 1) by omega]
      rfl

theorem evalCol_eq (col : List A) (k : ℕ) :
    evalCol col k = ∑ g ∈ Finset.range col.length, ((k : K) ^ g) • col.getD g 0 := by
  unfold evalCol
  rw [evalCol_aux k col 0]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [zero_add, Algebra.smul_def, map_pow, map_natCast]

theorem getD_map_range {β : Type} {m g : ℕ} (G : ℕ → β) (d : β) (hg : g < m) :
    ((List.range m).map G).getD g d = G g := by
  simp [List.getD_eq_getElem?_getD, hg]

theorem zipIdx_map_range {β : Type} (m : ℕ) (G : ℕ → β) :
    ((List.range m).map G).zipIdx = (List.range m).map fun g => (G g, g) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem colsOf_mem_length {f : ℕ} {xs : List A} {col : List A} (h : col ∈ colsOf f xs) :
    col.length = f + 1 := by
  simp only [colsOf, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  simp

theorem polyList_kingVec {d e : ℕ} {L : ℕ → List A} (hL : PolyList K d L) (k : ℕ) :
    PolyList K d (fun x => kingVec e (L x) k) := by
  have hlen := polyList_length hL
  have key : ∀ x, kingVec e (L x) k = (List.range (((L 0).length + e) / (e + 1))).map fun cc =>
      ∑ g ∈ Finset.range (e + 1), ((k : K) ^ g) • (L x).getD (cc * (e + 1) + g) 0 := by
    intro x
    simp only [kingVec, colsOf, List.map_map, hlen x 0]
    refine List.map_congr_left fun cc _ => ?_
    simp only [Function.comp, evalCol_eq (K := K), List.length_map, List.length_range]
    exact Finset.sum_congr rfl fun g hg => by rw [getD_map_range _ _ (Finset.mem_range.1 hg)]
  rw [show (fun x => kingVec e (L x) k) = _ from funext key]
  exact polyList_ofMap _ fun cc _ => isPoly_finset_sum _ _ fun g _ => (polyList_getD hL _).smul _

theorem col_eq (I : Nodes K) {f : ℕ} {col col' : List A} (hl : col.length = f + 1) (hl' : col'.length = f + 1)
    {G : List ℕ} (hG : G.Nodup) (hGN : ∀ k ∈ G, k ≤ I.N) (hGl : f < G.length) (hfN : f ≤ I.N)
    (h : ∀ k ∈ G, evalCol col k = evalCol col' k) : col = col' := by
  have hz : ∀ x : ℕ, ∑ g ∈ Finset.range (f + 1), ((x : K) ^ g) • (col.getD g 0 - col'.getD g 0) = 0 := by
    refine Alg.isPoly_eq_zero I (d := f)
      (F := fun x : ℕ => ∑ g ∈ Finset.range (f + 1), ((x : K) ^ g) • (col.getD g 0 - col'.getD g 0))
      ⟨_, fun _ => rfl⟩ hG hGN hGl (fun k hk => ?_)
    have e := h k hk
    rw [evalCol_eq (K := K), evalCol_eq (K := K), hl, hl'] at e
    show ∑ g ∈ Finset.range (f + 1), ((k : K) ^ g) • (col.getD g 0 - col'.getD g 0) = 0
    simp only [smul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 e
  have hc := coef_eq_zero I hfN hz
  apply List.ext_getElem (hl.trans hl'.symm)
  intro g h1 h2
  have e := sub_eq_zero.1 (hc g (by omega))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using e

theorem cols_eq (I : Nodes K) {f : ℕ} {cols : List (List A)} {xs : List A} {G : List ℕ}
    (hG : G.Nodup) (hGN : ∀ k ∈ G, k ≤ I.N) (hGl : f < G.length) (hfN : f ≤ I.N)
    (hc : ∀ col ∈ cols, col.length = f + 1)
    (h : ∀ k ∈ G, cols.map (fun col => evalCol col k) = kingVec f xs k) : cols = colsOf f xs := by
  obtain ⟨k0, hk0⟩ : ∃ k0, k0 ∈ G := List.exists_mem_of_length_pos (by omega)
  have hlen : cols.length = (colsOf f xs).length := by
    simpa [kingVec] using congrArg List.length (h k0 hk0)
  apply List.ext_getElem hlen
  intro i h1 h2
  refine col_eq I (hc _ (List.getElem_mem h1)) (colsOf_mem_length (List.getElem_mem h2)) hG hGN hGl hfN
    fun k hk => ?_
  have e := congrArg (fun l => l[i]?) (h k hk)
  simpa [kingVec, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using e

theorem padded_nil (f : ℕ) : padded f ([] : List A) = [] := by
  simp [padded, colsOf, Nat.div_eq_of_lt (Nat.lt_succ_self f)]

end Opening

end Gyre.Async
