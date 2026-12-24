import Mathlib
/-! Theorem 2, the lower bound on reruns, for a deterministic adaptive extractor and
arbitrary leaks. The simulator is taken in its counting form (an encoding argument). -/
open Finset
namespace RunCountFloor
variable {G Q W : Type}
section tries
variable [Fintype Q] [DecidableEq Q] (F : Finset (List Q))
def kids (v : List Q) : Finset Q := univ.filter fun q => q :: v ∈ F
/-- number of runs = leaves of the trie F below v (k levels left) -/
def runs : ℕ → List Q → ℕ
  | 0, _ => 1
  | k + 1, v => if kids F v = ∅ then 1 else ∑ q ∈ kids F v, runs k (q :: v)
def Solved : ℕ → List Q → Prop
  | 0, _ => True
  | k + 1, v => ∃ q q', q ≠ q' ∧ q :: v ∈ F ∧ q' :: v ∈ F ∧ Solved k (q :: v) ∧ Solved k (q' :: v)
theorem runs_pos (k : ℕ) : ∀ v, 1 ≤ runs F k v := by
  induction k with
  | zero => simp [runs]
  | succ k ih =>
    intro v; simp only [runs]; split_ifs with h
    · exact le_rfl
    · obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 h
      exact (ih _).trans (single_le_sum (f := fun q => runs F k (q :: v)) (fun _ _ => Nat.zero_le _) hq)
theorem solved_runs (k : ℕ) : ∀ v, Solved F k v → 2 ^ k ≤ runs F k v := by
  induction k with
  | zero => simp [runs]
  | succ k ih =>
    rintro v ⟨q, q', hne, h1, h2, s1, s2⟩
    have hs : ({q, q'} : Finset Q) ⊆ kids F v := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa [kids]
    have c := sum_le_sum_of_subset (f := fun q => runs F k (q :: v)) hs
    rw [sum_pair hne] at c
    have a := ih _ s1
    have b := ih _ s2
    have hn : kids F v ≠ ∅ := ne_empty_of_mem (hs (mem_insert_self _ _))
    simp only [runs, hn, ite_false, pow_succ]; omega
def Kept (D : List Q → Option Q) : List Q → Prop
  | [] => True
  | q :: v => Kept D v ∧ q :: v ∈ F ∧ D v ≠ some q
def Ed (D : List Q → Option Q) : ℕ → List Q → Finset (List Q)
  | 0, _ => ∅
  | k + 1, v => (kids F v).biUnion fun q =>
      insert (q :: v) (if D v = some q then ∅ else Ed D k (q :: v))
theorem Ed_card (D : List Q → Option Q) (hD : ∀ v q, q :: v ∈ F → ∃ q', D v = some q' ∧ q' :: v ∈ F)
    (k : ℕ) : ∀ v, (Ed F D k v).card + 1 ≤ 2 * runs F k v := by
  induction k with
  | zero => simp [Ed, runs]
  | succ k ih =>
    intro v; simp only [runs, Ed]; split_ifs with h
    · simp [h]
    · obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 h
      obtain ⟨j, hj, hjF⟩ := hD v q (by simpa [kids] using hq)
      have hjk : j ∈ kids F v := by simpa [kids] using hjF
      have h1 : ∑ q ∈ kids F v, ((insert (q :: v) (if D v = some q then ∅ else Ed F D k (q :: v))).card
          + if q = j then 1 else 0) ≤ ∑ q ∈ kids F v, 2 * runs F k (q :: v) := by
        refine sum_le_sum fun q _ => ?_
        have a := ih (q :: v)
        have b := runs_pos F k (q :: v)
        by_cases e : q = j
        · subst e; simp [hj]; omega
        · have : ¬ D v = some q := by rw [hj]; simpa using Ne.symm e
          simp only [this, e, ite_false]
          exact (card_insert_le _ _).trans a
      rw [sum_add_distrib, sum_ite_eq', ← mul_sum] at h1
      simp only [hjk, ite_true] at h1
      exact le_trans (Nat.add_le_add_right card_biUnion_le 1) h1
structure Mark (d : ℕ) (D : List Q → Option Q) (E : Finset (List Q)) : Prop where
  mem : ∀ v q, D v = some q → q :: v ∈ F
  len : ∀ v, Kept F D v → v.length < d
  ed : ∀ v q, Kept F D v → q :: v ∈ F → q :: v ∈ E
theorem exists_mark (d : ℕ) (h : runs F d [] < 2 ^ d) :
    ∃ D E, Mark F d D E ∧ E.card + 1 ≤ 2 * runs F d [] := by
  have ex : ∀ v : List Q, ∃ o : Option Q, (∀ q, o = some q → q :: v ∈ F) ∧ ∀ q, q :: v ∈ F →
      ∃ q', o = some q' ∧ (Solved F (d - v.length - 1) (q :: v) → Solved F (d - v.length - 1) (q' :: v)) := by
    intro v
    by_cases a : ∃ q, q :: v ∈ F ∧ Solved F (d - v.length - 1) (q :: v)
    · obtain ⟨q, h1, h2⟩ := a
      exact ⟨some q, fun _ e => by cases e; exact h1, fun _ _ => ⟨q, rfl, fun _ => h2⟩⟩
    · by_cases b : ∃ q, q :: v ∈ F
      · obtain ⟨q, h1⟩ := b
        exact ⟨some q, fun _ e => by cases e; exact h1,
          fun q' h' => ⟨q, rfl, fun s => absurd ⟨q', h', s⟩ a⟩⟩
      · exact ⟨none, fun _ e => (by cases e), fun q hq => absurd ⟨q, hq⟩ b⟩
  choose D h1 h2 using ex
  have lt : ∀ v : List Q, ¬ Solved F (d - v.length) v → ∃ k, d - v.length = k + 1 := by
    intro v hv
    rcases hk : d - v.length with _ | k
    · rw [hk] at hv; exact absurd trivial hv
    · exact ⟨k, rfl⟩
  have key : ∀ v, Kept F D v → ¬ Solved F (d - v.length) v ∧ Ed F D (d - v.length) v ⊆ Ed F D d [] := by
    intro v
    induction v with
    | nil => exact fun _ => ⟨fun s => absurd (solved_runs F d [] s) (by omega), subset_rfl⟩
    | cons q v ih =>
      rintro ⟨k1, k2, k3⟩
      obtain ⟨i1, i2⟩ := ih k1
      obtain ⟨k, hk⟩ := lt v i1
      have e : d - (q :: v).length = k := by simp only [List.length_cons]; omega
      obtain ⟨q', a, b⟩ := h2 v q k2
      rw [hk] at i1 i2 b; rw [e]
      refine ⟨fun s => i1 ⟨q, q', fun x => k3 (x ▸ a), k2, h1 v q' a, s, b s⟩, fun x hx => i2 ?_⟩
      simp only [Ed, mem_biUnion]
      exact ⟨q, by simpa [kids], by simp [k3, hx]⟩
  refine ⟨D, Ed F D d [], ⟨h1, fun v hv => ?_, fun v q hv hq => ?_⟩, Ed_card F D (fun v q hq => ?_) d []⟩
  · obtain ⟨k, hk⟩ := lt v (key v hv).1; omega
  · obtain ⟨k, hk⟩ := lt v (key v hv).1
    refine (key v hv).2 ?_
    rw [hk]; simp only [Ed, mem_biUnion]
    exact ⟨q, by simpa [kids], mem_insert_self _ _⟩
  · obtain ⟨q', a, -⟩ := h2 v q hq
    exact ⟨q', a, h1 v q' a⟩
end tries
/-- deterministic adaptive extractor: ask the edge q below prefix v, or output a guess -/
inductive Extractor (G Q W : Type) : Type
  | out (g : G) : Extractor G Q W
  | ask (q : Q) (v : List Q) (next : W × Option G → Extractor G Q W) : Extractor G Q W
variable [AddCommGroup G] [DecidableEq Q] (c : Q → G ≃ G) (f : Q → G → G → W) (d : ℕ)
/-- ω = (acc_0, w); an edge label q fixes BOTH the challenge c q and the leak function f q -/
def acc (ω : G × (List Q → G)) : List Q → G
  | [] => ω.1
  | q :: v => acc ω v + c q (ω.2 v)
def ans (ω : G × (List Q → G)) (q : Q) (v : List Q) : W × Option G :=
  (f q (acc c ω v) (ω.2 v), if v.length + 1 = d then some (acc c ω (q :: v)) else none)
def guess (ω : G × (List Q → G)) : Extractor G Q W → G
  | .out g => g
  | .ask q v n => guess ω (n (ans c f d ω q v))
/-- final set of visited prefixes, starting from V -/
def vis (ω : G × (List Q → G)) : Extractor G Q W → Finset (List Q) → Finset (List Q)
  | .out _, V => V
  | .ask q v n, V => vis ω (n (ans c f d ω q v)) (insert (q :: v) V)
/-- an edge is asked only below a visited prefix (runs start at the root; repeats are free) -/
def Legal (ω : G × (List Q → G)) : Extractor G Q W → Finset (List Q) → Prop
  | .out _, _ => True
  | .ask q v n, V => v ∈ V ∧ Legal ω (n (ans c f d ω q v)) (insert (q :: v) V)
theorem sub_vis (ω : G × (List Q → G)) (X : Extractor G Q W) : ∀ V, V ⊆ vis c f d ω X V := by
  induction X with
  | out => exact fun _ => subset_rfl
  | ask q v n ih => exact fun V => (subset_insert _ _).trans (ih _ _)
open Classical in
noncomputable def enc (F : Finset (List Q)) (D : List Q → Option Q) (ω : G × (List Q → G))
    (v : List Q) : G :=
  if Kept F D v then (D v).elim (ω.2 v) (fun q => acc c ω (q :: v)) else ω.2 v
theorem fiber [Fintype W] (F E : G × (List Q → G) → Finset (List Q))
    (D : G × (List Q → G) → List Q → Option Q) (X : Extractor G Q W) :
    ∀ (V : Finset (List Q)) (S : Finset (G × (List Q → G))) (n : ℕ),
    (∀ ω ∈ S, Mark (F ω) d (D ω) (E ω) ∧ vis c f d ω X V = F ω ∧ Legal c f d ω X V ∧
      guess c f d ω X = ω.1 ∧ (E ω \ V).card ≤ n) →
    (∀ ω ∈ S, ∀ ω' ∈ S, enc c (F ω) (D ω) ω = enc c (F ω') (D ω') ω') →
    (∀ ω ∈ S, ∀ ω' ∈ S, ∀ u ∈ V, (Kept (F ω) (D ω) u ↔ Kept (F ω') (D ω') u) ∧
      (¬ Kept (F ω) (D ω) u → acc c ω u = acc c ω' u) ∧
      ∀ q v, u = q :: v → ans c f d ω q v = ans c f d ω' q v) →
    S.card ≤ (2 * Fintype.card W) ^ n ∨ S.card ≤ 1 := by
  classical
  induction X with
  | out g =>
    intro V S n h1 h2 h3
    right
    have hK : ∀ ω ∈ S, ∀ ω' ∈ S, ∀ v, Kept (F ω) (D ω) v → Kept (F ω') (D ω') v := by
      intro ω hω ω' hω' v hv
      cases v with
      | nil => trivial
      | cons q v => exact (h3 ω hω ω' hω' _ (by have := (h1 ω hω).2.1; simp only [vis] at this; rw [this]; exact hv.2.1)).1.1 hv
    have hD : ∀ ω ∈ S, ∀ ω' ∈ S, ∀ v q, Kept (F ω) (D ω) v → D ω v = some q → D ω' v = some q := by
      intro ω hω ω' hω' v q hv hq
      by_contra hn
      have e1 : V = F ω := (h1 ω hω).2.1
      have e2 : V = F ω' := (h1 ω' hω').2.1
      exact (hK ω' hω' ω hω (q :: v) ⟨hK ω hω ω' hω' v hv,
        e2 ▸ e1 ▸ (h1 ω hω).1.mem v q hq, hn⟩).2.2 hq
    refine card_le_one.2 fun ω hω ω' hω' => ?_
    have hw : ∀ v, acc c ω v = acc c ω' v → ω.2 v = ω'.2 v := by
      intro v hv
      have e := congrFun (h2 ω hω ω' hω') v
      by_cases k : Kept (F ω) (D ω) v
      · have k' := hK ω hω ω' hω' v k
        have : D ω' v = D ω v := Option.ext fun q => ⟨hD ω' hω' ω hω v q k', hD ω hω ω' hω' v q k⟩
        simp only [enc, k, k', ite_true, this] at e
        cases hq : D ω v with
        | none => simpa [hq] using e
        | some q => simpa [hq, acc, hv] using e
      · have k' : ¬ Kept (F ω') (D ω') v := fun x => k (hK ω' hω' ω hω v x)
        simpa [enc, k, k'] using e
    have ha : ∀ v, acc c ω v = acc c ω' v := by
      intro v
      induction v with
      | nil => exact (h1 ω hω).2.2.2.1.symm.trans (h1 ω' hω').2.2.2.1
      | cons q v ih => simp only [acc, ih, hw v ih]
    exact Prod.ext (ha []) (funext fun v => hw v (ha v))
  | ask q v nx ih =>
    intro V S n h1 h2 h3
    have hW : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨f q 0 0⟩
    have sub : ∀ S' ⊆ S, ∀ n', (∀ ω ∈ S', (E ω \ insert (q :: v) V).card ≤ n') →
        (∀ ω ∈ S', ∀ ω' ∈ S', (Kept (F ω) (D ω) (q :: v) ↔ Kept (F ω') (D ω') (q :: v)) ∧
          (¬ Kept (F ω) (D ω) (q :: v) → acc c ω (q :: v) = acc c ω' (q :: v)) ∧
          ans c f d ω q v = ans c f d ω' q v) → S'.card ≤ (2 * Fintype.card W) ^ n' := by
      intro S' hS n' a b
      rcases S'.eq_empty_or_nonempty with rfl | ⟨ω0, h0⟩
      · simp
      have := ih (ans c f d ω0 q v) (insert (q :: v) V) S' n' (fun ω hω => by
          obtain ⟨m1, m2, m3, m4, -⟩ := h1 ω (hS hω)
          rw [(b ω0 h0 ω hω).2.2]
          exact ⟨m1, m2, m3.2, m4, a ω hω⟩)
        (fun ω hω ω' hω' => h2 ω (hS hω) ω' (hS hω'))
        (fun ω hω ω' hω' u hu => by
          rcases mem_insert.1 hu with rfl | hu
          · refine ⟨(b ω hω ω' hω').1, (b ω hω ω' hω').2.1, fun q' v' e => ?_⟩
            cases e; exact (b ω hω ω' hω').2.2
          · exact h3 ω (hS hω) ω' (hS hω') u hu)
      rcases this with x | x
      · exact x
      · exact x.trans (Nat.one_le_pow _ _ (by omega))
    left
    have mono : ∀ ω ∈ S, (E ω \ insert (q :: v) V).card ≤ n := fun ω hω =>
      (card_le_card (sdiff_subset_sdiff subset_rfl (subset_insert _ _))).trans (h1 ω hω).2.2.2.2
    have huF : ∀ ω ∈ S, q :: v ∈ F ω := fun ω hω => by
      rw [← (h1 ω hω).2.1]; exact sub_vis c f d ω (nx (ans c f d ω q v)) (insert (q :: v) V) (mem_insert_self _ _)
    by_cases hu : q :: v ∈ V
    · exact sub S subset_rfl n mono fun ω hω ω' hω' =>
        ⟨(h3 ω hω ω' hω' _ hu).1, (h3 ω hω ω' hω' _ hu).2.1, (h3 ω hω ω' hω' _ hu).2.2 q v rfl⟩
    by_cases hk : ∃ ω ∈ S, Kept (F ω) (D ω) v
    · obtain ⟨ω0, h0, k0⟩ := hk
      have hvV : v ∈ V := (h1 ω0 h0).2.2.1.1
      have kall : ∀ ω ∈ S, Kept (F ω) (D ω) v := fun ω hω => (h3 ω0 h0 ω hω v hvV).1.1 k0
      have dec : ∀ ω ∈ S, (E ω \ insert (q :: v) V).card + 1 ≤ n := fun ω hω => by
        have m : q :: v ∈ E ω \ V := mem_sdiff.2 ⟨(h1 ω hω).1.ed v q (kall ω hω) (huF ω hω), hu⟩
        rw [sdiff_insert, card_erase_add_one m]; exact (h1 ω hω).2.2.2.2
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := dec ω0 h0; omega⟩
      have hacc : ∀ ω ∈ S, ¬ Kept (F ω) (D ω) (q :: v) →
          enc c (F ω) (D ω) ω v = acc c ω (q :: v) := fun ω hω x => by
        have : D ω v = some q := by
          by_contra y; exact x ⟨kall ω hω, huF ω hω, y⟩
        simp [enc, kall ω hω, this]
      have := card_le_mul_card_image_of_maps_to (s := S) (t := (univ : Finset (Prop × W)))
        (f := fun ω => (Kept (F ω) (D ω) (q :: v), f q (acc c ω v) (ω.2 v))) (fun _ _ => mem_univ _)
        ((2 * Fintype.card W) ^ n') fun b _ => by
          refine sub _ (filter_subset _ _) n' (fun ω hω => ?_) fun ω hω ω' hω' => ?_
          · have := dec ω (mem_filter.1 hω).1; omega
          · obtain ⟨hω, e⟩ := mem_filter.1 hω
            obtain ⟨hω', e'⟩ := mem_filter.1 hω'
            obtain ⟨e1, e2⟩ := Prod.mk.inj (e.trans e'.symm)
            have A : ¬ Kept (F ω) (D ω) (q :: v) → acc c ω (q :: v) = acc c ω' (q :: v) := fun x => by
              rw [← hacc ω hω x, ← hacc ω' hω' (e1 ▸ x), h2 ω hω ω' hω']
            refine ⟨by rw [e1], A, ?_⟩
            simp only [ans, e2]
            split_ifs with l
            · rw [A fun x => by have := (h1 ω hω).1.len _ x; simp at this; omega]
            · rfl
      simpa [pow_succ] using this
    · refine sub S subset_rfl n mono fun ω hω ω' hω' => ?_
      have k : ¬ Kept (F ω) (D ω) v := fun x => hk ⟨ω, hω, x⟩
      have k' : ¬ Kept (F ω') (D ω') v := fun x => hk ⟨ω', hω', x⟩
      have a := (h3 ω hω ω' hω' v (h1 ω hω).2.2.1.1).2.1 k
      have w : ω.2 v = ω'.2 v := by simpa [enc, k, k'] using congrFun (h2 ω hω ω' hω') v
      exact ⟨⟨fun x => absurd x.1 k, fun x => absurd x.1 k'⟩, fun _ => by simp only [acc, a, w],
        by simp only [ans, acc, a, w]⟩
/-- prefixes at which the prover draws a w -/
abbrev Pre (Q : Type) (d : ℕ) := {v : List Q // v.length < d}
noncomputable instance [Fintype Q] : Fintype (Pre Q d) := (List.finite_length_lt Q d).fintype
def emb (ω : G × (Pre Q d → G)) : G × (List Q → G) :=
  (ω.1, fun v => if h : v.length < d then ω.2 ⟨v, h⟩ else 0)
open Classical in
/-- Theorem 2. With (acc_0, w) uniform and n < 2^d, Pr[legal, ≤ n runs, guess = acc_0] ≤ 2^((t+1)(2n-1)) / |G|. -/
theorem leak_guess_bound [Fintype G] [Fintype Q] [Fintype W] (t n : ℕ) (hW : Fintype.card W ≤ 2 ^ t)
    (hR : n < 2 ^ d) (X : Extractor G Q W) :
    ((univ.filter fun ω : G × (Pre Q d → G) => Legal c f d (emb d ω) X {[]} ∧
        runs (vis c f d (emb d ω) X {[]}) d [] ≤ n ∧ guess c f d (emb d ω) X = ω.1).card : ℝ)
      / Fintype.card (G × (Pre Q d → G)) ≤ 2 ^ ((t + 1) * (2 * n - 1)) / Fintype.card G := by
  set F := fun ω : G × (List Q → G) => vis c f d ω X {[]} with hF
  have ex : ∀ ω, ∃ D E, runs (F ω) d [] ≤ n → Mark (F ω) d D E ∧ E.card ≤ 2 * n - 1 := by
    intro ω
    by_cases h : runs (F ω) d [] ≤ n
    · obtain ⟨D, E, a, b⟩ := exists_mark (F ω) d (by omega)
      exact ⟨D, E, fun _ => ⟨a, by omega⟩⟩
    · exact ⟨fun _ => none, ∅, fun x => absurd x h⟩
  choose D E hDE using ex
  have inj : Function.Injective (emb (G := G) (Q := Q) d) := by
    intro a b e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext e1 (funext fun v => ?_)
    simpa [v.2] using congrFun e2 v.1
  have main := card_le_mul_card_image_of_maps_to
    (s := univ.filter fun ω : G × (Pre Q d → G) => Legal c f d (emb d ω) X {[]} ∧
        runs (vis c f d (emb d ω) X {[]}) d [] ≤ n ∧ guess c f d (emb d ω) X = ω.1)
    (t := (univ : Finset (Pre Q d → G)))
    (f := fun ω v => enc c (F (emb d ω)) (D (emb d ω)) (emb d ω) v.1) (fun _ _ => mem_univ _)
    (2 ^ ((t + 1) * (2 * n - 1))) fun b _ => by
      rw [← card_image_of_injective _ inj]
      refine (fiber c f d F E D X {[]} _ (2 * n - 1) ?_ ?_ ?_).elim (fun x => x.trans ?_)
        fun x => x.trans (Nat.one_le_pow _ _ (by norm_num))
      · intro ω hω
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hω
        obtain ⟨p1, p2, p3⟩ := (mem_filter.1 (mem_filter.1 ha).1).2
        exact ⟨(hDE _ p2).1, rfl, p1, p3, (card_le_card sdiff_subset).trans (hDE _ p2).2⟩
      · intro ω hω ω' hω'
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hω
        obtain ⟨a', ha', rfl⟩ := mem_image.1 hω'
        funext v
        by_cases l : v.length < d
        · exact congrFun ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm) ⟨v, l⟩
        · have k := mt ((hDE _ (mem_filter.1 (mem_filter.1 ha).1).2.2.1).1.len v) l
          have k' := mt ((hDE _ (mem_filter.1 (mem_filter.1 ha').1).2.2.1).1.len v) l
          simp only [enc, k, k', ite_false]
          simp [emb, l]
      · intro ω _ ω' _ u hu
        obtain rfl := mem_singleton.1 hu
        exact ⟨Iff.rfl, fun x => absurd trivial x, fun _ _ e => by cases e⟩
      · rw [pow_mul]; exact Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  have g0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have g1 : (0 : ℝ) < Fintype.card (Pre Q d → G) := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card G : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ g0.le
  rw [div_le_iff₀ g1]
  exact_mod_cast main
section linear
theorem closed_vis (ω : G × (List Q → G)) (X : Extractor G Q W) : ∀ V, Legal c f d ω X V →
    (∀ q v, q :: v ∈ V → v ∈ V) → ∀ q v, q :: v ∈ vis c f d ω X V → v ∈ vis c f d ω X V := by
  induction X with
  | out => exact fun _ _ h => h
  | ask q v n ih =>
    refine fun V hl h => ih _ _ hl.2 fun q' v' m => mem_insert_of_mem ?_
    rcases mem_insert.1 m with e | m
    · cases e; exact hl.1
    · exact h _ _ m
theorem same (ω ω' : G × (List Q → G)) (X : Extractor G Q W) : ∀ V,
    (∀ q v, q :: v ∈ vis c f d ω X V → ans c f d ω' q v = ans c f d ω q v) →
    vis c f d ω' X V = vis c f d ω X V ∧ guess c f d ω' X = guess c f d ω X := by
  induction X with
  | out => exact fun _ _ => ⟨rfl, rfl⟩
  | ask q v n ih =>
    intro V h
    have e := h q v (sub_vis c f d ω (n (ans c f d ω q v)) (insert (q :: v) V) (mem_insert_self _ _))
    simp only [vis, guess, e]
    exact ih _ _ h
variable (cc : Q → G ≃+ G) (F : Finset (List Q)) (D : List Q → Option Q)
open Classical in
noncomputable def wh (v : List Q) (h : G →+ G) : G →+ G :=
  if Kept F D v then (D v).elim 0 (fun q => -(((cc q).symm : G →+ G).comp h)) else 0
noncomputable def ah : List Q → G →+ G
  | [] => AddMonoidHom.id G
  | q :: v => ah v + (cc q : G →+ G).comp (wh cc F D v (ah v))
omit [DecidableEq Q] in
theorem ah_zero (hc : ∀ q v, q :: v ∈ F → v ∈ F) : ∀ u ∈ F, ¬ Kept F D u → ah cc F D u = 0 := by
  intro u
  induction u with
  | nil => exact fun _ h => absurd trivial h
  | cons q v ih =>
    intro m h
    by_cases k : Kept F D v
    · have : D v = some q := by
        by_contra y; exact h ⟨k, m, y⟩
      ext z; simp [ah, wh, k, this]
    · ext z; simp [ah, wh, k, ih (hc q v m) k]
omit [DecidableEq Q] in
theorem acc_shift (ω : G × (List Q → G)) (z : G) (u : List Q) :
    acc (fun q => (cc q).toEquiv) (ω + (z, fun v => wh cc F D v (ah cc F D v) z)) u
      = acc (fun q => (cc q).toEquiv) ω u + ah cc F D u z := by
  induction u with
  | nil => simp [acc, ah]
  | cons q v ih => simp only [acc, ih]; simp [ah]; abel
open Classical in
/-- Additive leaks and automorphisms c: t replaces t+1; adaptive, end to end. -/
theorem leak_guess_linear [Fintype G] [Fintype Q] [AddCommGroup W] [Fintype W] (φ : Q → G × G →+ W)
    (t n : ℕ) (hW : Fintype.card W ≤ 2 ^ t) (hR : n < 2 ^ d) (X : Extractor G Q W)
    (hc : c = fun q => (cc q).toEquiv) (hf : f = fun q x w => φ q (x, w)) :
    ((univ.filter fun ω : G × (Pre Q d → G) => Legal c f d (emb d ω) X {[]} ∧
        runs (vis c f d (emb d ω) X {[]}) d [] ≤ n ∧ guess c f d (emb d ω) X = ω.1).card : ℝ)
      / Fintype.card (G × (Pre Q d → G)) ≤ 2 ^ (t * (2 * n - 1)) / Fintype.card G := by
  have ex : ∀ F : Finset (List Q), ∃ D E, runs F d [] ≤ n → Mark F d D E ∧ E.card ≤ 2 * n - 1 := by
    intro F
    by_cases h : runs F d [] ≤ n
    · obtain ⟨D, E, a, b⟩ := exists_mark F d (by omega)
      exact ⟨D, E, fun _ => ⟨a, by omega⟩⟩
    · exact ⟨fun _ => none, ∅, fun x => absurd x h⟩
  choose D E hDE using ex
  let lk : Finset (List Q) → List Q → G → W := fun F u z => match u with
    | [] => 0
    | q :: v => φ q (ah cc F (D F) v z, wh cc F (D F) v (ah cc F (D F) v) z)
  have lka : ∀ F u a b, lk F u (a - b) = lk F u a - lk F u b := by
    intro F u a b
    cases u with
    | nil => simp [lk]
    | cons q v => simp only [lk, map_sub]; rw [← Prod.mk_sub_mk, map_sub]
  let H : Finset (List Q) → Finset G := fun F => univ.filter fun z => ∀ u ∈ E F, lk F u z = 0
  have hH : ∀ F, Fintype.card G ≤ (H F).card * Fintype.card W ^ (E F).card := by
    intro F
    have := card_le_mul_card_image_of_maps_to (s := (univ : Finset G))
      (t := (univ : Finset (E F → W))) (f := fun z u => lk F u.1 z) (fun _ _ => mem_univ _)
      (H F).card fun b _ => by
        rcases (univ.filter fun z : G => (fun u : E F => lk F u.1 z) = b).eq_empty_or_nonempty
          with e | ⟨z0, h0⟩
        · simp [e]
        refine card_le_card_of_injOn (fun z => z - z0) (fun z hz => ?_) fun a _ b _ e => by simpa using e
        have e := (mem_filter.1 hz).2.trans (mem_filter.1 h0).2.symm
        refine mem_filter.2 ⟨mem_univ _, fun u hu => ?_⟩
        rw [lka, sub_eq_zero]; exact congrFun e ⟨u, hu⟩
    simpa using this
  set S := univ.filter fun ω : G × (Pre Q d → G) => Legal c f d (emb d ω) X {[]} ∧
        runs (vis c f d (emb d ω) X {[]}) d [] ≤ n ∧ guess c f d (emb d ω) X = ω.1 with hS
  let V := fun ω : G × (Pre Q d → G) => vis c f d (emb d ω) X {[]}
  let σ : Finset (List Q) → G → G × (Pre Q d → G) := fun F z =>
    (z, fun v => wh cc F (D F) v.1 (ah cc F (D F) v.1) z)
  have key : ∀ ω ∈ S, ∀ z ∈ H (V ω), V (ω + σ (V ω) z) = V ω ∧
      guess c f d (emb d (ω + σ (V ω) z)) X = ω.1 := by
    intro ω hω z hz
    obtain ⟨p1, p2, p3⟩ := (mem_filter.1 hω).2
    have M := (hDE (V ω) p2).1
    have cl := closed_vis c f d _ X _ p1 (fun q v m => by simp at m)
    have e : emb d (ω + σ (V ω) z) = emb d ω +
        (z, fun v => wh cc (V ω) (D (V ω)) v (ah cc (V ω) (D (V ω)) v) z) := by
      refine Prod.ext rfl (funext fun v => ?_)
      by_cases l : v.length < d
      · simp [emb, σ, l]
      · simp [emb, l, wh, mt (M.len v) l]
    rw [← p3]
    refine same c f d _ _ X _ fun q v m => ?_
    have z1 : lk (V ω) (q :: v) z = 0 := by
      by_cases k : Kept (V ω) (D (V ω)) v
      · exact (mem_filter.1 hz).2 _ (M.ed v q k m)
      · simp only [lk, ah_zero cc (V ω) (D (V ω)) cl v (cl q v m) k, wh, k, ite_false]
        exact map_zero _
    have z2 : v.length + 1 = d → ah cc (V ω) (D (V ω)) (q :: v) = 0 := fun l =>
      ah_zero cc (V ω) (D (V ω)) cl _ m fun x => by have := M.len _ x; simp at this; omega
    rw [e]
    generalize V ω = F at z1 z2
    refine Prod.ext ?_ ?_
    · simp only [ans, hc, hf, acc_shift, Prod.snd_add, Pi.add_apply]
      rw [← Prod.mk_add_mk, map_add]; simp only [lk] at z1; rw [z1, add_zero]
    · simp only [ans, hc, acc_shift]
      split_ifs with l
      · simp [z2 l]
      · rfl
  have cnt : ∑ ω ∈ S, (H (V ω)).card ≤ Fintype.card (G × (Pre Q d → G)) := by
    rw [← card_sigma, ← card_univ]
    refine card_le_card_of_injOn (fun p => p.1 + σ (V p.1) p.2) (fun _ _ => by simp) ?_
    rintro ⟨ω, z⟩ h ⟨ω', z'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at h h' e
    obtain ⟨a1, a2⟩ := key ω h.1 z h.2
    obtain ⟨b1, b2⟩ := key ω' h'.1 z' h'.2
    rw [e] at a1 a2
    have eV : V ω = V ω' := a1.symm.trans b1
    have e1 : ω.1 = ω'.1 := a2.symm.trans b2
    have ez : z = z' := by simpa [σ, e1] using congrArg Prod.fst e
    subst ez
    rw [eV] at e
    rw [add_right_cancel e]
  have fin : S.card * Fintype.card G ≤ 2 ^ (t * (2 * n - 1)) * Fintype.card (G × (Pre Q d → G)) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ cnt)
    rw [mul_sum, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun ω hω => (hH (V ω)).trans ?_
    rw [mul_comm]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hW _).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ (hDE _ (mem_filter.1 hω).2.2.1).2)
  have g0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have g1 : (0 : ℝ) < Fintype.card (G × (Pre Q d → G)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ g1 g0]
  exact_mod_cast fin
end linear
end RunCountFloor
#print axioms RunCountFloor.exists_mark
#print axioms RunCountFloor.fiber
#print axioms RunCountFloor.leak_guess_bound
#print axioms RunCountFloor.leak_guess_linear
