import Model.Base
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM

variable {F : Type} [Field F] {ι : Type} [DecidableEq ι]

structure Sep (pt : ι → F) (sl : Nat → F) (S : List ι) (κ : Nat) : Prop where
  party : Distinct pt S
  slot : ∀ h, h < κ → ∀ h', h' < κ → sl h = sl h' → h = h'
  cross : ∀ i ∈ S, ∀ h, h < κ → pt i ≠ sl h

def pts (pt : ι → F) (sl : Nat → F) : ι ⊕ Nat → F := Sum.elim pt sl
def both (C : List ι) (k : Nat) : List (ι ⊕ Nat) := C.map .inl ++ (List.range k).map .inr

theorem length_both (C : List ι) (k : Nat) : (both C k).length = C.length + k := by simp [both]
theorem inl_mem_both {C : List ι} {k : Nat} {i : ι} : Sum.inl i ∈ both C k ↔ i ∈ C := by simp [both]
theorem inr_mem_both {C : List ι} {k h : Nat} : Sum.inr h ∈ both C k ↔ h < k := by simp [both]

theorem nodup_both {C : List ι} (hC : C.Nodup) (k : Nat) : (both C k).Nodup := by
  unfold both
  rw [List.nodup_append]
  refine ⟨nodup_map_of_injOn _ hC fun a _ b _ h => by injection h,
    nodup_map_of_injOn _ List.nodup_range fun a _ b _ h => by injection h, ?_⟩
  intro a ha b hb e
  simp only [List.mem_map] at ha hb
  obtain ⟨x, _, rfl⟩ := ha
  obtain ⟨y, _, rfl⟩ := hb
  cases e

theorem Sep.distinct {pt : ι → F} {sl : Nat → F} {S : List ι} {κ : Nat} (h : Sep pt sl S κ) {C : List ι}
    (hC : C.Nodup) (hs : C ⊆ S) {k : Nat} (hk : k ≤ κ) : Distinct (pts pt sl) (both C k) := by
  refine Distinct.of_inj (nodup_both hC k) ?_
  intro a ha b hb e
  cases a with
  | inl i => cases b with
    | inl j => rw [h.party.inj i (hs (inl_mem_both.1 ha)) j (hs (inl_mem_both.1 hb)) e]
    | inr g => exact absurd e (h.cross i (hs (inl_mem_both.1 ha)) g (by have := inr_mem_both.1 hb; omega))
  | inr g => cases b with
    | inl j => exact absurd e.symm (h.cross j (hs (inl_mem_both.1 hb)) g (by have := inr_mem_both.1 ha; omega))
    | inr g' =>
      rw [h.slot g (by have := inr_mem_both.1 ha; omega) g' (by have := inr_mem_both.1 hb; omega) e]

theorem Sep.mono {pt : ι → F} {sl : Nat → F} {S : List ι} {κ : Nat} (h : Sep pt sl S κ) {G : List ι}
    (hG : G.Nodup) (hs : G ⊆ S) {k : Nat} (hk : k ≤ κ) : Sep pt sl G k :=
  ⟨h.party.subset hG hs, fun a ha b hb => h.slot a (by omega) b (by omega),
    fun i hi a ha => h.cross i (hs hi) a (by omega)⟩

/-- The polynomial of least degree with the values u on the parties of C and t on the first k slots. -/
def pk (pt : ι → F) (sl : Nat → F) (C : List ι) (k : Nat) (u : ι → F) (t : Nat → F) : F → F :=
  interp (pts pt sl) (both C k) (Sum.elim u t)

section pk
variable {pt : ι → F} {sl : Nat → F} {S : List ι} {κ : Nat}

theorem pk_isPoly {C : List ι} (hC : C.Nodup) (k : Nat) (u : ι → F) (t : Nat → F) :
    IsPoly (C.length + k) (pk pt sl C k u t) := by
  have := interp_isPoly (pt := pts pt sl) (nodup_both hC k) (Sum.elim u t)
  rwa [length_both] at this

theorem pk_party (h : Sep pt sl S κ) {C : List ι} (hC : C.Nodup) (hs : C ⊆ S) {k : Nat} (hk : k ≤ κ)
    (u : ι → F) (t : Nat → F) {i : ι} (hi : i ∈ C) : pk pt sl C k u t (pt i) = u i :=
  interp_pt (h.distinct hC hs hk) (Sum.elim u t) (j := .inl i) (inl_mem_both.2 hi)

theorem pk_slot (h : Sep pt sl S κ) {C : List ι} (hC : C.Nodup) (hs : C ⊆ S) {k : Nat} (hk : k ≤ κ)
    (u : ι → F) (t : Nat → F) {g : Nat} (hg : g < k) : pk pt sl C k u t (sl g) = t g :=
  interp_pt (h.distinct hC hs hk) (Sum.elim u t) (j := .inr g) (inr_mem_both.2 hg)

theorem eq_of_party_slot (h : Sep pt sl S κ) {C : List ι} (hC : C.Nodup) (hs : C ⊆ S) {k : Nat} (hk : k ≤ κ)
    {n : Nat} {g g' : F → F} (hg : IsPoly n g) (hg' : IsPoly n g') (hn : n ≤ C.length + k)
    (e1 : ∀ i ∈ C, g (pt i) = g' (pt i)) (e2 : ∀ a, a < k → g (sl a) = g' (sl a)) (x : F) : g x = g' x := by
  refine hg.eq_of_pts hg' (h.distinct hC hs hk) (by rw [length_both]; exact hn) ?_ x
  intro a ha
  cases a with
  | inl i => exact e1 i (inl_mem_both.1 ha)
  | inr a => exact e2 a (inr_mem_both.1 ha)

end pk

theorem length_filter_not_mem {G T : List ι} (hG : G.Nodup) (hT : T.Nodup) (hs : T ⊆ G) :
    (G.filter fun j => decide (j ∉ T)).length + T.length = G.length := by
  have h1 : (G.filter fun j => decide (j ∈ T)).Perm T :=
    (List.perm_ext_iff_of_nodup (hG.filter _) hT).2 fun a => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  have h2 := List.length_eq_countP_add_countP (fun j => decide (j ∈ T)) (l := G)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, h1.length_eq] at h2
  have h3 : (G.filter fun j => decide (j ∉ T)) = G.filter fun a => decide ¬(decide (a ∈ T) = true) := by
    congr 1; funext a; simp
  rw [h3]; omega

/-- specs/moulin-packed.md, section 2, Algorithm 1: dealer i corrects the set U = B if i ∉ G, B ∖ {i} if i ∈ B, and else B without
its first party. -/
def corrSet (G B : List ι) (i : ι) : List ι :=
  if i ∈ G then (if i ∈ B then B.filter (· ≠ i) else B.tail) else B

/-- The parties of G outside U ∪ {i}. -/
def fixSet (G B : List ι) (i : ι) : List ι := G.filter fun j => decide (j ∉ corrSet G B i ∧ j ≠ i)

structure Open (G B : List ι) (dg : Nat) : Prop where
  nG : G.Nodup
  nB : B.Nodup
  sub : B ⊆ G
  ne : B ≠ []
  len : B.length + dg + 1 = G.length

theorem corrSet_sub (G B : List ι) (i : ι) : corrSet G B i ⊆ B := by
  intro j hj
  unfold corrSet at hj
  split at hj
  · split at hj
    · exact (List.mem_filter.1 hj).1
    · exact List.mem_of_mem_tail hj
  · exact hj

theorem not_mem_corrSet {G B : List ι} (hs : B ⊆ G) (i : ι) : i ∉ corrSet G B i := by
  intro hj
  unfold corrSet at hj
  split at hj
  · split at hj
    · simp at hj
    · rename_i h; exact h (List.mem_of_mem_tail hj)
  · rename_i h; exact h (hs hj)

theorem mem_fixSet {G B : List ι} {i j : ι} : j ∈ fixSet G B i ↔ j ∈ G ∧ j ∉ corrSet G B i ∧ j ≠ i := by
  simp [fixSet]

theorem fixSet_sub (G B : List ι) (i : ι) : fixSet G B i ⊆ G := fun _ h => (mem_fixSet.1 h).1

theorem length_fixSet {G B : List ι} {dg : Nat} (h : Open G B dg) (i : ι) : (fixSet G B i).length = dg + 1 := by
  have hl := h.len
  by_cases hG : i ∈ G
  · by_cases hB : i ∈ B
    · have e : fixSet G B i = G.filter fun j => decide (j ∉ B) := by
        unfold fixSet corrSet
        simp only [hG, hB, if_true]
        refine List.filter_congr fun j _ => ?_
        by_cases hj : j = i
        · subst hj; simp [hB]
        · simp [hj]
      have := length_filter_not_mem h.nG h.nB h.sub
      rw [e]; omega
    · have e : fixSet G B i = G.filter fun j => decide (j ∉ i :: B.tail) := by
        unfold fixSet corrSet
        simp only [hG, hB, if_true, if_false]
        refine List.filter_congr fun j _ => ?_
        simp [and_comm]
      have hn : (i :: B.tail).Nodup :=
        List.nodup_cons.2 ⟨fun hi => hB (List.mem_of_mem_tail hi), h.nB.sublist (List.tail_sublist B)⟩
      have hs : (i :: B.tail) ⊆ G := fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hG
        · exact h.sub (List.mem_of_mem_tail hj)
      have := length_filter_not_mem h.nG hn hs
      have hp : 0 < B.length := List.length_pos_iff.2 h.ne
      simp only [List.length_cons, List.length_tail] at this
      rw [e]; omega
  · have e : fixSet G B i = G.filter fun j => decide (j ∉ B) := by
      unfold fixSet corrSet
      simp only [hG, if_false]
      refine List.filter_congr fun j hj => ?_
      have : j ≠ i := fun e => hG (e ▸ hj)
      simp [this]
    have := length_filter_not_mem h.nG h.nB h.sub
    rw [e]; omega

/-- The polynomial p_i of dealer i, from its stream values v j. -/
def dealPoly (pt : ι → F) (G B : List ι) (i : ι) (v : ι → F) : F → F := interp pt (fixSet G B i) v

/-- The correction that dealer i sends for j, with no pad. -/
def corr (pt : ι → F) (G B : List ι) (v : ι → ι → F) (i j : ι) : F := dealPoly pt G B i (v i) (pt j) - v i j

/-- Step 4: the share that party j forms for output h, from the sum s that the coordinator hands it. -/
def share (pt : ι → F) (S G B : List ι) (v : ι → ι → F) (s : F) (h : Nat) (j : ι) : F :=
  pt j ^ h * dealPoly pt G B j (v j) (pt j) + lsum (S.filter (· ≠ j)) (fun i => pt i ^ h * v i j)
    + if j ∈ B then s else 0

def corrSum (pt : ι → F) (D G B : List ι) (v : ι → ι → F) (h : Nat) (j : ι) : F :=
  lsum D fun i => if j ∈ corrSet G B i then pt i ^ h * corr pt G B v i j else 0

def outPoly (pt : ι → F) (D G B : List ι) (v : ι → ι → F) (h : Nat) (x : F) : F :=
  lsum D fun i => pt i ^ h * dealPoly pt G B i (v i) x

theorem dealPoly_isPoly {pt : ι → F} {G B : List ι} {dg : Nat} (h : Open G B dg) (i : ι) (v : ι → F) :
    IsPoly (dg + 1) (dealPoly pt G B i v) := by
  have := interp_isPoly (pt := pt) (S := fixSet G B i) (h.nG.filter _) v
  rwa [length_fixSet h] at this

theorem outPoly_isPoly {pt : ι → F} {G B : List ι} {dg : Nat} (h : Open G B dg) (D : List ι) (v : ι → ι → F)
    (k : Nat) : IsPoly (dg + 1) (outPoly pt D G B v k) :=
  IsPoly.lsum fun i _ => (dealPoly_isPoly h i (v i)).smul _

theorem dealPoly_fix {pt : ι → F} {G B : List ι} (hG : Distinct pt G) {i j : ι} (v : ι → F)
    (hj : j ∈ fixSet G B i) : dealPoly pt G B i v (pt j) = v j := interp_pt (hG.filter _) v hj

theorem dealPoly_at {pt : ι → F} {G B : List ι} (hG : Distinct pt G) (v : ι → ι → F) {i j : ι} (hj : j ∈ G)
    (hne : i ≠ j) :
    dealPoly pt G B i (v i) (pt j) = v i j + if j ∈ corrSet G B i then corr pt G B v i j else 0 := by
  split
  · unfold corr; grind
  · rename_i hc
    rw [dealPoly_fix hG (v i) (mem_fixSet.2 ⟨hj, hc, fun e => hne e.symm⟩)]; grind

theorem lsum_split_at {R : Type} [CommRing R] {l : List ι} (hl : l.Nodup) {j : ι} (hj : j ∈ l) (f : ι → R) :
    lsum l f = f j + lsum (l.filter (· ≠ j)) f := by
  rw [lsum_filter_add l (fun a => decide (a = j)) f]
  have e1 : lsum (l.filter fun a => decide (a = j)) f = f j := by
    refine lsum_single (hl.filter _) (by simp [hj]) ?_
    intro b hb hne
    simp at hb
    exact absurd hb.2 hne
  have e2 : (l.filter fun a => !decide (a = j)) = l.filter (· ≠ j) := by congr 1; funext a; simp
  rw [e1, e2]

def shift (pt : ι → F) (S H G B : List ι) (v : ι → ι → F) (s : F) (h : Nat) (j : ι) : F :=
  lsum (S.filter fun i => decide (i ∉ H)) (fun i => pt i ^ h * v i j) + (if j ∈ B then s else 0)
    - corrSum pt H G B v h j

theorem share_eq {pt : ι → F} {S H G B : List ι} {dg : Nat} (hS : S.Nodup) (hH : H.Nodup) (hHS : H ⊆ S)
    (hG : Distinct pt G) (ho : Open G B dg) (v : ι → ι → F) (s : F) (h : Nat) {j : ι} (hj : j ∈ G) (hjH : j ∈ H) :
    share pt S G B v s h j = outPoly pt H G B v h (pt j) + shift pt S H G B v s h j := by
  unfold share shift outPoly corrSum
  rw [lsum_split_at hH hjH, lsum_split_at hH hjH (fun i => if j ∈ corrSet G B i then _ else 0)]
  have e0 : (if j ∈ corrSet G B j then pt j ^ h * corr pt G B v j j else 0) = 0 :=
    if_neg (not_mem_corrSet ho.sub j)
  have e1 : lsum (H.filter (· ≠ j)) (fun i => pt i ^ h * dealPoly pt G B i (v i) (pt j))
      = lsum (H.filter (· ≠ j)) (fun i => pt i ^ h * v i j)
        + lsum (H.filter (· ≠ j)) fun i => if j ∈ corrSet G B i then pt i ^ h * corr pt G B v i j else 0 := by
    rw [← lsum_add]
    refine lsum_congr fun i hi => ?_
    have hne : i ≠ j := by simpa using (List.mem_filter.1 hi).2
    rw [dealPoly_at hG v hj hne]
    split <;> grind
  have e2 : lsum (S.filter (· ≠ j)) (fun i => pt i ^ h * v i j)
      = lsum (H.filter (· ≠ j)) (fun i => pt i ^ h * v i j)
        + lsum (S.filter fun i => decide (i ∉ H)) fun i => pt i ^ h * v i j := by
    rw [lsum_filter_add (S.filter (· ≠ j)) (fun i => decide (i ∈ H))]
    congr 1
    · refine lsum_perm ((List.perm_ext_iff_of_nodup ((hS.filter _).filter _) (hH.filter _)).2 fun a => ?_) _
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hHS h.1, h.2⟩, h.1⟩⟩
    · refine lsum_perm ((List.perm_ext_iff_of_nodup ((hS.filter _).filter _) (hS.filter _)).2 fun a => ?_) _
      simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun e => h.2 (e ▸ hjH)⟩, h.2⟩⟩
  rw [e0, e1, e2]; grind

theorem deal_correct {pt : ι → F} {S G B : List ι} {dg : Nat} (hS : S.Nodup) (hGS : G ⊆ S) (hG : Distinct pt G)
    (ho : Open G B dg) (v : ι → ι → F) (h : Nat) :
    IsPoly (dg + 1) (outPoly pt S G B v h) ∧
      ∀ j ∈ G, share pt S G B v (corrSum pt S G B v h j) h j = outPoly pt S G B v h (pt j) := by
  refine ⟨outPoly_isPoly ho S v h, fun j hj => ?_⟩
  rw [share_eq hS hS (fun _ h => h) hG ho v _ h hj (hGS hj)]
  unfold shift
  have e1 : (S.filter fun i => decide (i ∉ S)) = [] := by simp
  rw [e1]
  split
  · simp only [lsum_nil]; grind
  · rename_i hB
    have : corrSum pt S G B v h j = 0 :=
      lsum_eq_zero fun i _ => if_neg fun hc => hB (corrSet_sub G B i hc)
    rw [this]; simp only [lsum_nil]; grind

/-- An inverse of the Vandermonde matrix on w honest dealers H0. -/
def VInv (pt : ι → F) (H0 : List ι) (u : Nat → ι → F) : Prop :=
  ∀ h, h < H0.length → ∀ k, lsum H0 (fun i => pt i ^ h * u k i) = if h = k then 1 else 0

theorem exists_vinv {pt : ι → F} {H0 : List ι} (h : Distinct pt H0) : ∃ u, VInv pt H0 u := by
  have := fun k : Nat => vandermonde_surj h (fun a => if a = k then (1 : F) else 0)
  exact ⟨fun k => Classical.choose (this k), fun a ha k => Classical.choose_spec (this k) a ha⟩

/-- Spread a change Δ h of the outputs h < |H0| over the dealers of H0. -/
def spread (H0 : List ι) (u : Nat → ι → F) (Δ : Nat → F) (i : ι) : F :=
  if i ∈ H0 then lsum (List.range H0.length) fun k => u k i * Δ k else 0

theorem spread_sum {pt : ι → F} {H H0 : List ι} (hH : H.Nodup) (h0 : H0.Nodup) (hs : H0 ⊆ H) {u : Nat → ι → F}
    (hu : VInv pt H0 u) (Δ : Nat → F) {h : Nat} (hh : h < H0.length) :
    lsum H (fun i => pt i ^ h * spread H0 u Δ i) = Δ h := by
  rw [lsum_subset hH h0 hs (fun a _ ha => by simp only [spread, if_neg ha]; grind)]
  have e : lsum H0 (fun i => pt i ^ h * spread H0 u Δ i)
      = lsum H0 fun i => lsum (List.range H0.length) fun k => pt i ^ h * u k i * Δ k := by
    refine lsum_congr fun i hi => ?_
    simp only [spread, if_pos hi]
    rw [← lsum_mul_left]
    exact lsum_congr fun k _ => by grind
  rw [e, lsum_comm]
  have e2 : lsum (List.range H0.length) (fun k => lsum H0 fun i => pt i ^ h * u k i * Δ k)
      = lsum (List.range H0.length) fun k => (if h = k then 1 else 0) * Δ k :=
    lsum_congr fun k _ => by rw [lsum_mul_right, hu h hh k]
  rw [e2, lsum_single List.nodup_range (List.mem_range.2 hh) (fun b _ hb => by rw [if_neg (Ne.symm hb)]; grind)]
  rw [if_pos rfl]; grind

theorem spread_isPoly {n : Nat} (H0 : List ι) (u : Nat → ι → F) {Δ : Nat → F → F}
    (h : ∀ k, k < H0.length → IsPoly n (Δ k)) (i : ι) : IsPoly n fun x => spread H0 u (fun k => Δ k x) i := by
  unfold spread
  split
  · exact IsPoly.lsum fun k hk => (h k (List.mem_range.1 hk)).smul _
  · exact IsPoly.zero n

theorem spread_zero (H0 : List ι) (u : Nat → ι → F) {Δ : Nat → F} (h : ∀ k, k < H0.length → Δ k = 0) (i : ι) :
    spread H0 u Δ i = 0 := by
  unfold spread
  split
  · exact lsum_eq_zero fun k hk => by rw [h k (List.mem_range.1 hk)]; grind
  · rfl

theorem spread_out {H H0 : List ι} (hs : H0 ⊆ H) (u : Nat → ι → F) (Δ : Nat → F) {i : ι} (hi : i ∉ H) :
    spread H0 u Δ i = 0 := if_neg fun h => hi (hs h)

theorem dealPoly_move {pt : ι → F} {G B : List ι} {dg : Nat} (hG : Distinct pt G) (ho : Open G B dg) (i : ι)
    (v : ι → F) {D : F → F} (hD : IsPoly (dg + 1) D) (x : F) :
    dealPoly pt G B i (fun j => v j + if j ∈ G then D (pt j) else 0) x = dealPoly pt G B i v x + D x := by
  unfold dealPoly
  rw [interp_add, interp_congr (w := fun j => D (pt j)) (fun j hj => if_pos (fixSet_sub G B i hj))]
  rw [interp_poly (S := fixSet G B i) (hG.filter _) hD (by rw [length_fixSet ho i]; omega)]

structure Lin {A : Type} (T : (A → F → F) → F) : Prop where
  add : ∀ p q, T (fun a x => p a x + q a x) = T p + T q
  smul : ∀ c p, T (fun a x => c * p a x) = c * T p

theorem Lin.zero {A : Type} {T : (A → F → F) → F} (h : Lin T) : T (fun _ _ => 0) = 0 := by
  have := h.smul 0 (fun _ _ => 0)
  have e : (fun (_ : A) (_ : F) => (0 : F) * 0) = fun _ _ => 0 := by funext a x; grind
  rw [e] at this; grind

theorem Lin.lsum {A κ' : Type} {T : (A → F → F) → F} (h : Lin T) (l : List κ') (c : κ' → F) (p : κ' → A → F → F) :
    T (fun a x => lsum l fun i => c i * p i a x) = lsum l fun i => c i * T (p i) := by
  induction l with
  | nil => exact h.zero
  | cons i l ih =>
    simp only [lsum_cons]
    rw [h.add (fun a x => c i * p i a x) (fun a x => MM.lsum l fun i => c i * p i a x), h.smul, ih]

theorem Lin.spread {A : Type} {T : (A → F → F) → F} (h : Lin T) (H0 : List ι) (u : Nat → ι → F)
    (Δ : A → Nat → F → F) (i : ι) :
    T (fun a x => spread H0 u (fun k => Δ a k x) i) = spread H0 u (fun k => T fun a => Δ a k) i := by
  unfold Packed.spread
  split
  · exact h.lsum _ (fun k => u k i) fun k a => Δ a k
  · exact h.zero

/-- specs/moulin-packed.md, section 2, Algorithm 2, step 1: dealer i reads Z_i(j) for each other j ∈ S from this second stream of
rk_ij, and fixes Z_i by Z_i(sl_0) = tg_{i,0}. -/
def maskPoly (pt : ι → F) (sl : Nat → F) (S : List ι) (i : ι) (w : ι → F) (t0 : F) : F → F :=
  pk pt sl (S.filter (· ≠ i)) 1 w fun _ => t0

theorem maskPoly_isPoly {pt : ι → F} {sl : Nat → F} {S : List ι} (hS : S.Nodup) {i : ι} (hi : i ∈ S) (w : ι → F)
    (t0 : F) : IsPoly S.length (maskPoly pt sl S i w t0) := by
  have := pk_isPoly (pt := pt) (sl := sl) (hS.filter (· ≠ i)) 1 w fun _ => t0
  rwa [length_filter_ne hS hi] at this

section mask
variable {pt : ι → F} {sl : Nat → F} {S : List ι} {κ : Nat} (h : Sep pt sl S κ) (hk : 1 ≤ κ)
include h hk

theorem maskPoly_other (i : ι) (w : ι → F) (t0 : F) {j : ι} (hj : j ∈ S) (hne : j ≠ i) :
    maskPoly pt sl S i w t0 (pt j) = w j :=
  pk_party h (h.party.nodup.filter _) (fun _ ha => (List.mem_filter.1 ha).1) hk _ _ (by simp [hj, hne])

theorem maskPoly_zero (i : ι) (w : ι → F) (t0 : F) : maskPoly pt sl S i w t0 (sl 0) = t0 :=
  pk_slot h (h.party.nodup.filter _) (fun _ ha => (List.mem_filter.1 ha).1) hk _ _ (by omega)

theorem maskPoly_move {i : ι} (hi : i ∈ S) (w : ι → F) (t0 : F) {E : F → F} (hE : IsPoly S.length E) (x : F) :
    maskPoly pt sl S i (fun j => w j + if j ∈ S then E (pt j) else 0) (t0 + E (sl 0)) x
      = maskPoly pt sl S i w t0 x + E x := by
  have hn := h.party.nodup
  refine eq_of_party_slot h (hn.filter (· ≠ i)) (fun _ ha => (List.mem_filter.1 ha).1) hk
    (maskPoly_isPoly hn hi _ _) ((maskPoly_isPoly hn hi w t0).add hE) (by rw [length_filter_ne hn hi]; omega) ?_ ?_ x
  · intro j hj
    have hj1 := (List.mem_filter.1 hj).1
    have hj2 : j ≠ i := by simpa using (List.mem_filter.1 hj).2
    rw [maskPoly_other h hk i _ _ hj1 hj2, maskPoly_other h hk i _ _ hj1 hj2, if_pos hj1]
  · intro a ha
    have : a = 0 := by omega
    subst this
    rw [maskPoly_zero h hk, maskPoly_zero h hk]

end mask

/-- The deal of a packed batch modulo P: dealings a of Algorithm 1 (deals 0 and 1 of specs/moulin-majority-bytes.md, section 7.1)
with receivers G a, open set B a and degree dg a, and dealings d of Algorithm 2 with targets T. -/
structure Sys (F ι A D : Type) [Field F] where
  pt : ι → F
  sl : Nat → F
  S : List ι
  κ : Nat
  G : A → List ι
  B : A → List ι
  dg : A → Nat
  T : D → Nat → (A → F → F) → F

structure Sys.Ok {A D : Type} (X : Sys F ι A D) : Prop where
  sep : Sep X.pt X.sl X.S X.κ
  kpos : 1 ≤ X.κ
  sub : ∀ a, X.G a ⊆ X.S
  opn : ∀ a, Open (X.G a) (X.B a) (X.dg a)
  lin : ∀ d g, Lin (X.T d g)

/-- All stream values of a batch: those of Algorithm 1 and those of Algorithm 2, by dealing, dealer and receiver. -/
abbrev Streams (F ι A D : Type) := (A → ι → ι → F) × (D → ι → ι → F)

namespace Sys
variable {A D : Type} (X : Sys F ι A D)

/-- The polynomials of dealer i in all dealings of Algorithm 1. -/
def dp (ω : Streams F ι A D) (i : ι) : A → F → F := fun a => dealPoly X.pt (X.G a) (X.B a) i (ω.1 a i)
def out (H : List ι) (ω : Streams F ι A D) (h : Nat) : A → F → F := fun a => outPoly X.pt H (X.G a) (X.B a) (ω.1 a) h
/-- The polynomial Z_i of dealer i in dealing d. -/
def zp (ω : Streams F ι A D) (d : D) (i : ι) : F → F := maskPoly X.pt X.sl X.S i (ω.2 d i) (X.T d 0 (X.dp ω i))
/-- Step 2: what dealer i sends for slot g. -/
def offs (ω : Streams F ι A D) (d : D) (i : ι) (g : Nat) : F := X.zp ω d i (X.sl g) - X.T d g (X.dp ω i)
/-- The value Z(j) that party j holds of mask (d, h): its own point and the stream values of all other dealers. -/
def zsh (ω : Streams F ι A D) (d : D) (h : Nat) (j : ι) : F :=
  lsum X.S fun i => X.pt i ^ h * if i = j then X.zp ω d j (X.pt j) else ω.2 d i j

def slotSum (H : List ι) (z : ι → F) (g : Nat) : F := lsum H fun j => lag X.pt X.S j (X.sl g) * z j

/-- The polynomial of degree below m with the values z on H and 0 on the other parties of S. -/
def ext (H : List ι) (z : ι → F) : F → F := interp X.pt X.S fun j => if j ∈ H then z j else 0

def move (H H0 : List ι) (u : Nat → ι → F) (Δ : A → Nat → F → F) (Δz : D → Nat → ι → F) : Streams F ι A D :=
  (fun a i j => if j ∈ X.G a then spread H0 u (fun k => Δ a k (X.pt j)) i else 0,
   fun d i j => if j ∈ X.S then spread H0 u (fun k => X.ext H (Δz d k) (X.pt j)) i else 0)

def plus (ω δ : Streams F ι A D) : Streams F ι A D :=
  (fun a i j => ω.1 a i j + δ.1 a i j, fun d i j => ω.2 d i j + δ.2 d i j)

variable {X}

theorem ext_slot (hX : X.Ok) {H : List ι} (hH : H.Nodup) (hs : H ⊆ X.S) (z : ι → F) (g : Nat) :
    X.ext H z (X.sl g) = X.slotSum H z g := by
  unfold ext slotSum interp
  rw [lsum_subset hX.sep.party.nodup hH hs (fun a _ ha => by simp only [if_neg ha]; grind)]
  exact lsum_congr fun j hj => by simp only [if_pos hj]

theorem ext_pt (hX : X.Ok) (H : List ι) (z : ι → F) {j : ι} (hj : j ∈ X.S) :
    X.ext H z (X.pt j) = if j ∈ H then z j else 0 := interp_pt hX.sep.party _ hj

structure Adm (X : Sys F ι A D) (H : List ι) (wd : Nat) (Δ : A → Nat → F → F) (Δz : D → Nat → ι → F) : Prop where
  deg : ∀ a k, k < wd → IsPoly (X.dg a + 1) (Δ a k)
  van : ∀ a k, k < wd → ∀ j ∈ X.G a, j ∉ H → Δ a k (X.pt j) = 0
  tgt : ∀ d k, k < wd → ∀ g, g < X.κ → X.slotSum H (Δz d k) g = X.T d g fun a => Δ a k

section lift
variable (hX : X.Ok) {H H0 : List ι} (hH : H.Nodup) (hs : H ⊆ X.S) (h0 : H0.Nodup) (hs0 : H0 ⊆ H)
  {u : Nat → ι → F} (hu : VInv X.pt H0 u) {Δ : A → Nat → F → F} {Δz : D → Nat → ι → F}
  (hA : Adm X H H0.length Δ Δz) (ω : Streams F ι A D)
include hX hA

theorem dp_move (i : ι) :
    X.dp (plus ω (X.move H H0 u Δ Δz)) i = fun a x => X.dp ω i a x + spread H0 u (fun k => Δ a k x) i := by
  funext a x
  exact dealPoly_move (hX.sep.party.subset (hX.opn a).nG (hX.sub a)) (hX.opn a) i (ω.1 a i)
    (D := fun x => spread H0 u (fun k => Δ a k x) i) (spread_isPoly H0 u (hA.deg a) i) x

theorem tgt_move (d : D) (g : Nat) (i : ι) :
    X.T d g (X.dp (plus ω (X.move H H0 u Δ Δz)) i)
      = X.T d g (X.dp ω i) + spread H0 u (fun k => X.T d g fun a => Δ a k) i := by
  rw [dp_move hX hA, (hX.lin d g).add, (hX.lin d g).spread]

include hH hs in
theorem spread_tgt (d : D) {g : Nat} (hg : g < X.κ) (i : ι) :
    spread H0 u (fun k => X.T d g fun a => Δ a k) i = spread H0 u (fun k => X.ext H (Δz d k) (X.sl g)) i := by
  unfold spread
  split
  · exact lsum_congr fun k hk => by simp only [ext_slot hX hH hs, hA.tgt d k (List.mem_range.1 hk) g hg]
  · rfl

include hH hs in
theorem zp_move (d : D) {i : ι} (hi : i ∈ X.S) (x : F) :
    X.zp (plus ω (X.move H H0 u Δ Δz)) d i x = X.zp ω d i x + spread H0 u (fun k => X.ext H (Δz d k) x) i := by
  unfold zp
  rw [tgt_move hX hA, spread_tgt hX hH hs hA d hX.kpos]
  exact maskPoly_move hX.sep hX.kpos hi (ω.2 d i) _ (E := fun x => spread H0 u (fun k => X.ext H (Δz d k) x) i)
    (spread_isPoly H0 u (fun k _ => interp_isPoly hX.sep.party.nodup _) i) x

include hH hs h0 hs0 hu in
theorem zsh_move (d : D) {h : Nat} (hh : h < H0.length) {j : ι} (hj : j ∈ H) :
    X.zsh (plus ω (X.move H H0 u Δ Δz)) d h j = X.zsh ω d h j + Δz d h j := by
  have e : Δz d h j = lsum X.S fun i => X.pt i ^ h * spread H0 u (fun k => X.ext H (Δz d k) (X.pt j)) i := by
    rw [spread_sum hX.sep.party.nodup h0 (fun a ha => hs (hs0 ha)) hu _ hh, ext_pt hX H _ (hs hj), if_pos hj]
  unfold zsh
  rw [e, ← lsum_add]
  refine lsum_congr fun i _ => ?_
  split
  · rename_i hij
    subst hij
    rw [zp_move hX hH hs hA ω d (hs hj)]; grind
  · simp only [plus, move, if_pos (hs hj)]; grind

end lift

def bad (G H : List ι) : List ι := G.filter fun j => decide (j ∉ H)

theorem mem_bad {G H : List ι} {j : ι} : j ∈ bad G H ↔ j ∈ G ∧ j ∉ H := by simp [bad]

def fill (X : Sys F ι A D) (H : List ι) (t : Nat → F) (j : ι) : F :=
  pk X.pt X.sl (bad X.S H) X.κ (fun _ => 0) t (X.pt j)

theorem slotSum_fill (hX : X.Ok) {H : List ι} (hH : H.Nodup) (hs : H ⊆ X.S)
    (hm : (bad X.S H).length + X.κ ≤ X.S.length) (t : Nat → F) {g : Nat} (hg : g < X.κ) :
    X.slotSum H (X.fill H t) g = t g := by
  have hn : (bad X.S H).Nodup := hX.sep.party.nodup.filter _
  have hb : bad X.S H ⊆ X.S := fun _ h => (mem_bad.1 h).1
  rw [← ext_slot hX hH hs]
  unfold ext
  rw [interp_congr (w := fun j => pk X.pt X.sl (bad X.S H) X.κ (fun _ => 0) t (X.pt j))]
  · rw [interp_poly hX.sep.party (pk_isPoly hn _ _ _) hm, pk_slot hX.sep hn hb (Nat.le_refl _) _ _ hg]
  · intro j hj
    split
    · rfl
    · rename_i hj'
      rw [pk_party hX.sep hn hb (Nat.le_refl _) _ _ (mem_bad.2 ⟨hj, hj'⟩)]

def zpoly (X : Sys F ι A D) (H : List ι) (ω : Streams F ι A D) (d : D) (h : Nat) (x : F) : F :=
  lsum H fun i => X.pt i ^ h * X.zp ω d i x

def off (X : Sys F ι A D) (H : List ι) (ω : Streams F ι A D) (d : D) (h g : Nat) : F :=
  lsum H fun i => X.pt i ^ h * X.offs ω d i g

theorem off_zero (hX : X.Ok) (H : List ι) (ω : Streams F ι A D) (d : D) (h : Nat) : X.off H ω d h 0 = 0 :=
  lsum_eq_zero fun i _ => by unfold offs zp; rw [maskPoly_zero hX.sep hX.kpos]; grind

theorem zpoly_isPoly (hX : X.Ok) {H : List ι} (hs : H ⊆ X.S) (ω : Streams F ι A D) (d : D) (h : Nat) :
    IsPoly X.S.length (X.zpoly H ω d h) :=
  IsPoly.lsum fun _ hi => (maskPoly_isPoly hX.sep.party.nodup (hs hi) _ _).smul _

theorem extraction (hX : X.Ok) (H : List ι) (ω : Streams F ι A D) (d : D) (h g : Nat) :
    X.zpoly H ω d h (X.sl g) = X.T d g (X.out H ω h) + X.off H ω d h g := by
  have e : X.T d g (X.out H ω h) = lsum H fun i => X.pt i ^ h * X.T d g (X.dp ω i) :=
    (hX.lin d g).lsum H (fun i => X.pt i ^ h) fun i => X.dp ω i
  rw [e]
  unfold zpoly off offs
  rw [← lsum_add]
  exact lsum_congr fun i _ => by grind

theorem zsh_eq (hX : X.Ok) {H : List ι} (hH : H.Nodup) (hs : H ⊆ X.S) (ω : Streams F ι A D) (d : D) (h : Nat)
    {j : ι} (hj : j ∈ H) :
    X.zsh ω d h j = X.zpoly H ω d h (X.pt j) + lsum (bad X.S H) fun i => X.pt i ^ h * ω.2 d i j := by
  unfold zsh zpoly
  rw [lsum_filter_add X.S (fun i => decide (i ∈ H))]
  congr 1
  · rw [lsum_perm ((List.perm_ext_iff_of_nodup (hX.sep.party.nodup.filter _) hH).2 fun a => by
      simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩)]
    refine lsum_congr fun i hi => ?_
    split
    · rename_i e; rw [e]
    · rename_i e; unfold zp; rw [maskPoly_other hX.sep hX.kpos i _ _ (hs hj) (Ne.symm e)]
  · have e : (X.S.filter fun a => !decide (a ∈ H)) = bad X.S H := by unfold bad; congr 1; funext a; simp
    rw [e]
    exact lsum_congr fun i hi => by rw [if_neg fun e : i = j => (mem_bad.1 hi).2 (e ▸ hj)]

end Sys

end MM.Packed
