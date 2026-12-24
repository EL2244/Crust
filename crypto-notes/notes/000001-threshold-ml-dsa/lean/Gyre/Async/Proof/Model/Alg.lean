import Gyre.Async.Statement.Model.Base

namespace Gyre.Async

variable {R V V' : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

theorem Alg.isPoly_monomial {d k : ℕ} (hk : k ≤ d) (c : V) :
    IsPoly R d (fun x => ((x : R) ^ k) • c) := by
  refine ⟨fun j => if j = k then c else 0, fun x => ?_⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h

theorem isPoly_const (d : ℕ) (c : V) : IsPoly R d (fun _ => c) := by
  simpa using Alg.isPoly_monomial (R := R) (Nat.zero_le d) c

theorem isPoly_zero (d : ℕ) : IsPoly R d (fun _ => (0 : V)) := isPoly_const d 0

theorem IsPoly.add {d : ℕ} {F G : ℕ → V} (hF : IsPoly R d F) (hG : IsPoly R d G) :
    IsPoly R d (fun x => F x + G x) := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  refine ⟨fun k => a k + b k, fun x => ?_⟩
  simp only [ha x, hb x, smul_add, Finset.sum_add_distrib]

theorem IsPoly.map {d : ℕ} {F : ℕ → V} (φ : V →ₗ[R] V') (hF : IsPoly R d F) :
    IsPoly R d (fun x => φ (F x)) := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun k => φ (a k), fun x => ?_⟩
  simp only [ha x, map_sum, map_smul]

theorem IsPoly.smul {d : ℕ} {F : ℕ → V} (c : R) (hF : IsPoly R d F) :
    IsPoly R d (fun x => c • F x) := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun k => c • a k, fun x => ?_⟩
  simp only [ha x, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem IsPoly.neg {d : ℕ} {F : ℕ → V} (hF : IsPoly R d F) : IsPoly R d (fun x => - F x) := by
  simpa using hF.smul (-1 : R)

theorem IsPoly.sub {d : ℕ} {F G : ℕ → V} (hF : IsPoly R d F) (hG : IsPoly R d G) :
    IsPoly R d (fun x => F x - G x) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem isPoly_list_sum {ι : Type} {d : ℕ} (l : List ι) (F : ι → ℕ → V)
    (h : ∀ i ∈ l, IsPoly R d (F i)) : IsPoly R d (fun x => (l.map fun i => F i x).sum) := by
  induction l with
  | nil => simpa using isPoly_zero (R := R) (V := V) d
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem isPoly_finset_sum {ι : Type} {d : ℕ} (s : Finset ι) (F : ι → ℕ → V)
    (h : ∀ i ∈ s, IsPoly R d (F i)) : IsPoly R d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_zero (R := R) (V := V) d
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem IsPoly.mono {d e : ℕ} {F : ℕ → V} (h : IsPoly R d F) (hde : d ≤ e) : IsPoly R e F := by
  obtain ⟨a, ha⟩ := h
  have hF : F = fun x : ℕ => ∑ k ∈ Finset.range (d + 1), ((x : R) ^ k) • a k := funext ha
  rw [hF]
  refine isPoly_finset_sum _ (fun k (x : ℕ) => ((x : R) ^ k) • a k) fun k hk => ?_
  have := Finset.mem_range.1 hk
  exact Alg.isPoly_monomial (by omega) _

theorem Alg.isPoly_mulX {d : ℕ} {F : ℕ → V} (h : IsPoly R d F) :
    IsPoly R (d + 1) (fun x => (x : R) • F x) := by
  obtain ⟨a, ha⟩ := h
  have hF : (fun x : ℕ => (x : R) • F x)
      = fun x : ℕ => ∑ k ∈ Finset.range (d + 1), ((x : R) ^ (k + 1)) • a k := by
    funext x
    rw [ha x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, pow_succ']
  rw [hF]
  refine isPoly_finset_sum _ (fun k (x : ℕ) => ((x : R) ^ (k + 1)) • a k) fun k hk => ?_
  have := Finset.mem_range.1 hk
  exact Alg.isPoly_monomial (by omega) _

theorem Alg.isPoly_mulLinear {d : ℕ} {F : ℕ → V} (h : IsPoly R d F) (c : R) :
    IsPoly R (d + 1) (fun x => ((x : R) - c) • F x) := by
  simp only [sub_smul]
  exact (Alg.isPoly_mulX h).sub ((h.smul c).mono (Nat.le_succ d))

theorem Alg.exists_quot {d : ℕ} {F : ℕ → V} (h : IsPoly R (d + 1) F) (m : ℕ) :
    ∃ G : ℕ → V, IsPoly R d G ∧ ∀ x : ℕ, F x = F m + ((x : R) - (m : R)) • G x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun x => ∑ k ∈ Finset.range (d + 1 + 1), ∑ i ∈ Finset.range k,
    ((x : R) ^ i) • (((m : R) ^ (k - 1 - i)) • a k), ?_, fun x => ?_⟩
  · refine isPoly_finset_sum _ (fun k (x : ℕ) => ∑ i ∈ Finset.range k,
      ((x : R) ^ i) • (((m : R) ^ (k - 1 - i)) • a k)) fun k hk => ?_
    refine isPoly_finset_sum _
      (fun i (x : ℕ) => ((x : R) ^ i) • (((m : R) ^ (k - 1 - i)) • a k)) fun i hi => ?_
    have h1 := Finset.mem_range.1 hk
    have h2 := Finset.mem_range.1 hi
    exact Alg.isPoly_monomial (by omega) _
  · rw [ha x, ha m, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_smul]
    rw [← Finset.sum_smul, smul_smul, ← add_smul, mul_comm, geom_sum₂_mul]
    congr 1
    ring

theorem Alg.invDiff_spec (I : Nodes R) {a b : ℕ} (ha : a ≤ I.N) (hb : b ≤ I.N) (hab : a ≠ b) :
    ((a : R) - (b : R)) * I.invDiff a b = 1 := by
  unfold Nodes.invDiff
  split_ifs with h
  · rw [← Nat.cast_sub h]
    exact I.inv_spec _ (by omega) (by omega)
  · have h' : a ≤ b := by omega
    have := I.inv_spec (b - a) (by omega) (by omega)
    rw [Nat.cast_sub h'] at this
    rw [← this]
    ring

theorem Alg.isPoly_eq_zero (I : Nodes R) : ∀ {d : ℕ} {F : ℕ → V} {nodes : List ℕ}, IsPoly R d F →
    nodes.Nodup → (∀ l ∈ nodes, l ≤ I.N) → d < nodes.length → (∀ m ∈ nodes, F m = 0) →
    ∀ x, F x = 0 := by
  intro d
  induction d with
  | zero =>
    intro F nodes hF _ _ hd h x
    obtain ⟨a, ha⟩ := hF
    obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hd
    have h1 := h m hm
    rw [ha m] at h1
    rw [ha x]
    simpa using h1
  | succ d ih =>
    intro F nodes hF hn hN hd h x
    cases nodes with
    | nil => simp at hd
    | cons m rest =>
      obtain ⟨G, hG, hFG⟩ := Alg.exists_quot hF m
      have hm : F m = 0 := h m (by simp)
      have hn' := List.nodup_cons.1 hn
      have hG0 : ∀ l ∈ rest, G l = 0 := by
        intro l hl
        have hlm : l ≠ m := fun e => hn'.1 (e ▸ hl)
        have h1 := hFG l
        rw [h l (by simp [hl]), hm, zero_add] at h1
        have h2 := Alg.invDiff_spec I (hN l (by simp [hl])) (hN m (by simp)) hlm
        calc G l = (((l : R) - (m : R)) * I.invDiff l m) • G l := by rw [h2, one_smul]
          _ = I.invDiff l m • (((l : R) - (m : R)) • G l) := by rw [smul_smul, mul_comm]
          _ = 0 := by rw [← h1, smul_zero]
      have := ih hG hn'.2 (fun l hl => hN l (by simp [hl])) (by simpa using hd) hG0 x
      rw [hFG x, hm, this, smul_zero, add_zero]

theorem isPoly_ext (I : Nodes R) {d : ℕ} {F G : ℕ → V} (hF : IsPoly R d F) (hG : IsPoly R d G)
    {nodes : List ℕ} (hn : nodes.Nodup) (hN : ∀ l ∈ nodes, l ≤ I.N) (hd : d < nodes.length)
    (h : ∀ m ∈ nodes, F m = G m) : F = G := by
  funext x
  exact sub_eq_zero.1
    (Alg.isPoly_eq_zero I (hF.sub hG) hn hN hd (fun m hm => sub_eq_zero.2 (h m hm)) x)

theorem Alg.w_self (I : Nodes R) {nodes : List ℕ} (hN : ∀ l ∈ nodes, l ≤ I.N) {m : ℕ}
    (hm : m ≤ I.N) : I.w nodes m m = 1 := by
  unfold Nodes.w
  apply List.prod_eq_one
  intro r hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
  have hl' := List.mem_filter.1 hl
  have hlm : l ≠ m := by simpa using hl'.2
  exact Alg.invDiff_spec I hm (hN l hl'.1) (Ne.symm hlm)

theorem Alg.w_other (I : Nodes R) {nodes : List ℕ} {m x : ℕ} (hx : x ∈ nodes) (hxm : x ≠ m) :
    I.w nodes m x = 0 := by
  unfold Nodes.w
  apply List.prod_eq_zero
  exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hxm⟩, by simp⟩

theorem interp_node (I : Nodes R) {nodes : List ℕ} (hn : nodes.Nodup) (hN : ∀ l ∈ nodes, l ≤ I.N)
    (v : ℕ → V) {m : ℕ} (hm : m ∈ nodes) : I.interp nodes v m = v m := by
  unfold Nodes.interp
  rw [← List.sum_toFinset _ hn, Finset.sum_eq_single m]
  · rw [Alg.w_self I hN (hN m hm), one_smul]
  · intro l _ hlm
    rw [Alg.w_other I hm (Ne.symm hlm), zero_smul]
  · intro h
    exact absurd (List.mem_toFinset.2 hm) h

theorem Alg.isPoly_prod_smul (L : List ℕ) (f : ℕ → R) (c : V) :
    IsPoly R L.length (fun x => (L.map fun l : ℕ => ((x : R) - (l : R)) * f l).prod • c) := by
  induction L with
  | nil => simpa using isPoly_const (R := R) 0 c
  | cons l L ih =>
    have := Alg.isPoly_mulLinear (ih.smul (f l)) (l : R)
    simpa only [List.map_cons, List.prod_cons, List.length_cons, smul_smul, mul_assoc] using this

theorem interp_isPoly (I : Nodes R) (nodes : List ℕ) (v : ℕ → V) :
    IsPoly R (nodes.length - 1) (I.interp nodes v) := by
  refine isPoly_list_sum nodes (fun m x => I.w nodes m x • v m) fun m hm => ?_
  refine (Alg.isPoly_prod_smul _ (I.invDiff m) (v m)).mono ?_
  have : (nodes.filter fun l => decide (l ≠ m)).length < nodes.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨m, hm, by simp⟩
  omega

theorem interp_of_isPoly (I : Nodes R) {nodes : List ℕ} (hn : nodes.Nodup)
    (hN : ∀ l ∈ nodes, l ≤ I.N) {d : ℕ} {F : ℕ → V} (hF : IsPoly R d F) (hd : d < nodes.length)
    (x : ℕ) : I.interp nodes F x = F x := by
  have h := isPoly_ext I (interp_isPoly I nodes F) (hF.mono (by omega)) hn hN (by omega)
    (fun m hm => interp_node I hn hN F hm)
  exact congrFun h x

theorem interp_congr (I : Nodes R) {nodes : List ℕ} {v v' : ℕ → V} (h : ∀ m ∈ nodes, v m = v' m) :
    I.interp nodes v = I.interp nodes v' := by
  funext x
  unfold Nodes.interp
  congr 1
  exact List.map_congr_left fun m hm => by rw [h m hm]

theorem interp_zero (I : Nodes R) (nodes : List ℕ) (x : ℕ) :
    I.interp nodes (fun _ => (0 : V)) x = 0 := by
  simp [Nodes.interp]

theorem interp_add (I : Nodes R) (nodes : List ℕ) (v v' : ℕ → V) (x : ℕ) :
    I.interp nodes (fun m => v m + v' m) x = I.interp nodes v x + I.interp nodes v' x := by
  simp only [Nodes.interp, smul_add, List.sum_map_add]

theorem interp_map (I : Nodes R) (nodes : List ℕ) (φ : V →ₗ[R] V') (v : ℕ → V) (x : ℕ) :
    I.interp nodes (fun m => φ (v m)) x = φ (I.interp nodes v x) := by
  simp only [Nodes.interp, map_list_sum, List.map_map, Function.comp_def, map_smul]

theorem interp_smul (I : Nodes R) (nodes : List ℕ) (c : R) (v : ℕ → V) (x : ℕ) :
    I.interp nodes (fun m => c • v m) x = c • I.interp nodes v x :=
  interp_map I nodes (c • LinearMap.id : V →ₗ[R] V) v x

theorem interp_sub (I : Nodes R) (nodes : List ℕ) (v v' : ℕ → V) (x : ℕ) :
    I.interp nodes (fun m => v m - v' m) x = I.interp nodes v x - I.interp nodes v' x := by
  have h := interp_add I nodes v (fun m => (-1 : R) • v' m) x
  rw [interp_smul] at h
  simpa [sub_eq_add_neg] using h

end Gyre.Async
