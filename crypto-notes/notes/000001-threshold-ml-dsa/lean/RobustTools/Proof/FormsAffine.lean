import RobustTools.Proof.FormsBase
/-! The form `Δ` is affine, and a summary fixes it up to its constant term. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Checks
open SeedEngine (Triple lag)

namespace Form
section Spaces
variable {T η J K : Type} [CommRing K]
/-- The affine functions as a space. -/
def affine (A : Submodule K (η → K)) (J : Type) : Submodule K (η × (J → K) → K) where
  carrier := {φ | Affine A φ}
  zero_mem' := ⟨0, A.zero_mem, 0, fun _ _ => by simp⟩
  add_mem' := fun ⟨a, ha, l, e⟩ ⟨a', ha', l', e'⟩ => ⟨a + a', A.add_mem ha ha', l + l', fun u v => by simp [e, e']; ring⟩
  smul_mem' k _ := fun ⟨a, ha, l, e⟩ => ⟨k • a, A.smul_mem k ha, k • l, fun u v => by simp [e, mul_add]⟩
/-- The constant functions as a space. -/
def constant (T K : Type) [CommRing K] : Submodule K (T → K) where
  carrier := {φ | ∃ k, ∀ u, φ u = k}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := fun ⟨a, e⟩ ⟨a', e'⟩ => ⟨a + a', fun u => by simp [e, e']⟩
  smul_mem' k _ := fun ⟨a, e⟩ => ⟨k * a, fun u => by simp [e]⟩

theorem mem_mul {M : Submodule K (T → K)} (k : K) {φ : T → K} (h : φ ∈ M) : (fun u => k * φ u) ∈ M := M.smul_mem k h
theorem mem_add {M : Submodule K (T → K)} {φ ψ : T → K} (h : φ ∈ M) (h' : ψ ∈ M) : (fun u => φ u + ψ u) ∈ M := M.add_mem h h'
theorem mem_sub {M : Submodule K (T → K)} {φ ψ : T → K} (h : φ ∈ M) (h' : ψ ∈ M) : (fun u => φ u - ψ u) ∈ M := M.sub_mem h h'
theorem mem_neg {M : Submodule K (T → K)} {φ : T → K} (h : φ ∈ M) : (fun u => -φ u) ∈ M := M.neg_mem h
theorem mem_sum {M : Submodule K (T → K)} {ι : Type} (s : Finset ι) {φ : ι → T → K} (h : ∀ i ∈ s, φ i ∈ M) :
    (fun u => ∑ i ∈ s, φ i u) ∈ M := by
  simpa only [Finset.sum_fn] using M.sum_mem h
theorem mem_list {M : Submodule K (T → K)} {ι : Type} (l : List ι) {φ : ι → T → K} (h : ∀ i ∈ l, φ i ∈ M) :
    (fun u => (l.map (φ · u)).sum) ∈ M := by
  induction l with
  | nil => exact M.zero_mem
  | cons a l ih => exact mem_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem affine_const {A : Submodule K (η → K)} (h : 1 ∈ A) (k : K) : (fun _ => k) ∈ affine A J :=
  ⟨k • 1, A.smul_mem k h, 0, fun _ _ => by simp⟩
theorem affine_at (A : Submodule K (η → K)) (i : J) : (fun h => h.2 i) ∈ affine A J :=
  ⟨0, A.zero_mem, .proj i, fun _ _ => by simp⟩

/-- All entries lie in the space. -/
def Inside (M : Submodule K (T → K)) (c : T → Triple Unit K) : Prop :=
  (∀ k, (fun u => (c u).X () k) ∈ M) ∧ (∀ k, (fun u => (c u).Y () k) ∈ M) ∧ (fun u => (c u).Z ()) ∈ M
theorem Inside.next {M : Submodule K (T → K)} {c : T → Triple Unit K} (h : Inside M c) {g : T → ℕ → K} (hg : ∀ m, (g · m) ∈ M)
    (ν : ℕ → K) (b B : ℕ) (z : K) : Inside M fun u => (c u).next ν b B () (g u) z := by
  simp only [Inside, Triple.next, SeedEngine.fold, if_true]
  exact ⟨fun _ => mem_sum _ fun _ _ => mem_mul _ (h.1 _), fun _ => mem_sum _ fun _ _ => mem_mul _ (h.2.1 _),
    mem_add (mem_mul _ h.2.2) (mem_sub (mem_sum _ fun m _ => mem_mul _ (hg m)) (mem_mul _ (mem_sum _ fun m _ => hg m)))⟩
/-- The difference of two claims. -/
def less (c c' : Triple Unit K) : Triple Unit K := ⟨c.X - c'.X, c.Y - c'.Y, c.Z - c'.Z⟩
theorem next_less (c c' : Triple Unit K) (ν : ℕ → K) (b B : ℕ) (g g' : ℕ → K) (z : K) :
    less (c.next ν b B () g z) (c'.next ν b B () g' z) = (less c c').next ν b B () (g - g') z := by
  simp only [less, Triple.next, Triple.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext _
  · funext k; simp [SeedEngine.fold, mul_sub]
  · funext k; simp [SeedEngine.fold, mul_sub]
  · simp [mul_sub]; ring

variable (x : Claim η K)
/-- The linear part of the wires of inputs. -/
def inputs : (Mask → K) →ₗ[K] (ℕ → K) := LinearMap.pi fun i => if i < x.inner.length then .proj (Mask.input i) else 0
theorem wires_eq (h : η × (Mask → K)) (e : ℕ → K) : x.wires h e = (h.1, inputs x h.2 + fun i => if i < x.inner.length then e i else 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Claim.wires, inputs, Pi.add_apply, LinearMap.pi_apply]
  split_ifs <;> simp
theorem affine_wires {A : Submodule K (η → K)} (h1 : 1 ∈ A) {φ : η × (ℕ → K) → K} (h : Affine A φ) (e : ℕ → K) :
    (fun u => φ (x.wires u e)) ∈ affine A Mask := by
  obtain ⟨a, ha, l, w⟩ := h
  refine ⟨a + l (fun i => if i < x.inner.length then e i else 0) • 1, A.add_mem ha (A.smul_mem _ h1), l.comp (inputs x), fun u v => ?_⟩
  simp [wires_eq, w]; ring
theorem alike_wires {A : Submodule K (η → K)} {x' : Claim η K} (n : x.inner.length = x'.inner.length) {φ φ' : η × (ℕ → K) → K}
    (h : Affine A φ) (a : Alike φ φ') (e e' : ℕ → K) : (fun u => φ (x.wires u e) - φ' (x'.wires u e')) ∈ constant _ K := by
  obtain ⟨b, -, l, w⟩ := h
  obtain ⟨k, a⟩ := a
  refine ⟨k + l (fun i => if i < x.inner.length then e i else 0) - l (fun i => if i < x.inner.length then e' i else 0), fun u => ?_⟩
  beta_reduce
  rw [show φ' (x'.wires u e') = φ (x'.wires u e') - k by rw [a, add_sub_cancel_right], wires_eq, wires_eq, w, w]
  simp only [inputs, n, map_add]; ring

theorem getD_mem {M : Submodule K (T → K)} {ι : Type} (l : List ι) {φ : ι → T → K} (h : ∀ i ∈ l, φ i ∈ M) {l' : List (T → K)}
    (h' : ∀ ψ ∈ l', ψ ∈ M) (k : ℕ) : (fun u => (l.map (φ · u) ++ l'.map (· u)).getD k 0) ∈ M := by
  induction l generalizing k with
  | nil =>
    induction l' generalizing k with
    | nil => exact M.zero_mem
    | cons a l' ih => cases k; exacts [h' a (by simp), ih (fun i hi => h' i (by simp [hi])) _]
  | cons a l ih => cases k; exacts [h a (by simp), ih (fun i hi => h i (by simp [hi])) _]

theorem getD_sub {M : Submodule K (T → K)} {ι : Type} {l l' : List ι} {φ φ' : ι → T → K}
    (h : List.Forall₂ (fun i i' => (fun u => φ i u - φ' i' u) ∈ M) l l') (ψ : List (T → K)) (k : ℕ) :
    (fun u => (l.map (φ · u) ++ ψ.map (· u)).getD k 0 - (l'.map (φ' · u) ++ ψ.map (· u)).getD k 0) ∈ M := by
  induction h generalizing k with
  | nil => exact (show _ = (0 : T → K) from funext fun _ => sub_self _) ▸ M.zero_mem
  | cons a _ ih => cases k; exacts [a, ih _]

theorem sum_sub {M : Submodule K (T → K)} {ι : Type} {l l' : List ι} {φ φ' : ι → T → K}
    (h : List.Forall₂ (fun i i' => (fun u => φ i u - φ' i' u) ∈ M) l l') :
    (fun u => (l.map (φ · u)).sum - (l'.map (φ' · u)).sum) ∈ M := by
  induction h with
  | nil => exact (show _ = (0 : T → K) from funext fun _ => sub_self _) ▸ M.zero_mem
  | cons a _ ih => convert mem_add a ih using 2; simp only [List.map_cons, List.sum_cons]; ring

theorem zipIdx_rel {ι : Type} {l l' : List ι} {n : ℕ} {r : ι × ℕ → ι × ℕ → Prop} (h : List.Forall₂ r (l.zipIdx n) (l'.zipIdx n)) :
    List.Forall₂ (fun y y' => r y y' ∧ y.2 = y'.2 ∧ y ∈ l.zipIdx n) (l.zipIdx n) (l'.zipIdx n) := by
  induction l generalizing l' n with
  | nil => cases l' <;> simp_all
  | cons a l ih =>
    cases l' with
    | nil => simp at h
    | cons a' l' =>
      rw [List.zipIdx_cons, List.zipIdx_cons] at h ⊢
      rw [List.forall₂_cons] at h ⊢
      exact ⟨⟨h.1, rfl, by simp⟩, (ih h.2).imp fun _ _ k => ⟨k.1, k.2.1, List.mem_cons_of_mem _ k.2.2⟩⟩

theorem with_mem {ι : Type} {l l' : List ι} {r : ι → ι → Prop} (h : List.Forall₂ r l l') : List.Forall₂ (fun y y' => r y y' ∧ y ∈ l) l l' := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨a, by simp⟩ (ih.imp fun _ _ k => ⟨k.1, List.mem_cons_of_mem _ k.2⟩)
theorem start_less {M : Submodule K (T → K)} {x x' : Claim η K} (ω : ℕ → K) {v v' : T → η × (ℕ → K)} (x₀ : T → K)
    (hp : List.Forall₂ (fun z z' => z.1 = z'.1 ∧ (fun u => z.2.1 (v u) - z'.2.1 (v' u)) ∈ M ∧ (fun u => z.2.2 (v u) - z'.2.2 (v' u)) ∈ M)
      x.products x'.products)
    (ha : List.Forall₂ (fun y y' => y.2 = y'.2 ∧ (fun u => y.1.rest (v u) - y'.1.rest (v' u)) ∈ M) x.all x'.all) :
    Inside M fun u => less (x.start ω (v u) (x₀ u)) (x'.start ω (v' u) (x₀ u)) := by
  simp only [Inside, less, Claim.start, Pi.sub_apply]
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · simpa only [List.map_cons, List.map_nil] using getD_sub (φ := fun z u => ω z.1 * z.2.1 (v u)) (φ' := fun z u => ω z.1 * z.2.1 (v' u))
      (hp.imp fun z z' w => by simpa only [← w.1, mul_sub] using mem_mul (ω z.1) w.2.1) [x₀] k
  · simpa only [List.map_nil, List.append_nil] using getD_sub (hp.imp fun z z' w => w.2.2) [] k
  · have := mem_neg (sum_sub (φ := fun y u => ω y.2 * y.1.rest (v u)) (φ' := fun y u => ω y.2 * y.1.rest (v' u))
      (ha.imp fun y y' w => by simpa only [← w.1, mul_sub] using mem_mul (ω y.2) w.2))
    convert this using 2
    ring
end Spaces

variable {G : Checks} {S S' : G.Statement} {t t' : G.Talk} {c : G.Rg}

theorem folded_affine (ok : G.Ok) (s : Straight S) (n : ℕ) : Inside (affine (G.forms c) Mask) fun h => folded S t c h n := by
  induction n with
  | zero =>
    have p (z) (hz : z ∈ (S c).products) : Affine (G.forms c) z.2.1 ∧ Affine (G.forms c) z.2.2 := by
      obtain ⟨y, hy, -, hp⟩ := mem_products hz
      exact (s c y hy).1 _ hp
    refine ⟨fun k => getD_mem _ (fun z hz => mem_mul _ (affine_wires _ (ok c).1 (p z hz).1 _)) (l' := [fun h => h.2 .last])
      (fun _ h => List.mem_singleton.1 h ▸ affine_at _ _) k, fun k => ?_,
      mem_neg (mem_list _ fun y hy => mem_mul _ (affine_wires _ (ok c).1 (s c y hy).2 _))⟩
    simpa only [folded, Claim.start, List.map_nil, List.append_nil] using
      getD_mem _ (fun z hz => affine_wires (S c) (ok c).1 (p z hz).2 (said t c 0)) (l' := []) (by simp) k
  | succ n ih => exact ih.next (fun m => mem_add (affine_at _ _) (affine_const (ok c).1 _)) ..

theorem delta_affine (ok : G.Ok) (s : Straight S) : Affine (G.forms c) (delta S t c) := by
  have := folded_affine (t := t) (c := c) ok s (S c).blocks.length
  change (fun h => delta S t c h) ∈ affine (G.forms c) Mask
  unfold delta
  by_cases p : (S c).Plain
  · simp only [if_pos p]; exact mem_neg this.2.2
  · simp only [if_neg p]
    exact mem_add (mem_sub (mem_mul _ (this.2.1 0)) this.2.2) (mem_mul _ (mem_sub (this.1 0) (affine_const (ok c).1 _)))
end Form
open Form

theorem deltaForm : DeltaForm := fun G S S' t t' c ok s => by
  refine ⟨delta_affine ok s, fun hb hn ha hc hx => ?_⟩
  have at' (n : ℕ) : t[n]?.map (·.2 c) = t'[n]?.map (·.2 c) := by rw [← List.getElem?_map, hc, List.getElem?_map]
  have co (n : ℕ) : coin t' c n = coin t c n := by
    have := congrArg (fun o => (o.map (·.2)).getD 0) (at' n)
    simp only [Option.map_map] at this; exact this.symm
  have we : Checks.omega t' c = Checks.omega t c := funext fun p => by
    have := congrArg (fun o => (o.map fun y => y.1.1 (G.pair c p).1 * y.1.2 (G.pair c p).2).getD 0) (at' 0)
    simp only [Option.map_map] at this; exact this.symm
  have de : depth S' = depth S := by simp only [depth, hb]
  have ha := zipIdx_rel ha
  have pr : List.Forall₂ (fun z z' => z.1 = z'.1 ∧ (Alike z.2.1 z'.2.1 ∧ Alike z.2.2 z'.2.2) ∧ Affine (G.forms c) z.2.1 ∧
      Affine (G.forms c) z.2.2) (S c).products (S' c).products :=
    List.rel_flatMap ha fun y y' k => List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      ((with_mem k.1.1).imp fun _ _ w => ⟨k.2.1, w.1, (s c y k.2.2).1 _ w.2⟩))
  have main (n : ℕ) : Inside (constant _ _) fun h => less (folded S t c h n) (folded S' t' c h n) := by
    induction n with
    | zero =>
      simp only [folded, we]
      exact start_less _ _ (pr.imp fun z z' w => ⟨w.1, alike_wires _ hn w.2.2.1 w.2.1.1 _ _, alike_wires _ hn w.2.2.2 w.2.1.2 _ _⟩)
        (ha.imp fun y y' w => ⟨w.2.1, alike_wires _ hn (s c y w.2.2).2 w.1.2 _ _⟩)
    | succ n ih =>
      simp only [folded, ← hb, co, next_less]
      exact ih.next (fun m => ⟨said t c (n + 1) m - said t' c (n + 1) m, fun u => by simp⟩) ..
  obtain ⟨⟨x, hX⟩, ⟨y, hY⟩, z, hZ⟩ : _ ∧ _ ∧ _ := ⟨(main (S c).blocks.length).1 0, (main (S c).blocks.length).2.1 0,
    (main (S c).blocks.length).2.2⟩
  have pl : (S' c).Plain ↔ (S c).Plain := by
    simp only [Claim.Plain, ← List.length_eq_zero_iff, pr.length_eq]
  simp only [less, Pi.sub_apply, sub_eq_iff_eq_add] at hX hY hZ
  by_cases p : (S c).Plain
  · exact ⟨-z, fun u => by simp only [delta, pl, if_pos p, ← hb, hZ]; ring⟩
  · exact ⟨said t c (depth S + 1) 0 * y - z + coin t c (depth S + 1) * x, fun u => by
      simp only [delta, pl, if_neg p, ← hb, de, ← hx, co, hX, hY, hZ]; ring⟩

end RobustTools.Proof
