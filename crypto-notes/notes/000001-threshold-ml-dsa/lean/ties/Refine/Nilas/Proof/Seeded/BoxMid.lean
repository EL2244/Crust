import Refine.Nilas.Proof.Seeded.BoxLayers
/-! # From the first step's late world to the second step's early world -/
noncomputable section
namespace Refine.Nilas.Seeded.Mid
open Aeneas Aeneas.Std Result Common Common.Hop Rust nilas Classical Function Refine.Nilas.Code
open Rime.Keygen.Shown (any tableHost tabled)
open scoped ENNReal

/-! ## Hedges in bytes -/
theorem hedgeOf_patch (D : Fresh) (n : Dig) : hedgeOf (patch D n) = n := by
  funext j; simp only [hedgeOf, patch]; rw [dif_pos ⟨by omega, by omega⟩]; congr 1; ext; simp
theorem patch_patch (D : Fresh) (n m : Dig) : patch (patch D n) m = patch D m := by
  funext j; simp only [patch]; split_ifs <;> rfl
/-- The bytes outside the hedge. -/
abbrev Rest := {j : Fin 270448 // ¬ (48 ≤ j.val ∧ j.val < 112)} → Fin 256
def cut : Fresh ≃ Rest × Dig where
  toFun D := (fun j => D j.1, hedgeOf D)
  invFun p := fun j => if h : 48 ≤ j.val ∧ j.val < 112 then p.2 ⟨j.val - 48, by omega⟩ else p.1 ⟨j, h⟩
  left_inv D := by
    funext j; simp only [hedgeOf]; split_ifs with h
    · exact congrArg D (Fin.ext (by simp; omega))
    · rfl
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact dif_neg j.2
    · simp only [hedgeOf]; rw [dif_pos ⟨by omega, by omega⟩]; exact congrArg p.2 (Fin.ext (by simp))
theorem patch_cut (D : Fresh) (n : Dig) : patch D n = cut.symm ((cut D).1, n) := by
  funext j; simp only [patch, cut, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
/-- Bytes with a new uniform hedge are uniform. -/
theorem patch_law : ((unif Fresh).bind fun b => (unif Dig).map (patch b)) = unif Fresh := by
  have e1 : (unif Fresh).map (fun b => (cut b).1) = unif Rest := by
    rw [show (fun b => (cut b).1) = Prod.fst ∘ cut from rfl, ← PMF.map_comp, unif_map_equiv, unif_prod]
    simp [PMF.map_bind, PMF.map_comp]
  calc ((unif Fresh).bind fun b => (unif Dig).map (patch b))
      = ((unif Fresh).map fun b => (cut b).1).bind fun o => (unif Dig).map fun n => cut.symm (o, n) := by
        rw [PMF.bind_map]; exact congrArg _ (funext fun b => congrArg (PMF.map · _) (funext fun n => patch_cut b n))
    _ = ((unif Rest).bind fun o => (unif Dig).map (o, ·)).map cut.symm := by
        rw [e1, PMF.map_bind]; exact congrArg _ (funext fun o => (PMF.map_comp ..).symm)
    _ = unif Fresh := by rw [← unif_prod, unif_map_equiv]
theorem fix_ofFn_append (n : Dig) (y : Bytes) : fix 64 (List.ofFn n ++ y) = n := by
  funext i; simp only [fix]
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem split_put (o : ℕ) (n : Dig) (r : Bytes) (h : o ≤ r.length) : split o (put o n r) = (n, r) := by
  have l : (r.take o).length = o := List.length_take_of_le h
  have l' : (r.take o ++ List.ofFn n).length = o + 64 := by simp [l]
  refine Prod.ext ?_ ?_
  · simp only [split, put]; rw [List.append_assoc, List.drop_left' l, fix_ofFn_append]
  · simp only [split, put]
    rw [List.drop_left' l', List.append_assoc, List.take_left' l, List.take_append_drop]
theorem long_put (o : ℕ) (n : Dig) (r : Bytes) (h : o ≤ r.length) : Long o (put o n r) := by
  simp only [Long, put, List.length_append, List.length_take, List.length_ofFn, List.length_drop]; omega
theorem split_inj {o : ℕ} {z z' : Bytes} (h : Long o z) (h' : Long o z') (e : split o z = split o z') : z = z' := by
  have back : ∀ z : Bytes, Long o z → put o (split o z).1 (split o z).2 = z := fun z h => by
    have l : (z.take o).length = o := List.length_take_of_le (by unfold Long at h; omega)
    have m : List.ofFn (fix 64 (z.drop o)) = (z.drop o).take 64 := by
      refine List.ext_getElem (by unfold Long at h; simp; omega) fun i h1 h2 => ?_
      rw [List.getElem_ofFn, List.getElem_take, fix, List.getD_eq_getElem]
    simp only [split, put]
    rw [List.take_left' l, List.drop_left' l, m, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [← back z h, e, back z' h']

/-! ## The desk -/
def places (d : Desk) : List (ℕ × Bytes) := d.shares.map fun x => (x.1, x.2.1)
theorem runAt_some {d : Desk} {h ℓ : ℕ} {r : Bytes} {D : Fresh} (e : d.runAt h r = some (ℓ, D)) : d.shares[ℓ]? = some (h, r, D) := by
  obtain ⟨⟨⟨h', r', D'⟩, j⟩, f, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  have c := List.find?_some f
  simp only [decide_eq_true_eq] at c
  obtain ⟨rfl, rfl⟩ := c
  simpa using List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some f)
theorem runAt_none {d : Desk} {h : ℕ} {r : Bytes} : d.runAt h r = none ↔ ∀ e ∈ d.shares, (e.1, e.2.1) ≠ (h, r) := by
  simp only [Desk.runAt, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, ne_eq, Prod.mk.injEq]
  refine ⟨fun c e he => ?_, fun c e he => c _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 he))⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  exact c (e, i) (List.mem_zipIdx_iff_getElem?.2 hi)
theorem runAt_add (d : Desk) (x : ℕ × Bytes × Fresh) (h : ℕ) (r : Bytes) : Desk.runAt { d with shares := d.shares ++ [x] } h r =
    (d.runAt h r).or (if x.1 = h ∧ x.2.1 = r then some (d.shares.length, x.2.2) else none) := by
  simp only [Desk.runAt, List.zipIdx_append, List.find?_append, Option.map_or]
  congr 1
  by_cases c : x.1 = h ∧ x.2.1 = r <;> simp [c]
theorem runAt_places {d e : Desk} (p : places d = places e) (h : ℕ) (r : Bytes) :
    (d.runAt h r).map (·.1) = (e.runAt h r).map (·.1) := by
  have one : ∀ (l : List (ℕ × Bytes × Fresh)) (k : ℕ), ((l.zipIdx k).find? fun e => e.1.1 = h ∧ e.1.2.1 = r).map (·.2) =
      (((l.map fun x => (x.1, x.2.1)).zipIdx k).find? fun e => e.1.1 = h ∧ e.1.2 = r).map (·.2) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons x l ih => intro k; by_cases c : x.1 = h ∧ x.2.1 = r <;> simp only [List.map_cons, List.zipIdx_cons, List.find?_cons, c, decide_true, decide_false, and_self, ih, Option.map_some]
  simp only [Desk.runAt, Option.map_map, comp_def, one]
  exact congrArg (fun l : List (ℕ × Bytes) => ((l.zipIdx 0).find? fun e => e.1.1 = h ∧ e.1.2 = r).map (·.2)) p
theorem places_get {d e : Desk} (p : places d = places e) (ℓ : ℕ) :
    (d.shares[ℓ]?).map (fun x => (x.1, x.2.1)) = (e.shares[ℓ]?).map fun x => (x.1, x.2.1) := by
  rw [← List.getElem?_map, ← List.getElem?_map]; exact congrArg (·[ℓ]?) p
theorem places_length {d e : Desk} (p : places d = places e) : d.shares.length = e.shares.length := by
  simpa [places] using congrArg List.length p
theorem places_at {d e : Desk} (p : places d = places e) (ℓ : ℕ) (P : ℕ → Prop) :
    (∃ x ∈ d.shares[ℓ]?, P x.1) ↔ ∃ x ∈ e.shares[ℓ]?, P x.1 := by
  have := places_get p ℓ
  rcases h1 : d.shares[ℓ]? with _ | x <;> rcases h2 : e.shares[ℓ]? with _ | y <;> rw [h1, h2] at this
  · cases this
  · cases this
  · have : x.1 = y.1 := (Prod.mk.inj (Option.some.inj (show some (x.1, x.2.1) = some (y.1, y.2.1) from this))).1
    simp [this]
theorem places_new {d e : Desk} (p : places d = places e) (u : ℕ × Bytes) :
    (∀ x ∈ d.shares, (x.1, x.2.1) ≠ u) ↔ ∀ x ∈ e.shares, (x.1, x.2.1) ≠ u := by
  have a : ∀ d : Desk, (∀ x ∈ d.shares, (x.1, x.2.1) ≠ u) ↔ u ∉ places d := fun d => by simp [places]
  rw [a, a, p]
theorem under_lt {d : Desk} {h ℓ : ℕ} (u : d.Under h ℓ) : ℓ < d.shares.length := by
  obtain ⟨x, hx, -⟩ := u; exact (List.getElem?_eq_some_iff.1 hx).1
theorem bytes_add (d : Desk) (x : ℕ × Bytes × Fresh) {ℓ : ℕ} (h : ℓ < d.shares.length) :
    Desk.bytes { d with shares := d.shares ++ [x] } ℓ = d.bytes ℓ := by
  simp only [Desk.bytes, List.getElem?_append_left h]
theorem bytes_new (d : Desk) (x : ℕ × Bytes × Fresh) : Desk.bytes { d with shares := d.shares ++ [x] } d.shares.length = x.2.2 := by
  simp [Desk.bytes]
theorem nameOf_eq {l : List (ℕ × Dig)} {g : ℕ → Dig} (h : ∀ x ∈ l, x.2 = g x.1) {ℓ : ℕ} (m : ℓ ∈ l.map (·.1)) : nameOf l ℓ = g ℓ := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  rcases f : l.find? (·.1 = x.1) with _ | y
  · simpa using List.find?_eq_none.1 f x hx
  · have c : y.1 = x.1 := by simpa using List.find?_some f
    rw [nameOf, f, ← c]; exact h y (List.mem_of_find?_eq_some f)

/-! ## Reads on lazy tables -/
section Reads
variable {Z Z' α α' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
def Off (T T' : Tab V) (c : Z) : Prop := ∀ z, z ≠ c → T' z = T z
theorem read_both {T : Tab V} {U : Tab V'} (c : Z) (c' : Z') (f : V c → V' c') (hT : U c' = (T c).map f) (hν : ν' c' = (ν c).map f)
    {k : V c → Prog Z V α} {k' : V' c' → Prog Z' V' α'} {G G'} (h : ∀ v T' U', Off T T' c → Off U U' c' → T' c = some v →
      U' c' = some (f v) → avg (lazyT ν (k v) T') G ≤ avg (lazyT ν' (k' (f v)) U') G') :
    avg (lazyT ν (.ask c k) T) G ≤ avg (lazyT ν' (.ask c' k') U) G' := by
  cases e : T c with
  | some v =>
    rw [e] at hT
    rw [lazyT_ask_some _ e, lazyT_ask_some _ hT]; exact h v T U (fun _ _ => rfl) (fun _ _ => rfl) e hT
  | none =>
    rw [e] at hT
    rw [lazyT_ask_none _ e, lazyT_ask_none _ hT, hν, PMF.bind_map, avg_bind, avg_bind]
    exact avg_le_avg fun v _ => h v _ _ (fun _ n => update_of_ne n ..) (fun _ n => update_of_ne n ..) (update_self ..) (update_self ..)
theorem read_right {U : Tab V'} (c' : Z') {k' : V' c' → Prog Z' V' α'} {a G'}
    (h : ∀ v U', Off U U' c' → a ≤ avg (lazyT ν' (k' v) U') G') : a ≤ avg (lazyT ν' (.ask c' k') U) G' := by
  cases e : U c' with
  | some v => rw [lazyT_ask_some _ e]; exact h v U fun _ _ => rfl
  | none =>
    rw [lazyT_ask_none _ e, avg_bind, ← Hop.avg_const (ν' c') a]
    exact avg_le_avg fun v _ => h v _ fun _ n => update_of_ne n ..
end Reads
end Refine.Nilas.Seeded.Mid
