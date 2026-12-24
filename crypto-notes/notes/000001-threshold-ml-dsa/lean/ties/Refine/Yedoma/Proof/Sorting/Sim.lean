import Refine.Yedoma.Proof.Sorting.Cuts
import Refine.Yedoma.Proof.Sorting.Pure
/-! # Steps on lists of members give the functions on lists of bits -/
noncomputable section
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std yedoma
open _root_.ExactSeeds.Sorter (Row Bit)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n L : ℕ}

/-- The values of a list of members in lane x. -/
def vals (V : Reading σ W S) (l : List (Member W)) (x : ℕ) : List Bit := l.map (V.value · x)
@[simp] theorem vals_length (l : List (Member W)) (x : ℕ) : (vals V l x).length = l.length := by simp [vals]
@[simp] theorem vals_nil (x : ℕ) : vals V [] x = [] := rfl
@[simp] theorem vals_cons (a) (l : List (Member W)) (x : ℕ) : vals V (a :: l) x = V.value a x :: vals V l x := rfl
@[simp] theorem vals_append (l m : List (Member W)) (x : ℕ) : vals V (l ++ m) x = vals V l x ++ vals V m x := by simp [vals]
theorem vals_set (l : List (Member W)) (k a x) : vals V (l.set k a) x = (vals V l x).set k (V.value a x) := by simp [vals, List.map_set]
theorem vals_tail (l : List (Member W)) (x) : vals V l.tail x = (vals V l x).tail := by simp [vals]
theorem vals_drop (l : List (Member W)) (k x) : vals V (l.drop k) x = (vals V l x).drop k := by simp [vals]
theorem vals_take (l : List (Member W)) (k x) : vals V (l.take k) x = (vals V l x).take k := by simp [vals]
theorem value_get (l : List (Member W)) (k x) : V.value l[k]! x = (vals V l x).getD k 0 := by
  by_cases h : k < l.length <;> simp [vals, h, default]
theorem row_eq (l : List (Member W)) (x k) : row V l x k = (vals V l x).getD k 0 := value_get l k x
theorem fits_set {l : List (Member W)} {k a} (h : V.Fits u n l) (ha : V.Fits u n [a]) : V.Fits u n (l.set k a) := fun w hw => by
  rcases List.mem_or_eq_of_mem_set hw with h' | h'
  exacts [h w h', ha w (by simp [h'])]

/-- At a price of at most k, x gives a member, or a list of len members, on n lanes with the values f. -/
def One (k : ℕ) (u : V.World) (n : ℕ) (x : Does σ (Member W)) (f : ℕ → Bit) : Prop :=
  V.Gives k u x fun a u' => V.Fits u' n [a] ∧ V.Each u' n fun l => V.value a l = f l
def Holds (u : V.World) (n : ℕ) (r : List (Member W)) (len : ℕ) (f : ℕ → List Bit) : Prop :=
  r.length = len ∧ V.Fits u n r ∧ V.Each u n fun l => vals V r l = f l
def Many (k : ℕ) (u : V.World) (n : ℕ) (x : Does σ (List (Member W))) (len : ℕ) (f : ℕ → List Bit) : Prop :=
  V.Gives k u x fun r u' => Holds u' n r len f

theorem sum_one (hC : Units G V L) {l : List (Member W)} (h : V.Fits u n l) : One l.length u n (G.sum l) fun x => (vals V l x).sum :=
  (sum_holds hC h).mono (by omega) fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, rfl⟩
theorem sum2 (hC : Units G V L) {a b : Member W} (ha : V.Fits u n [a]) (hb : V.Fits u n [b]) : One 2 u n (G.sum [a, b]) fun x => V.value a x + V.value b x :=
  (sum_one hC (Reading.fits_cons.2 ⟨ha, hb⟩)).imp fun _ _ _ h => ⟨h.1, h.2.mono fun _ _ e => by simpa using e⟩
theorem no_one (hC : Units G V L) {a : Member W} (h : V.Fits u n [a]) : One 2 u n (G.no a) fun x => 1 + V.value a x :=
  (no_holds hC h).mono (by omega) fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, rfl⟩
theorem mul_one' (hC : Units G V n) {a b : Member W} (ha : V.Fits u n [a]) (hb : V.Fits u n [b]) :
    One 34 u n (G.mul a b) fun x => V.value a x * V.value b x :=
  (mul_holds hC ha hb).imp fun _ _ _ h => ⟨h.1, h.2.1⟩
theorem every_one (hC : Units G V n) {l : List (Member W)} (h : V.Fits u n l) : One (34 * l.length) u n (G.every l) fun x => (vals V l x).prod :=
  (every_holds hC h).imp fun _ _ _ h => ⟨h.1, h.2.1⟩
theorem place_one (hC : Units G V n) {l : List (Member W)} {p : List (Member W × Member W)} (h : V.Fits u n l) (hp : p.length < 256)
    (h1 : ∀ y ∈ p, V.Fits u n [y.1] ∧ V.Fits u n [y.2]) : One (l.length + 16 * p.length + 18) u n (G.place p l)
      fun x => (p.map fun y => V.value y.1 x * V.value y.2 x).sum + (vals V l x).sum :=
  (place_holds hC hp
    (fun w hw => by obtain ⟨y, hy, e⟩ := List.mem_map.1 hw; exact (h1 y hy).1 w (by simp [e]))
    (fun w hw => by obtain ⟨y, hy, e⟩ := List.mem_map.1 hw; exact (h1 y hy).2 w (by simp [e])) h).imp fun _ _ _ h => ⟨h.1, h.2.1⟩

/-- A fold on a state that abs reads in each lane follows the fold of g there. -/
theorem fold_sim (hC : Units G V L) {α β γ : Type} {f : α → γ → Does σ α} (abs : α → ℕ → β) (ok : ℕ → α → V.World → Prop) (g : ℕ → β → γ → β)
    {l : List γ} {a : α} {k : ℕ} (h0 : ok 0 a u)
    (hs : ∀ i (h : i < l.length) a u', V.Later (i * k) [] u u' → ok i a u' → V.Gives k u' (f a l[i]) fun b u'' =>
      ok (i + 1) b u'' ∧ V.Each u'' n fun x => abs b x = g x (abs a x) l[i]) :
    V.Gives (l.length * k) u (l.foldlM f a) fun b u' => ok l.length b u' ∧ V.Each u' n fun x => abs b x = l.foldl (g x) (abs a x) := by
  refine (hC.foldlM (fun i b u' => ok i b u' ∧ V.Each u' n fun x => abs b x = (l.take i).foldl (g x) (abs a x))
    ⟨h0, fun _ _ _ => rfl⟩ ?_).imp fun b u' _ h => by simpa using h
  rintro i h b u' la ⟨h1, h2⟩
  refine (hs i h b u' la h1).imp fun c u'' la' ⟨h3, h4⟩ => ⟨h3, (h4.and (la'.each h2)).mono fun x _ ⟨e1, e2⟩ => ?_⟩
  rw [e1, e2, List.take_succ_eq_append_getElem h, List.foldl_append]; rfl

theorem map_sim (hC : Units G V L) {γ : Type} {g : γ → Does σ (Member W)} (f : γ → ℕ → Bit) {l : List γ} {k : ℕ}
    (hs : ∀ c ∈ l, ∀ u' j, V.Later j [] u u' → One k u' n (g c) (f c)) :
    Many (l.length * k) u n (l.mapM g) l.length fun x => l.map (f · x) := by
  refine (hC.mapM (fun i a u' => V.Fits u' n [a] ∧ V.Each u' n fun x => ∀ h : i < l.length, V.value a x = f l[i] x)
    (fun _ _ _ _ _ l x => ⟨l.fits x.1, l.each x.2⟩) fun i hi u' la =>
      (hs _ (List.getElem_mem hi) u' _ la).imp fun _ _ _ h => ⟨h.1, h.2.mono fun _ _ e _ => e⟩).imp ?_
  refine fun r u' _ ⟨h1, h2⟩ => ⟨h1, fun w hw => ?_, fun ag x hx => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hw
    exact (h2 i hi).1 w (by simp [e])
  · refine List.ext_getElem (by simp [h1]) fun i a b => ?_
    simpa [vals] using (h2 i (by simpa using a)).2 ag x hx (by simpa using b)

theorem lower_many (hC : Units G V L) {l : List (Member W)} (h : V.Fits u n l) (step : ℕ) :
    Many (2 * l.length) u n (G.lowerBy l step) l.length fun x => lowerP (vals V l x) step := by
  refine ((fold_sim hC (n := n) (k := 2) (vals V) (fun _ a u' => a.length = l.length ∧ V.Fits u' n a)
    (fun _ l k => if k &&& step = 0 then l.set k (l.getD k 0 + l.getD (k + step) 0) else l) ⟨rfl, h⟩ ?_).more
    (by simp; omega)).imp fun r u' _ h => ⟨h.1.1, h.1.2, by simpa [lowerP] using h.2⟩
  rintro i hi a u' - ⟨h1, h2⟩
  split
  · refine hC.map ((sum2 hC (h2.get _) (h2.get _)).imp fun b u'' la h => ⟨⟨by simp [h1], fits_set (la.fits h2) h.1⟩, ?_⟩)
    exact h.2.mono fun x _ e => by simp only [vals_set, e, value_get]
  · exact hC.pure ⟨⟨h1, h2⟩, fun _ _ _ => rfl⟩

theorem hot_many (hC : Units G V L) {l : List (Member W)} (h : V.Fits u n l) (hl : l.length ≤ 16) :
    Many (8 * l.length) u n (G.hot l) l.length fun x => hotP (vals V l x) := by
  have : Nat.clog 2 l.length ≤ 4 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by simpa using hl)
  refine ((fold_sim hC (n := n) (k := 2 * l.length) (vals V) (fun _ a u' => a.length = l.length ∧ V.Fits u' n a)
    (fun _ l i => lowerP l (2 ^ i)) ⟨rfl, h⟩ ?_).more (by simp; nlinarith)).imp
      fun r u' _ h => ⟨h.1.1, h.1.2, by simpa [hotP] using h.2⟩
  rintro i hi a u' - ⟨h1, h2⟩
  exact ((lower_many hC h2 _).more (by omega)).imp fun b u'' _ h => ⟨⟨h.1.trans h1, h.2.1⟩, h.2.2⟩

theorem more_many (hC : Units G V L) {l : List (Member W)} (h : V.Fits u n l) :
    Many (2 * l.length) u n (G.more l) (l.length - 1) fun x => moreP (vals V l x) := by
  refine ((fold_sim hC (n := n) (k := 2) (vals V) (fun _ a u' => a.length = l.length - 1 ∧ V.Fits u' n a)
    (fun _ out i => out.set (l.length - 2 - i) (out.getD (l.length - 2 - i) 0 + out.getD (l.length - 1 - i) 0))
    ⟨by simp, h.sub fun _ => List.mem_of_mem_tail⟩ ?_).more
    (by simp; omega)).imp fun r u' _ h => ⟨h.1.1, h.1.2, by simpa [moreP, vals_tail] using h.2⟩
  rintro i hi a u' - ⟨h1, h2⟩
  refine hC.map ((sum2 hC (h2.get _) (h2.get _)).imp fun b u'' la h => ⟨⟨by simp [h1], fits_set (la.fits h2) h.1⟩, ?_⟩)
  exact h.2.mono fun x _ e => by simp only [vals_set, e, value_get]

theorem both_many (hC : Units G V n) {a b : List (Member W)} (ha : V.Fits u n a) (hb : V.Fits u n b) (hl : a.length < 256) :
    Many ((a.length + b.length) * (16 * a.length + 18)) u n (G.both a b) (a.length + b.length - 1) fun x => bothP (vals V a x) (vals V b x) := by
  refine ((map_sim hC (n := n) (k := 16 * a.length + 18) (l := List.range (a.length + b.length - 1)) (fun s x =>
    (((List.range a.length).filter fun i => i ≤ s ∧ s - i < b.length).map fun i =>
      (vals V a x).getD i 0 * (vals V b x).getD (s - i) 0).sum) fun s _ u' j la => ?_).more
      (Nat.mul_le_mul_right _ (by simp))).imp fun r u' _ h => ⟨by simpa using h.1, h.2.1, by simpa [bothP] using h.2.2⟩
  have hl' : ((List.range a.length).filter fun i => i ≤ s ∧ s - i < b.length).length ≤ a.length := by
    simpa using List.length_filter_le _ (List.range a.length)
  refine ((place_one hC (l := []) (by simp) (by simp only [List.length_map]; omega) ?_).more
    (by simp only [List.length_map, List.length_nil]; omega)).imp fun _ _ _ h => ⟨h.1, h.2.mono fun x _ e => ?_⟩
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨(la.fits ha).get _, (la.fits hb).get _⟩
  · simp only [e, List.map_map, Function.comp_def, value_get, vals_nil, List.sum_nil, add_zero]

theorem inner_one (hC : Units G V n) {a b : List (Member W)} (ha : V.Fits u n a) (hb : V.Fits u n b) (hl : a.length < 256) :
    One (16 * a.length + 18) u n (G.inner a b) fun x => innerP (vals V a x) (vals V b x) := by
  refine ((place_one hC (l := []) (p := a.zip b) (by simp) (by simp; omega) fun y hy => ?_).more
    (by simp)).imp fun _ _ _ h => ⟨h.1, h.2.mono fun x _ e => ?_⟩
  · exact ⟨ha.one (List.of_mem_zip hy).1, hb.one (List.of_mem_zip hy).2⟩
  · simpa [innerP, vals, List.zip_map, Function.comp_def] using e

theorem fill_many (hC : Units G V L) {l : List (Member W)} {ν : Member W} (h : V.Fits u n l) (hν : V.Fits u n [ν]) :
    Many l.length u n (G.fill ν l) l.length fun x => fillP (V.value ν x) (vals V l x) := by
  refine hC.map (((sum_one hC (fits_set (k := 0) h hν)).more (by simp)).imp fun b u' la e =>
    ⟨by simp, fits_set (la.fits h) e.1, e.2.mono fun x _ e => ?_⟩)
  simp only [vals_set, e, fillP]

theorem gaps_many (hC : Units G V L) {a b : List (Member W)} (ha : V.Fits u n a) (hb : V.Fits u n b) :
    Many (a.length * 2) u n (G.gaps a b) a.length fun x => gapsP (vals V a x) (vals V b x) := by
  refine ((map_sim hC (n := n) (k := 2) (l := List.range a.length) (fun r x => (vals V a x).getD r 0 + (vals V b x).getD r 0)
    fun r _ u' j la => ?_).more (by simp)).imp fun r u' _ h => ⟨by simpa using h.1, h.2.1, by simpa [gapsP] using h.2.2⟩
  split
  · exact (sum2 hC ((la.fits ha).get _) ((la.fits hb).get _)).imp fun _ _ _ h =>
      ⟨h.1, h.2.mono fun x _ e => by simp only [e, value_get]⟩
  · next c => exact hC.pure ⟨(la.fits ha).get _, fun _ x _ => by
      simp only [value_get, List.getD_eq_default (vals V b x) 0 (n := r) (by simpa using c), add_zero]⟩
end Refine.Yedoma.Proof.Sorting
