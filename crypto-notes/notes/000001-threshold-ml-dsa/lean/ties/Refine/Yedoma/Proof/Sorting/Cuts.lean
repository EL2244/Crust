import Refine.Yedoma.Statement.Sorting
import Refine.Yedoma.Proof.Adders.Add
import Refine.Yedoma.Proof.Adders.Tables
import ExactSeeds.Proof.Sorting
/-! # Runs of a vector, and vectors end to end -/
noncomputable section
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std yedoma
open _root_.ExactSeeds.Sorter (Row)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u : V.World} {n L : ℕ}

/-- The values of a list of members in lane x, and zero past its end. -/
def row (V : Reading σ W S) (l : List (Member W)) (x : ℕ) : Row := fun k => V.value l[k]! x

/-- A claim that may use the cap on the lanes of a vector that exists. -/
theorem small (hC : Units G V L) {α : Type} {w : W} {N k : ℕ} {x : Does σ α} {p : α → V.World → Prop} (h : V.Has u w N)
    (g : N < lanes → V.Gives k u x p) : V.Gives k u x p := fun s hs hr => g (hC.count s u w N hs h).2.1 s hs hr

theorem cut_holds (hC : Units G V L) {w : W} {N i len : ℕ} (h : V.Has u w N) (hi : (i + 1) * len ≤ N) :
    V.Gives 1 u (G.cut w i len) fun a u' => V.Fits u' len [a] ∧ V.Each u' len fun x => V.value a x = V.val w (i * len + x) := by
  refine small hC h fun hN => ?_
  have e : i * len + len ≤ N := by rwa [Nat.succ_mul] at hi
  refine hC.map ((hC.concat u [(w, i * len, len)] (by simp [lanes]) (by simp; omega) (by simpa using ⟨N, h, e⟩)).imp ?_)
  rintro a u' - ⟨h1, h2⟩
  refine ⟨by simpa using h1, fun ag x hx => ?_⟩
  simpa [joined, hx] using h2 ag x (by simpa using hx)

theorem cuts_holds (hC : Units G V L) {w : W} {N k len : ℕ} (h : V.Has u w N) (hk : k * len ≤ N) :
    V.Gives k u (G.cuts w k len) fun r u' => r.length = k ∧ V.Fits u' len r ∧
      V.Each u' len fun x => ∀ i < k, row V r x i = V.val w (i * len + x) := by
  have := hC.mapM (u := u) (k := 1) (g := (G.cut w · len)) (l := List.range k)
    (fun i a u' => V.Fits u' len [a] ∧ V.Each u' len fun x => V.value a x = V.val w (i * len + x))
    (fun _ _ _ _ _ l x => ⟨l.fits x.1, l.each x.2⟩) fun i hi u' l => by
      have hi : i < k := by simpa using hi
      simpa using cut_holds hC (l.has h) ((Nat.mul_le_mul_right _ hi).trans hk)
  simp only [List.length_range, mul_one] at this
  refine this.imp fun r u' _ ⟨h1, h2⟩ => ⟨h1, fun w hw => ?_, fun ag x hx i hi => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hw
    exact (h2 i hi).1 w (by simp [e])
  · have := (h2 i (by omega)).2 ag x hx
    simpa [row, show i < r.length by omega] using this

theorem joined_even {R : Type} [CommRing R] (v : W → ℕ → R) (ws : List W) {len i x : ℕ} (hi : i < ws.length) (hx : x < len) :
    joined v (ws.map (·, 0, len)) (i * len + x) = v ws[i] x := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [joined, hx]
    | succ i =>
      have : ¬ (i + 1) * len + x < len := by rw [Nat.succ_mul]; omega
      have e : (i + 1) * len + x - len = i * len + x := by rw [Nat.succ_mul]; omega
      simp only [List.map_cons, joined, this, if_false, e, List.getElem_cons_succ]
      exact ih _

theorem join_holds (hC : Units G V L) {l : List (Member W)} {len : ℕ} (h : V.Fits u len l) (hl : l.length < lanes) (hn : len < lanes)
    (hs : l.length * len < lanes) :
    V.Gives (2 * l.length + 1) u (G.join l len) fun w u' => V.Has u' w (l.length * len) ∧
      (V.Agrees u' → ∀ i < l.length, ∀ x < len, V.val w (i * len + x) = row V l x i) := by
  refine hC.bind (wires_holds hC hn h) (by omega) ?_
  rintro ws u' - ⟨h1, h2⟩
  have e : ((ws.map (·, 0, len)).map (·.2.2)).sum = l.length * len := by simp [Function.comp_def, h1]
  refine ((hC.concat u' (ws.map (·, 0, len)) (by simpa [h1] using hl) (by rwa [e]) ?_).more (by omega)).imp ?_
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨len, (h2 i hi).1, by simp⟩
  · rintro w u'' la ⟨h3, h4⟩
    rw [e] at h3 h4
    refine ⟨h3, fun ag i hi x hx => ?_⟩
    have : i * len + x < l.length * len := by
      have := Nat.mul_le_mul_right len (show i + 1 ≤ l.length from hi)
      rw [Nat.succ_mul] at this; omega
    rw [h4 ag _ this, joined_even _ _ (by omega) hx]
    exact (h2 i (by omega)).2 (la.agrees ag) x hx
end Refine.Yedoma.Proof.Sorting
