import Refine.Gyre.Proof.Basic
import Refine.Mldsa.Proof.Ntt
import Rust.Gyre.Funs.Circuit
import Gyre.Circuit.Proof.Base
/-! # Flat vectors as rows of 256 words, and the product with the matrix -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth matAct nth_lt)
open Mldsa (Poly AllRed vq rq fv)

/-- Coefficient `c` of a list of rows. -/
def cellOf (l : List Poly) (c : ℕ) : U32 := (l[c / 256]!).val[c % 256]!
theorem cellOf_pair (l : List Poly) (i j : ℕ) (hj : j < 256) : cellOf l (256 * i + j) = (l[i]!).val[j]! := by
  rw [cellOf, show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem cellOf_set {N : Usize} (a : Array Poly N) (i j : Usize) (x : U32) {c : ℕ} (hi : i.val = c / 256) (hj : j.val = c % 256)
    (hN : i.val < N.val) (k : ℕ) : cellOf (a.set i ((a.val[i.val]!).set j x)).val k = if k = c then x else cellOf a.val k := by
  unfold cellOf
  rw [Mldsa.set_get a i _ _ hN]
  by_cases e : k / 256 = i.val
  · rw [if_pos e, Mldsa.set_get _ j _ _ (by show j.val < 256; omega), e]
    exact if_congr (by omega) rfl rfl
  · rw [if_neg e, if_neg (by omega)]
/-- One write of a coefficient, as the code makes it. -/
theorem write_cell {N : Usize} {β : Type} (a : Array Poly N) (i j : Usize) (x : U32) {c : ℕ} (hi : i.val = c / 256)
    (hj : j.val = c % 256) (hN : i.val < N.val) (k : Array Poly N → Result β) {P : β → Prop}
    (h : ∀ a', (∀ m, cellOf a'.val m = if m = c then x else cellOf a.val m) → k a' ⦃ P ⦄) :
    (do let (r, back) ← Array.index_mut_usize a i
        let r1 ← Array.update r j x
        k (back r1)) ⦃ P ⦄ := by
  have : j.val < 256 := by omega
  step as ⟨r, back, er, eb⟩
  step as ⟨r1, e1⟩
  refine h _ fun m => ?_
  rw [eb, e1, er, ← getElem!_pos a.val i.val]
  exact cellOf_set a i j x hi hj hN m
theorem red_of_cells {l : List Poly} {n : ℕ} {f : ℕ → Fq} (hl : n ≤ l.length) (h : ∀ c < n * 256, Is (cellOf l c) (f c)) :
    AllRed l n ∧ Fips204.flat (vq l n) = fun c : Fin (n * 256) => f c := by
  refine ⟨⟨hl, fun i hi j hj => ?_⟩, funext fun c => ?_⟩
  · rw [← cellOf_pair l i j hj]; exact (h _ (by nlinarith)).1
  · show (vq l n)[c.divNat.val][c.modNat.val] = _
    rw [Mldsa.vq_getElem, rq, Vector.getElem_ofFn]
    exact (h c c.2).2
theorem cells_of_red {l : List Poly} {n : ℕ} {v : Vec n Fq} (h : AllRed l n) (e : Fips204.flat (vq l n) = v) (c : ℕ)
    (hc : c < n * 256) : Is (cellOf l c) (nth v c) := by
  refine ⟨h.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num)), ?_⟩
  rw [nth_lt v hc, ← e]
  show _ = (vq l n)[c / 256][c % 256]
  rw [Mldsa.vq_getElem, rq, Vector.getElem_ofFn]; rfl
theorem matrixOf_eq {a : mldsa.ring.Matrix} {A : Vector (Vector Fips204.Rq 5) 6} (h : Mldsa.IsMatrix a A) :
    matrixOf a = Fips204.toMat A := by
  refine congrArg Fips204.toMat (Vector.ext fun r hr => ?_)
  rw [Vector.getElem_ofFn]; exact (h.2.2.2.2 ⟨r, hr⟩).2
theorem app_flat (A : Vector (Vector Fips204.Rq 5) 6) (v : Vector Fips204.Rq 5) :
    Fips204.flat ((Fips204.matrixVectorNTT A (v.map Fips204.ntt)).map Fips204.intt) = (Fips204.toMat A).app (Fips204.flat v) := by
  rw [Fips204.applied]
  funext x
  refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j x.modNat) ?_
  exact (Fips204.intt_get _).symm
theorem each_ends {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons a l ih =>
    unfold zeroize.each
    exact spec_bind (h a) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_row {N : Usize} (a : Array U32 N) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ :=
  spec_bind (each_ends _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
theorem wipe_rows {N : Usize} (a : Array Poly N) : Array.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ :=
  spec_bind (each_ends _ wipe_row _) fun _ _ => (spec_ok _).2 trivial
theorem N1_val : circuit.N1.val = 1280 := by unfold circuit.N1; rfl
theorem N2_val : circuit.N2.val = 1536 := by unfold circuit.N2; rfl

theorem apply_spec {a : mldsa.ring.Matrix} {v : Slice U32} {f : ℕ → Fq} (ha : Shaped a) (hv : Reads v.val 1280 f) :
    circuit.apply a v ⦃ r => Has r.val 1536 (nth (matAct (matrixOf a) fun c => f c)) ⦄ := by
  obtain ⟨A, hA⟩ := ha
  have h1 := N1_val; have h2 := N2_val
  unfold circuit.apply circuit.apply_loop0 circuit.apply_loop1
  refine spec_bind (index_loop _ (fun k (x : Array Poly 5#usize) => ∀ c < k, Is (cellOf x.val c) (f c))
    (fun x => ∀ c < 5 * 256, Is (cellOf x.val c) (f c)) _ _ _ (by simp) (by simp) ?_ ?_) fun x hx => ?_
  · intro c it it' x hc e h
    simp only [circuit.apply_loop0.body, e, bind_tc_ok]
    refine spec_bind (read_slice hv rfl (by omega)) fun y hy => ?_
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    refine write_cell x i j y ei ej (by show i.val < 5; omega) (fun a => ok (cont (it', a))) fun x' hx' => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun m hm => ?_⟩
    rw [hx']; split_ifs with c'
    exacts [c' ▸ hy, h m (by omega)]
  · intro it it' x e h
    simp only [circuit.apply_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => h c (by omega)⟩
  obtain ⟨hr, hf⟩ := red_of_cells (n := 5) (by simp) hx
  step as ⟨s, es⟩
  step as ⟨s1, back, e1, eb⟩
  refine spec_bind (Mldsa.times_spec a A s s1 hA (by rw [es]; simpa using hr) (by rw [e1]; simp)) fun s2 ⟨r1, r2, r3⟩ => ?_
  have hl : s2.val.length = 6 := by rw [r3.1, e1]; simp
  have ev : (back s2).val = s2.val := by rw [eb]; simp [Array.from_slice, hl]
  have hc := cells_of_red r1 (v := matAct (matrixOf a) fun c => f c) (by
    have e0 : s.val = x.val := by rw [es]; simp
    rw [matrixOf_eq hA, Gyre.Circuit.matAct_eq, ← hf, ← e0]
    exact (congrArg Fips204.flat r2).trans (app_flat A _))
  step as ⟨o, eo⟩
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U32) => Has o.val k (nth (matAct (matrixOf a) fun c => f c)))
    (fun o => Has o.val 1536 (nth (matAct (matrixOf a) fun c => f c))) _ _ _ (by simp) (eo ▸ has_nil) ?_ ?_) fun o ho => ?_
  · intro c it it' o hc' e h
    simp only [circuit.apply_loop1.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    refine spec_bind (Mldsa.read_spec _ i (by show i.val < 6; omega)) fun r er =>
      spec_bind (Mldsa.read_spec _ j (by show j.val < 256; omega)) fun y ey => ?_
    have hy : Is y (nth (matAct (matrixOf a) fun c => f c) c.val) := by
      rw [ey, er, ev, ei, ej]; exact hc _ (by omega)
    exact spec_bind (push_has h hy (by omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · intro it it' o e h
    simp only [circuit.apply_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2 ▸ h⟩
  exact spec_bind (wipe_rows x) fun _ _ => spec_bind (wipe_rows _) fun _ _ => (spec_ok _).2 ho
end Refine.Gyre
