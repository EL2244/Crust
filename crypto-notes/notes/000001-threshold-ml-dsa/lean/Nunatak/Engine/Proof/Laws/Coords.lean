import Nunatak.Engine.Proof.Laws.Fresh
import Nunatak.Engine.Proof.Facts.Claims
import Nunatak.Engine.Proof.Adder.Lies
/-! # What a corrupt signer reads in one coordinate is uniform

In one coordinate of either side, the corrupt signer reads the dealt halves (if it is the second signer) and the honest
signer's bits. With the top part of the hidden index uniform (on the nonce side, the top part of the hidden piece; on the
commitment side, the top bits that `η` masks) and the honest signer's halves uniform, what it reads is uniform, whatever it
sent (`Adder.Uniform`). -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Adder
open scoped ENNReal

/-- What the corrupt signer `i` reads in one coordinate of a shape `S`, when the honest signer's index there is `idx` and
its halves are `s`, the corrupt signer's index is `io` and its halves `so`, `r` are the bits of the index of piece `C`
plus one and `t` the corrupt signer's bits by place: for a corrupt second signer (`i = 1`) the dealer's halves and the
first signer's bits, for a corrupt first signer the second signer's bits. -/
def coordView (S : Shape) (i : Fin 2) (io : ℕ) (so : Nunatak.Adder.Seed S.n) (r t : ℕ → Bit) (idx : ℕ)
    (s : Nunatak.Adder.Seed S.n) : Reads S (decide (i = 1)) → Bit :=
  readView S (decide (i = 1)) (if i = 1 then Engine.Adder.dealt S idx io s so else 0,
    fun p => if S.w ≤ p ∧ p < S.n then Engine.Adder.sent S (if i = 1 then Engine.Adder.local₁ idx s
      else Engine.Adder.local₂ idx s (Engine.Adder.dealt S io idx so s)) r t p else 0)

theorem readView_not_two (S : Shape) (two : Bool) (h : ¬ two = true) (a a' : Slot S.n → Bit) (b : ℕ → Bit) :
    readView S two (a, b) = readView S two (a', b) := by
  funext q
  rcases q with ⟨l, hl⟩ | j
  · exact absurd hl.1 h
  · rfl

/-- **One coordinate is uniform** when the top part of the honest signer's index and its halves are uniform. -/
theorem coordView_unif (S : Shape) (hS : S.Ok) (hwb : S.w < S.b) (i : Fin 2) (io : ℕ) (so : Nunatak.Adder.Seed S.n)
    (r t : ℕ → Bit) {lo : ℕ} (hlo : lo < 2 ^ S.b) :
    (unif (Fin (2 ^ (S.n - S.b)) × Nunatak.Adder.Seed S.n)).map
      (fun x => coordView S i io so r t (lo + 2 ^ S.b * x.1.val) x.2) = unif (Reads S (decide (i = 1)) → Bit) := by
  have hU := Engine.Adder.uniform S lo r t hS hwb hlo
  rw [← freshView_unif S (decide (i = 1)) hS]
  have hswap : (fun x : Fin (2 ^ (S.n - S.b)) × Nunatak.Adder.Seed S.n =>
      coordView S i io so r t (lo + 2 ^ S.b * x.1.val) x.2) =
      (fun su : Nunatak.Adder.Seed S.n × Fin (2 ^ (S.n - S.b)) =>
        coordView S i io so r t (lo + 2 ^ S.b * su.2.val) su.1) ∘ Equiv.prodComm _ _ := rfl
  rw [hswap, ← PMF.map_comp, unif_map_equiv]
  by_cases hi : i = 1
  · subst hi
    have h1 := congrArg (PMF.map (readView S (decide ((1 : Fin 2) = 1)))) (hU.1 io so)
    rw [PMF.map_comp, PMF.map_comp] at h1
    refine Eq.trans ?_ h1
    congr 1
  · have h2 := congrArg (PMF.map (fun b => readView S (decide (i = 1)) (0, b))) (hU.2 io so)
    rw [PMF.map_comp, PMF.map_comp] at h2
    have e1 : (fun su : Nunatak.Adder.Seed S.n × Fin (2 ^ (S.n - S.b)) =>
        coordView S i io so r t (lo + 2 ^ S.b * su.2.val) su.1) =
        (fun b => readView S (decide (i = 1)) (0, b)) ∘ fun su => fun p => if S.w ≤ p ∧ p < S.n then
          Engine.Adder.sent S (Engine.Adder.local₂ (lo + 2 ^ S.b * su.2.val) su.1
            (Engine.Adder.dealt S io (lo + 2 ^ S.b * su.2.val) so su.1)) r t p else 0 := by
      funext su; simp only [coordView, if_neg hi, Function.comp_apply]
    have e2 : (fun ug => readView S (decide (i = 1)) (Engine.Adder.freshView S ug)) =
        (fun b => readView S (decide (i = 1)) (0, b)) ∘ fun ug => (Engine.Adder.freshView S ug).2 := by
      funext ug; exact readView_not_two S _ (by simpa using hi) _ _ _
    rw [e1, e2]; exact h2

/-- A corrupt signer reads the honest signer's index only through its bits below `n`. -/
theorem coordView_lowEq (hM : Facts.Mod) (S : Shape) (hS : S.Ok) (i : Fin 2) (io : ℕ)
    (so : Nunatak.Adder.Seed S.n) (r t : ℕ → Bit) {idx idx' : ℕ} (s : Nunatak.Adder.Seed S.n)
    (h : Facts.LowEq S.n idx idx') : coordView S i io so r t idx s = coordView S i io so r t idx' s := by
  have hio : Facts.LowEq S.n io io := fun _ _ => rfl
  have hd₂ : Engine.Adder.dealt S idx io s so = Engine.Adder.dealt S idx' io s so := hM.1 S idx idx' io io s so hS h hio
  have hd₁ : Engine.Adder.dealt S io idx so s = Engine.Adder.dealt S io idx' so s := hM.1 S io io idx idx' so s hS hio h
  have hL : ∀ L L' : Local S.n, Facts.LocalLowEq L L' → ∀ p, p < S.n →
      Engine.Adder.sent S L r t p = Engine.Adder.sent S L' r t p :=
    fun L L' hL p hp => ((hM.2.1 S L L' hS hL).2.2.2 r r 0 t p hp fun _ _ => rfl).2
  unfold coordView
  congr 2
  · split_ifs <;> simp only [hd₂]
  · funext p
    split_ifs with hp hi <;> try rfl
    · exact hL (Engine.Adder.local₁ idx s) (Engine.Adder.local₁ idx' s) ⟨fun j hj => h j hj, rfl, rfl⟩ p hp.2
    · refine hL (Engine.Adder.local₂ idx s (Engine.Adder.dealt S io idx so s))
        (Engine.Adder.local₂ idx' s (Engine.Adder.dealt S io idx' so s)) ⟨fun j hj => h j hj, ?_, rfl⟩ p hp.2
      funext l; cases l <;> simp [Engine.Adder.local₂, hd₁]
end Nunatak.Engine.Laws
