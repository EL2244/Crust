import Meta.Num
import Sylvanite.Proof.Impl.ProtoDefs
/-! Counting loops, and lists that grow by one entry per step. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params

/-- A loop that counts from 0 to `n`. -/
theorem count_loop {σ : Type} (body : σ × Usize → Result (ControlFlow (σ × Usize) σ)) (n : ℕ)
    (I : ℕ → σ → Prop) (s0 : σ) (h0 : I 0 s0)
    (step : ∀ s (i : Usize), i.val < n → I i.val s → body (s, i) ⦃ r => ∃ s' i',
      r = .cont (s', i') ∧ i'.val = i.val + 1 ∧ I (i.val + 1) s' ⦄)
    (stop : ∀ s (i : Usize), n ≤ i.val → body (s, i) = .ok (.done s)) :
    loop body (s0, 0#usize) ⦃ r => I n r ⦄ := by
  apply loop.spec_decr_nat (fun p : σ × Usize => n - p.2.val) (fun p => p.2.val ≤ n ∧ I p.2.val p.1)
  · rintro ⟨s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    by_cases c : i.val < n
    · apply WP.spec_mono (step s i c h2)
      rintro r ⟨s', i', rfl, e, h⟩
      exact ⟨⟨by dsimp only; omega, by dsimp only; rw [e]; exact h⟩, by dsimp only; omega⟩
    · rw [stop s i (by omega)]
      obtain rfl : n = i.val := by omega
      simpa only [WP.spec_ok] using h2
  · exact ⟨by simp, h0⟩

variable {L : Usize} {p n : ℕ}

/-- The first `i` entries of `f`. -/
def FpsTo (p : ℕ) {n : ℕ} (f : Fin n → ZMod p) (i : ℕ) (v : List (fp.Fp L)) : Prop :=
  v.length = i ∧ ∀ (j : Fin n) (h : j.val < v.length), Fp.Rep p v[j.val] (f j)

theorem FpsTo.nil (f : Fin n → ZMod p) : FpsTo (L := L) p f 0 [] := ⟨rfl, fun _ h => by simp at h⟩

theorem FpsTo.snoc {f : Fin n → ZMod p} {i : ℕ} {v : List (fp.Fp L)} (h : FpsTo p f i v) (hi : i < n)
    {a : fp.Fp L} (ha : Fp.Rep p a (f ⟨i, hi⟩)) : FpsTo p f (i + 1) (v ++ [a]) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun j hj => ?_⟩
  by_cases c : j.val < v.length
  · rw [List.getElem_append_left c]; exact h j c
  · have e : j.val = v.length := by simp at hj; omega
    obtain rfl : j = ⟨v.length, hi⟩ := Fin.ext e
    simpa using ha

theorem FpsTo.full {f : Fin n → ZMod p} {v : List (fp.Fp L)} (h : FpsTo p f n v) : Fps p v f :=
  ⟨h.1, h.2⟩

theorem Fps.nth {f : Fin n → ZMod p} {v : List (fp.Fp L)} (h : Fps p v f) {i : ℕ} (hi : i < n)
    {a : fp.Fp L} {h' : i < v.length} (e : a = v[i]) : Fp.Rep p a (f ⟨i, hi⟩) :=
  e ▸ h.rep ⟨i, hi⟩ h'

theorem take_ofFn_succ {α : Type} (f : Fin n → α) {i : ℕ} (hi : i < n) :
    (List.ofFn f).take (i + 1) = (List.ofFn f).take i ++ [f ⟨i, hi⟩] := by
  rw [List.take_add_one, List.getElem?_ofFn]; simp [hi]

theorem take_ofFn_all {α : Type} (f : Fin n → α) : (List.ofFn f).take n = List.ofFn f :=
  List.take_of_length_le (by simp)

/-- The encodings of the first `i` entries. -/
def encTo {P : Params} (f : Fin n → P.F) (i : ℕ) : List Byte := ((List.ofFn f).take i).flatMap encF

theorem encTo_succ {P : Params} (f : Fin n → P.F) {i : ℕ} (hi : i < n) :
    encTo f (i + 1) = encTo f i ++ encF (f ⟨i, hi⟩) := by
  simp [encTo, take_ofFn_succ f hi]

theorem encTo_all {P : Params} (f : Fin n → P.F) : encTo f n = encFs f := by
  rw [encTo, take_ofFn_all, encFs]

theorem length_encTo {P : Params} (f : Fin n → P.F) {i : ℕ} (hi : i ≤ n) :
    (encTo f i).length = num(fpBytes) * i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [encTo_succ f hi, List.length_append, ih (by omega)]; simp [encF, digitsN]; omega

theorem nGrp_le {cx : params_ctx.Ctx} {P : Params} {C : Consts P} (h : Ctx.WF cx C) : P.nGrp ≤ 2048 := by
  have := h.num.small
  rw [h.num.nGrp]
  exact (Nat.div_le_self _ _).trans (by omega)

end Sylvanite.Impl
