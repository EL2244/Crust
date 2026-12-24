import Refine.Pingo.Proof.Claim.Sums
/-! # The lists and the sum of the claim -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Finset
open _root_.Pingo.Relation (Entry Shared Leaf Later Rule)
namespace Cl

theorem ofFn_range {n : ℕ} (f : Fin n → F) (g : ℕ → F) (h : ∀ i : Fin n, f i = g i) : List.ofFn f = (List.range n).map g :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [h]
theorem upto_ofFn {n : ℕ} {l} {f : Fin n → F} (h : Holds l (List.ofFn f)) :
    Upto l n fun i => if hi : i < n then f ⟨i, hi⟩ else 0 := by
  have := h.upto
  rw [List.length_ofFn] at this
  exact this.congr le_rfl fun i hi => by simp [hi]
theorem row_small {d r} (h : OnRow d r) : r.Bt < 2 ^ 20 := (by decide : ∀ r ∈ Coin.rows.take 10, r.Bt < 2 ^ 20) r h.2
theorem NORM_spec : relation.NORM ⦃ r => r.val = 8200 ⦄ := by
  unfold relation.NORM
  have : params.DIRECTION_BITS.val = 13 := by simp [params.DIRECTION_BITS]
  step as ⟨i, hi⟩
  have : i.val = 8192 := by rw [hi, ‹params.DIRECTION_BITS.val = 13›]; simp [I64.size, I64.numBits, Int.bmod, Int.shiftLeft_eq]
  step as ⟨j, hj⟩
  omega

theorem zeros (n : Usize) (m : ℕ) (h : n.val = m) :
    alloc.vec.from_elem Fe.Insts.CoreCloneClone Fe.ZERO n ⦃ r => r.val.length = m ∧ Upto r.val m fun _ => 0 ⦄ := by
  subst h
  step as ⟨r, hr, hl⟩
  · rfl
  exact ⟨by simp [hr], hr ▸ upto_replicate zero_is _⟩

theorem roots {x : Slice Fe} {W X : ℕ → F} (hx : Upto x.val 311 X) {xs ys : V} {A B : List F} (hA : Holds xs.val A) (hB : Holds ys.val B)
    (lA : A.length < 2 ^ 10) (lB : B.length < 2 ^ 10) {a b c d e : Fe} (ha : Is a (W 0)) (hb : Is b (-W 1)) (hc : Is c (-W 2))
    (hd : Is d (W 3)) (he : Is e (-W 4)) (n : Usize) (hn : n.val = 5) :
    relation.claim_loop3 ⟨0#usize, n⟩ x xs ys (Array.make 5#usize [(3#i32, a), (4#i32, b), (3#i32, c), (3#i32, d), (3#i32, e)])
      params.at.SQUARES ⦃ u v q => q.val = 308 ∧ Holds u.val (A ++ (List.range' 292 16).map X) ∧
      Holds v.val (B ++ (List.range' 292 16).map fun j => (if j < 295 then W 0 else if j < 299 then -W 1 else if j < 302 then -W 2 else
        if j < 305 then W 3 else -W 4) * X j) ⦄ :=
  loop3 hx hA hB lA lB _ _ n _ hn (by simp [params.at.SQUARES]) fun g hg => by
    interval_cases g <;> refine ⟨by simp [off], fun j h1 h2 => ?_⟩ <;> simp only [off, List.getD_cons_succ, List.getD_cons_zero] at h1 h2 <;>
      split_ifs <;> first | omega | simpa

/-- The lists that the code builds are those of the model. -/
theorem xs_eq (P : Relation.Public) (s : Shared F) (x0 : F) {X κ E β : ℕ → F} (hX : ∀ e : Entry, X e.index = s.entry e)
    (hκ : ∀ t : Fin 128, κ t = s.kappa t) (hE : ∀ l : Fin 16, E l = s.e l) (hβ : ∀ l : Fin 13, β l = s.beta l) :
    [] ++ (List.range 257).map X ++ (List.range 128).map κ ++ [X 275] ++ (List.range' 292 16).map X ++ [X 277, X 308, X 309] ++
      (List.range 16).map E ++ (List.range 13).map β ++ [s.rank P] ++ [X 274] ++ [x0] = Relation.xs P s x0 := by
  have l (e : Later) : s.later e = X e.index := (hX (.inr e)).symm
  rw [Relation.xs, ofFn_range s.a X fun i => (hX (.inl (.dir i))).symm, ofFn_range s.kappa κ fun i => (hκ i).symm,
    ofFn_range s.e E fun i => (hE i).symm, ofFn_range s.beta β fun i => (hβ i).symm]
  simp [l, Later.index, List.ofFn_succ, List.range']
theorem ys_eq (P : Relation.Public) (s : Shared F) (γ : Rule → F) {X W T G E β : ℕ → F} (hX : ∀ e : Entry, X e.index = s.entry e)
    (hW : ∀ ρ, W ρ.index = γ ρ) (hT : ∀ t : Fin 257, T t = ∑ i, P.matrix i t * s.key P i)
    (hG : ∀ t : Fin 128, G t = s.form P (t.castLE (by omega))) (hE : ∀ l : Fin 16, E l = s.e l) (hβ : ∀ l : Fin 13, β l = s.beta l) :
    [] ++ (List.range 257).map (fun i => 4 * W 0 * X i + W 5 * T i) ++
      (List.range 128).map (fun i => 4 * (W 3 + W 4) * ((if i = 0 then 1 else 2) * G i)) ++ [4 * (W 3 + W 4) * X 275] ++
      (List.range' 292 16).map (fun j => (if j < 295 then W 0 else if j < 299 then -W 1 else if j < 302 then -W 2 else
        if j < 305 then W 3 else -W 4) * X j) ++ [W 7 * X 277, W 7 * X 308, W 7 * X 309] ++
      (List.range 16).map (fun l => W (8 + l) * E l) ++ (List.range 13).map (fun l => W (24 + l) * β l) ++
      [4 * W 1 * (s.lastRank - s.rank P)] ++ [4 * W 2 * (s.lastRadius - X 274) + W 6 * X 276] ++ [0] = Relation.ys P s γ := by
  have l (e : Later) : s.later e = X e.index := (hX (.inr e)).symm
  have g (ρ) : γ ρ = W ρ.index := (hW ρ).symm
  rw [Relation.ys, ofFn_range _ (fun i => 4 * W 0 * X i + W 5 * T i) fun i => by
      rw [g, g, hT, Shared.a, show s.leaf (.dir i) = X i from (hX (.inl (.dir i))).symm]; rfl,
    ofFn_range _ (fun i => 4 * (W 3 + W 4) * ((if i = 0 then 1 else 2) * G i)) fun i => by
      rw [g, g, hG]; simp only [Fin.ext_iff]; rfl,
    ofFn_range (fun l => γ (.r2 l) * s.e l) (fun l => W (8 + l) * E l) fun i => by rw [g, hE]; rfl,
    ofFn_range (fun l => γ (.r10 l) * s.beta l) (fun l => W (24 + l) * β l) fun i => by rw [g, hβ]; rfl]
  simp [l, g, Later.index, Rule.index, List.ofFn_succ, List.range']

theorem z_eq (r) (P : Relation.Public) (s : Shared F) (γ : Rule → F) {X W E β : ℕ → F} (hX : ∀ e : Entry, X e.index = s.entry e)
    (hW : ∀ ρ, W ρ.index = γ ρ) (hE : ∀ l : Fin 16, E l = s.e l) (hβ : ∀ l : Fin 13, β l = s.beta l) :
    Relation.Z r P s γ = W 0 * 268960001 - W 1 - W 2 + W 3 * (4 * r.Bt ^ 2 + 1) + W 4 * (4 * r.Bt ^ 2 - 8 * X 275 - 1) + W 5 * X 276 +
      W 6 * (X 277 - 2 ^ 63 * s.score P - r.half) + W 7 * (r.theta ^ 2 - X 310) + ∑ l ∈ range 16, W (8 + l) * E l +
      ∑ l ∈ range 13, W (24 + l) * β l := by
  have l (e : Later) : s.later e = X e.index := (hX (.inr e)).symm
  rw [← Fin.sum_univ_eq_sum_range (fun l => W (8 + l) * E l) 16, ← Fin.sum_univ_eq_sum_range (fun l => W (24 + l) * β l) 13]
  simp only [Relation.Z, ← hW, l, Rule.index, Later.index, hE, hβ]
  norm_num

theorem rule_index (ρ : Rule) : ρ.index < 37 := by
  cases ρ <;> simp only [Rule.index] <;> omega
end Cl

end Refine.Pingo
