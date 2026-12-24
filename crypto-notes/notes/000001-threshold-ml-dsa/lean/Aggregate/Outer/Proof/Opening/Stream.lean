import Aggregate.Outer.Proof.Opening.Main
import Aggregate.Outer.Statement.Streams
/-! # Uniform draws from the outer hash's stream, and the round-by-round bound on transcripts

This module proves that each of five readings of drawn words (words, field elements, pairs, lists, and query indices of at most 32 bits cut from half-words)
maps the uniform distribution on words to
the uniform distribution on its values, because every fiber has one size. So the runs of draws of the opening of section 7.3 of specs/aggregate-proof-system.md
are uniform (`run_law`). The module carries the imported bound `opening_sound` on the
opening's protocol tree over to a round-by-round statement on transcripts, for any acceptance test that realises the tree (`open_rbr`). -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.StreamProof

def Keeps {X C : Type} [Fintype X] [Nonempty X] [Fintype C] [Nonempty C] (f : X → C) : Prop :=
  (PMF.uniformOfFintype X).map f = PMF.uniformOfFintype C

section Basic
variable {X C : Type} [Fintype X] [Fintype C] [Nonempty X] [Nonempty C]

theorem keeps_of_card (f : X → C) (k : ℕ) (h' : ∀ c, Nat.card {x // f x = c} = k) : Keeps f := by
  have h : ∀ c, Fintype.card {x // f x = c} = k := fun c => by rw [← h' c, Nat.card_eq_fintype_card]
  have hX : Fintype.card X = Fintype.card C * k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp [h, Finset.sum_const, Finset.card_univ]
  ext c
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun x => c = f x).card = k := by
    rw [← h c, Fintype.card_subtype]; congr 1; ext x; simp [eq_comm]
  rw [hc, hX]
  have hk : k ≠ 0 := by
    intro hk0
    have := Fintype.card_pos (α := X)
    rw [hX, hk0, mul_zero] at this
    exact lt_irrefl 0 this
  push_cast
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp [hk])),
    mul_comm ((Fintype.card C : ENNReal))⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [hk]) (by simp), one_mul]

theorem Keeps.card_mul {f : X → C} (h : Keeps f) (c : C) :
    Fintype.card {x // f x = c} * Fintype.card C = Fintype.card X := by
  have h1 := congrArg (fun μ : PMF C => μ c) h
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply] at h1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at h1
  have hc : (Finset.univ.filter fun x => c = f x).card = Fintype.card {x // f x = c} := by
    rw [Fintype.card_subtype]; congr 1; ext x; simp [eq_comm]
  rw [hc] at h1
  have hX : (Fintype.card X : ENNReal) ≠ 0 := by simp
  have hC : (Fintype.card C : ENNReal) ≠ 0 := by simp
  have h2 : (Fintype.card {x // f x = c} : ENNReal) * Fintype.card C = Fintype.card X := by
    calc (Fintype.card {x // f x = c} : ENNReal) * Fintype.card C
        = Fintype.card {x // f x = c} * ((Fintype.card X : ENNReal)⁻¹ * Fintype.card X) *
            Fintype.card C := by rw [ENNReal.inv_mul_cancel hX (by simp), mul_one]
      _ = (Fintype.card {x // f x = c} * (Fintype.card X : ENNReal)⁻¹) * Fintype.card C *
            Fintype.card X := by ring
      _ = Fintype.card X := by rw [h1, ENNReal.inv_mul_cancel hC (by simp), one_mul]
  exact_mod_cast h2

theorem Keeps.card_eq {f : X → C} (h : Keeps f) (c : C) :
    Nat.card {x // f x = c} = Fintype.card X / Fintype.card C := by
  rw [Nat.card_eq_fintype_card, ← h.card_mul c, Nat.mul_div_cancel _ Fintype.card_pos]

theorem Keeps.surjective {f : X → C} (h : Keeps f) : Function.Surjective f := by
  intro c
  by_contra hn
  have he : IsEmpty {x // f x = c} := ⟨fun x => hn ⟨x.1, x.2⟩⟩
  have h0 := h.card_mul c
  rw [Fintype.card_eq_zero, zero_mul] at h0
  exact Fintype.card_ne_zero h0.symm

theorem Keeps.comp {D : Type} [Fintype D] [Nonempty D] {f : X → C} {g : C → D} (hg : Keeps g)
    (hf : Keeps f) : Keeps (g ∘ f) := by
  unfold Keeps at *
  rw [← PMF.map_comp, hf, hg]

theorem keeps_equiv (e : X ≃ C) : Keeps e :=
  keeps_of_card e 1 fun c => Nat.card_eq_one_iff_exists.2
    ⟨⟨e.symm c, by simp⟩, fun y => Subtype.ext (by simp [← y.2])⟩

theorem keeps_fst : Keeps (Prod.fst : X × C → X) :=
  keeps_of_card _ (Nat.card C) fun a => Nat.card_congr
    ⟨fun x => x.1.2, fun b => ⟨(a, b), rfl⟩, fun x => Subtype.ext (Prod.ext x.2.symm rfl),
      fun _ => rfl⟩

theorem keeps_snd : Keeps (Prod.snd : X × C → C) :=
  keeps_fst.comp (keeps_equiv (Equiv.prodComm X C))

theorem Keeps.prodMap {X' C' : Type} [Fintype X'] [Fintype C'] [Nonempty X'] [Nonempty C']
    {f : X → C} {g : X' → C'} (hf : Keeps f) (hg : Keeps g) : Keeps (Prod.map f g) :=
  keeps_of_card _ (Fintype.card X / Fintype.card C * (Fintype.card X' / Fintype.card C')) fun c => by
    rw [← hf.card_eq c.1, ← hg.card_eq c.2, ← Nat.card_prod]
    exact Nat.card_congr
      ⟨fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩),
        fun y => ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem Keeps.piMap {ι : Type} [Fintype ι] [DecidableEq ι] {f : X → C} (hf : Keeps f) :
    Keeps fun (v : ι → X) i => f (v i) :=
  keeps_of_card _ ((Fintype.card X / Fintype.card C) ^ Fintype.card ι) fun g => by
    have e : {v : ι → X // (fun i => f (v i)) = g} ≃ ∀ i, {x // f x = g i} :=
      ⟨fun v i => ⟨v.1 i, congrFun v.2 i⟩, fun u => ⟨fun i => (u i).1, funext fun i => (u i).2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_pi]
    simp only [hf.card_eq, Finset.prod_const, Finset.card_univ]

theorem keeps_restrict {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {e : ι → ι'} (he : Function.Injective e) : Keeps fun (v : ι' → X) i => v (e i) := by
  have h := (keeps_equiv (Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl X))).comp
    (keeps_fst.comp
      (keeps_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range e) fun _ => X)))
  exact h

end Basic

/-- `cut d x` keeps the low `d` bits of a 32-bit half-word `x`, that is, x mod 2^d, as an element of `Fin (2 ^ d)`. The
proof of `rows_uniform` uses it to describe how a query index is cut from a half of a drawn word. -/
def cut (d : ℕ) (x : Fin (2 ^ 32)) : Fin (2 ^ d) := ⟨x % 2 ^ d, Nat.mod_lt _ (by positivity)⟩

theorem keeps_cut {d : ℕ} (hd : d ≤ 32) : Keeps (cut d) := by
  have hs : 2 ^ 32 = 2 ^ (32 - d) * 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hd]
  have h := (keeps_snd (X := Fin (2 ^ (32 - d))) (C := Fin (2 ^ d))).comp
    (keeps_equiv ((finCongr hs).trans finProdFinEquiv.symm))
  exact h

def halves : Word ≃ (Fin 2 → Fin (2 ^ 32)) :=
  (finCongr (by rw [← pow_mul])).trans finFunctionFinEquiv.symm

theorem halves_val (w : Word) (s : Fin 2) : (halves w s : ℕ) = w / 2 ^ (32 * (s : ℕ)) % 2 ^ 32 := by
  rw [pow_mul]
  exact finFunctionFinEquiv_symm_apply_val _ _

theorem word_uniform : Decode.word.Uniform := keeps_equiv (Equiv.funUnique (Fin 1) Word)

theorem elem_uniform {E : Type} [Fintype E] [Nonempty E] (e : Word × Word ≃ E) :
    (Decode.elem e).Uniform := keeps_equiv ((piFinTwoEquiv fun _ => Word).trans e)

theorem pair_uniform {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {a : Decode A}
    {b : Decode B} (ha : a.Uniform) (hb : b.Uniform) : (a.pair b).Uniform :=
  (Keeps.prodMap ha hb).comp (keeps_equiv (Fin.appendEquiv a.w b.w).symm)

theorem pi_uniform {A : Type} [Fintype A] [Nonempty A] (m : ℕ) {a : Decode A} (ha : a.Uniform) :
    (Decode.pi m a).Uniform := by
  have h := (Keeps.piMap (ι := Fin m) ha).comp (keeps_equiv
    ((Equiv.arrowCongr (finProdFinEquiv (m := m) (n := a.w)).symm (Equiv.refl Word)).trans
      (Equiv.curry _ _ _)))
  refine Eq.trans (congrArg (fun f => PMF.map f _) ?_) h
  funext v i
  refine congrArg a.run (funext fun j => congrArg v (Fin.ext ?_))
  show (i : ℕ) * a.w + j = j + a.w * i
  ring

def place (t : ℕ) (q : Fin t) : Fin ((t + 1) / 2) × Fin 2 :=
  (⟨q % ((t + 1) / 2), Nat.mod_lt _ (by have := q.2; omega)⟩,
    ⟨q / ((t + 1) / 2), by
      have := q.2
      exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩)

theorem place_injective (t : ℕ) : Function.Injective (place t) := by
  intro q q' h
  have h1 : (q : ℕ) % ((t + 1) / 2) = q' % ((t + 1) / 2) := congrArg (fun p => (p.1 : ℕ)) h
  have h2 : (q : ℕ) / ((t + 1) / 2) = q' / ((t + 1) / 2) := congrArg (fun p => (p.2 : ℕ)) h
  apply Fin.ext
  rw [← Nat.div_add_mod q ((t + 1) / 2), ← Nat.div_add_mod q' ((t + 1) / 2), h1, h2]

theorem rows_uniform (t : ℕ) {d : ℕ} (hd : d ≤ 32) : (Decode.rows t d).Uniform := by
  have h := (keeps_restrict (X := Fin (2 ^ d)) (place_injective t)).comp
    ((keeps_equiv (Equiv.curry (Fin ((t + 1) / 2)) (Fin 2) (Fin (2 ^ d))).symm).comp
      (Keeps.piMap (ι := Fin ((t + 1) / 2))
        ((Keeps.piMap (ι := Fin 2) (keeps_cut hd)).comp (keeps_equiv halves))))
  refine Eq.trans (congrArg (fun f => PMF.map f _) ?_) h
  funext iw q
  apply Fin.ext
  show _ = (halves (iw (place t q).1) (place t q).2 : ℕ) % 2 ^ d
  rw [halves_val, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hd)]
  rfl

end Aggregate.Iop.StreamProof

namespace Aggregate.Iop

open Aggregate.Iop.StreamProof

theorem open_rbr : RbrStmt := by
  intro K E _ _ _ _ _ nz ncols κ cm kd l rest X M Y _ _ Wit front dec acc n hl hnz hok hcm hz hfront
    hreal ext hext
  refine ⟨RBR.ofTree (M₁ := fun _ => {f : ℕ → ℕ → K // ∀ r t, ncols ≤ t → f r t = 0}) n Wit acc _
    (fun x m => ⟨dec x m, hz x m⟩)
    (fun x f => outerCheck nz (fun r => algebraMap K E (cm r)) kd (front x)
      fun r t => algebraMap K E (f.1 r t))
    (fun x f => ext x f.1) hreal (fun x f hE => ?_), fun _ _ _ => rfl⟩
  exact opening_sound K E nz ncols κ cm kd l rest (Wit x) (front x) f.1 hl hnz hok hcm f.2 (hfront x)
    fun W hW hw => hE (hext x f.1 ⟨W, hW, hw⟩)

end Aggregate.Iop

namespace Aggregate.Iop

open Aggregate.Iop.StreamProof

theorem run_law : RunLawStmt := by
  intro E _ _ e nz t depth hd
  have he := elem_uniform e
  have hp := pair_uniform he he
  have hr := rows_uniform t hd
  exact ⟨pi_uniform nz hp, pair_uniform word_uniform hp,
    pair_uniform word_uniform (pair_uniform hp (pi_uniform nz hp)),
    pair_uniform word_uniform (pi_uniform nz he),
    pair_uniform word_uniform (pair_uniform hr (pi_uniform nz he)),
    pair_uniform word_uniform (pair_uniform hr (pair_uniform (pi_uniform nz he) (pi_uniform t he))),
    pair_uniform word_uniform he⟩

end Aggregate.Iop
