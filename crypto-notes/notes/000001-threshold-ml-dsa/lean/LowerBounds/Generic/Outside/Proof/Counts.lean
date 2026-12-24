import LowerBounds.Generic.Outside.Proof.Replies
import LowerBounds.Generic.Outside.Proof.Tags
/-! # Counts of calls -/
noncomputable section
namespace LowerBounds.Generic.Outside
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member member G TagInput)
open Dispersed (toOne)

section General
variable {Q Q' Z α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q' → Bool}
theorem serve_pair {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c₁ c₂ : Q → Bool} {k₁ k₂ m₁ m₂ : ℕ}
    (hh : ∀ x s, (h x s).Calls o (k₁ * (c₁ x).toNat + k₂ * (c₂ x).toNat)) {p : Prog Q R α} (h₁ : p.Calls c₁ m₁)
    (h₂ : p.Calls c₂ m₂) (s : σ) : (p.serve h s).Calls o (k₁ * m₁ + k₂ * m₂) := by
  simpa using Prog.Calls.serve_sum (o' := o) (univ : Finset Bool) (fun b => if b then c₁ else c₂) (fun b => if b then k₁ else k₂)
    (h := h) (fun x s => by simpa using hh x s) (p := p) (m := fun b => if b then m₁ else m₂)
    (fun b _ => by cases b <;> simpa) s
theorem calls_aside (c : Q → Bool) (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (h : p.Calls (Sum.elim c fun _ => false) n) : (aside ν p).Calls c n := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x s => ?_) h _).mono (by simp))
  rcases x with x | z
  · exact Prog.Calls.map ((Prog.Calls.call _).mono (by simp))
  · simp only [keeps]
    cases s z
    exacts [Prog.Calls.map (Prog.Calls.sample _ _), trivial]
theorem toOne_calls {K X : Type} {Y : X → Type} [Fintype K] [Nonempty K] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {N n : ℕ}
    (F : K → (x : X) → Y x) (C : Finset (Fin N)) (p : (Fin N → K) → Prog (Fin N × X) (fun x => Y x.2) Prop) (i : Fin N)
    (h : ∀ ks, (p ks).Calls (fun x => x.1 = i) n) : (toOne F C p i).Calls (fun _ => true) n := by
  refine Prog.Calls.sample_bind fun ks => calls_aside _ _ ((Prog.Calls.via (k := 1) (fun x => ?_) (h ks)).mono (by simp))
  split
  · exact (Prog.Calls.call_one _).mono (by simp [*])
  · split
    exacts [Prog.Calls.call_zero rfl _, trivial]
end General

namespace Form
variable {S : Signer} {K : Type} {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m} (Λ : Form ρ E) (A : Λ.Forger)
def up : (c : Λ.Check) → Prog Λ.W.Use Vouchers.Use.Ans c.Ans
  | .vouch e s => call (R := Vouchers.Use.Ans) (.vouch e s)
  | .test e i s w => call (R := Vouchers.Use.Ans) (.test e i s w)
theorem passes_calls (o : Λ.W.Use → Bool) (a : ℕ) (h : ∀ e i s w, (o (.test e i s w)).toNat ≤ a) (i s words) :
    (Λ.passes Λ.up i s words).Calls o (#Λ.members * a) := by
  refine Prog.Calls.bind (b := 0) ((calls_sum (n := fun e => if e ∈ Λ.members then a else 0) fun e => ?_).mono ?_) fun _ => trivial
  · split
    · cases words e with
      | none => trivial
      | some w => exact (Prog.Calls.call _).mono (h _ _ _ _)
    · trivial
  · simp
/-- The replies make `n_E` tests for a light signer, one voucher for an evaluator, and one test for a judge. -/
theorem replies_calls (o : Λ.W.Use → Bool) (a b : ℕ) (ha : ∀ e i s w, (o (.test e i s w)).toNat ≤ a)
    (hb : ∀ e s, (o (.vouch e s)).toNat ≤ b) (part : Fin ρ.N → Vectors ρ E → Game (Fin ρ.m → ZMod E.P)) (d x n) :
    (Λ.replies A Λ.up (fun i _ v => (part i v).via (·.elim)) d x n).Calls o
      (#Λ.members * a * (Λ.isTested A x).toNat + b * (Λ.isEvaluate x).toNat + a * (Λ.isAccuse x).toNat) := by
  cases x with
  | sign i msg v words =>
    simp only [replies]
    split
    · trivial
    split
    · rename_i h1 h2
      refine Prog.Calls.bind_le (b := 0) (Λ.passes_calls o a ha _ _ _) (fun _ => ?_) (by simp [isTested, isEvaluate, isAccuse, h1, h2])
      split
      exacts [Prog.Calls.map (calls_closed _ _ _ _), trivial]
    · exact Prog.Calls.map (calls_closed _ _ _ _)
  | evaluate e d' mu =>
    simp only [replies]
    split
    exacts [Prog.Calls.map ((Prog.Calls.call _).mono ((hb _ _).trans (by simp [isTested, isEvaluate, isAccuse]))), trivial]
  | accuse j e mu h w =>
    simp only [replies]
    split
    exacts [Prog.Calls.bind_le (b := 0) (Prog.Calls.call _) (fun _ => trivial) ((ha _ _ _ _).trans (by simp [isAccuse])), trivial]
variable [Fintype K] [Nonempty K]
theorem vouchers_calls (o : Λ.W.Use → Bool) (a b : ℕ) (ha : ∀ e i s w, (o (.test e i s w)).toNat ≤ a)
    (hb : ∀ e s, (o (.vouch e s)).toNat ≤ b) {Q' Qe Qj : ℕ} (h : Λ.Bounded A Q' Qe Qj) (x) :
    (Λ.toVouchers A x).Calls o (#Λ.members * a * Q' + b * Qe + a * Qj) := by
  show Prog.Calls o (_ <$> (Λ.played A x).via Λ.up) _
  refine Prog.Calls.map ?_
  rw [played_eq, via_bind]
  refine Prog.Calls.bind_le (a := 0) (by rw [via_closed _ _ _ (·.elim)]; exact calls_closed _ _ _ _) (fun u => ?_) (zero_add _).le
  rw [after_via, after]
  simp only [via_call]
  refine Prog.Calls.bind (b := 0) ?_ fun _ => Prog.Calls.bind (a := 0) (b := 0) (calls_closed _ _ _ _) fun _ => trivial
  have := Prog.Calls.serve_sum (o' := o) (univ : Finset (Fin 3)) ![Λ.isTested A, Λ.isEvaluate, Λ.isAccuse]
    ![#Λ.members * a, b, a] (fun y n => by
      simpa [Fin.sum_univ_three] using Λ.replies_calls A o a b ha hb (fun i v => partialOn ρ E v (u.2.2.2 i))
        ⟨u.1.1, u.2.1, u.2.2.1, x.1, Λ.rest⟩ y n) (m := ![Q', Qe, Qj])
    (p := A.run ((u.1.1, u.2.1, u.2.2.1, fun j => if j ∈ A.corrupt then some (u.2.2.2 j) else none), x))
    (fun i _ => by fin_cases i; exacts [(h _).1, (h _).2.1, (h _).2.2]) (⟨[], [], [], []⟩ : Λ.Notes)
  simpa [Fin.sum_univ_three] using this
end Form

variable {T : Type} (tag : Key → TagInput T → Key) (pair : Member → Party → Prop) (bad : Finset Member) (C : Finset Party)
theorem tags_calls (X : (tags tag pair).Forger) {n t : ℕ} (hn : ∀ x, (X x).Calls Vouchers.Use.isVouch n)
    (ht : ∀ x, (X x).Calls Vouchers.Use.isTest t) (p : Pairs) :
    (toOne tag (hidden pair bad C)ᶜ (withTags tag pair bad C X) p).Calls (fun _ => true) (n + t) := by
  refine toOne_calls _ _ _ _ fun ks => calls_aside _ _ (Prog.Calls.bind (b := 0) ?_ fun _ => trivial)
  refine (serve_pair (k₁ := 1) (k₂ := 1) (fun c b => Prog.Calls.map ?_) (hn _) (ht _) _).mono (by simp)
  cases c with
  | label z => exact Prog.Calls.call_zero rfl _
  | vouch e s =>
    refine (calls_sum (n := fun i => if number e i = p then 1 else 0) fun i => ?_).mono ?_
    · split
      · refine Prog.Calls.map ((Prog.Calls.call _).mono ?_)
        by_cases h : number e i = p <;> simp [h]
      · trivial
    · rw [← card_filter]
      refine (card_le_one.2 fun a ha b hb => ?_).trans (by simp [Vouchers.Use.isVouch])
      exact (number_inj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)).2
  | test e i s w =>
    dsimp only
    split
    exacts [Prog.Calls.map ((Prog.Calls.call_one _).mono (by simp [Vouchers.Use.isTest])), trivial]
theorem hidden_card (L : Finset Member) (N : ℕ) (h : ∀ e i, pair e i → e ∈ L ∧ i.val < N) :
    #(hidden pair bad C) ≤ #L * N := by
  have c : #{i : Party | i.val < N} ≤ N := by
    refine (card_le_card_of_injOn (t := range N) Fin.val (fun i hi => ?_) fun a _ b _ e => Fin.ext e).trans (card_range N).le
    simpa using hi
  refine (card_le_card (t := Finset.image (fun x : Member × Party => number x.1 x.2) (L ×ˢ ({i : Party | i.val < N} : Finset Party))) fun m hm => ?_).trans
    (card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_left _ c))
  obtain ⟨e, i, rfl, hp, -⟩ := (mem_filter.1 hm).2
  exact mem_image.2 ⟨(e, i), mem_product.2 ⟨(h e i hp).1, mem_filter.2 ⟨mem_univ _, (h e i hp).2⟩⟩, rfl⟩

end LowerBounds.Generic.Outside
