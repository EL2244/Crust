import Sylvanite.Spec.Lemmas.Math.Quantum.Step
import Sylvanite.Proof.Math.Quantum.Block
import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
/-! One step of the compressed oracle: weight, validity, support and potential. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α β : Type} {L L' : Log Q R} {ψ : Vec (Bas R M)}

theorem wp_co_act (I : Instr M.W) (F) :
    wp (co (.inl (.act I)) L) F ψ = ∑ j, F (j, L) (onW (I.K j) ψ) := rfl

theorem wp_co_prog (q : Q) (r : R q) (F) :
    wp (co (.inr (.prog q r)) L) F ψ = F ((), ⟨q, r⟩ :: L) ψ := rfl

theorem always_cmeas {g : Part R → β} {P : β → Vec (Bas R M) → Prop}
    (h : ∀ i, P i (proj (fun b => g (view L b.2) = i) ψ)) : Always (cmeas g L) P ψ :=
  fun _ => h _

theorem wsq_mono {B : Type} [Fintype B] {m m' : B → ℝ≥0∞} (h : ∀ b, m b ≤ m' b) (φ : Vec B) :
    wsq m φ ≤ wsq m' φ := Finset.sum_le_sum fun b _ => by gcongr; exact h b

theorem wsq_add_const {B : Type} [Fintype B] (m : B → ℝ≥0∞) (a) (φ : Vec B) :
    wsq (fun b => m b + a) φ = wsq m φ + a * nsq φ := by
  simp only [wsq, nsq, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem valid_start (L : Log Q R) : Valid L (start R M) := fun x _ =>
  validAt_empty fun b hb => if_neg fun e => hb (by rw [e])

theorem Valid.cons (h : Valid L ψ) (q r) : Valid (⟨q, r⟩ :: L) ψ := fun x hx => h x <| by
  by_cases e : x.1 = q
  · subst e; simp at hx
  · rwa [Log.get_cons_ne e] at hx

theorem Valid.read (h : Valid L ψ) (y : M.D) (r) :
    Valid (⟨y.1, r⟩ :: L) (take y r (swap y ψ)) := fun x hx =>
  ValidAt.read (h.cons _ r x hx) (fun e => by subst e; simp at hx) r

theorem co_valid (x : Op R M ⊕ AP R) {L : Log Q R} {ψ} (h : Valid L ψ) :
    Always (co x L) (fun o => Valid o.2) ψ := by
  rcases x with (I | q) | (q | ⟨q, r⟩)
  · exact fun j y hy => ValidAt.onW (h y hy) _
  · exact fun _ y hy => ValidAt.cquery (h y hy) L q
  · exact always_cread (fun _ _ => h) (fun hq r _ => h.read ⟨q, hq⟩ r) fun _ r _ => h.cons q r
  · exact h.cons q r

variable (rel : Q → Prop)

variable {rel} {s : ℕ}

theorem Supp.pot_le (h : Supp rel s L ψ) : pot rel L ψ ≤ s * nsq ψ := by
  rw [pot, nsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases e : ψ b = 0
  · simp [e]
  · gcongr; exact h b e

theorem supp_start : Supp rel 0 [] (start R M) := fun b hb => by
  have : b.2 = fun _ => none := by_contra fun e => hb (if_neg e)
  simp [size, this]

theorem pot_eq_wsq (rel : Q → Prop) (L) (ψ : Vec (Bas R M)) :
    pot rel L ψ = wsq (fun b => size rel L b.2) ψ := rfl

open Classical in
theorem pot_cons (rel : Q → Prop) (q r) (ψ : Vec (Bas R M)) :
    pot rel (⟨q, r⟩ :: L) ψ ≤ pot rel L ψ + (if rel q then 1 else 0 : ℕ) * nsq ψ := by
  rw [pot_eq_wsq, pot_eq_wsq, ← wsq_add_const]
  exact wsq_mono (fun b => by exact_mod_cast size_cons rel q r b.2) ψ

theorem co_pot (rel : Q → Prop) (x : Op R M ⊕ AP R) (L) (ψ : Vec (Bas R M)) :
    wp (co x L) (fun o => pot rel o.2) ψ ≤ pot rel L ψ + wq rel x * nsq ψ := by
  classical
  rcases x with (I | q) | (q | ⟨q, r⟩)
  · rw [wp_co_act]
    exact (wsq_onW (m := fun db => size rel L db) I ψ).le.trans le_self_add
  · rw [wp_co_query]
    refine (wsq_mono (m' := fun b => sizeOff rel L q b + 1)
      (fun b => by exact_mod_cast le_sizeOff rel q b) _).trans ?_
    rw [wsq_cquery (fun w w' db e => by rw [sizeOff_congr rel (b := (w', db)) (b' := (w, db)) e fun _ _ => rfl])
      fun b x o e => by rw [sizeOff_congr rel (b := b) (b' := put b x o) rfl fun y hy =>
        update_of_ne (fun ey => hy (ey ▸ e)) ..], wsq_add_const]
    gcongr
    · exact wsq_mono (fun b => by exact_mod_cast sizeOff_le rel q b) _
    · simp [wq, weight]
  · rw [wp_co_ask]
    cases h : L.get q with
    | some r => rw [cread_of_some h]; exact le_self_add
    | none =>
      by_cases hq : q ∈ M.D
      · rw [wp_cread_in ⟨q, hq⟩ h]
        let m := fun b : Bas R M => (size rel L (update b.2 ⟨q, hq⟩ none) : ℝ≥0∞) +
          wq (R := R) (M := M) rel (.inr (.ask q))
        refine le_trans (Finset.sum_le_sum fun r _ => (?_ : _ ≤ wsq m _))
          ((wsq_read_le (ψ := ψ) ⟨q, hq⟩ (by simp [m])).trans ?_)
        · refine Finset.sum_le_sum fun b _ => ?_
          cases e : b.2 ⟨q, hq⟩ with
          | some _ => simp [take_apply, e]
          | none =>
            gcongr
            simp only [m, ← e, update_eq_self]
            exact_mod_cast size_cons rel q r b.2
        · rw [wsq_add_const]
          gcongr
          exact wsq_mono (fun b => by exact_mod_cast size_erase_le rel _ b.2) _
      · rw [wp_cread_out hq h]
        exact ex_le_of_le _ fun r _ => pot_cons rel q r ψ
  · exact pot_cons rel q r ψ

theorem coX_pot (rel : Q → Prop) (x : (Op R M ⊕ AP R) ⊕ (Part R → β)) (L) (ψ : Vec (Bas R M)) :
    wp (coX x L) (fun o => pot rel o.2) ψ ≤ pot rel L ψ + wqX rel x * nsq ψ := by
  rcases x with x | g
  · exact co_pot rel x L ψ
  · refine le_trans (le_of_eq ?_) le_self_add
    show wp ((·, L) <$> cmeas g L) _ ψ = _
    rw [wp_map, wp_cmeas]
    exact wsq_cmeas (L := L) (ψ := ψ) g fun b => size rel L b.2

end Sylvanite.Quantum
