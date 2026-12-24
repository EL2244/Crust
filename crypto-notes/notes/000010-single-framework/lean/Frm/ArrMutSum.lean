import Frm.ArrMutSumBase
namespace Frm.Arr.Mut
open Lean.Grind
variable {K : Type} [CommRing K]

/-- One map φ, then the end. -/
def one (φ : (Nat → K) → K) (_ : Unit) : List K → Option ((Nat → K) → K) | [] => some φ | _ => none
theorem one_fits {a : Arr} (ho : a.cls.once = true) (W) {φ} (h : Lin K [1] φ) :
    Fits a K (Lin K) (prog (X := K) true [1] W (one φ) (0 : K)) :=
  ⟨ho.symm, fun _ _ _ _ _ _ => rfl, fun _ _ _ vs ψ e => by
    match vs, e with
    | [], e => cases e; exact h, rfl⟩
abbrev SumA (n : Nat) (K : Type) := (Fin n × Sum.Act Unit Unit K) ⊕ (((Lss.Dlv (Fin n) (Fin n) (Lab Unit Unit) K K ⊕
  (Fin n × Sum.GReq (Fin n) (Lab Unit Unit) K K)) ⊕ (((Lss.DN (Fin n) K ⊕ K) ⊕ Unit) ⊕ Sum.Naming (Fin n) (Lab Unit Unit) K K)) ⊕ Empty)
abbrev SumC (n : Nat) (K : Type) := Unit ⊕ (((Bool ⊕ Option K) ⊕ (((Option (Fin n → K) ⊕ Unit) ⊕
  List (Fin n × Lss.Msg (Fin n) (Fin n) (Lab Unit Unit) K K)) ⊕ Unit)) ⊕ Empty)
def rq {n : Nat} (W : List (Fin n)) (φ : (Nat → K) → K) : Sum.GReq (Fin n) (Lab Unit Unit) K K := ⟨⟨((), (), 1), W, [1], φ⟩, [], false⟩
theorem cor_iff {a : Arr} (w : World a) (i) : cor a w i = true ↔ i ∈ w.bad := decide_eq_true_iff
/-- One sum among sets of two of three parties, degree 1, one corrupt party, for values that are not finite. -/
def sumOpen : Arr := ⟨⟨true, true, false, false, false, false⟩, .sum, .pads, 3, 2, 1, 1, 0, 3, false⟩
def outside : World sumOpen := ⟨[(2 : Fin 3)], [], Nat.le_refl 1, Nat.zero_le _⟩
theorem cor_outside : cor sumOpen outside = fun i : Fin 3 => i == 2 := funext fun (i : Fin 3) =>
  Bool.eq_iff_iff.2 ((cor_iff outside i).trans (List.mem_singleton.trans (beq_iff_eq (a := i) (b := 2)).symm))
theorem nd01 : [(0 : Fin 3), (1 : Fin 3)].Nodup := by simp
/-- The message of party 0 is a unit multiple of the value, if the share of the corrupt party is 0. -/
theorem weight (E : Env sumOpen K K K) : ∃ c, ∀ x : K, c * (Sum.coOf (sh sumOpen outside E) [(0 : Fin 3), (1 : Fin 3)] ((0 : Fin 3), (0 : Fin 3)) *
    (sh sumOpen outside E).share (fun _ => 0) x (0 : Fin 3) (0 : Fin 3) + 0 + 0) = x := by
  obtain ⟨-, -, k, -, h1, h2⟩ := Sum.shamir_sums (L := Unit) (X := K) (O := K) (com := fun _ => 0) (deg := fun _ => 1) (inv := E.inv)
    (bad := fun _ => [(2 : Fin 3)]) (fun i j n _ => E.apart i j n) (Q' := fun x => x.gate = false ∧ x.r.W = [(0 : Fin 3), (1 : Fin 3)])
    (fun x h => ⟨h.1, h.2 ▸ nd01, 0, fun _ _ => rfl, h.2 ▸ Nat.le_refl 2⟩) ⟨⟨(), [(0 : Fin 3), (1 : Fin 3)], [], fun _ => 0⟩, [], false⟩ ⟨rfl, rfl⟩
  obtain ⟨t, ht⟩ := E.apart (2 : Fin 3) (0 : Fin 3) (show (2 : Fin 3) ≠ 0 by decide)
  refine ⟨E.inv (1 : Fin 3) * (E.pt (1 : Fin 3) - E.pt (0 : Fin 3)) * (t * E.pt (2 : Fin 3)), fun z => ?_⟩
  have s : (sh sumOpen outside E).share (fun _ => 0) z (0 : Fin 3) (0 : Fin 3) =
      1 * 0 + (E.pt (0 : Fin 3) ^ 1 * 0 + 0) + (1 + (E.pt (0 : Fin 3) ^ 1 * (0 - E.inv (2 : Fin 3) * 1) + 0)) * z :=
    if_pos (List.mem_singleton.2 rfl)
  have a : ∀ x y p q r i j s : K, i * q = 1 → j * r = 1 → t * (r - p) = 1 → x * 1 + (y * 1 + 0) = 1 → x * p ^ 1 + (y * q ^ 1 + 0) = 0 →
      s = 1 * 0 + (p ^ 1 * 0 + 0) + (1 + (p ^ 1 * (0 - j * 1) + 0)) * z → i * (q - p) * (t * r) * (x * s + 0 + 0) = z := by
    intro x y p q r i j s a b c d e f; grind
  exact a _ _ _ _ _ _ _ _ (E.unit (1 : Fin 3)) (E.unit (2 : Fin 3)) ht h1 (h2 0 Nat.one_pos) s
/-- An approval of party 0 for the set [0, 1] does not make the input accepted. -/
theorem not_signed {L : List (Appr (Fin 3) Unit)} (hL : ∀ a ∈ L, a = (0, (), some [0, 1])) : ¬ (pol sumOpen outside).Signed true L () := by
  rintro ⟨W, ⟨nd, len⟩, g⟩
  have g : ∀ i ∈ W, (i == (2 : Fin 3)) = false → Approved L i W () := fun i m c => g i m ((congrFun cor_outside i).trans c)
  have n1 : (1 : Fin 3) ∉ W := fun m => by rcases g _ m rfl with k | k <;> cases hL _ k
  have n0 : (0 : Fin 3) ∉ W := fun m => by
    rcases g _ m rfl with k | k
    · cases hL _ k
    · exact n1 (by rw [show W = [(0 : Fin 3), 1] from Option.some.inj (congrArg (·.2.2) (hL _ k))]; exact .tail _ (.head _))
  have := count_in (p := fun i => decide (i ∈ W)) (l := [(2 : Fin 3)]) nd fun i k => by
    have k := _root_.of_decide_eq_true k
    match i, k with
    | ⟨0, _⟩, k => exact absurd k n0
    | ⟨1, _⟩, k => exact absurd k n1
    | ⟨2, _⟩, _ => exact List.mem_singleton.2 rfl
  rw [List.filter_eq_self.2 fun _ k => _root_.decide_eq_true k] at this
  exact absurd (Nat.le_trans len this) (by decide)

end Frm.Arr.Mut
