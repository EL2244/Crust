import Signer.Spec
import Fips.Twin
import Orc.PlantA
/-! The law of ExpandS with its pattern: on streams that do not run out, the values are uniform and independent of the pattern. -/
namespace MlDsa.Signer.Sd.Lw
open Skel Skel.Dist Classical MlDsa.Signer.Spec
open Problems (unifNat keyLaw tab draws)
open Problems.PF (unifNat_mul unifNat_mass unifNat_supp E_one)
open Orc (octets iid_mass iid_supp iid_congr iid_mul draws_iid draws_supp)

def nibs (s : Bytes) : List Nat := s.flatMap fun b => [b % 16, b / 16]
def acc (l : List Nat) : List Int := l.filterMap fun z : Nat => if z < 15 then some (2 - z % 5) else none
def marks (l : List Nat) : List Bool := l.map fun z => decide (z < 15)
def pairs : List Bool → List Nat
  | a :: b :: l => ((if a then 1 else 0) + if b then 2 else 0) :: pairs l
  | _ => []
def digit : Dist Int := (unifNat 15).map fun x : Nat => 2 - (x : Int) % 5

theorem halves_eq (s : Bytes) : Fips.halves s = acc (nibs s) := Fips.halves_eq s
theorem pattern_eq (s : Bytes) : pattern s = pairs (marks (nibs s)) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    show _ :: pattern s = pairs (decide (b % 16 < 15) :: decide (b / 16 < 15) :: marks (nibs s))
    rw [pairs, ← ih]
    simp only [decide_eq_true_eq]
theorem acc_lo {z : Nat} (h : z < 15) (l : List Nat) : acc (z :: l) = (2 - (z : Int) % 5) :: acc l := by
  unfold acc; rw [List.filterMap_cons, if_pos h]
theorem acc_hi {z : Nat} (h : ¬ z < 15) (l : List Nat) : acc (z :: l) = acc l := by
  unfold acc; rw [List.filterMap_cons, if_neg h]
theorem marks_cons (z : Nat) (l : List Nat) : marks (z :: l) = decide (z < 15) :: marks l := rfl
theorem digit_eqv : Eqv digit ((unifNat 5).map fun x : Nat => (x : Int) - 2) := fun g => by
  unfold digit unifNat
  rw [E_map, E_map, E_unif, E_unif, show List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] from rfl,
    show List.range 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [lsum_cons, lsum_nil]
  show ((15 : Nat) : Rat)⁻¹ * (g 2 + (g 1 + (g 0 + (g (-1) + (g (-2) + (g 2 + (g 1 + (g 0 + (g (-1) + (g (-2) +
    (g 2 + (g 1 + (g 0 + (g (-1) + (g (-2) + 0))))))))))))))) = ((5 : Nat) : Rat)⁻¹ * (g (-2) + (g (-1) + (g 0 + (g 1 + (g 2 + 0)))))
  rw [show ((5 : Nat) : Rat)⁻¹ = 3 * ((15 : Nat) : Rat)⁻¹ by decide +kernel]
  grind

attribute [local irreducible] unifNat
theorem iid_succ {α : Type} (d : Dist α) (n : Nat) (G : List α → Rat) :
    (iid d (n + 1)).E G = d.E fun a => (iid d n).E fun l => G (a :: l) := by simp only [iid, E_bind, E_map]
theorem E_zero' {α : Type} (d : Dist α) : d.E (fun _ => 0) = 0 := by rw [E_const, Rat.mul_zero]
theorem E_ite {α : Type} (d : Dist α) (p : Prop) [Decidable p] (f : α → Rat) :
    d.E (fun a => if p then 0 else f a) = if p then 0 else d.E f := by
  split
  · exact E_zero' d
  · rfl

theorem law_nibs (n : Nat) (G : List Nat → Rat) : (octets n).E (fun s => G (nibs s)) = (iid (unifNat 16) (2 * n)).E G := by
  induction n generalizing G with
  | zero => simp only [octets, iid, E_pure]; rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from rfl, iid_succ, octets, iid_succ]
    simp only [iid_succ]
    rw [E_comm (unifNat 16) (unifNat 16),
      ← unifNat_mul 16 16 fun a b => (iid (unifNat 16) (2 * n)).E fun l => G (a :: b :: l)]
    exact E_congr _ fun x => ih fun l => G (x % 16 :: x / 16 :: l)

theorem law_acc (n m : Nat) (G : List Int → List Bool → Rat) :
    (iid (unifNat 16) n).E (fun l => if (acc l).length < m then 0 else G ((acc l).take m) (marks l)) =
      (iid digit m).E fun vs => (iid (unifNat 16) n).E fun l => if (acc l).length < m then 0 else G vs (marks l) := by
  induction n generalizing m G with
  | zero =>
    cases m with
    | zero => simp only [iid, E_pure, List.take_zero]
    | succ m =>
      have e : (acc []).length < m + 1 := Nat.succ_pos m
      rw [show iid (unifNat 16) 0 = Dist.pure [] from rfl]
      simp only [E_pure, if_pos e, E_zero']
  | succ n ih =>
    cases m with
    | zero => simp only [show iid digit 0 = Dist.pure [] from rfl, E_pure, List.take_zero]
    | succ m =>
      let Φ : Nat → Rat := fun z => (iid digit m).E fun vs => (iid (unifNat 16) n).E fun l =>
        if (acc l).length < m then 0 else G ((2 - (z : Int) % 5) :: vs) (true :: marks l)
      let Ψ : Rat := (iid digit (m + 1)).E fun vs => (iid (unifNat 16) n).E fun l =>
        if (acc l).length < m + 1 then 0 else G vs (false :: marks l)
      have l1 : (iid (unifNat 16) (n + 1)).E (fun l => if (acc l).length < m + 1 then 0 else G ((acc l).take (m + 1)) (marks l)) =
          (unifNat (15 + 1)).E fun z => if z < 15 then Φ z else Ψ := by
        rw [iid_succ]
        refine E_congr _ fun z => ?_
        split
        · next h =>
          refine Eq.trans (E_congr _ fun l => ?_) (ih m fun vs ms => G ((2 - (z : Int) % 5) :: vs) (true :: ms))
          simp only [acc_lo h, marks_cons, List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons, decide_eq_true h]
        · next h =>
          refine Eq.trans (E_congr _ fun l => ?_) (ih (m + 1) fun vs ms => G vs (false :: ms))
          simp only [acc_hi h, marks_cons, decide_eq_false h]
      rw [l1, ← Orc.redraw 15 1]
      simp only [iid_succ (unifNat 16)]
      rw [E_comm (iid digit (m + 1))]
      refine E_congr _ fun z => ?_
      split
      · next h =>
        rw [iid_succ, digit, E_map]
        refine E_congr_supp fun x hx => ?_
        rw [if_pos (unifNat_supp hx)]
        refine E_congr _ fun vs => E_congr _ fun l => ?_
        simp only [acc_lo h, marks_cons, List.length_cons, Nat.add_lt_add_iff_right, decide_eq_true h]
      · next h =>
        refine E_congr _ fun vs => E_congr _ fun l => ?_
        simp only [acc_hi h, marks_cons, decide_eq_false h]

theorem law_one (G : List Int → List Nat → Rat) :
    (octets 512).E (fun s => if (Fips.halves s).length < 256 then 0 else G ((Fips.halves s).take 256) (pattern s)) =
      (iid digit 256).E fun vs => (octets 512).E fun s => if (Fips.halves s).length < 256 then 0 else G vs (pattern s) := by
  simp only [halves_eq, pattern_eq]
  refine (law_nibs 512 fun l => if (acc l).length < 256 then 0 else G ((acc l).take 256) (pairs (marks l))).trans ?_
  refine (law_acc _ 256 fun vs ms => G vs (pairs ms)).trans (E_congr _ fun vs => ?_)
  exact (law_nibs 512 fun l => if (acc l).length < 256 then 0 else G vs (pairs (marks l))).symm

theorem ite_short (s : Bytes) (ss : List Bytes) (x : Rat) : (if Short ((s :: ss).map Fips.halves) then 0 else x) =
    if (Fips.halves s).length < 256 then 0 else if Short (ss.map Fips.halves) then 0 else x := by
  have e : Short ((s :: ss).map Fips.halves) ↔ (Fips.halves s).length < 256 ∨ Short (ss.map Fips.halves) := by
    unfold Short; simp only [List.map_cons, List.mem_cons, exists_eq_or_imp]
  by_cases a : (Fips.halves s).length < 256
  · rw [if_pos (e.2 (.inl a)), if_pos a]
  · rw [if_neg a]
    by_cases b : Short (ss.map Fips.halves)
    · rw [if_pos (e.2 (.inr b)), if_pos b]
    · rw [if_neg fun c => (e.1 c).elim a b, if_neg b]

theorem law_rows (k : Nat) (G : List (List Int) → List (List Nat) → Rat) :
    (iid (octets 512) k).E (fun ss => if Short (ss.map Fips.halves) then 0 else
        G (ss.map fun s => (Fips.halves s).take 256) (ss.map pattern)) =
      (iid (iid digit 256) k).E fun vss => (iid (octets 512) k).E fun ss =>
        if Short (ss.map Fips.halves) then 0 else G vss (ss.map pattern) := by
  induction k generalizing G with
  | zero => simp only [iid, E_pure, List.map_nil]
  | succ k ih =>
    simp only [iid_succ _ k, ite_short, E_ite]
    simp only [List.map_cons]
    let K : List Int → List Nat → Rat := fun vs p => (iid (iid digit 256) k).E fun vss => (iid (octets 512) k).E fun ss =>
      if Short (ss.map Fips.halves) then 0 else G (vs :: vss) (p :: ss.map pattern)
    refine Eq.trans (E_congr _ fun s => ?_) ((law_one K).trans (E_congr _ fun vs => ?_))
    · exact congrArg _ (ih fun vss ps => G ((Fips.halves s).take 256 :: vss) (pattern s :: ps))
    · rw [E_comm (iid (iid digit 256) k)]
      exact E_congr _ fun s => (E_ite _ _ _).symm

def unrow (vss : List (List Int)) (n : Nat) : Int := (vss.getD (n / 256) []).getD (n % 256) 0
theorem secret_eq (ss : List Bytes) : secret ss = unrow (ss.map fun s => (Fips.halves s).take 256) := funext fun n => by
  have e : (ss.map fun s => (Fips.halves s).take 256).getD (n / 256) [] = (Fips.halves (ss.getD (n / 256) [])).take 256 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ss[n / 256]? <;> rfl
  unfold secret unrow
  rw [e]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide))]
theorem getD_flatten (vss : List (List Int)) (h : ∀ v ∈ vss, v.length = 256) (n : Nat) : vss.flatten.getD n 0 = unrow vss n := by
  induction vss generalizing n with
  | nil => rfl
  | cons v vss ih =>
    have l : v.length = 256 := h v List.mem_cons_self
    rw [List.flatten_cons]
    unfold unrow
    by_cases c : n < 256
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, List.getD_cons_zero]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · rw [show n / 256 = (n - 256) / 256 + 1 by omega, show n % 256 = (n - 256) % 256 by omega, List.getD_cons_succ]
      refine Eq.trans ?_ (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) (n - 256))
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), l]
theorem draws_list {d : Dist Int} (n : Nat) (H : (Nat → Int) → Rat) :
    (draws d 0 n).E H = (iid d n).E fun l => H (l.getD · 0) := by
  rw [← draws_iid d 0 n fun l => H (l.getD · 0)]
  refine E_congr_supp fun v hv => congrArg H (funext fun i => ?_)
  by_cases c : i < n
  · simp [tab, c]
  · rw [(draws_supp hv).2 i (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp [tab]; omega)]; rfl
theorem key_rows (H : (Nat → Int) → Rat) : keyLaw.E H = (iid (iid digit 256) 15).E fun vss => H (unrow vss) := by
  rw [keyLaw, draws_list, ← iid_congr digit_eqv, show 3840 = 256 * 15 from rfl, iid_mul]
  refine E_congr_supp fun vss h => congrArg H (funext fun n => ?_)
  exact getD_flatten vss (fun v hv => (iid_supp ((iid_supp h).2 v hv)).1) n
theorem law_secret (F : (Nat → Int) → List (List Nat) → Rat) :
    (iid (octets 512) 15).E (fun ss => if Short (ss.map Fips.halves) then 0 else F (secret ss) (ss.map pattern)) =
      keyLaw.E fun s => (iid (octets 512) 15).E fun ss => if Short (ss.map Fips.halves) then 0 else F s (ss.map pattern) := by
  simp only [secret_eq]
  rw [key_rows]
  exact law_rows 15 fun vss ps => F (unrow vss) ps
end MlDsa.Signer.Sd.Lw
