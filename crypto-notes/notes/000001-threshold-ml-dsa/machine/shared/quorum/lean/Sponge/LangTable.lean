import Sponge.Table
import Sponge.Keccak
import Lang.Logic
/-! What the table computes. -/
namespace Threshold.Lang
open Sponge (sponge firstBlock keccakF lanesOf)
open Classical in
/-- What the table computes, on any 25 words. -/
noncomputable def onLanes (π : Sponge.St → Sponge.St) (A : Array Nat) : Array Nat :=
  if h : ∃ x, lanesOf x = A then lanesOf (π h.choose) else zeros 25
variable {π : Sponge.St → Sponge.St} {O : Oracle} {vs : List Nat} {as : List Vec} {a : Array Nat}
theorem onLanes_lanes (x : Sponge.St) : onLanes π (lanesOf x) = lanesOf (π x) := by
  have h : ∃ y, lanesOf y = lanesOf x := ⟨x, rfl⟩
  rw [onLanes, dif_pos h, Sponge.lanesOf_inj h.choose_spec]
theorem size_onLanes (A : Array Nat) : (onLanes π A).size = 25 := by
  unfold onLanes; split
  · exact (Sponge.lanes_lanesOf _).1
  · exact size_zeros

open Classical in
theorem hit_val (hv : ∀ j < 25, vs.getD j 0 = rd a j) (ha : a.size = 25) (x : Sponge.St) : Val vs as (hit x) (bit (lanesOf x = a)) := by
  have k : ∀ l : List Nat, (∀ j ∈ l, j < 25) → Val vs as (l.foldr (fun j => .bin .and .u8 (.bin .eq .u64 (.var j) (.lit (rd (lanesOf x) j)))) (.lit 1))
      (bit (∀ j ∈ l, rd a j = rd (lanesOf x) j)) := fun l => by
    induction l with
    | nil => intro _; exact Val.lit.cast (by simp [bit])
    | cons j l ih =>
      intro h
      refine (Val.bin (Val.bin (Val.var (hv j (h j List.mem_cons_self))) Val.lit rfl) (ih fun i hi => h i (List.mem_cons_of_mem _ hi)) rfl).cast ?_
      simp only [bit, List.forall_mem_cons]
      by_cases p : rd a j = rd (lanesOf x) j <;> by_cases q : ∀ i ∈ l, rd a i = rd (lanesOf x) i
      · rw [if_pos p, if_pos q, if_pos ⟨p, q⟩]; rfl
      · rw [if_pos p, if_neg q, if_neg fun z => q z.2]; rfl
      · rw [if_neg p, if_pos q, if_neg fun z => p z.1]; rfl
      · rw [if_neg p, if_neg q, if_neg fun z => p z.1]; rfl
  refine (k _ fun j hj => List.mem_range.1 hj).cast ?_
  have : (∀ j ∈ List.range 25, rd a j = rd (lanesOf x) j) ↔ lanesOf x = a :=
    ⟨fun h => vec_ext ((Sponge.lanes_lanesOf x).1.trans ha.symm) fun i hi =>
      (h i (List.mem_range.2 ((Sponge.lanes_lanesOf x).1 ▸ hi))).symm, fun h _ _ => by rw [h]⟩
  simp only [bit, this]
open Classical in
theorem pick_val (hv : ∀ j < 25, vs.getD j 0 = rd a j) (ha : a.size = 25) (i : Nat) (l : List Sponge.St) :
    Val vs as (pick π i l) (if ∃ x ∈ l, lanesOf x = a then rd (onLanes π a) i else 0) := by
  induction l with
  | nil => exact Val.lit.cast (by simp)
  | cons x l ih =>
    refine (Val.selBit (hit_val hv ha x) Val.lit ih).cast ?_
    by_cases p : lanesOf x = a
    · rw [if_pos p, if_pos ⟨x, List.mem_cons_self, p⟩, ← p, onLanes_lanes]
    · rw [if_neg p]; simp [p]
theorem pick_univ (hv : ∀ j < 25, vs.getD j 0 = rd a j) (ha : a.size = 25) (i : Nat) :
    Val vs as (pick π i (MM.univ _)) (rd (onLanes π a) i) := by
  refine (pick_val hv ha i _).cast ?_
  split
  · rfl
  · rename_i h
    rw [onLanes, dif_neg fun ⟨x, e⟩ => h ⟨x, MM.mem_univ x, e⟩, rd_zeros]

variable {tr : Events} {Q : Post} {H : Events → Prop}
theorem loads_wp (ha : a.size = 25) (l : List Nat) (hl : ∀ j ∈ l, j < 25) (vs : List Nat) (hn : 25 ≤ vs.length)
    (k : ∀ ws : List Nat, (∀ j, ws.getD j 0 = if j ∈ l then rd a j else vs.getD j 0) → Q ws [a] tr) :
    wp O (l.foldr (fun j => .seq (.set j (.get 0 (.lit j)))) .skip) vs [a] tr Q H := by
  induction l generalizing vs with
  | nil => exact wp_skip (k vs fun _ => by simp)
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    refine wp_seq (wp_set (Val.get (A := a) rfl ha Val.lit hj) (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ (by simpa using hn)
      fun ws h => k ws fun i => ?_))
    rw [h i]
    by_cases p : i ∈ l
    · simp [p]
    · by_cases e : i = j
      · subst e; simp [p, List.getD_eq_getElem?_getD, show i < vs.length by omega]
      · simp [p, e, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem stores_wp {E : Nat → Expr} {B : Vec} (hE : ∀ j as, Val vs as (E j) (rd B j)) (l : List Nat) (hl : ∀ j ∈ l, j < 25) (A : Vec) (hA : A.size = 25)
    (k : ∀ C : Vec, C.size = 25 → (∀ j, rd C j = if j ∈ l then rd B j else rd A j) → Q vs [C] tr) :
    wp O (l.foldr (fun j => .seq (.put 0 (.lit j) (E j))) .skip) vs [A] tr Q H := by
  induction l generalizing A with
  | nil => exact wp_skip (k A hA fun _ => by simp)
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    refine wp_seq (wp_put (A := A) rfl hA Val.lit (hE j _) hj (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ (by rw [size_wr]; exact hA)
      fun C c h => k C c fun i => ?_))
    rw [h i, rd_wr]
    by_cases p : i ∈ l
    · simp [p]
    · by_cases e : i = j
      · subst e; simp [p, hA, hj]
      · simp [p, e]
theorem on_keccak : Kp.keccak_f.on π = { Kp.keccak_f with body := table π } := by
  unfold Proc.on Proc.with; rw [if_pos (show Kp.keccak_f.head.name = "keccak_f" from rfl)]
theorem table_does {a : Array Nat} (ha : a.size = 25) : (Kp.keccak_f.on π).Does O [] [a] fun _ out => out 0 = onLanes π a := by
  rw [on_keccak]
  intro tr
  have n : 25 ≤ (Kp.keccak_f.head.frameV []).length := by decide +kernel
  show wp O (tableOf _) (Kp.keccak_f.head.frameV []) [a] tr _ _
  generalize Kp.keccak_f.head.frameV [] = vs at n
  refine wp_seq (wp_unroll (n := 0) Val.lit Val.lit rfl (wp_seq (loads_wp ha _ (fun j hj => List.mem_range.1 hj) vs n fun ws h => ?_)))
  refine stores_wp (B := onLanes π a) (fun j _ => pick_univ (fun i hi => by rw [h i, if_pos (List.mem_range.2 hi)]) ha j) _
    (fun j hj => List.mem_range.1 hj) a ha fun C c e => ⟨rfl, 0, Val.lit, ?_⟩
  exact vec_ext (c.trans (size_onLanes a).symm) fun i hi => by
    show rd C i = _
    rw [e i, if_pos (List.mem_range.2 (c ▸ hi))]
theorem flat_does {a : Array Nat} (ha : a.size = 25) :
    Proc.Does { Kp.keccak_f with body := flat } O [] [a] fun _ out => out 0 = zeros 25 := by
  intro tr
  have n : 25 ≤ (Kp.keccak_f.head.frameV []).length := by decide +kernel
  show wp O (tableOf _) (Kp.keccak_f.head.frameV []) [a] tr _ _
  generalize Kp.keccak_f.head.frameV [] = vs at n
  refine wp_seq (wp_unroll (n := 0) Val.lit Val.lit rfl (wp_seq (loads_wp ha _ (fun j hj => List.mem_range.1 hj) vs n fun ws h => ?_)))
  refine stores_wp (B := zeros 25) (fun j _ => Val.lit.cast (rd_zeros ..).symm) _
    (fun j hj => List.mem_range.1 hj) a ha fun C c e => ⟨rfl, 0, Val.lit, ?_⟩
  exact vec_ext (c.trans size_zeros.symm) fun i hi => by
    show rd C i = _
    rw [e i, if_pos (List.mem_range.2 (c ▸ hi))]
end Threshold.Lang
