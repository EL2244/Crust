import Frm.LssInst
import Frm.ConSplit
namespace Frm.Con
open Skel Frm.Lss Lean.Grind
variable {Pt Pb X K : Type} [CommRing K]

theorem ksum_app {ι : Type} (l l' : List ι) (f : ι → K) : ksum (l ++ l') f = ksum l f + ksum l' f := by
  induction l with
  | nil => simp only [ksum, List.nil_append, List.foldr_nil]; grind
  | cons a l ih => simp only [ksum, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]; grind
theorem ksum_lc {ι : Type} (l : List ι) (f g h : ι → K) (r : K) (e : ∀ j ∈ l, h j = f j + r * g j) :
    ksum l h = ksum l f + r * ksum l g := by
  induction l with
  | nil => simp only [ksum, List.foldr_nil]; grind
  | cons a l ih =>
    have := ih fun j hj => e j (List.mem_cons_of_mem _ hj)
    have ea := e a List.mem_cons_self
    simp only [ksum, List.foldr_cons] at this ⊢; rw [this, ea]; grind
def pol (n : Nat) (b : Nat → K) (x : K) : K := ksum (List.range n) fun j => x ^ (j + 1) * b j
theorem pol_pad (n : Nat) (b : Nat → K) (x : K) : pol (n + 1) (fun j => if j < n then b j else 0) x = pol n b x := by
  unfold pol
  rw [List.range_succ, ksum_app, ksum_lc (List.range n) (fun j => x ^ (j + 1) * b j) (fun _ => 0) _ 0
    fun j hj => by simp only [if_pos (List.mem_range.1 hj)]; grind]
  simp only [ksum, List.foldr_cons, List.foldr_nil, Nat.lt_irrefl, if_false]; grind
theorem pol_up (n : Nat) (b : Nat → K) (x : K) : pol (n + 1) (fun j => match j with | 0 => 1 | j + 1 => b j) x = x * (1 + pol n b x) := by
  unfold pol
  rw [List.range_succ_eq_map]
  show x ^ (0 + 1) * 1 + ksum ((List.range n).map Nat.succ) _ = _
  rw [Lss.ksum_map, ksum_lc (List.range n) (fun _ => 0) (fun j => x ^ (j + 1) * b j) _ x fun j _ => by
    show x ^ (j + 1 + 1) * b j = _; grind, ksum_lc (List.range n) (fun _ => 0) (fun _ => 0) (fun _ => (0 : K)) (-1) fun _ _ => by grind]
  grind
/-- The product of the factors 1 + γ c · x. -/
def ell (γ : Pt → K) (C : List Pt) (x : K) : K := C.foldr (fun c p => (1 + γ c * x) * p) 1
theorem ell_pol (γ : Pt → K) (C : List Pt) : ∃ b, ∀ x, ell γ C x = 1 + pol C.length b x := by
  induction C with
  | nil => exact ⟨fun _ => 0, fun x => by simp only [ell, pol, ksum, List.foldr_nil, List.length_nil, List.range_zero]; grind⟩
  | cons c C ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨fun j => (if j < C.length then b j else 0) + γ c * (match j with | 0 => 1 | j + 1 => b j), fun x => ?_⟩
    have := ksum_lc (List.range (C.length + 1)) (fun j => x ^ (j + 1) * (if j < C.length then b j else 0))
      (fun j => x ^ (j + 1) * (match j with | 0 => 1 | j + 1 => b j))
      (fun j => x ^ (j + 1) * ((if j < C.length then b j else 0) + γ c * (match j with | 0 => 1 | j + 1 => b j))) (γ c)
      fun j _ => by grind
    have p := pol_pad C.length b x
    have u := pol_up C.length b x
    show (1 + γ c * x) * ell γ C x = 1 + pol (C.length + 1) _ x
    unfold pol at p u hb ⊢
    rw [this, p, u, hb]; grind
theorem ell_kills [Mod K X] (γ : Pt → K) {C : List Pt} {c : Pt} (h : c ∈ C) {t : K} (e : ∀ x : X, Mod.smul (1 + γ c * t) x = 0)
    (x : X) : Mod.smul (ell γ C t) x = 0 := by
  induction C with
  | nil => cases h
  | cons a C ih =>
    show Mod.smul ((1 + γ a * t) * ell γ C t) x = 0
    rw [Mod.mul_smul]
    rcases List.mem_cons.1 h with rfl | h
    · exact e _
    · rw [ih h, smul_zero]

/-- **Shamir sharing at degree |C|**, for a list C that holds all corrupt parties and points on C that act invertibly on X. -/
theorem shamir_splits [Mod K X] (cor : Pt → Bool) (gen : Dist X) (pub : X → Pb) {uX : List X}
    (hs : ∀ (t : X) (G : X → Rat), (Dist.unif uX).E (fun z => G (z + t)) = (Dist.unif uX).E G) (pt γ : Pt → K) (C : List Pt)
    (hC : ∀ i, cor i = true → i ∈ C) (hγ : ∀ c ∈ C, ∀ x : X, Mod.smul (1 + γ c * pt c) x = 0) :
    Splits cor (linDeal gen pub uX (fun i j => pt i ^ (j + 1)) (List.range C.length) fun _ => (1 : K))
      (linSplit gen pub fun i => ell γ C (pt i)) ((coinsJ K uX (List.range C.length)).map (row (fun i j => pt i ^ (j + 1)) (List.range C.length)))
      fun a j => a j :=
  let ⟨b, hb⟩ := ell_pol γ C
  linear_splits cor gen pub _ _ _ hs List.nodup_range b (fun i => hb (pt i)) fun i h => ell_kills γ (hC i h) (hγ i (hC i h))

end Frm.Con
