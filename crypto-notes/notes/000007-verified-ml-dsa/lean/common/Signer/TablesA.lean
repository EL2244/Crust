import Signer.TablesDef
import Quant.Poly
/-! Polynomials over extensions of a finite field give tables that are uniform on k points at a time. -/
namespace MlDsa.Signer.Once
open Skel Skel.Q Skel.Dist Classical Quant Target Lean.Grind
open Problems (unifT unifNat)
open FinSum (FinT univ peval card)

structure Base.Ok (K : Base) (s : Nat) : Prop where
  field : IsField K.L.T
  law : ∀ g : Nat → Rat, (unifT K.L.T).E (fun a => g (K.num a)) = (unifNat s).E g
  back : ∀ b < 256, K.num (K.ofNum b) = b
variable {K : Base} {s : Nat} (h : K.Ok s)
include h
theorem rise_field : ∀ n, IsField (rise K n).T
  | 0 => h.field
  | n + 1 => (rise_field n).ext (missed_spec (rise_field n))
omit h in
theorem unif_pair {α β : Type} [FinT α] [FinT β] (g : α × β → Rat) :
    (unifT (α × β)).E g = (unifT α).E fun a => (unifT β).E fun b => g (a, b) := by
  have l : (univ (α × β)).length = (univ α).length * (univ β).length := FinSum.length_pairs ..
  have s : lsum (univ (α × β)) g = lsum (univ α) fun a => lsum (univ β) fun b => g (a, b) := by
    show lsum (FinSum.pairs _ _) _ = _
    unfold FinSum.pairs
    simp only [lsum_flatMap, lsum_map]
  simp only [unifT, E_unif, lsum_mul_left]
  rw [s, l, Rat.natCast_mul, Rat.inv_mul_rev]
  grind
theorem coords_law : ∀ (n) (G : List Nat → Rat), (unifT (rise K n).T).E (fun a => G (coords K n a)) = (iid (unifNat s) (2 ^ n)).E G
  | 0, G => by
    refine (h.law fun x => G [x]).trans ?_
    simp only [Nat.pow_zero, iid, E_bind, E_map, E_pure]
  | n + 1, G => by
    rw [Nat.pow_succ, Nat.mul_two, Orc.iid_add, ← coords_law n]
    refine (unif_pair (α := (rise K n).T) (β := (rise K n).T) _).trans (E_congr _ fun a => ?_)
    exact coords_law n fun l => G (coords K n a ++ l)
theorem coords_pack : ∀ (n) (l : List Nat), (∀ b ∈ l, b < 256) → coords K n (pack K n l) = (List.range (2 ^ n)).map (l.getD · 0)
  | 0, l, hl => by
    refine congrArg (fun x => [x]) (h.back _ ?_)
    cases l with
    | nil => decide
    | cons b l => exact hl b List.mem_cons_self
  | n + 1, l, hl => by
    show coords K n (pack K n l) ++ coords K n (pack K n (l.drop (2 ^ n))) = _
    rw [coords_pack n l hl, coords_pack n _ fun b m => hl b (List.mem_of_mem_drop m), Nat.pow_succ, Nat.mul_two, List.range_add,
      List.map_append, List.map_map]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem pack_inj {n : Nat} {l m : List Nat} (hl : ∀ b ∈ l, b < 256) (hm : ∀ b ∈ m, b < 256) (e : l.length = m.length) (le : l.length ≤ 2 ^ n)
    (z : pack K n l = pack K n m) : l = m := by
  have a := congrArg (coords K n) z
  rw [coords_pack h n l hl, coords_pack h n m hm, List.map_inj_left] at a
  refine List.ext_getElem e fun i x y => ?_
  have := a i (List.mem_range.2 (by omega))
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem x, List.getElem?_eq_getElem y, Option.getD_some] using this
omit h

variable {J V : Type}
/-- The value at a point has the law μ and is independent of the values at fewer than k others. -/
structure New (μ : Dist V) (k : Nat) (D : Dist (J → V)) : Prop where
  mass : D.mass = 1
  new : ∀ x, ∀ S : List J, x ∉ S → S.length < k → ∀ (g : V → Rat) (G : (J → V) → Rat), (∀ h h', (∀ z ∈ S, h z = h' z) → G h = G h') →
    D.E (fun h => g (h x) * G h) = μ.E g * D.E G
theorem New.wise {μ : Dist V} {k : Nat} {D D' : Dist (J → V)} (a : New μ k D) (b : New μ k D') : Wise k D D' := fun l hl => by
  unfold Dist.Pr
  induction l with
  | nil => exact a.mass.trans b.mass.symm
  | cons e l ih =>
    have ih := ih (Nat.le_of_succ_le hl)
    have s : ∀ h : J → V, ind ((e :: l).all fun e => h e.1 = e.2) = ind (h e.1 = e.2) * ind (l.all fun e => h e.1 = e.2) := fun h => by
      by_cases c : h e.1 = e.2 <;> simp [c]
    simp only [s]
    by_cases m : e.1 ∈ l.map (·.1)
    · obtain ⟨e', m, w⟩ := List.mem_map.1 m
      have t : ∀ h : J → V, ind (h e.1 = e.2) * ind (l.all fun e => h e.1 = e.2) = ind (e'.2 = e.2) * ind (l.all fun e => h e.1 = e.2) :=
        fun h => by
          cases c : l.all fun e => decide (h e.1 = e.2)
          · simp
          · rw [← w, _root_.of_decide_eq_true (List.all_eq_true.1 c e' m)]
      simp only [t, E_mul_left, ih]
    · have loc : ∀ h h' : J → V, (∀ z ∈ l.map (·.1), h z = h' z) →
          ind (l.all fun e => h e.1 = e.2) = ind (l.all fun e => h' e.1 = e.2) := fun h h' w =>
        congrArg ind (Bool.eq_iff_iff.2 (by
          simp only [List.all_eq_true]
          exact forall_congr' fun x => forall_congr' fun m => by rw [w _ (List.mem_map_of_mem m)]))
      have n : (l.map (·.1)).length < k := by rw [List.length_map]; exact hl
      rw [a.new _ _ m n (fun y => ind (y = e.2)) _ loc, b.new _ _ m n (fun y => ind (y = e.2)) _ loc, ih]
theorem prod_new [DecidableEq J] {μ : Dist V} (hμ : μ.mass = 1) (e₀ : J → V) {u : List J} (hn : u.Nodup) (all : ∀ x, x ∈ u) (k : Nat) :
    New μ k (prodF (fun _ => μ) e₀ u) where
  mass := prodF_mass _ (fun _ => hμ) u
  new x S hS _ g G hG := by
    have e : ∀ (f : J → V) y, G (setAt f x y) = G (setAt f x (e₀ x)) := fun f y => hG _ _ fun z hz => by
      have n : z ≠ x := fun c => hS (c ▸ hz)
      rw [setAt_ne _ _ n, setAt_ne _ _ n]
    rw [prodF_extract _ e₀ hn (all x) (e₀ x), prodF_extract _ e₀ hn (all x) (e₀ x) G]
    simp only [setAt_self, e, E_mul_left, E_mul_right, E_const, hμ, Rat.one_mul]
theorem family_new (h : K.Ok s) {n : Nat} (k : Nat) {name : J → Bytes} (hi : ∀ x y, pack K n (name x) = pack K n (name y) → x = y)
    {φ : List Nat → V} {μ : Dist V} (hφ : ∀ g : V → Rat, (iid (unifNat s) (2 ^ n)).E (fun l => g (φ l)) = μ.E g) :
    New μ k (family K n k name φ) where
  mass := (E_map ..).trans (iid_mass k)
  new x S hS hk g G hG := by
    unfold family
    rw [E_map, E_map, ← hφ, ← coords_law h]
    refine poly_fresh (rise_field h n) (pack K n (name x)) (S.map fun z => pack K n (name z)) (fun m => ?_)
      (by rw [List.length_map]; exact hk) (fun a => g (φ (coords K n a)))
      (fun p => G fun x => φ (coords K n (p (pack K n (name x))))) fun p p' w => hG _ _ fun z hz => ?_
    · obtain ⟨y, m, e⟩ := List.mem_map.1 m
      exact hS (hi y x e ▸ m)
    · rw [w _ (List.mem_map_of_mem (f := fun z => pack K n (name z)) hz)]
theorem New.congr {μ : Dist V} {k : Nat} {D D' : Dist (J → V)} (a : New μ k D) (e : ∀ G, D'.E G = D.E G) : New μ k D' :=
  ⟨(e _).trans a.mass, fun x S b c g G hG => by rw [e, e]; exact a.new x S b c g G hG⟩

theorem deg_all (l : List (J × V)) : Deg l.length fun h : J → V => ind (l.all fun e => h e.1 = e.2) := by
  induction l with
  | nil => exact .const 0 1
  | cons e l ih => exact (ih.pin e.1 e.2).congr fun h => by by_cases c : h e.1 = e.2 <;> simp [c]
theorem deg_emb {J' V' : Type} {d : Nat} {f : (J → V) → Rat} (hf : Deg d f) (emb : (J' → V') → J → V)
    (he : ∀ x v, (∃ j w, ∃ b : Prop, ∀ t, emb t x = v ↔ t j = w ∧ b) ∨ ∃ b : Prop, ∀ t, emb t x = v ↔ b) : Deg d fun t => f (emb t) := by
  induction hf with
  | const d c => exact .const d c
  | add _ _ a b => exact a.add b
  | @pin d f x v _ a =>
    rcases he x v with ⟨j, w, b, e⟩ | ⟨b, e⟩ <;> by_cases c : b
    · exact (a.pin j w).congr fun t => by simp only [e, c, and_true]
    · exact (Deg.const _ 0).congr fun t => by simp only [e, c, and_false, if_false]
    · exact (a.more (Nat.le_succ _)).congr fun t => by simp only [e, c, if_true]
    · exact (Deg.const _ 0).congr fun t => by simp only [e, c, if_false]
theorem Wise.eq {k d : Nat} {D D' : Dist (J → V)} (w : Wise k D D') {f : (J → V) → Rat} (hf : Deg d f) (l : d ≤ k) : D.E f = D'.E f := by
  have := w.deg hf [] (by simpa using l)
  simpa only [List.all_nil, ind_true, Rat.one_mul] using this

theorem pieces_law (d : Dist Nat) (hd : d.mass = 1) (m : Nat) : ∀ (n N : Nat), m * n ≤ N → ∀ G : List Bytes → Rat,
    (iid d N).E (fun l => G (pieces m n l)) = (iid (iid d m) n).E G
  | 0, N, _, G => by simp only [pieces, iid, E_pure, E_const, Orc.iid_mass hd, Rat.one_mul]
  | n + 1, N, le, G => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ N by rw [Nat.mul_succ] at le; omega)
    rw [Orc.iid_add, iid, E_bind]
    refine E_congr_supp fun a ha => ?_
    rw [E_map, ← pieces_law d hd m n r (by rw [Nat.mul_succ] at le; omega)]
    have z := (Orc.iid_supp ha).1
    exact E_congr _ fun b => by rw [pieces, List.take_left' z, List.drop_left' z]
end MlDsa.Signer.Once
