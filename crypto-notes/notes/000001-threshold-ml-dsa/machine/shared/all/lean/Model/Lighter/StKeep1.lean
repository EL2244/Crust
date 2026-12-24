import Model.Lighter.StDef
import Model.Lighter.GaRec
/-! Independent draws along lists and pools. -/
namespace Lighter.StK
open Skel Sig E2E Classical Skel.Dist Skel.Prog
variable {α β : Type}
theorem E_nil (f : α → Dist β) (G : List β → Rat) : (each f []).E G = G [] := E_pure _ _
theorem E_cons (f : α → Dist β) (a : α) (l : List α) (G : List β → Rat) :
    (each f (a :: l)).E G = (f a).E fun b => (each f l).E fun r => G (b :: r) := by simp only [each, E_bind, E_map]
theorem each_mass {f : α → Dist β} (h : ∀ a, (f a).mass = 1) : ∀ l, (each f l).mass = 1
  | [] => by simp [each, mass]
  | a :: l => PF.mass_bind (h a) fun _ => by rw [PF.mass_map]; exact each_mass h l
theorem each_append (f : α → Dist β) : ∀ (l l' : List α) (G : List β → Rat),
    (each f (l ++ l')).E G = (each f l).E fun r => (each f l').E fun r' => G (r ++ r')
  | [], l', G => by simp only [List.nil_append, E_nil]
  | a :: l, l', G => by
    simp only [List.cons_append, E_cons]
    exact E_congr _ fun b => each_append f l l' fun r => G (b :: r)
theorem each_congr {f g : α → Dist β} : ∀ (l : List α), (∀ a ∈ l, f a = g a) → each f l = each g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [each]
    rw [h a List.mem_cons_self, each_congr l fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem each_supp {f : α → Dist β} : ∀ {l : List α} {r : List β}, (each f l).Supp r →
    r.length = l.length ∧ ∀ (i : Nat) a, l[i]? = some a → ∃ b, r[i]? = some b ∧ (f a).Supp b
  | [], r, h => by rw [supp_pure h]; exact ⟨rfl, fun i a e => by simp at e⟩
  | a :: l, r, h => by
    obtain ⟨x, hx, h⟩ := supp_bind h
    obtain ⟨r', hr, rfl⟩ := supp_map h
    obtain ⟨h1, h2⟩ := each_supp hr
    refine ⟨by simp [h1], fun i c e => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact ⟨x, rfl, hx⟩
    | succ i => exact h2 i c (by simpa using e)
theorem each_set (f : α → Dist β) {a₀ : α} (h0 : (f a₀).mass = 1) (a : α) : ∀ (l : List α) (p : Nat), p < l.length → ∀ F : List β → Rat,
    (each f (l.set p a)).E F = (f a).E fun b => (each f (l.set p a₀)).E fun r => F (r.set p b)
  | [], _, h, _ => by simp at h
  | c :: l, 0, _, F => by
    simp only [List.set_cons_zero, E_cons]
    exact E_congr _ fun b => (PF.E_one h0 _).symm
  | c :: l, p + 1, h, F => by
    simp only [List.set_cons_succ, E_cons]
    rw [E_comm (f a)]
    exact E_congr _ fun x => each_set f h0 a l p (by simpa using h) fun r => F (x :: r)
theorem prod_each {γ : Type} (d : Nat → Dist α) (e₀ : Nat → α) (f : Nat → α → Dist γ) : ∀ (u : List Nat), u.Nodup → ∀ G : List γ → Rat,
    (prodF d e₀ u).E (fun y => (each (fun a => f a (y a)) u).E G) = (each (fun a => (d a).bind (f a)) u).E G
  | [], _, G => by simp only [prodF, E_pure, E_nil]
  | j :: u, h, G => by
    have h' := List.nodup_cons.1 h
    simp only [prodF, E_bind, E_map, E_cons, setAt_self]
    refine E_congr _ fun x => ?_
    rw [E_comm (prodF d e₀ u)]
    refine E_congr _ fun b => ?_
    rw [← prod_each d e₀ f u h'.2 fun r => G (b :: r)]
    refine E_congr _ fun e => ?_
    rw [each_congr (g := fun a => f a (e a)) u fun a ha => by rw [setAt_ne _ _ fun z : a = j => h'.1 (z ▸ ha)]]

/-- A draw for each entry of a pool. -/
def pl (g : α → Dist β) (p : Pool α) : Dist (Pool β) := each (fun e => (g e.2).map fun x => (e.1, x)) p
theorem pl_nil (g : α → Dist β) (G : Pool β → Rat) : (pl g []).E G = G [] := E_pure _ _
theorem pl_cons (g : α → Dist β) (e : (Nat × Nat) × α) (p : Pool α) (G : Pool β → Rat) :
    (pl g (e :: p)).E G = (g e.2).E fun x => (pl g p).E fun r => G ((e.1, x) :: r) := by simp only [pl, E_cons, E_map]
theorem pl_append (g : α → Dist β) (p p' : Pool α) (G : Pool β → Rat) :
    (pl g (p ++ p')).E G = (pl g p).E fun r => (pl g p').E fun r' => G (r ++ r') := each_append _ _ _ _
variable {g : α → Dist β}
theorem pl_mass (h : ∀ a, (g a).mass = 1) (p : Pool α) : (pl g p).mass = 1 := each_mass (fun e => by rw [PF.mass_map]; exact h _) p
theorem pl_filter (h : ∀ a, (g a).mass = 1) (j : Nat × Nat) : ∀ (p : Pool α) (G : Pool β → Rat),
    (pl g p).E (fun r => G (r.filter (·.1 ≠ j))) = (pl g (p.filter (·.1 ≠ j))).E G
  | [], G => by simp only [pl_nil, List.filter_nil]
  | e :: p, G => by
    by_cases c : e.1 = j
    · simp only [pl_cons, List.filter_cons, c, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
      rw [PF.E_one (h _)]; exact pl_filter h j p G
    · simp only [pl_cons, List.filter_cons, c, ne_eq, not_false_eq_true, decide_true, if_true]
      exact E_congr _ fun x => pl_filter h j p fun r => G ((e.1, x) :: r)
theorem pl_take (h : ∀ a, (g a).mass = 1) (j : Nat × Nat) : ∀ (p : Pool α) (G : Option β → Pool β → Rat),
    (pl g p).E (fun r => G (r.lookup j) (r.filter (·.1 ≠ j))) = match p.lookup j with
      | none => (pl g (p.filter (·.1 ≠ j))).E (G none)
      | some n => (g n).E fun x => (pl g (p.filter (·.1 ≠ j))).E (G (some x))
  | [], G => by simp only [pl_nil, List.filter_nil, List.lookup_nil]
  | (i, n) :: p, G => by
    by_cases c : i = j
    · subst c
      simp only [pl_cons, List.filter_cons, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false, List.lookup_cons, beq_self_eq_true]
      exact E_congr _ fun x => pl_filter h i p (G (some x))
    · have c' : (j == i) = false := by simpa using fun z : j = i => c z.symm
      simp only [pl_cons, List.filter_cons, c, ne_eq, not_false_eq_true, decide_true, if_true, List.lookup_cons, c']
      have ih := fun x => pl_take h j p fun o r => G o ((i, x) :: r)
      simp only [ne_eq] at ih
      rw [E_congr _ ih]
      cases p.lookup j with
      | none => rfl
      | some m => exact E_comm _ _ _
theorem pl_takeAll (h : ∀ a, (g a).mass = 1) : ∀ (js : List (Nat × Nat)) (p : Pool α) (G : Option (List β × Pool β) → Rat),
    (pl g p).E (fun r => G (takeAll js r)) = match takeAll js p with
      | none => G none
      | some x => (each g x.1).E fun gs => (pl g x.2).E fun r => G (some (gs, r))
  | [], p, G => by simp only [takeAll, E_nil]
  | j :: l, p, G => by
    simp only [takeAll]
    rw [pl_take h j p fun o r => G (o.bind fun n => (takeAll l r).map fun t => (n :: t.1, t.2))]
    cases p.lookup j with
    | none => simp only [Option.bind_none]; exact PF.E_one (pl_mass h _) _
    | some n =>
      simp only [Option.bind_some]
      rw [E_congr _ fun x => pl_takeAll h l _ fun o => G (o.map fun t => (x :: t.1, t.2))]
      cases takeAll l (p.filter (·.1 ≠ j)) with
      | none => simp only [Option.map_none]; exact PF.E_one (h _) _
      | some t => simp only [Option.map_some, E_cons]
theorem pl_range (b : Nat) (n : Nat → α) : ∀ (m s : Nat) (G : Pool β → Rat),
    (pl g ((List.range' s m).map fun a => ((b, a), n a))).E G
      = (each (fun a => g (n a)) (List.range' s m)).E fun gs => G ((gs.zipIdx s).map fun x => ((b, x.2), x.1))
  | 0, s, G => by simp only [List.range'_zero, List.map_nil, pl_nil, E_nil, List.zipIdx_nil]
  | m + 1, s, G => by
    simp only [List.range'_succ, List.map_cons, pl_cons, E_cons, List.zipIdx_cons]
    exact E_congr _ fun x => pl_range b n m (s + 1) fun r => G (((b, s), x) :: r)
end Lighter.StK
