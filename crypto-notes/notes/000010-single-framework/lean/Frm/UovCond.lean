import Base.Unif
namespace Frm.Ov
open Skel Skel.Dist Arith Unif Classical
variable {α β : Type}

/-- The uniform distribution on the elements with the property p. It is empty if there are none. -/
noncomputable def cond [FinT α] (p : α → Prop) : Dist α := unif ((univ α).filter fun a => decide (p a))

theorem supp_cond [FinT α] {p : α → Prop} {a : α} (h : (cond p).Supp a) : p a := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
  cases e; exact of_decide_eq_true (List.mem_filter.1 hy).2
theorem cond_mass [FinT α] {p : α → Prop} (h : ∃ a, p a) : (cond p).mass = 1 :=
  let ⟨a, ha⟩ := h
  mass_unif (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_univ a, decide_eq_true ha⟩))
theorem cond_bij [FinT α] [FinT β] {p : α → Prop} {q : β → Prop} (f : α → β) (g : β → α) (h1 : ∀ a, g (f a) = a)
    (h2 : ∀ b, f (g b) = b) (h : ∀ a, p a ↔ q (f a)) (G : β → Rat) : (cond p).E (fun a => G (f a)) = (cond q).E G := by
  have e : (((univ α).filter fun a => decide (p a)).map f).Perm ((univ β).filter fun b => decide (q b)) :=
    (List.perm_ext_iff_of_nodup (nodup_map_of_injOn f (nodup_univ.sublist List.filter_sublist) fun a _ b _ e => by
      rw [← h1 a, e, h1]) (nodup_univ.sublist List.filter_sublist)).2 fun b => by
      simp only [List.mem_map, List.mem_filter, mem_univ, decide_eq_true_eq, true_and]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ (h a).1 ha, fun hb => ⟨g b, (h _).2 ((h2 b).symm ▸ hb), h2 b⟩⟩
  unfold cond
  rw [E_unif, E_unif, ← lsum_perm' e, Skel.lsum_map, ← e.length_eq, List.length_map]

theorem lsum_split (l : List α) (p : α → Prop) (f : α → Rat) (c : Rat) : Skel.lsum l (fun a => if p a then f a else c) +
    (l.filter fun a => decide (p a)).length * c = Skel.lsum (l.filter fun a => decide (p a)) f + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp only [Skel.lsum_cons, List.filter_cons, h, decide_true, if_true, List.length_cons, Rat.natCast_add]; grind
    · simp only [Skel.lsum_cons, List.filter_cons, h, decide_false, if_false, List.length_cons, Rat.natCast_add,
        Bool.false_eq_true]; grind
/-- One round of resampling: draw a uniform element, keep it if it has the property p, and otherwise draw from D. -/
noncomputable def retry [FinT α] (p : α → Prop) (D : Dist α) : Dist α := (unifT α).bind fun a => if p a then .pure a else D
/-- **Resampling until p holds**: if some element has the property p, then cond p is the one solution of D = retry p D. -/
theorem retry_iff [FinT α] {p : α → Prop} (h : ∃ a, p a) (D : Dist α) : Eqv D (retry p D) ↔ Eqv D (cond p) := by
  obtain ⟨a, ha⟩ := h
  have ne : ∀ {l : List α}, a ∈ l → (l.length : Rat) ≠ 0 := fun m e =>
    List.ne_nil_of_mem m (List.length_eq_zero_iff.1 (Rat.natCast_eq_zero_iff.1 e))
  have n1 := Rat.mul_inv_cancel _ (ne (mem_univ a))
  have n2 := Rat.mul_inv_cancel _ (ne (List.mem_filter.2 ⟨mem_univ a, (decide_eq_true ha : decide (p a) = true)⟩ :
    a ∈ (univ α).filter fun a => decide (p a)))
  have e : ∀ f, (retry p D).E f = ((univ α).length : Rat)⁻¹ * Skel.lsum (univ α) fun a => if p a then f a else D.E f := fun f => by
    unfold retry unifT; rw [E_bind, E_unif]; congr 1
    exact Skel.lsum_congr fun a _ => by split <;> simp
  refine forall_congr' fun f => ?_
  have s := lsum_split (univ α) p f (D.E f)
  unfold cond
  rw [e, E_unif]
  generalize Skel.lsum (univ α) _ = x at *
  generalize Skel.lsum (List.filter _ _) f = y at *
  generalize D.E f = z at *
  generalize (((univ α).filter _).length : Rat) = c at *
  generalize ((univ α).length : Rat) = n at *
  constructor <;> intro k
  · have : x = n * z := by rw [k]; grind
    have : c * z = y := by grind
    rw [← this]; grind
  · have : y = c * z := by rw [k]; grind
    have : x = n * z := by grind
    rw [this]; grind

/-- A signer that gives up after n rounds. -/
noncomputable def tries [FinT α] (p : α → Prop) : Nat → Dist α | 0 => .zero | n + 1 => retry p (tries p n)
/-- It outputs cond p, unless all n rounds fail. -/
theorem tries_eq [FinT α] {p : α → Prop} (h : ∃ a, p a) (n : Nat) (f : α → Rat) :
    (tries p n).E f = (1 - (unifT α).Pr (fun a => decide (¬ p a)) ^ n) * (cond p).E f := by
  have e : ∀ D : Dist α, (retry p D).E f = (unifT α).E (fun a => if p a then f a else 0) +
      (unifT α).Pr (fun a => decide (¬ p a)) * D.E f := fun D => by
    unfold retry Pr; rw [E_bind, ← E_mul_right, ← E_add]
    exact E_congr _ fun a => by by_cases c : p a <;> simp [c]
  have c := ((retry_iff h _).2 (Eqv.refl _) f).trans (e _)
  induction n with
  | zero => simp [tries]
  | succ n ih => rw [tries, e, ih, Rat.pow_succ]; grind

def funs (l : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => (pairs l (funs l n)).map fun x => Fin.cases x.1 x.2
instance [FinT α] (n : Nat) : FinT (Fin n → α) where
  elems := funs (univ α) n
  nodup := by
    induction n with
    | zero => simp [funs]
    | succ n ih =>
      exact nodup_map_of_injOn _ (nodup_pairs nodup_univ ih) fun a _ b _ e =>
        Prod.ext (congrFun e 0) (funext fun i => congrFun e i.succ)
  complete := by
    induction n with
    | zero => exact fun f => List.mem_singleton.2 (funext fun i => i.elim0)
    | succ n ih =>
      exact fun f => List.mem_map.2 ⟨(f 0, fun i => f i.succ), mem_pairs.2 ⟨mem_univ _, ih _⟩,
        funext fun i => by cases i using Fin.cases <;> rfl⟩

end Frm.Ov
