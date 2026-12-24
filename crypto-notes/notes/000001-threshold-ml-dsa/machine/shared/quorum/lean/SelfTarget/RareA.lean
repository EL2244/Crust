import SelfTarget.Deg
import SelfTarget.InjDef
/-! Induction over trees and degrees with fixed entries, and one entry of a table drawn first. -/
namespace Threshold.Target
open Skel Skel.Dist Classical
variable {T V : Type}

theorem Tree.fix {k : Nat} {c : Rat} {f : (T → V) → Rat} (h : Tree k c f) (x : T) (s : V) :
    Tree k c fun F => f (setAt F x s) := by
  induction h with
  | leaf k a b => exact .leaf k a b
  | add _ _ a b => exact .add a b
  | more _ a b ih => exact .more ih a b
  | read y g _ ih =>
    by_cases e : y = x
    · subst e; simp only [setAt_self]; exact .more (ih s) (Nat.le_succ _) Rat.le_refl
    · simp only [setAt_ne _ _ e]; exact .read y (fun s' F => g s' (setAt F x s)) ih
theorem Deg.fix {d : Nat} {f : (T → V) → Rat} (h : Deg d f) (x : T) (s : V) : Deg d fun F => f (setAt F x s) := by
  induction h with
  | const d c => exact .const d c
  | add _ _ a b => exact .add a b
  | pin y s' _ ih =>
    by_cases e : y = x
    · subst e
      simp only [setAt_self]
      by_cases z : s = s'
      · simp only [if_pos z]; exact ih.more (Nat.le_succ _)
      · simp only [if_neg z]; exact .const _ 0
    · simp only [setAt_ne _ _ e]; exact .pin y s' ih
theorem Tree.ind {P : Nat → Rat → ((T → V) → Rat) → Prop} (leaf : ∀ k c x, 0 ≤ x → x ≤ c → P k c fun _ => x)
    (add : ∀ k c c' f g, Tree k c f → Tree k c' g → P k c f → P k c' g → P k (c + c') fun F => f F + g F)
    (more : ∀ k k' c c' f, Tree k c f → P k c f → k ≤ k' → c ≤ c' → P k' c' f)
    (read : ∀ k c x (g : V → (T → V) → Rat), (∀ s, Tree k c fun F => g s (setAt F x s)) →
      (∀ s, P k c fun F => g s (setAt F x s)) → P (k + 1) c fun F => g (F x) F)
    {k c f} (h : Tree k c f) : P k c f := by
  have main : ∀ n k c f, Tree k c f → k < n → P k c f := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => nomatch h
    | succ n ihn =>
      intro k c f h
      induction h with
      | leaf k a b => exact fun _ => leaf k _ _ a b
      | add a b ia ib => exact fun l => add _ _ _ _ _ a b (ia l) (ib l)
      | more a b c' ih => exact fun l => more _ _ _ _ _ a (ih (by omega)) b c'
      | read x g a _ => exact fun l => read _ _ x g (fun s => (a s).fix x s) fun s => ihn _ _ _ ((a s).fix x s) (by omega)
  exact main _ k c f h (Nat.lt_succ_self k)
theorem Deg.ind {P : Nat → ((T → V) → Rat) → Prop} (const : ∀ d c, P d fun _ => c)
    (add : ∀ d f g, P d f → P d g → P d fun F => f F + g F)
    (pin : ∀ d (f : (T → V) → Rat) x s, P d (fun F => f (setAt F x s)) → P (d + 1) fun F => if F x = s then f F else 0)
    {d f} (h : Deg d f) : P d f := by
  have main : ∀ n d f, Deg d f → d < n → P d f := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => nomatch h
    | succ n ihn =>
      intro d f h
      induction h with
      | const d c => exact fun _ => const d c
      | add _ _ ia ib => exact fun l => add _ _ _ (ia l) (ib l)
      | pin x s a _ => exact fun l => pin _ _ x s (ihn _ _ (a.fix x s) (by omega))
  exact main _ d f h (Nat.lt_succ_self d)

theorem set_const (x : T) (v : V) : setAt (fun _ : T => v) x v = fun _ => v := funext fun y => by unfold setAt; split <;> rfl
theorem erase_ne {x y : T} (l : List T) (e : y ≠ x) : (y :: l).erase x = y :: l.erase x :=
  List.erase_cons_tail (by simpa using e)
theorem prod_pull (D : Dist V) (v₀ : V) {l : List T} {x : T} (hx : x ∈ l) (f : (T → V) → Rat) :
    (prodF (fun _ => D) (fun _ => v₀) l).E f =
      D.E fun v => (prodF (fun _ => D) (fun _ => v₀) (l.erase x)).E fun F => f (setAt F x v) := by
  induction l generalizing f with
  | nil => cases hx
  | cons y l ih =>
    by_cases e : y = x
    · subst e; simp only [List.erase_cons_head, prodF, E_bind, E_map]
    · have hx' := (List.mem_cons.1 hx).resolve_left (Ne.symm e)
      simp only [erase_ne l e, prodF, E_bind, E_map]
      rw [E_congr _ fun w => ih hx' _, E_comm]
      exact E_congr _ fun v => E_congr _ fun w => E_congr _ fun F => by rw [setAt_comm _ e]
theorem prod_out (D : Dist V) (v₀ : V) {l : List T} {x : T} (hx : x ∉ l) (f : (T → V) → Rat) :
    (prodF (fun _ => D) (fun _ => v₀) l).E f = (prodF (fun _ => D) (fun _ => v₀) l).E fun F => f (setAt F x v₀) := by
  induction l generalizing f with
  | nil => simp only [prodF, E_pure, set_const]
  | cons y l ih =>
    have e : y ≠ x := fun z => hx (z ▸ List.mem_cons_self)
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun w => (ih (fun m => hx (List.mem_cons_of_mem _ m)) _).trans (E_congr _ fun F => ?_)
    rw [setAt_comm _ e]
theorem inj_out (v₀ : V) {l : List T} {x : T} (hx : x ∉ l) (u : List V) (f : (T → V) → Rat) :
    (inj v₀ l u).E f = (inj v₀ l u).E fun F => f (setAt F x v₀) := by
  induction l generalizing f u with
  | nil => simp only [inj, E_pure, set_const]
  | cons y l ih =>
    have e : y ≠ x := fun z => hx (z ▸ List.mem_cons_self)
    simp only [inj, E_bind, E_map]
    refine E_congr _ fun w => (ih (fun m => hx (List.mem_cons_of_mem _ m)) _ _).trans (E_congr _ fun F => ?_)
    rw [setAt_comm _ e]
theorem supp_unif {u : List V} {v : V} (h : (unif u).Supp v) : v ∈ u := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨a, ha, e⟩ := List.mem_map.1 hw
  have e' : a = v := congrArg Prod.fst e
  exact e' ▸ ha
theorem lsum_erase {u : List V} (hu : u.Nodup) (w : V) (ψ : V → Rat) :
    lsum (u.erase w) ψ = lsum u fun v => if v = w then 0 else ψ v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have n := List.nodup_cons.1 hu
    by_cases e : a = w
    · subst e
      rw [List.erase_cons_head, lsum_cons, if_pos rfl, Rat.zero_add]
      exact lsum_congr fun v hv => (if_neg fun z : v = a => n.1 (z ▸ hv)).symm
    · rw [erase_ne u e, lsum_cons, lsum_cons, if_neg e, ih n.2]
theorem pair_swap {u : List V} (hu : u.Nodup) (φ : V → V → Rat) :
    ((unif u).E fun w => (unif (u.erase w)).E fun v => φ w v) = (unif u).E fun v => (unif (u.erase v)).E fun w => φ w v := by
  have a : ∀ ψ : V → V → Rat, ((unif u).E fun w => (unif (u.erase w)).E fun v => ψ w v) = (u.length : Rat)⁻¹ *
      (((u.length - 1 : Nat) : Rat)⁻¹ * lsum u fun w => lsum u fun v => if v = w then 0 else ψ w v) := fun ψ => by
    rw [E_unif]
    refine congrArg _ ?_
    rw [← lsum_mul_left]
    refine lsum_congr fun w hw => ?_
    rw [E_unif, List.length_erase_of_mem hw, lsum_erase hu]
  rw [a φ, a fun v w => φ w v, lsum_comm]
  refine congrArg _ (congrArg _ (lsum_congr fun w _ => lsum_congr fun v _ => ?_))
  by_cases e : v = w
  · rw [if_pos e, if_pos e.symm]
  · rw [if_neg e, if_neg (Ne.symm e)]
theorem inj_pull (v₀ : V) {l : List T} {x : T} (hx : x ∈ l) {u : List V} (hu : u.Nodup) (f : (T → V) → Rat) :
    (inj v₀ l u).E f = (unif u).E fun v => (inj v₀ (l.erase x) (u.erase v)).E fun F => f (setAt F x v) := by
  induction l generalizing f u with
  | nil => cases hx
  | cons y l ih =>
    by_cases e : y = x
    · subst e; simp only [List.erase_cons_head, inj, E_bind, E_map]
    · have hx' := (List.mem_cons.1 hx).resolve_left (Ne.symm e)
      simp only [erase_ne l e, inj, E_bind, E_map]
      rw [E_congr _ fun w => ih hx' (hu.erase w) _, pair_swap hu]
      refine E_congr _ fun v => E_congr _ fun w => ?_
      rw [List.erase_comm]
      exact E_congr _ fun F => by rw [setAt_comm _ e]
theorem inj_mass (v₀ : V) (l : List T) (u : List V) (h : l.length ≤ u.length) : (inj v₀ l u).mass = 1 := by
  induction l generalizing u with
  | nil => simp [inj, mass]
  | cons y l ih =>
    have ne : u ≠ [] := fun e => by subst e; simp at h
    refine Eq.trans ?_ (mass_unif ne)
    unfold mass
    simp only [inj, E_bind, E_map]
    refine E_congr_supp fun v hv => ih _ ?_
    rw [List.length_erase_of_mem (supp_unif hv)]
    simp at h; omega
theorem inj_supp (v₀ : V) {l : List T} (hl : l.Nodup) {u : List V} (hu : u.Nodup) {ι : T → V} (h : (inj v₀ l u).Supp ι) :
    (∀ x ∈ l, ι x ∈ u) ∧ ∀ x ∈ l, ∀ x' ∈ l, ι x = ι x' → x = x' := by
  induction l generalizing u ι with
  | nil => simp
  | cons y l ih =>
    have n := List.nodup_cons.1 hl
    obtain ⟨v, hv, h⟩ := supp_bind h
    obtain ⟨ι', h', rfl⟩ := supp_map h
    obtain ⟨a, b⟩ := ih n.2 (hu.erase v) h'
    have o : ∀ x ∈ l, setAt ι' y v x = ι' x := fun x m => setAt_ne _ _ fun z => n.1 (z ▸ m)
    have ne : ∀ x ∈ l, ι' x ≠ v := fun x m => ((hu.mem_erase_iff).1 (a x m)).1
    refine ⟨fun x m => ?_, fun x m x' m' e => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · rw [setAt_self]; exact supp_unif hv
      · rw [o x m]; exact List.mem_of_mem_erase (a x m)
    · rcases List.mem_cons.1 m with rfl | r <;> rcases List.mem_cons.1 m' with rfl | r'
      · rfl
      · rw [setAt_self, o x' r'] at e; exact absurd e.symm (ne x' r')
      · rw [setAt_self, o x r] at e; exact absurd e (ne x r)
      · rw [o x r, o x' r'] at e; exact b x r x' r' e
end Threshold.Target
