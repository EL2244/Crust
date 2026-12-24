import SelfTarget.RareA
/-! Laws that do not change under swaps of values are uniform on injections. -/
namespace Threshold.Target
open Skel Skel.Dist Classical
variable {T V C : Type}

noncomputable def swp (a b x : V) : V := if x = a then b else if x = b then a else x
/-- f reads the entries at l only. -/
def Local (l : List T) (f : (T → V) → Rat) : Prop := ∀ F F', (∀ x ∈ l, F x = F' x) → f F = f F'
theorem swp_swp (a b x : V) : swp a b (swp a b x) = x := by unfold swp; grind
theorem swp_inj {a b x y : V} (h : swp a b x = swp a b y) : x = y := by rw [← swp_swp a b x, h, swp_swp]
theorem swp_mem {u : List V} {a b x : V} (ha : a ∈ u) (hb : b ∈ u) (hx : x ∈ u) : swp a b x ∈ u := by unfold swp; grind
theorem swp_eq {a b v x : V} (ha : a ≠ v) (hb : b ≠ v) : swp a b x = v ↔ x = v := by unfold swp; grind
theorem swp_left {a b x : V} : swp a b x = b ↔ x = a := by unfold swp; grind
theorem sum_perm {u u' : List V} (h : u.Perm u') (f : V → Rat) : lsum u f = lsum u' f := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [lsum_cons, lsum_cons, ih]
  | swap x y l => simp only [lsum_cons]; grind
  | trans _ _ a b => exact a.trans b
theorem Local.set {x : T} {l : List T} {f : (T → V) → Rat} (h : Local (x :: l) f) (v : V) : Local l fun F => f (setAt F x v) :=
  fun F F' e => h _ _ fun y hy => by
    unfold setAt
    split
    · rfl
    · next n => exact e y ((List.mem_cons.1 hy).resolve_left n)
theorem inj_perm (v₀ : V) (l : List T) {u u' : List V} (h : u.Perm u') (f : (T → V) → Rat) :
    (inj v₀ l u).E f = (inj v₀ l u').E f := by
  induction l generalizing u u' f with
  | nil => rfl
  | cons x l ih =>
    simp only [inj, E_bind, E_map]
    rw [E_congr _ fun v => ih (h.erase v) _, E_unif, E_unif, h.length_eq, sum_perm h]
theorem inj_map (φ : V → C) (v₀ : V) (l : List T) (u : List V) (f : (T → C) → Rat) :
    (inj v₀ l u).E (fun ι => f fun x => φ (ι x)) = (inj (φ v₀) l (u.map φ)).E f := by
  induction l generalizing u f with
  | nil => simp only [inj, E_pure]
  | cons x l ih =>
    simp only [inj, E_bind, E_map]
    rw [E_unif, E_unif, List.length_map, lsum_map]
    refine congrArg _ (lsum_congr fun v hv => ?_)
    have p : ((u.erase v).map φ).Perm ((u.map φ).erase (φ v)) := by
      have a := (((List.perm_cons_erase hv).map φ).erase (φ v)).symm
      rwa [List.map_cons, List.erase_cons_head] at a
    rw [← inj_perm _ _ p, ← ih]
    refine E_congr _ fun ι => congrArg f (funext fun y => ?_)
    unfold setAt
    split <;> rfl
theorem inj_base (v₀ v₁ : V) (l : List T) (u : List V) {f : (T → V) → Rat} (loc : Local l f) :
    (inj v₀ l u).E f = (inj v₁ l u).E f := by
  induction l generalizing u f with
  | nil => simp only [inj, E_pure]; exact loc _ _ fun _ h => nomatch h
  | cons x l ih =>
    simp only [inj, E_bind, E_map]
    exact E_congr _ fun v => ih _ (loc.set v)
theorem inj_swap (v₀ : V) (l : List T) {u : List V} (hu : u.Nodup) {a b : V} (ha : a ∈ u) (hb : b ∈ u) {f : (T → V) → Rat}
    (loc : Local l f) : (inj v₀ l u).E (fun ι => f fun x => swp a b (ι x)) = (inj v₀ l u).E f := by
  have n : (u.map (swp a b)).Nodup := List.pairwise_map.2 (hu.imp fun h e => h (swp_inj e))
  have p : (u.map (swp a b)).Perm u := (List.perm_ext_iff_of_nodup n hu).2 fun y =>
    ⟨fun h => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; exact swp_mem ha hb hx,
      fun h => List.mem_map.2 ⟨swp a b y, swp_mem ha hb h, swp_swp ..⟩⟩
  rw [inj_map, inj_perm _ _ p, inj_base _ v₀ _ _ loc]
theorem supp_restrict {α : Type} {d : Dist α} {p : α → Bool} {y : α} (h : (d.restrict p).Supp y) : d.Supp y ∧ p y = true := by
  obtain ⟨x, hx, h⟩ := supp_bind h
  cases e : p x
  · rw [e] at h; obtain ⟨w, hw, -⟩ := h; cases hw
  · rw [e] at h
    have z : y = x := supp_pure h
    exact ⟨z ▸ hx, z ▸ e⟩
theorem E_split (μ : Dist (T → V)) {u : List V} (hu : u.Nodup) {x : T} (h : ∀ ι, μ.Supp ι → ι x ∈ u) (g : (T → V) → Rat) :
    μ.E g = lsum u fun v => μ.E fun ι => if ι x = v then g ι else 0 := by
  rw [← E_lsum]
  exact E_congr_supp fun ι hι => (lsum_ite_eq hu (h ι hι) fun _ => g ι).symm
theorem E_at (μ : Dist (T → V)) (x : T) (v : V) (g : (T → V) → Rat) :
    (μ.restrict fun ι => decide (ι x = v)).E g = μ.E fun ι => if ι x = v then g ι else 0 := by
  rw [E_restrict]
  exact E_congr _ fun ι => by simp only [decide_eq_true_eq]
theorem Local.at {x : T} {l : List T} {f : (T → V) → Rat} (h : Local l f) (v : V) :
    Local (x :: l) fun ι => if ι x = v then f ι else 0 := fun F F' e => by
  show (if F x = v then f F else 0) = if F' x = v then f F' else 0
  rw [e x List.mem_cons_self, h F F' fun y hy => e y (List.mem_cons_of_mem _ hy)]
theorem sym (v₀ : V) {l : List T} (hl : l.Nodup) {u : List V} (hu : u.Nodup) (μ : Dist (T → V))
    (supp : ∀ ι, μ.Supp ι → (∀ x ∈ l, ι x ∈ u) ∧ ∀ x ∈ l, ∀ x' ∈ l, ι x = ι x' → x = x')
    (inv : ∀ a ∈ u, ∀ b ∈ u, ∀ f, Local l f → μ.E (fun ι => f fun x => swp a b (ι x)) = μ.E f)
    {f : (T → V) → Rat} (loc : Local l f) : μ.E f = μ.mass * (inj v₀ l u).E f := by
  induction l generalizing u μ f with
  | nil =>
    simp only [inj, E_pure]
    rw [← E_const]
    exact E_congr _ fun ι => loc _ _ fun _ h => nomatch h
  | cons x l ih =>
    have n := List.nodup_cons.1 hl
    have sx : ∀ ι, μ.Supp ι → ι x ∈ u := fun ι h => (supp ι h).1 x List.mem_cons_self
    have same : ∀ a ∈ u, ∀ b ∈ u, (μ.E fun ι => if ι x = a then 1 else 0) = μ.E fun ι => if ι x = b then 1 else 0 := fun a ha b hb => by
      rw [← inv a ha b hb _ (Local.at (l := l) (f := fun _ => 1) (fun _ _ _ => rfl) b)]
      exact E_congr _ fun ι => by simp only [swp_left]
    have ms : ∀ v ∈ u, (μ.E fun ι => if ι x = v then 1 else 0) = μ.mass * (u.length : Rat)⁻¹ := fun v hv => by
      have l0 : (u.length : Rat) ≠ 0 := fun e => List.ne_nil_of_mem hv (List.length_eq_zero_iff.1 (Rat.natCast_eq_zero_iff.1 e))
      rw [mass, E_split μ hu sx fun _ => 1, lsum_congr fun a ha => same a ha v hv, lsum_const, Rat.mul_comm (u.length : Rat), Rat.mul_assoc,
        Rat.mul_inv_cancel _ l0, Rat.mul_one]
    simp only [inj, E_bind, E_map]
    rw [E_split μ hu sx f, E_unif, ← Rat.mul_assoc, ← lsum_mul_left]
    refine lsum_congr fun v hv => ?_
    have a := ih n.2 (hu.erase v) (μ.restrict fun ι => decide (ι x = v)) (fun ι h => by
        obtain ⟨s, e⟩ := supp_restrict h
        have e := of_decide_eq_true e
        have t := supp ι s
        refine ⟨fun y hy => hu.mem_erase_iff.2 ⟨fun z => n.1 ?_, t.1 y (List.mem_cons_of_mem _ hy)⟩,
          fun y hy y' hy' => t.2 y (List.mem_cons_of_mem _ hy) y' (List.mem_cons_of_mem _ hy')⟩
        exact t.2 y (List.mem_cons_of_mem _ hy) x List.mem_cons_self (z.trans e.symm) ▸ hy)
      (fun a ha b hb g hg => by
        have ha := hu.mem_erase_iff.1 ha
        have hb := hu.mem_erase_iff.1 hb
        rw [E_at, E_at, ← inv a ha.2 b hb.2 _ (hg.at v)]
        exact E_congr _ fun ι => by simp only [swp_eq ha.1 hb.1]) (loc.set v)
    rw [mass, E_at, E_at, ms v hv] at a
    rw [← a]
    refine E_congr _ fun ι => ?_
    split
    · next e =>
      refine congrArg f (funext fun y => ?_)
      unfold setAt
      split
      · next z => rw [z, e]
      · rfl
    · rfl
end Threshold.Target
