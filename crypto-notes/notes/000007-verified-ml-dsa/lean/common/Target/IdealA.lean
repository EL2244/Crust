import Quant.Count.Laws
/-! Lazy tables as means over tables, and registers with one more part. -/
namespace MlDsa.Target.Id
open Skel Skel.Q Skel.Dist Classical Quant

section lazy
variable {K Z : Type} [DecidableEq K] {uZ : List Z} (hZ : Full uZ) (z₀ : Z) {zs : List K} (hn : zs.Nodup)
theorem lazy_keeps {τ : Table K Z} {κ : K} {r : Z × Table K Z} (h : (lazy uZ τ κ).Supp r) (x : K) (e : look τ x ≠ none) :
    look r.2 x ≠ none := (lazy_look h).2 x e
include hZ hn
theorem lazy_mean {κ : K} (hκ : κ ∈ zs) (τ : Table K Z) (G : Z × Table K Z → Rat) (Φ : Z → (K → Z) → Rat)
    (hG : ∀ r, (lazy uZ τ κ).Supp r → G r = (tabs uZ z₀ zs).E fun a => Φ r.1 (over r.2 a)) :
    (lazy uZ τ κ).E G = (tabs uZ z₀ zs).E fun a => Φ (over τ a κ) (over τ a) := by
  rw [E_congr_supp hG]
  cases e : look τ κ with
  | some y =>
    rw [E_lazy_some e]
    exact E_congr _ fun h => by rw [Br.over_some e]
  | none =>
    rw [E_lazy_none e, tabs_resample hZ z₀ hn hκ (fun a => Φ (over τ a κ) (over τ a)), E_comm (tabs uZ z₀ zs)]
    refine E_congr _ fun y => E_congr _ fun h => ?_
    rw [Br.over_set e, Br.over_some (τ := (κ, y) :: τ) (y := y) (by simp only [look, if_true])]
theorem fill_mean (l : List K) (hl : ∀ x ∈ l, x ∈ zs) (τ : Table K Z) (Φ : (K → Z) → Rat) :
    ((fill uZ l τ).E fun τ' => (tabs uZ z₀ zs).E fun a => Φ (over τ' a)) = (tabs uZ z₀ zs).E fun a => Φ (over τ a) := by
  induction l generalizing τ with
  | nil => simp only [fill, E_pure]
  | cons x l ih =>
    simp only [fill, E_bind]
    exact lazy_mean hZ z₀ hn (hl x List.mem_cons_self) τ _ (fun _ => Φ) fun r _ =>
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) r.2
end lazy

section regs
variable {X Y β : Type} {G : Reg X Y}
theorem insOf_M (l : List β) (M : β → G.B → G.B → Rat) : (insOf (R := G) l M).M = M := by
  unfold insOf; split <;> rfl
theorem insOf_l (l : List β) (M : β → G.B → G.B → Rat) (h : ∀ v, lsum l (fun o => G.nrm (G.app (M o) v)) ≤ G.nrm v) :
    (insOf (R := G) l M).l = l := by
  unfold insOf; rw [dif_pos h]
theorem app_perm (π : G.B → G.B) (v : G.V) : G.app (fun b b' => if b' = π b then 1 else 0) v = fun b => v (π b) :=
  funext fun b => by
    refine Eq.trans (lsum_congr fun c _ => ?_) (lsum_ite_eq G.nodup (G.all (π b)) v)
    dsimp only
    by_cases e : c = π b
    · rw [if_pos e, if_pos e.symm, Rat.one_mul]
    · rw [if_neg e, if_neg fun z => e z.symm, Rat.zero_mul]
theorem ev_perm [DecidableEq X] {α : Type} {π : G.B → G.B} (hπ : ∀ b, π (π b) = b) (h : X → Y) (g : α → Rat) (k : QP G X Y α)
    (v : G.V) : ev h g (.meas (perm π) fun _ => k) v = ev h g k fun b => v (π b) := by
  have l : (perm (R := G) π).l = [()] := insOf_l _ _ fun w => by
    rw [lsum_cons, lsum_nil, Rat.add_zero, app_perm]
    exact le_of_eq' (lsum_invol G.nodup G.all π hπ fun b => w b * w b)
  have M : (perm (R := G) π).M = fun _ b b' => if b' = π b then 1 else 0 := insOf_M _ _
  show lsum (perm π).l (fun o => ev h g k (G.app ((perm π).M o) v)) = _
  rw [l, M, lsum_cons, lsum_nil, Rat.add_zero, app_perm]
end regs

section pairs
variable {B W : Type} {l : List B} {u : List W}
theorem lsum_pairs (f : B × W → Rat) : lsum (FinSum.pairs l u) f = lsum l fun b => lsum u fun z => f (b, z) := by
  unfold FinSum.pairs
  rw [lsum_flatMap]
  exact lsum_congr fun b _ => lsum_map ..
variable (hu : Full u)
include hu
theorem lift_row (M : B → Rat) (z : W) (N w : B × W → Rat) (h1 : ∀ c, c.2 = z → N c = M c.1) (h2 : ∀ c, c.2 ≠ z → N c = 0) :
    lsum (FinSum.pairs l u) (fun c => N c * w c) = lsum l fun c => M c * w (c, z) := by
  rw [lsum_pairs]
  refine lsum_congr fun b _ => ?_
  refine Eq.trans (lsum_congr fun y _ => ?_) (lsum_ite_eq hu.nodup (hu.all z) fun y => M b * w (b, y))
  by_cases e : y = z
  · rw [if_pos e.symm, h1 (b, y) e]
  · rw [if_neg fun x => e x.symm, h2 (b, y) e, Rat.zero_mul]
theorem sum_ext (z : W) (f : B → Rat) (F : B × W → Rat) (h1 : ∀ b, F (b, z) = f b) (h2 : ∀ c, c.2 ≠ z → F c = 0) :
    lsum (FinSum.pairs l u) F = lsum l f := by
  rw [lsum_pairs]
  refine lsum_congr fun b _ => ?_
  refine Eq.trans (lsum_congr fun y _ => ?_) (lsum_ite_eq hu.nodup (hu.all z) fun _ => f b)
  by_cases e : y = z
  · rw [if_pos e.symm, e, h1]
  · rw [if_neg fun x => e x.symm, h2 (b, y) e]
end pairs
end MlDsa.Target.Id
