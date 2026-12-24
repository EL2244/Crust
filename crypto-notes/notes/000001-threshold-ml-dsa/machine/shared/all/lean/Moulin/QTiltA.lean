import Model.QM.Bridge
/-! Functions of one coin for each point, and the same small rotation at each coin. -/
namespace Threshold.Moulin.Tilt
open Skel Skel.Dist Skel.Q
variable {X : Type} [DecidableEq X] {zs l : List X} {x x₀ : X} {co si : Rat}

def coins (zs : List X) : Dist (X → Bool) := tabs [false, true] false zs
theorem full2 : Full [false, true] := ⟨by decide, fun y => by cases y <;> simp⟩
theorem E_two (G : Bool → Rat) : (unif [false, true]).E G = 2⁻¹ * (G false + G true) := by
  rw [E_unif, lsum_cons, lsum_cons, lsum_nil, Rat.add_zero]; rfl
def other (c : X → Bool) (x : X) : X → Bool := setAt c x (!c x)
theorem other_set (c : X → Bool) (x : X) (b : Bool) : other (setAt c x b) x = setAt c x (!b) := by
  unfold other; rw [setAt_setAt, setAt_self]
theorem other_self (c : X → Bool) (x : X) : other c x x = !c x := setAt_self ..
theorem other_ne (c : X → Bool) (h : x₀ ≠ x) : other c x x₀ = c x₀ := setAt_ne _ _ h
theorem coins_pair (hn : zs.Nodup) (hx : x ∈ zs) (F : (X → Bool) → Rat) :
    (coins zs).E F = (coins zs).E fun c => 2⁻¹ * (F (setAt c x false) + F (setAt c x true)) :=
  (tabs_resample full2 false hn hx F).trans (E_congr _ fun _ => E_two _)
theorem coins_other (hn : zs.Nodup) (hx : x ∈ zs) (F : (X → Bool) → Rat) : ((coins zs).E fun c => F (other c x)) = (coins zs).E F := by
  rw [coins_pair hn hx fun c => F (other c x), coins_pair hn hx F]
  refine E_congr _ fun c => ?_
  rw [other_set, other_set, Rat.add_comm]; rfl

/-- The rotation at the coin of x, and at all coins of a list. -/
def rot (co si : Rat) (x : X) (f : (X → Bool) → Rat) (c : X → Bool) : Rat := co * f c + (if c x then si else -si) * f (other c x)
def turn (co si : Rat) : List X → ((X → Bool) → Rat) → (X → Bool) → Rat
  | [], f => f
  | x :: l, f => rot co si x (turn co si l f)
def ns (zs : List X) (f : (X → Bool) → Rat) : Rat := (coins zs).E fun c => f c * f c

theorem rot_ns (h : co * co + si * si = 1) (hn : zs.Nodup) (hx : x ∈ zs) (f : (X → Bool) → Rat) : ns zs (rot co si x f) = ns zs f := by
  unfold ns
  rw [coins_pair hn hx fun c => rot co si x f c * rot co si x f c, coins_pair hn hx fun c => f c * f c]
  refine E_congr _ fun c => ?_
  simp only [rot, other_set, setAt_self, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  generalize f (setAt c x false) = a
  generalize f (setAt c x true) = b
  have e : (co * a + -si * b) * (co * a + -si * b) + (co * b + si * a) * (co * b + si * a) = (co * co + si * si) * (a * a + b * b) := by grind
  rw [e, h, Rat.one_mul]
theorem turn_ns (h : co * co + si * si = 1) (hn : zs.Nodup) (hl : ∀ x ∈ l, x ∈ zs) (f : (X → Bool) → Rat) :
    ns zs (turn co si l f) = ns zs f := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (rot_ns h hn (hl x List.mem_cons_self) _).trans (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
theorem rot_sub (f g : (X → Bool) → Rat) : (fun c => rot co si x f c - rot co si x g c) = rot co si x fun c => f c - g c :=
  funext fun c => by simp only [rot]; grind
theorem turn_sub (f g : (X → Bool) → Rat) : (fun c => turn co si l f c - turn co si l g c) = turn co si l fun c => f c - g c := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [turn]; rw [rot_sub, ih]
theorem turn_smul (a : Rat) (f : (X → Bool) → Rat) : turn co si l (fun c => a * f c) = fun c => a * turn co si l f c := by
  induction l with
  | nil => rfl
  | cons x l ih => funext c; simp only [turn, ih, rot]; grind
theorem turn_add (f g : (X → Bool) → Rat) : turn co si l (fun c => f c + g c) = fun c => turn co si l f c + turn co si l g c := by
  induction l with
  | nil => rfl
  | cons x l ih => funext c; simp only [turn, ih, rot]; grind
theorem turn_zero : turn co si l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => funext c; simp only [turn, ih, rot]; grind
theorem turn_lsum {ι : Type} (u : List ι) (a : ι → Rat) (f : ι → (X → Bool) → Rat) :
    turn co si l (fun c => lsum u fun i => a i * f i c) = fun c => lsum u fun i => a i * turn co si l (f i) c := by
  induction u with
  | nil => exact turn_zero
  | cons i u ih => simp only [lsum_cons]; rw [turn_add, turn_smul, ih]

/-- f where the coin of x is false, and g where it is true. -/
def sel (x : X) (f g : (X → Bool) → Rat) (c : X → Bool) : Rat := if c x then g c else f c
theorem rot_sel (h : x₀ ≠ x) (f g : (X → Bool) → Rat) : rot co si x (sel x₀ f g) = sel x₀ (rot co si x f) (rot co si x g) :=
  funext fun c => by
    simp only [rot, sel, other_ne c h]
    cases c x₀ <;> rfl
theorem turn_sel (h : x₀ ∉ l) (f g : (X → Bool) → Rat) : turn co si l (sel x₀ f g) = sel x₀ (turn co si l f) (turn co si l g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [turn]
    rw [ih fun m => h (List.mem_cons_of_mem _ m), rot_sel fun e => h (by rw [e]; exact List.mem_cons_self)]
/-- A choice by one coin nearly commutes with the rotations. -/
theorem gap (h : co * co + si * si = 1) (hz : zs.Nodup) (hn : l.Nodup) (hl : ∀ x ∈ l, x ∈ zs) (hx : x₀ ∈ l) (f g : (X → Bool) → Rat) :
    ns zs (fun c => turn co si l (sel x₀ f g) c - sel x₀ (turn co si l f) (turn co si l g) c) = si * si * ns zs fun c => f c - g c := by
  induction l with
  | nil => cases hx
  | cons x l ih =>
    have hl' : ∀ y ∈ l, y ∈ zs := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hn' := List.nodup_cons.1 hn
    simp only [turn]
    by_cases e : x₀ = x
    · subst e
      rw [turn_sel hn'.1, ← turn_ns h hz hl' fun c => f c - g c, ← turn_sub]
      generalize turn co si l f = F
      generalize turn co si l g = G
      unfold ns
      rw [← coins_other hz (hl x₀ List.mem_cons_self) fun c => (F c - G c) * (F c - G c), ← E_mul_left]
      refine E_congr _ fun c => ?_
      simp only [rot, sel, other_self]
      cases c x₀ <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] <;> grind
    · rw [← rot_sel e, rot_sub, rot_ns h hz (hl x List.mem_cons_self)]
      exact ih hn'.2 hl' ((List.mem_cons.1 hx).resolve_left e)

/-- The product state. -/
def amp (α : Bool → Rat) : List X → (X → Bool) → Rat
  | [], _ => 1
  | x :: l, c => α (c x) * amp α l c
def tilted (co si : Rat) (α : Bool → Rat) (b : Bool) : Rat := co * α b + (if b then si else -si) * α (!b)
theorem amp_set (α : Bool → Rat) (h : x ∉ l) (c : X → Bool) (b : Bool) : amp α l (setAt c x b) = amp α l c := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [amp]
    rw [ih fun m => h (List.mem_cons_of_mem _ m), setAt_ne _ _ fun e : y = x => h (by rw [← e]; exact List.mem_cons_self)]
theorem turn_amp (α : Bool → Rat) (hn : l.Nodup) : turn co si l (amp α l) = amp (tilted co si α) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hn' := List.nodup_cons.1 hn
    have e : amp α (x :: l) = sel x (fun c => α false * amp α l c) fun c => α true * amp α l c := funext fun c => by
      simp only [amp, sel]; cases c x <;> rfl
    simp only [turn]
    rw [e, turn_sel hn'.1, turn_smul, turn_smul, ih hn'.2]
    funext c
    have k : amp (tilted co si α) l (other c x) = amp (tilted co si α) l c := amp_set _ hn'.1 c _
    simp only [rot, sel, other_self, amp, tilted, k]
    generalize amp (tilted co si α) l c = A
    cases c x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true] <;> grind

/-- The coin with the amplitudes α. -/
def coin (α : Bool → Rat) (h : α false * α false + α true * α true = 1) : Dist Bool where
  atoms := [(false, α false * α false), (true, α true * α true)]
  nn p hp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact sq_nn _
  le1 := by rw [lsum_cons, lsum_cons, lsum_nil, Rat.add_zero]; exact le_of_eq' h
theorem E_coin (α : Bool → Rat) (h) (G : Bool → Rat) : (coin α h).E G = α false * α false * G false + α true * α true * G true := by
  show _ + (_ + 0) = _
  rw [Rat.add_zero]
theorem coins_amp (α : Bool → Rat) (h) (hn : l.Nodup) (G : (X → Bool) → Rat) :
    ((coins l).E fun c => amp α l c * amp α l c * G c) = 2⁻¹ ^ l.length * (prodF (fun _ => coin α h) (fun _ => false) l).E G := by
  induction l generalizing G with
  | nil => simp only [coins, tabs, prodF, E_pure, amp, List.length_nil, Rat.pow_zero, Rat.one_mul]
  | cons x l ih =>
    have hn' := List.nodup_cons.1 hn
    have k : ∀ b, ((coins l).E fun c => amp α (x :: l) (setAt c x b) * amp α (x :: l) (setAt c x b) * G (setAt c x b)) =
        α b * α b * (2⁻¹ ^ l.length * (prodF (fun _ => coin α h) (fun _ => false) l).E fun c => G (setAt c x b)) := fun b => by
      rw [← ih hn'.2, ← E_mul_left]
      refine E_congr _ fun c => ?_
      simp only [amp, setAt_self, amp_set α hn'.1]
      grind
    have a : ∀ F : (X → Bool) → Rat, (coins (x :: l)).E F = (unif [false, true]).E fun b => (coins l).E fun c => F (setAt c x b) := fun F => by
      simp only [coins, tabs, prodF, E_bind, E_map]
    rw [a, E_two, k, k]
    simp only [prodF, E_bind, E_map, E_coin, List.length_cons, Rat.pow_succ]
    grind
end Threshold.Moulin.Tilt
