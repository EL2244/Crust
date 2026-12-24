import Quant.Q.Closed
namespace Skel.Q.Co
open Skel Skel.Dist Classical
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X]

abbrev Db (X Y : Type) := X → Option Y
def cell (uY : List Y) : Dist (Option Y) := (unif [true, false]).bind fun s => if s then .pure none else (unif uY).map some
def wip (uY : List Y) (v : Option Y → Rat) : Rat := (unif uY).E (fun y => v (some y)) - v none
def Sc (uY : List Y) (v : Option Y → Rat) : Option Y → Rat
  | none => v none + wip uY v
  | some y => v (some y) - wip uY v
def Sx (uY : List Y) (x : X) (f : Db X Y → Rat) (D : Db X Y) : Rat := Sc uY (fun c => f (setAt D x c)) (D x)
def Tl (uY : List Y) : List X → (Db X Y → Rat) → Db X Y → Rat
  | [], f => f
  | z :: l, f => Sx uY z (Tl uY l f)
def M (uY : List Y) (zs : List X) : Dist (Db X Y) := prodF (fun _ => cell uY) (fun _ => none) zs
def tb (y0 : Y) (D : Db X Y) (x : X) : Y := (D x).getD y0
noncomputable def emp (l : List X) (D : Db X Y) : Rat := if ∀ z ∈ l, D z = none then 1 else 0
noncomputable def ful (l : List X) (D : Db X Y) : Rat := if ∀ z ∈ l, D z ≠ none then 1 else 0

variable {uY : List Y} {zs l : List X} {x z : X}
private theorem sqA (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
private theorem oneA (hne : uY ≠ []) (a : Rat) : (unif uY).E (fun _ => a) = a := by rw [E_const, mass_unif hne, Rat.one_mul]
private theorem shiftA (hne : uY ≠ []) (g : Y → Rat) (w : Rat) : (unif uY).E (fun y => (g y - w) * (g y - w)) =
    (unif uY).E (fun y => g y * g y) - 2 * w * (unif uY).E g + w * w := by
  rw [E_congr _ (g := fun y => (g y * g y - 2 * w * g y) + w * w) fun y => by grind, E_add, E_sub, E_mul_left, oneA hne]
private def wvA : Option Y → Rat
  | none => -1
  | some _ => 1
private theorem Sc_eqA (v : Option Y → Rat) (c : Option Y) : Sc uY v c = v c - wvA c * wip uY v := by
  cases c with
  | none => show v none + wip uY v = v none - (-1) * wip uY v; grind
  | some y => show v (some y) - wip uY v = v (some y) - 1 * wip uY v; grind
private theorem sameA (D : Db X Y) (x : X) : setAt D x (D x) = D := by
  funext j; unfold setAt; split
  · next h => rw [h]
  · rfl
private theorem Sx_eqA (f : Db X Y → Rat) (D : Db X Y) :
    Sx uY x f D = f D - wvA (D x) * wip uY (fun c => f (setAt D x c)) := by
  unfold Sx; rw [Sc_eqA, sameA]
private theorem wip_addA (p q : Option Y → Rat) : wip uY (fun c => p c + q c) = wip uY p + wip uY q := by
  simp only [wip, E_add]; grind
private theorem wip_subA (p q : Option Y → Rat) (k : Rat) : wip uY (fun c => p c - k * q c) = wip uY p - k * wip uY q := by
  simp only [wip, E_sub, E_mul_left]; grind
private theorem wip_commA (g : Option Y → Option Y → Rat) :
    wip uY (fun c => wip uY fun c' => g c c') = wip uY (fun c' => wip uY fun c => g c c') := by
  have h := E_comm (unif uY) (unif uY) (fun y y' => g (some y) (some y'))
  simp only [wip, E_sub]
  rw [h]; grind
private theorem wip_ScA (hne : uY ≠ []) (v : Option Y → Rat) : wip uY (Sc uY v) = - wip uY v := by
  have h : (unif uY).E (fun y => v (some y) - wip uY v) = (unif uY).E (fun y => v (some y)) - wip uY v := by
    rw [E_sub, oneA hne]
  have e : wip uY v = (unif uY).E (fun y => v (some y)) - v none := rfl
  show (unif uY).E (fun y => v (some y) - wip uY v) - (v none + wip uY v) = - wip uY v
  rw [h]; grind
theorem E_cell (uY : List Y) (f : Option Y → Rat) : (cell uY).E f = (1 / 2) * (f none + (unif uY).E fun y => f (some y)) := by
  have h2 : ((([true, false] : List Bool).length : Nat) : Rat)⁻¹ = 1 / 2 := by decide +kernel
  unfold cell
  rw [E_bind, E_unif, h2]
  simp only [lsum_cons, lsum_nil, if_true, Bool.false_eq_true, if_false, E_pure, E_map, Rat.add_zero]
theorem cell_mass (hne : uY ≠ []) : (cell uY).mass = 1 := by
  unfold mass
  rw [E_cell, oneA hne]
  decide +kernel
theorem M_resample (hne : uY ≠ []) (hx : x ∈ zs) (G : Db X Y → Rat) :
    (M uY zs).E G = (M uY zs).E fun D => (cell uY).E fun c => G (setAt D x c) := by
  have one : ∀ a : Rat, (cell uY).E (fun _ => a) = a := fun a => by rw [E_const, cell_mass hne, Rat.one_mul]
  induction zs generalizing G with
  | nil => cases hx
  | cons z l ih =>
    by_cases e : z = x
    · subst e
      simp only [M, prodF, E_bind, E_map, setAt_setAt]
      rw [one]; exact E_comm _ _ _
    · have hx' : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h.symm e
        · exact h
      simp only [M, prodF, E_bind, E_map]
      refine E_congr _ fun c => (ih hx' fun D => G (setAt D z c)).trans ?_
      refine E_congr _ fun D => E_congr _ fun c' => ?_
      show G (setAt (setAt D x c') z c) = G (setAt (setAt D z c) x c')
      rw [setAt_comm D e c c']
theorem wip_sq (hne : uY ≠ []) (v : Option Y → Rat) : wip uY v * wip uY v ≤ 4 * (cell uY).E fun c => v c * v c := by
  have j := E_nonneg (unif uY) (f := fun y => (v (some y) - (unif uY).E fun y => v (some y)) *
    (v (some y) - (unif uY).E fun y => v (some y))) fun _ => sqA _
  rw [shiftA hne (fun y => v (some y))] at j
  rw [E_cell, ← Rat.mul_assoc, show (4 : Rat) * (1 / 2) = 2 by decide +kernel]
  unfold wip
  generalize ((unif uY).E fun y => v (some y)) = m at *
  generalize ((unif uY).E fun y => v (some y) * v (some y)) = s at *
  generalize v none = a at *
  have p := sqA (m + a)
  have e1 : (m - a) * (m - a) = 2 * (m * m) + 2 * (a * a) - (m + a) * (m + a) := by grind
  have e2 : s - 2 * m * m + m * m = s - m * m := by grind
  rw [e1]; rw [e2] at j
  generalize (m + a) * (m + a) = z at *
  generalize m * m = t at *
  generalize a * a = r at *
  grind
theorem Sc_norm (hne : uY ≠ []) (v : Option Y → Rat) : ((cell uY).E fun c => Sc uY v c * Sc uY v c) = (cell uY).E fun c => v c * v c := by
  rw [E_cell, E_cell]
  refine congrArg _ ?_
  have h := shiftA hne (fun y => v (some y)) (wip uY v)
  have e : wip uY v = (unif uY).E (fun y => v (some y)) - v none := rfl
  show (v none + wip uY v) * (v none + wip uY v) + (unif uY).E (fun y => (v (some y) - wip uY v) * (v (some y) - wip uY v)) =
    v none * v none + (unif uY).E fun y => v (some y) * v (some y)
  rw [h, e]; grind
theorem Sc_Sc (hne : uY ≠ []) (v : Option Y → Rat) : Sc uY (Sc uY v) = v := by
  funext c
  rw [Sc_eqA (Sc uY v), wip_ScA hne, Sc_eqA v]; grind
theorem Sc_zero (c : Option Y) : Sc uY (fun _ => 0) c = 0 := by
  rw [Sc_eqA]; unfold wip; rw [E_zero]; grind
theorem Sx_set (f : Db X Y → Rat) (D : Db X Y) (c : Option Y) : Sx uY x f (setAt D x c) = Sc uY (fun c' => f (setAt D x c')) c := by
  simp only [Sx, setAt_setAt, setAt_self]
theorem Sx_Sx (hne : uY ≠ []) (f : Db X Y → Rat) : Sx uY x (Sx uY x f) = f := by
  funext D
  have e : (fun c => Sx uY x f (setAt D x c)) = Sc uY (fun c' => f (setAt D x c')) := funext fun c => Sx_set f D c
  show Sc uY (fun c => Sx uY x f (setAt D x c)) (D x) = f D
  rw [e, Sc_Sc hne, sameA]
theorem Sx_comm (h : x ≠ z) (f : Db X Y → Rat) : Sx uY x (Sx uY z f) = Sx uY z (Sx uY x f) := by
  funext D
  have key : ∀ {x z : X}, x ≠ z → Sx uY x (Sx uY z f) D = f D - wvA (D z) * wip uY (fun c => f (setAt D z c)) -
      wvA (D x) * (wip uY (fun c => f (setAt D x c)) -
        wvA (D z) * wip uY (fun c => wip uY fun c' => f (setAt (setAt D x c) z c'))) := by
    intro x z h
    have e : (fun c => Sx uY z f (setAt D x c)) =
        fun c => f (setAt D x c) - wvA (D z) * wip uY (fun c' => f (setAt (setAt D x c) z c')) :=
      funext fun c => by rw [Sx_eqA, setAt_ne D c (Ne.symm h)]
    rw [Sx_eqA (Sx uY z f), e, wip_subA, Sx_eqA]
  have c := wip_commA (uY := uY) (fun c c' => f (setAt (setAt D x c) z c'))
  have e2 : (fun c' => wip uY fun c => f (setAt (setAt D x c) z c')) = fun c' => wip uY fun c => f (setAt (setAt D z c') x c) :=
    funext fun c' => congrArg _ (funext fun c => by rw [setAt_comm D h])
  rw [key h, key (Ne.symm h), c, e2]; grind
theorem Sx_zero : Sx uY x (fun _ : Db X Y => 0) = fun _ => 0 := funext fun _ => Sc_zero _
theorem Sx_add (f g : Db X Y → Rat) : Sx uY x (fun D => f D + g D) = fun D => Sx uY x f D + Sx uY x g D := by
  funext D
  rw [Sx_eqA, Sx_eqA, Sx_eqA, wip_addA]; grind
theorem Sx_norm (hne : uY ≠ []) (hx : x ∈ zs) (m : Db X Y → Rat) (hm : ∀ D c, m (setAt D x c) = m D) (f : Db X Y → Rat) :
    ((M uY zs).E fun D => m D * (Sx uY x f D * Sx uY x f D)) = (M uY zs).E fun D => m D * (f D * f D) := by
  refine (M_resample hne hx _).trans (Eq.trans ?_ (M_resample hne hx _).symm)
  refine E_congr _ fun D => ?_
  simp only [hm, Sx_set, E_mul_left]
  rw [Sc_norm hne]
theorem Tl_Sx (l : List X) (f : Db X Y → Rat) : Tl uY l (Sx uY x f) = Sx uY x (Tl uY l f) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    show Sx uY z (Tl uY l (Sx uY x f)) = Sx uY x (Sx uY z (Tl uY l f))
    rw [ih]
    by_cases e : z = x
    · rw [e]
    · exact Sx_comm e _
theorem Tl_erase (hx : x ∈ l) (f : Db X Y → Rat) : Tl uY l f = Tl uY (l.erase x) (Sx uY x f) := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    by_cases e : z = x
    · have h : (z :: l).erase x = l := by simp [e]
      rw [h, Tl_Sx, e]; rfl
    · have h : (z :: l).erase x = z :: l.erase x := by simp [e]
      have m : x ∈ l := by
        rcases List.mem_cons.1 hx with h' | h'
        · exact absurd h'.symm e
        · exact h'
      rw [h]
      show Sx uY z (Tl uY l f) = Sx uY z (Tl uY (l.erase x) (Sx uY x f))
      rw [ih m]
theorem Tl_sel (hx : x ∉ l) (f : Option Y → Db X Y → Rat) : Tl uY l (fun D => f (D x) D) = fun D => Tl uY l (f (D x)) D := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have hz : x ≠ z := fun e => hx (by simp [e])
    have hl : x ∉ l := fun h => hx (List.mem_cons_of_mem _ h)
    show Sx uY z (Tl uY l fun D => f (D x) D) = _
    rw [ih hl]
    funext D
    show Sc uY (fun c => Tl uY l (f (setAt D z c x)) (setAt D z c)) (D z) = Sc uY (fun c => Tl uY l (f (D x)) (setAt D z c)) (D z)
    have e : (fun c => Tl uY l (f (setAt D z c x)) (setAt D z c)) = fun c => Tl uY l (f (D x)) (setAt D z c) :=
      funext fun c => by rw [setAt_ne D c hz]
    rw [e]
theorem Tl_zero : Tl uY l (fun _ : Db X Y => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    show Sx uY z (Tl uY l fun _ : Db X Y => 0) = _
    rw [ih]; exact Sx_zero
theorem Sc_smul (a : Rat) (v : Option Y → Rat) (c : Option Y) : Sc uY (fun c => a * v c) c = a * Sc uY v c := by
  have e : wip uY (fun c => a * v c) = a * wip uY v := by
    unfold wip
    rw [E_mul_left (unif uY) a fun y => v (some y)]
    grind
  cases c with
  | none => show a * v none + wip uY (fun c => a * v c) = a * (v none + wip uY v); rw [e]; grind
  | some y => show a * v (some y) - wip uY (fun c => a * v c) = a * (v (some y) - wip uY v); rw [e]; grind
theorem Sx_smul (a : Rat) (f : Db X Y → Rat) : Sx uY x (fun D => a * f D) = fun D => a * Sx uY x f D :=
  funext fun D => Sc_smul a (fun c => f (setAt D x c)) (D x)
theorem Sx_lsum {ι : Type} (u : List ι) (m : ι → Rat) (f : ι → Db X Y → Rat) :
    Sx uY x (fun D => lsum u fun i => m i * f i D) = fun D => lsum u fun i => m i * Sx uY x (f i) D := by
  induction u with
  | nil => exact Sx_zero
  | cons i u ih =>
    show Sx uY x (fun D => m i * f i D + lsum u fun i => m i * f i D) =
      fun D => m i * Sx uY x (f i) D + lsum u fun i => m i * Sx uY x (f i) D
    rw [Sx_add (fun D => m i * f i D) (fun D => lsum u fun i => m i * f i D), Sx_smul, ih]
theorem Tl_lsum {ι : Type} (u : List ι) (m : ι → Rat) (f : ι → Db X Y → Rat) :
    Tl uY l (fun D => lsum u fun i => m i * f i D) = fun D => lsum u fun i => m i * Tl uY l (f i) D := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    show Sx uY z (Tl uY l fun D => lsum u fun i => m i * f i D) = _
    rw [ih]
    exact Sx_lsum u m fun i => Tl uY l (f i)
theorem Tl_norm (hne : uY ≠ []) (hl : ∀ z ∈ l, z ∈ zs) (m : Db X Y → Rat) (hm : ∀ z ∈ l, ∀ D c, m (setAt D z c) = m D)
    (f : Db X Y → Rat) :
    ((M uY zs).E fun D => m D * (Tl uY l f D * Tl uY l f D)) = (M uY zs).E fun D => m D * (f D * f D) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    exact (Sx_norm hne (hl z (by simp)) m (hm z (by simp)) (Tl uY l f)).trans
      (ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) fun w hw => hm w (List.mem_cons_of_mem _ hw))
theorem emp_nil (D : Db X Y) : emp [] D = 1 := by
  unfold emp; exact if_pos fun _ h => nomatch h
theorem ful_nil (D : Db X Y) : ful [] D = 1 := by
  unfold ful; exact if_pos fun _ h => nomatch h
theorem emp_cons (D : Db X Y) : emp (z :: l) D = (if D z = none then 1 else 0) * emp l D := by
  unfold emp
  by_cases h1 : D z = none
  · by_cases h2 : ∀ w ∈ l, D w = none
    · have h : ∀ w ∈ z :: l, D w = none := List.forall_mem_cons.2 ⟨h1, h2⟩
      rw [if_pos h, if_pos h1, if_pos h2, Rat.one_mul]
    · have h : ¬ ∀ w ∈ z :: l, D w = none := fun h => h2 fun w hw => h w (List.mem_cons_of_mem _ hw)
      rw [if_neg h, if_neg h2, Rat.mul_zero]
  · have h : ¬ ∀ w ∈ z :: l, D w = none := fun h => h1 (h z (by simp))
    rw [if_neg h, if_neg h1, Rat.zero_mul]
theorem ful_cons (D : Db X Y) : ful (z :: l) D = (if D z = none then 0 else 1) * ful l D := by
  unfold ful
  by_cases h1 : D z = none
  · have h : ¬ ∀ w ∈ z :: l, D w ≠ none := fun h => h z (by simp) h1
    rw [if_neg h, if_pos h1, Rat.zero_mul]
  · by_cases h2 : ∀ w ∈ l, D w ≠ none
    · have h : ∀ w ∈ z :: l, D w ≠ none := List.forall_mem_cons.2 ⟨h1, h2⟩
      rw [if_pos h, if_neg h1, if_pos h2, Rat.one_mul]
    · have h : ¬ ∀ w ∈ z :: l, D w ≠ none := fun h => h2 fun w hw => h w (List.mem_cons_of_mem _ hw)
      rw [if_neg h, if_neg h2, Rat.mul_zero]
theorem emp_set (hz : z ∉ l) (D : Db X Y) (c : Option Y) : emp l (setAt D z c) = emp l D := by
  have e : ∀ w ∈ l, setAt D z c w = D w := fun w hw => setAt_ne D c fun h => hz (h ▸ hw)
  unfold emp
  by_cases h : ∀ w ∈ l, D w = none
  · have h' : ∀ w ∈ l, setAt D z c w = none := fun w hw => (e w hw).trans (h w hw)
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ w ∈ l, setAt D z c w = none := fun k => h fun w hw => (e w hw).symm.trans (k w hw)
    rw [if_neg h, if_neg h']
theorem ful_set (hz : z ∉ l) (D : Db X Y) (c : Option Y) : ful l (setAt D z c) = ful l D := by
  have e : ∀ w ∈ l, setAt D z c w = D w := fun w hw => setAt_ne D c fun h => hz (h ▸ hw)
  unfold ful
  by_cases h : ∀ w ∈ l, D w ≠ none
  · have h' : ∀ w ∈ l, setAt D z c w ≠ none := fun w hw k => h w hw ((e w hw).symm.trans k)
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ w ∈ l, setAt D z c w ≠ none := fun k => h fun w hw j => k w hw ((e w hw).trans j)
    rw [if_neg h, if_neg h']
theorem Sc_emp (c : Option Y) : Sc uY (fun c => if c = none then 1 else 0) c = if c = none then 0 else 1 := by
  have e : wip uY (fun c : Option Y => if c = none then (1 : Rat) else 0) = -1 := by
    unfold wip
    rw [E_congr (unif uY) (g := fun _ => 0) fun y => if_neg (by simp), E_zero]
    show (0 : Rat) - (if (none : Option Y) = none then 1 else 0) = -1
    rw [if_pos rfl]; grind
  cases c with
  | none =>
    show (if (none : Option Y) = none then (1 : Rat) else 0) + wip uY _ = _
    rw [e, if_pos rfl, if_pos rfl]; grind
  | some y =>
    show (if some y = none then (1 : Rat) else 0) - wip uY _ = _
    rw [e, if_neg (by simp), if_neg (by simp)]; grind
theorem Tl_init' (hn : l.Nodup) (m : Db X Y → Rat) (hm : ∀ z ∈ l, ∀ D c, m (setAt D z c) = m D) :
    Tl uY l (fun D => m D * emp l D) = fun D => m D * ful l D := by
  induction l generalizing m with
  | nil => funext D; show m D * emp [] D = _; rw [emp_nil, ful_nil]
  | cons z l ih =>
    have hz := List.nodup_cons.1 hn
    have e : (fun D => m D * emp (z :: l) D) = fun D => (m D * if D z = none then 1 else 0) * emp l D :=
      funext fun D => by rw [emp_cons, Rat.mul_assoc]
    show Sx uY z (Tl uY l fun D => m D * emp (z :: l) D) = _
    rw [e, ih hz.2 (fun D => m D * if D z = none then 1 else 0) fun w hw D c => by
      have : z ≠ w := fun k => hz.1 (k ▸ hw)
      simp only [hm w (List.mem_cons_of_mem _ hw), setAt_ne D c this]]
    funext D
    show Sc uY (fun c => (m (setAt D z c) * if setAt D z c z = none then 1 else 0) * ful l (setAt D z c)) (D z) = _
    have e2 : (fun c => (m (setAt D z c) * if setAt D z c z = none then 1 else 0) * ful l (setAt D z c)) =
        fun c => (m D * ful l D) * if c = none then 1 else 0 := funext fun c => by
      rw [hm z (by simp), ful_set hz.1, setAt_self]; grind
    rw [e2, Sc_smul, Sc_emp, ful_cons]; grind
theorem Tl_init (hne : uY ≠ []) (hn : l.Nodup) (a : Rat) : Tl uY l (fun D : Db X Y => a * emp l D) = fun D => a * ful l D :=
  have _ := hne
  Tl_init' hn (fun _ => a) fun _ _ _ _ => rfl
theorem E_M_cons (G : Db X Y → Rat) :
    (M uY (z :: l)).E G = (cell uY).E fun c => (M uY l).E fun D => G (setAt D z c) := by
  simp only [M, prodF, E_bind, E_map]
theorem M_emp (hne : uY ≠ []) (hn : zs.Nodup) : (M uY zs).E (emp zs) = (1 / 2) ^ zs.length := by
  have _ := hne
  induction zs with
  | nil => simp only [M, prodF, E_pure, emp_nil, List.length_nil, Rat.pow_zero]
  | cons z l ih =>
    have hz := List.nodup_cons.1 hn
    have e : ∀ c : Option Y, ((M uY l).E fun D => emp (z :: l) (setAt D z c)) = (if c = none then 1 else 0) * (1 / 2) ^ l.length :=
      fun c => by
        rw [← ih hz.2, ← E_mul_left]
        exact E_congr _ fun D => by rw [emp_cons, emp_set hz.1, setAt_self]
    rw [E_M_cons, E_congr _ e, E_cell, if_pos rfl,
      E_congr (unif uY) (g := fun _ => 0) fun y => by rw [if_neg (by simp), Rat.zero_mul], E_zero, List.length_cons, Rat.pow_succ]
    grind
theorem tb_set (y0 y : Y) (D : Db X Y) : tb y0 (setAt D z (some y)) = setAt (tb y0 D) z y := by
  funext w
  unfold tb setAt
  split <;> rfl
theorem M_ful (hn : zs.Nodup) (y0 : Y) (G : (X → Y) → Rat) :
    ((M uY zs).E fun D => ful zs D * G (tb y0 D)) = (1 / 2) ^ zs.length * (tabs uY y0 zs).E G := by
  induction zs generalizing G with
  | nil =>
    simp only [M, tabs, prodF, E_pure, ful_nil, List.length_nil, Rat.pow_zero]
    rfl
  | cons z l ih =>
    have hz := List.nodup_cons.1 hn
    have e0 : ((M uY l).E fun D => ful (z :: l) (setAt D z none) * G (tb y0 (setAt D z none))) = 0 := by
      rw [E_congr _ (g := fun _ => 0) fun D => by rw [ful_cons, setAt_self, if_pos rfl, Rat.zero_mul, Rat.zero_mul], E_zero]
    have e1 : ∀ y, ((M uY l).E fun D => ful (z :: l) (setAt D z (some y)) * G (tb y0 (setAt D z (some y)))) =
        (1 / 2) ^ l.length * (tabs uY y0 l).E fun h => G (setAt h z y) := fun y => by
      rw [← ih hz.2 fun h => G (setAt h z y)]
      exact E_congr _ fun D => by rw [ful_cons, setAt_self, if_neg (by simp), Rat.one_mul, ful_set hz.1, tb_set]
    have e2 : (tabs uY y0 (z :: l)).E G = (unif uY).E fun y => (tabs uY y0 l).E fun h => G (setAt h z y) := by
      simp only [tabs, prodF, E_bind, E_map]
    rw [E_M_cons, E_cell, e0, E_congr _ e1, E_mul_left, e2, List.length_cons, Rat.pow_succ]
    grind

end Skel.Q.Co
