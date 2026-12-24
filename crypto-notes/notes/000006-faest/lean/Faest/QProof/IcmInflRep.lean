import Faest.QProof.IcmPot
/-! Functions of low degree in the indicators `[E_k(x) = v]`, and the sum over all transpositions. -/
namespace Faest.QI.Infl
open Prog hiding pure bind
open Ideal
variable {κ n : Nat} {D : Rat} {t : Nat}

def Ag (E : Cipher κ n) (tb : List (Triple κ n)) : Prop := ∀ e ∈ tb, E.enc e.1 e.2.1 = e.2.2

/-- `f` is a combination of products of at most `t` indicators, of weighted size at most `W`. -/
inductive Rep (D : Rat) (t : Nat) : (Cipher κ n → Rat) → Rat → Prop
  | mono (tb : List (Triple κ n)) (c W : Rat) : tb.length ≤ t → c * D ^ tb.length ≤ W → -c * D ^ tb.length ≤ W →
      Rep D t (fun E => c * ind (Ag E tb)) W
  | add {f g W V} : Rep D t f W → Rep D t g V → Rep D t (fun E => f E + g E) (W + V)
  | congr {f g W V} : Rep D t f W → (∀ E, Valid E → g E = f E) → W ≤ V → Rep D t g V

theorem Rep.zero {W : Rat} (h : 0 ≤ W) : Rep (κ := κ) (n := n) D t (fun _ => 0) W :=
  .congr (.mono [] 0 W (Nat.zero_le _) (by grind) (by grind)) (fun _ _ => by grind) Rat.le_refl

theorem Rep.nonneg {f : Cipher κ n → Rat} {W} (h : Rep D t f W) : 0 ≤ W := by
  induction h <;> grind

theorem Rep.smul {f : Cipher κ n → Rat} {W} (h : Rep D t f W) {c c' : Rat} (h1 : c ≤ c') (h2 : -c ≤ c') :
    Rep D t (fun E => c * f E) (c' * W) := by
  induction h with
  | mono tb a W hl p q =>
    have u (x : Rat) (e1 : x ≤ W) (e2 : -x ≤ W) : c * x ≤ c' * W := by
      have := Rat.mul_nonneg (show 0 ≤ c' - c by grind) (show 0 ≤ W + x by grind)
      have := Rat.mul_nonneg (show 0 ≤ c' + c by grind) (show 0 ≤ W - x by grind)
      grind
    refine .congr (.mono tb (c * a) (c' * W) hl ?_ ?_) (fun _ _ => by grind) Rat.le_refl
    · have := u _ p (by grind); grind
    · have := u _ q (by grind); grind
  | add _ _ i j => exact .congr (.add i j) (fun _ _ => by grind) (by grind)
  | congr _ e l i =>
    exact .congr i (fun E v => by rw [e E v]) (Rat.mul_le_mul_of_nonneg_left l (by grind))

theorem Rep.lsum {α : Type} {l : List α} {f : α → Cipher κ n → Rat} {W : α → Rat} (h : ∀ a ∈ l, Rep D t (f a) (W a)) :
    Rep D t (fun E => lsum l fun a => f a E) (lsum l W) := by
  induction l with
  | nil => exact .zero Rat.le_refl
  | cons a l ih => exact .add (h a (by simp)) (ih fun b e => h b (by simp [e]))

theorem pow_le {a b : Nat} (hD : 1 ≤ D) (h : a ≤ b) : D ^ a ≤ D ^ b := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih =>
    rename_i m _
    have : 0 < D ^ m := Rat.pow_pos (by grind)
    have := Rat.mul_le_mul_of_nonneg_left hD (Rat.le_of_lt this)
    rw [Rat.pow_succ]; grind

theorem Rep.bound (hD : 1 ≤ D) {f : Cipher κ n → Rat} {W} (h : Rep D t f W) {E} (hE : Valid E) :
    f E ≤ W ∧ -f E ≤ W := by
  induction h with
  | mono tb a W hl p q =>
    have o : 1 ≤ D ^ tb.length := by simpa using pow_le (a := 0) hD (Nat.zero_le _)
    by_cases e : Ag E tb
    · simp only [ind_true e]
      rcases Rat.le_total (a := 0) (b := a) with s | s
      · have := Rat.mul_le_mul_of_nonneg_left o s; grind
      · have := Rat.mul_le_mul_of_nonneg_left o (show 0 ≤ -a by grind); grind
    · simp only [ind_false e]; grind
  | add _ _ i j => grind
  | congr _ e l i => rw [e E hE]; grind

/-- Twice the operator `𝓛` of the paper. -/
def Bop (f : Cipher κ n → Rat) (E : Cipher κ n) : Rat := lsum Enum.elems fun T : Triple κ n => f E - f (E.swapIn T)

theorem lsum_prod {α β : Type} [Enum α] [Enum β] (f : α × β → Rat) :
    lsum Enum.elems f = lsum Enum.elems fun a => lsum Enum.elems fun b => f (a, b) := by
  show lsum (List.flatMap _ _) f = _
  simp only [lsum_flatMap, lsum_map]

theorem swapIn_symm (E : Cipher κ n) (k a b) : E.swapIn (k, a, b) = E.swapIn (k, b, a) := by
  have : swap a b = swap b a := by funext z; unfold swap; grind
  simp only [Cipher.swapIn, this]

section
variable (tb : List (Triple κ n))
def Pt (k : BitVec κ) (a : BitVec n) : Prop := ∃ v, (k, a, v) ∈ tb
def OK : Prop := ∀ e ∈ tb, ∀ e' ∈ tb, e.1 = e'.1 → (e.2.1 = e'.2.1 ↔ e.2.2 = e'.2.2)
def rest (k : BitVec κ) (a : BitVec n) : List (Triple κ n) := tb.filter fun e => !(e.1 = k ∧ e.2.1 = a)
def moveT (T : Triple κ n) : List (Triple κ n) :=
  tb.map fun e => (e.1, if e.1 = T.1 then swap T.2.1 T.2.2 e.2.1 else e.2.1, e.2.2)
variable {tb}

theorem ag_swap (E : Cipher κ n) (T) : Ag (E.swapIn T) tb ↔ Ag E (moveT tb T) := by
  simp only [Ag, moveT, List.forall_mem_map, Cipher.swapIn]

theorem ag_far {E : Cipher κ n} {k a b} (ha : ¬Pt tb k a) (hb : ¬Pt tb k b) : Ag (E.swapIn (k, a, b)) tb ↔ Ag E tb := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  obtain ⟨j, x, v⟩ := e
  simp only [Cipher.swapIn]
  split
  · next h => subst h; rw [swap_other (show x ≠ a from fun e => ha ⟨v, e ▸ he⟩) (show x ≠ b from fun e => hb ⟨v, e ▸ he⟩)]
  · rfl

theorem mem_rest {k a} {e : Triple κ n} : e ∈ rest tb k a ↔ e ∈ tb ∧ ¬(e.1 = k ∧ e.2.1 = a) := by
  simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem ag_near (ok : OK tb) {E : Cipher κ n} {k a v b} (hv : (k, a, v) ∈ tb) (hb : b = a ∨ ¬Pt tb k b) :
    Ag (E.swapIn (k, a, b)) tb ↔ Ag E (rest tb k a) ∧ E.enc k b = v := by
  have key (e : Triple κ n) (he : e ∈ tb) (h : ¬(e.1 = k ∧ e.2.1 = a)) :
      (E.swapIn (k, a, b)).enc e.1 e.2.1 = E.enc e.1 e.2.1 := by
    obtain ⟨j, x, w⟩ := e
    simp only [Cipher.swapIn]
    split
    · next s =>
      subst s
      have n1 : x ≠ a := fun e => h ⟨rfl, e⟩
      rw [swap_other n1 fun e => hb.elim (fun s => n1 (e.trans s)) fun s => s ⟨w, e ▸ he⟩]
    · rfl
  have at_a : (E.swapIn (k, a, b)).enc k a = E.enc k b := by simp [Cipher.swapIn, swap]
  constructor
  · exact fun h => ⟨fun e he => (key e (mem_rest.1 he).1 (mem_rest.1 he).2).symm.trans (h e (mem_rest.1 he).1),
      at_a.symm.trans (h _ hv)⟩
  · intro ⟨h1, h2⟩ e he
    by_cases s : e.1 = k ∧ e.2.1 = a
    · rw [s.1, s.2, at_a, h2]; exact ((ok e he _ hv s.1).1 s.2).symm
    · rw [key e he s]; exact h1 e (mem_rest.2 ⟨he, s⟩)

theorem swapIn_self (E : Cipher κ n) (k a) : E.swapIn (k, a, a) = E := by
  have : swap a a = fun z => z := by funext z; unfold swap; grind
  simp [Cipher.swapIn, this]

open Classical in
theorem row (ok : OK tb) {E : Cipher κ n} (hE : Valid E) {k a v} (hv : (k, a, v) ∈ tb) :
    lsum Enum.elems (fun b => (2 - ind (Pt tb k b)) * (ind (Ag E tb) - ind (Ag (E.swapIn (k, a, b)) tb))) =
      lsum Enum.elems (fun b => if b ≠ a ∧ Pt tb k b then ind (Ag E tb) - ind (Ag E (moveT tb (k, a, b)))
        else 2 * ind (Ag E tb)) + -2 * ind (Ag E (rest tb k a)) := by
  rw [← lsum_pick (E.dec k v) fun _ => -2 * ind (Ag E (rest tb k a)), ← lsum_add]
  refine lsum_congr fun b _ => ?_
  have iff : E.dec k v = b ↔ E.enc k b = v := ⟨fun e => e ▸ (hE k v).2, fun e => e ▸ (hE k b).1⟩
  rw [ind_congr iff]
  by_cases c : b ≠ a ∧ Pt tb k b
  · rw [ite_eq_left c, ind_true c.2, ← ag_swap]
    by_cases r : Ag E (rest tb k a)
    · obtain ⟨w, hw⟩ := c.2
      have := r _ (mem_rest.2 ⟨hw, fun s => c.1 s.2⟩)
      rw [ind_false (p := E.enc k b = v) fun e => c.1 ((ok _ hw _ hv rfl).2 (this.symm.trans e))]
      grind
    · rw [ind_false r]; grind
  · have hb : b = a ∨ ¬Pt tb k b := by grind
    have e := ind_congr (ag_near ok (E := E) hv hb)
    rw [ind_and] at e
    rw [ite_eq_right c]
    rcases hb with rfl | hb
    · rw [swapIn_self] at e ⊢; grind
    · rw [ind_false hb]; grind

theorem Bop_rows (E : Cipher κ n) : Bop (fun E => ind (Ag E tb)) E = lsum Enum.elems fun ka : BitVec κ × BitVec n =>
    ind (Pt tb ka.1 ka.2) * lsum Enum.elems fun b =>
      (2 - ind (Pt tb ka.1 b)) * (ind (Ag E tb) - ind (Ag (E.swapIn (ka.1, ka.2, b)) tb)) := by
  unfold Bop
  rw [lsum_prod, lsum_prod]
  refine lsum_congr fun k _ => ?_
  rw [lsum_prod]
  let g (a b : BitVec n) := ind (Pt tb k a) * ((2 - ind (Pt tb k b)) * (ind (Ag E tb) - ind (Ag (E.swapIn (k, a, b)) tb)))
  have h (a b) : ind (Ag E tb) - ind (Ag (E.swapIn (k, a, b)) tb) = 1 / 2 * g a b + 1 / 2 * g b a := by
    simp only [g, swapIn_symm E k b a]
    by_cases p : Pt tb k a <;> by_cases q : Pt tb k b
    · rw [ind_true p, ind_true q]; grind
    · rw [ind_true p, ind_false q]; grind
    · rw [ind_false p, ind_true q]; grind
    · rw [ind_false p, ind_false q, ind_congr (ag_far p q)]; grind
  simp only [← lsum_mul_left]
  show _ = lsum _ fun a => lsum _ fun b => g a b
  simp only [h, lsum_add, lsum_mul_left]
  rw [lsum_comm _ _ fun a b => g b a]
  grind

theorem rep_Bop_mono (hD : 1 ≤ D) (hl : tb.length ≤ t) :
    Rep D t (Bop fun E => ind (Ag E tb)) (2 * t * (2 ^ n + 1 / D) * D ^ tb.length) := by
  have pD : 0 < D ^ tb.length := Rat.pow_pos (by grind)
  have pN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
  have pI := one_div_pos (show 0 < D by grind)
  have c0 : 0 ≤ 2 * (2 ^ n + 1 / D) * D ^ tb.length := Rat.mul_nonneg (by grind) (Rat.le_of_lt pD)
  by_cases sat : ∃ E, Valid E ∧ Ag E tb
  · obtain ⟨E0, v0, a0⟩ := sat
    have ok : OK tb := fun e he e' he' s => by
      rw [← a0 e he, ← a0 e' he', s]
      exact ⟨fun h => by rw [h], v0.inj⟩
    have one (ka : BitVec κ × BitVec n) : Rep D t (fun E => ind (Pt tb ka.1 ka.2) * lsum Enum.elems fun b =>
        (2 - ind (Pt tb ka.1 b)) * (ind (Ag E tb) - ind (Ag (E.swapIn (ka.1, ka.2, b)) tb)))
        (ind (Pt tb ka.1 ka.2) * (2 * (2 ^ n + 1 / D) * D ^ tb.length)) := by
      by_cases p : Pt tb ka.1 ka.2
      · refine Rep.smul ?_ Rat.le_refl (by rw [ind_true p]; decide)
        obtain ⟨v, hv⟩ := p
        have lt : (rest tb ka.1 ka.2).length + 1 ≤ tb.length :=
          List.length_filter_lt_length_iff_exists.2 ⟨_, hv, by simp⟩
        have r2 : 2 * D ^ (rest tb ka.1 ka.2).length ≤ 2 * (1 / D * D ^ tb.length) := by
          have := Rat.mul_le_mul_of_nonneg_left (pow_le hD lt) (Rat.le_of_lt pI)
          rw [Rat.pow_succ] at this
          have e : 1 / D * (D ^ (rest tb ka.1 ka.2).length * D) = D ^ (rest tb ka.1 ka.2).length := by grind
          grind
        have pR : 0 < D ^ (rest tb ka.1 ka.2).length := Rat.pow_pos (by grind)
        refine .congr (.add (Rep.lsum (W := fun _ => 2 * D ^ tb.length) fun b _ => ?_)
          (.mono (rest tb ka.1 ka.2) (-2) (2 * (1 / D * D ^ tb.length)) (by omega) (by grind) (by grind)))
          (fun E hE => row ok hE hv) ?_
        · split
          · have ml : (moveT tb (ka.1, ka.2, b)).length = tb.length := List.length_map _
            exact .congr (.add (.mono tb 1 (D ^ tb.length) hl (by grind) (by grind))
              (.mono (moveT tb (ka.1, ka.2, b)) (-1) (D ^ tb.length) (by omega) (by rw [ml]; grind) (by rw [ml]; grind)))
              (fun _ _ => by grind) (by grind)
          · exact .mono tb 2 _ hl Rat.le_refl (by grind)
        · rw [lsum_const]
          have : ((Enum.elems : List (BitVec n)).length : Rat) = 2 ^ n := by
            show (card (BitVec n) : Rat) = _
            simp
          rw [this]; grind
      · rw [ind_false p]; exact .congr (.zero Rat.le_refl) (fun _ _ => by grind) (by grind)
    refine .congr (Rep.lsum fun ka _ => one ka) (fun E _ => Bop_rows E) ?_
    rw [lsum_mul_right]
    have := lsum_ind_le_length (s := tb.map fun e => (e.1, e.2.1)) (p := fun ka : BitVec κ × BitVec n => Pt tb ka.1 ka.2)
      Enum.nodup fun a _ ⟨v, hv⟩ => List.mem_map.2 ⟨_, hv, rfl⟩
    rw [List.length_map] at this
    have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans this (Rat.natCast_le_natCast.2 hl)) c0
    grind
  · refine .congr (.zero Rat.le_refl) (fun E hE => ?_) ?_
    · unfold Bop
      rw [lsum_congr (g := fun _ => 0) fun T _ => by
        show ind _ - ind _ = _
        rw [ind_false fun h => sat ⟨_, hE, h⟩, ind_false fun h => sat ⟨_, valid_swapIn hE T, h⟩]; grind, lsum_zero]
    · have := Rat.mul_nonneg (Rat.natCast_nonneg (a := t)) c0
      grind
end

theorem Rep.Bop (hD : 1 ≤ D) {f : Cipher κ n → Rat} {W} (h : Rep D t f W) :
    Rep D t (Bop f) (2 * t * (2 ^ n + 1 / D) * W) := by
  induction h with
  | mono tb a W hl p q =>
    have pD : 0 < D ^ tb.length := Rat.pow_pos (by grind)
    have pI := Rat.le_of_lt (one_div_pos pD)
    have p' := Rat.mul_le_mul_of_nonneg_right p pI
    have q' := Rat.mul_le_mul_of_nonneg_right q pI
    have e (x : Rat) : x * D ^ tb.length * (1 / D ^ tb.length) = x := by grind
    rw [e] at p' q'
    refine .congr ((rep_Bop_mono hD hl).smul p' q') (fun E _ => ?_) (Std.le_of_eq (by grind))
    unfold Infl.Bop
    rw [← lsum_mul_left]; exact lsum_congr fun _ _ => by grind
  | add _ _ i j =>
    refine .congr (.add i j) (fun E _ => ?_) (by grind)
    unfold Infl.Bop
    rw [← lsum_add]; exact lsum_congr fun _ _ => by grind
  | congr r e l i =>
    refine .congr i (fun E v => lsum_congr fun T _ => by rw [e E v, e _ (valid_swapIn v T)])
      (Rat.mul_le_mul_of_nonneg_left l ?_)
    have pN : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)
    have pI := one_div_pos (show 0 < D by grind)
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (by grind)

end Faest.QI.Infl
