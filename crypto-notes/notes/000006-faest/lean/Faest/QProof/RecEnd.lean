import Faest.QProof.RecPot
/-! The last step: measured points are in the database. Operations on states. -/
namespace Faest
namespace Rc
open Prog
variable {m d : Nat} {L LT : List Query}

noncomputable def BR : List Query → PState m d → PState m d
  | [], g => g
  | x :: R, g => PB x (BR R g)

theorem comm_BR (ws R : List Query) : Comm (m := m) (d := d) ws (BR R) := by
  induction R with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons x R ih =>
    exact ⟨fun g h => by simp only [BR, ih.sub, PB_sub], fun y hy g => by simp only [BR, PA_PB, ih.pa y hy]⟩

theorem sp_BR (R rest : List Query) {G : Form m d} (h : ∀ S g, 0 ≤ G S g) (g) :
    sp rest (fun S g => G (R ++ S) (BR R g)) g ≤ sp (R ++ rest) G g := by
  induction R generalizing G with
  | nil => exact Rat.le_refl
  | cons x R ih =>
    refine Rat.le_trans (sp_mono (fun S _ g => ?_) g) (ih (G := tr x G) fun S g => Rat.add_nonneg (h _ _) (h _ _))
    have := h (R ++ S) (PA x (BR R g))
    simp only [tr, BR, List.cons_append]; grind

theorem PA_PB_self (x) (g : PState m d) : PA x (PB x g) = fun _ _ => 0 := by
  simp only [PB, PA_sub, PA_PA]; funext H w; simp only [psub, qsub]; grind

theorem rest_le (R : List Query) (h : ∀ x ∈ R, x ∈ L) (g : PState m d) :
    NL L (psub g (BR R g)) ≤ lsum R fun x => NL L (PA x g) := by
  induction R with
  | nil =>
    have : NL L (psub g (BR [] g)) = 0 := by
      unfold NL Wt E0
      rw [Es_congr (g := fun _ => 0) fun H => ?_, Es_const]
      rw [qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by simp only [psub, qsub, BR]; grind, lsum_zero]; simp
    rw [this]; exact Rat.le_refl
  | cons x R ih =>
    have hx := h x List.mem_cons_self
    have i := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have p1 := Wt_PA_PB_le hx (psub g (BR (x :: R) g))
    have p2 := Wt_PA_PB_le hx (psub g (BR R g))
    have p3 := NL_nonneg (L := L) (PA x (psub g (BR R g)))
    have e1 : PA x (psub g (BR (x :: R) g)) = PA x g := by
      rw [PA_sub, BR, PA_PB_self]; funext H w; simp only [psub, qsub]; grind
    have e2 : PB x (psub g (BR (x :: R) g)) = PB x (psub g (BR R g)) := by
      rw [PB_sub, PB_sub, BR, PB_PB]
    rw [e1, e2] at p1
    simp only [lsum_cons]
    unfold NL at *
    grind

theorem Wt_split {ω : Fn m → Rat} (h0 : ∀ H, 0 ≤ ω H) (h1 : ∀ H, ω H ≤ 1) (g b : PState m d) :
    Tri (Wt L ω g) (Wt L ω b) 1 (NL L (psub g b)) := by
  refine Tri.mono (m := Wt L ω (psub g b)) ?_ Rat.le_refl Rat.le_refl ⟨by decide, Rat.le_refl⟩
    ⟨Wt_nonneg h0 _, Wt_mono h1 _⟩
  refine Tri.Es fun H => ?_
  simp only [qnorm_eq, ← lsum_mul_left]
  refine Tri.lsum fun w _ t ht => ?_
  have := Rat.mul_le_mul_of_nonneg_left (Tri.sq (b H w) (g H w - b H w) t ht) (h0 H)
  simp only [psub, qsub]
  generalize 1 / t = u at *
  grind

variable {tags : List Tag} {P : Fn m → Cache m → Prop} {n : Nat} {δ : Tag → Rat}

theorem end_tri (hP : RecP tags P n δ) (hn : LT.Nodup) (hT : ∀ y ∈ LT, y ∈ L ∧ y.tag ∈ tags)
    {R ign : List Query} (hR : R.Nodup) (hRT : ∀ x ∈ R, x ∈ LT ∧ x ∉ ign) (hlen : R.length ≤ n) {r0 : Rat}
    (hr0 : (n : Rat) / 2 ^ m ≤ r0 * r0) (y : Fn m) {g : PState m d}
    (hg : ∀ H w, g H w ≠ 0 → (∀ x ∈ R, H x = y x) ∧ P H (recd y R)) :
    Tri (NL L g) (Pot L LT (om P ign) g) r0 (NL L g) := by
  let ω : Fn m → Rat := fun H => ind ((∀ x ∈ R, H x = y x) ∧ P H (recd y R))
  let rest := LT.filter (· ∉ R)
  have perm : LT.Perm (R ++ rest) := (List.perm_ext_iff_of_nodup hn (by
      refine List.nodup_append.2 ⟨hR, hn.filter _, fun a ha b hb e => ?_⟩
      subst e; simpa [ha] using (List.mem_filter.1 hb).2)).2 fun a => by
    by_cases e : a ∈ R
    · simp [e, (hRT a e).1]
    · simp [e, rest]
  have e0 : NL L g = Wt L ω g := by
    refine Es_congr fun H => ?_
    by_cases z : ∃ w, g H w ≠ 0
    · obtain ⟨w, z⟩ := z; simp only [ω, ind_true (hg H w z)]
    · rw [qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by
        rw [show g H w = 0 from Classical.byContradiction fun k => z ⟨w, k⟩]; simp, lsum_zero]; simp
  have a : Wt L ω (BR R g) ≤ Pot L LT (om P ign) g := by
    unfold Pot
    rw [sp_perm perm fun S S' p g => by simp only [om_perm hP ign S S' p]]
    refine Rat.le_trans ?_ (sp_BR R rest (fun S g => Wt_nonneg (fun _ => ind_nonneg _) g) g)
    rw [← sp_const (ws := rest) (F := Wt L ω) (fun z hz g => ?_), sp_op (comm_BR rest R)]
    · refine sp_mono (fun S _ g => Wt_mono (fun H => ind_mono fun ⟨c, p⟩ => hP.mono H _ _ (fun e he _ => ?_) p) _) g
      have ⟨e1, e2⟩ := mem_recd.1 he
      exact mem_recd.2 ⟨by simp [e1, (hRT _ e1).2], by rw [e2, c _ e1]⟩
    · have ⟨z1, z2⟩ := List.mem_filter.1 hz
      have z2 : z ∉ R := by simpa using z2
      refine Wt_pyth (hT z z1).1 (fun H a => ind_congr ?_) g
      rw [P_upd hP (hT z z1).2]
      refine and_congr_left' (forall_congr' fun x => forall_congr' fun hx => ?_)
      rw [upd_ne _ _ fun (e : x = z) => z2 (e ▸ hx)]
  have b : NL L (psub g (BR R g)) ≤ r0 * r0 * NL L g := by
    refine Rat.le_trans (rest_le R (fun x hx => (hT x (hRT x hx).1).1) g) ?_
    refine Rat.le_trans (lsum_le_length_mul fun x hx =>
      Wt_thin (hT x (hRT x hx).1).1 (y := y x) fun H w k => (hg H w k).1 x hx) ?_
    have N0 := NL_nonneg (L := L) g
    have l : (R.length : Rat) * (1 / 2 ^ m) ≤ r0 * r0 := by
      refine Rat.le_trans ?_ hr0
      have := div_le_div_right' (c := 2 ^ m) (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 hlen)
      simp only [Rat.div_def] at *; grind
    have := Rat.mul_le_mul_of_nonneg_right l N0
    unfold NL at *; grind
  have k := Wt_split (L := L) (ω := ω) (fun _ => ind_nonneg _) (fun _ => ind_le_one _) g (BR R g)
  rw [← e0] at k
  have k2 : Tri (NL L g) (Wt L ω (BR R g)) r0 (NL L g) := k.scale (by grind)
  intro t ht
  have := k2 t ht
  have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + t by grind)
  grind

def gateP (U : Fin d → Fin d → Rat) (g : PState m d) : PState m d := fun H => applyGate U (g H)
theorem comm_gate (ws) (U : Fin d → Fin d → Rat) : Comm (m := m) ws (gateP U) where
  sub g h := by
    funext H i
    simp only [gateP, applyGate, psub, qsub, sumFin_eq]
    have := lsum_add (List.finRange d) (fun w => U i w * (g H w - h H w)) (fun w => U i w * h H w)
    rw [lsum_congr (g := fun w => U i w * g H w) fun w _ => by grind] at this
    grind
  pa y _ g := by
    funext H i
    simp only [gateP, applyGate, PA, sumFin_eq, avg_lsum, avg_mul_left]

/-- Keep the basis states that satisfy `b`. -/
def keep (b : Fin d → Prop) [DecidablePred b] (g : PState m d) : PState m d :=
  fun H w => if b w then g H w else 0
theorem comm_keep (ws) (b : Fin d → Prop) [DecidablePred b] : Comm (m := m) ws (keep b) where
  sub g h := by funext H w; simp only [keep, psub, qsub]; split <;> grind
  pa y _ g := by funext H w; simp only [keep, PA]; split <;> simp

theorem Wt_keep {J : Type} [DecidableEq J] {l : List J} (hl : l.Nodup) (x : Fin d → J) (hx : ∀ w, x w ∈ l) (ω)
    (g : PState m d) : lsum l (fun z => Wt L ω (keep (x · = z) g)) = Wt L ω g := by
  unfold Wt E0
  rw [← Es_lsum]
  refine Es_congr fun H => ?_
  rw [lsum_mul_left]; congr 1
  simp only [qnorm_eq]
  rw [lsum_comm]
  refine lsum_congr fun w _ => ?_
  rw [lsum_congr (g := fun z => ind (z = x w) * (g H w * g H w)) fun z _ => ?_, lsum_mul_right,
    lsum_ind_eq_of_nodup hl, ind_true (hx w), Rat.one_mul]
  simp only [keep]
  by_cases e : x w = z
  · rw [ite_eq_left e, ind_true e.symm, Rat.one_mul]
  · rw [ite_eq_right e, ind_false (Ne.symm e)]; simp

def vq (put : BitVec m → Fin d → Fin d) (_ : Unit) (y : BitVec m) (ψ : QState d) : QState d := fun w => ψ (put y w)
theorem iso_vq {put : BitVec m → Fin d → Fin d} (h : ∀ y w, put y (put y w) = w) : Iso [()] (vq put) where
  sub _ _ _ _ := rfl
  av _ _ _ := rfl
  norm y ψ := by
    simp only [lsum_cons, lsum_nil, Rat.add_zero, qnorm_eq, vq]
    have inj : ∀ a b, put y a = put y b → a = b := fun a b e => by rw [← h y a, e, h]
    have p : ((List.finRange d).map (put y)).Perm (List.finRange d) :=
      perm_elems (nodup_map_of_inj (List.nodup_finRange d) inj) fun a =>
        List.mem_map.2 ⟨put y a, List.mem_finRange _, h y a⟩
    exact (lsum_map _ _ fun w => ψ w * ψ w).symm.trans (lsum_perm p _)

def vc (j y : BitVec m) (ψ : QState d) : QState d := fun w => if y = j then ψ w else 0
theorem iso_vc : Iso (Enum.elems : List (BitVec m)) (vc (d := d)) where
  sub j y a b := by funext w; simp only [vc, qsub]; split <;> grind
  av j y f := by funext w; simp only [vc]; split <;> simp
  norm y ψ := by
    rw [lsum_congr (g := fun j => ind (j = y) * qnorm ψ) fun j _ => ?_, lsum_mul_right,
      lsum_ind_eq_of_nodup Enum.nodup, ind_true (Enum.complete y), Rat.one_mul]
    by_cases e : y = j
    · rw [ind_true e.symm, Rat.one_mul]; congr 1; funext w; simp [vc, e]
    · rw [ind_false (Ne.symm e), qnorm_eq, lsum_congr (g := fun _ => 0) fun w _ => by simp [vc, e], lsum_zero]; simp

end Rc
end Faest
