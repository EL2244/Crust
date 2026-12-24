import Quant.FreshA
/-! Adaptive reprogramming: new values on a list of points that is drawn with small chance for each point. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist
variable {X Y : Type} [DecidableEq X] {R : Reg X Y}

/-- T and T' take the same steps, with at most n queries. Then they compare with a factor a and an error κ, at once or after T
has drawn at most L points and the values at these points have been drawn again. -/
inductive Draw (uY : List Y) (π : Rat) (L : Nat) (a κ : Rat) : Nat → QP R X Y Bool → QP R X Y Bool → Prop
  | done {n T T'} : (∀ h w, ev h ind T w ≤ a * ev h ind T' w + κ * R.nrm w) → Draw uY π L a κ n T T'
  | draw {n} {γ : Type} (S : Dist γ) (pts : γ → List X) {K : γ → QP R X Y Bool} {T'} : (∀ c, S.Supp c → (pts c).length ≤ L) →
      (∀ x, S.Pr (fun c => decide (x ∈ pts c)) ≤ π) →
      (∀ h w, S.E (fun c => (fill uY (pts c) []).E fun u => ev (over u h) ind (K c) w) ≤ a * ev h ind T' w + κ * R.nrm w) →
      Draw uY π L a κ n (.coin S K) T'
  | ask {n} (x : X) {k k'} : (∀ y, Draw uY π L a κ n (k y) (k' y)) → Draw uY π L a κ (n + 1) (.ask x k) (.ask x k')
  | coin {n} {β : Type} (d : Dist β) {k k'} : (∀ b, d.Supp b → Draw uY π L a κ n (k b) (k' b)) →
      Draw uY π L a κ n (.coin d k) (.coin d k')
  | meas {n} {β : Type} (I : Ins R β) {k k'} : (∀ o, Draw uY π L a κ n (k o) (k' o)) → Draw uY π L a κ n (.meas I k) (.meas I k')
  | qry {n} (ov : Table X Y) {k k'} : Draw uY π L a κ n k k' → Draw uY π L a κ (n + 1) (.qry ov k) (.qry ov k')
  | le {n m T T₁ T₁' T'} : n ≤ m → (∀ h w, ev h ind T w ≤ ev h ind T₁ w) → Draw uY π L a κ n T₁ T₁' →
      (∀ h w, ev h ind T₁' w ≤ ev h ind T' w) → Draw uY π L a κ m T T'

variable {uY : List Y} {π a κ : Rat} {L : Nat}
theorem Draw.mono {n m : Nat} {T T' : QP R X Y Bool} (h : n ≤ m) (H : Draw uY π L a κ n T T') : Draw uY π L a κ m T T' :=
  .le h (fun _ _ => Rat.le_refl) H fun _ _ => Rat.le_refl
/-- A program that has stopped. -/
theorem Draw.stop (n : Nat) (T' : QP R X Y Bool) : Draw uY π L a κ n (.coin (Dist.zero : Dist Empty) Empty.elim) T' :=
  .le (Nat.le_refl n) (fun _ _ => Rat.le_refl) (.coin (k' := Empty.elim) (Dist.zero : Dist Empty) fun b => b.elim)
    fun h w => Rat.le_trans (le_of_eq' (E_zero_dist _)) (ev_nonneg h ind_nonneg T' w)
theorem Draw.all {β : Type} {P : Prog X Y β} {m n : Nat} {k k' : β → QP R X Y Bool}
    (hP : Prog.Budget (fun _ => 1) P m) (hk : ∀ b, Draw uY π L a κ n (k b) (k' b)) :
    Draw uY π L a κ (m + n) ((QP.ofProg P).bind k) ((QP.ofProg P).bind k') := by
  induction P generalizing m with
  | ret b => exact (hk b).mono (by omega)
  | ask x f ih =>
    have := hP.1
    exact (Draw.ask x fun y => ih y (hP.2 y)).mono (by dsimp only at this ⊢; omega)
  | coin d f ih => exact .coin d fun b hb => ih b (hP b hb)
/-- A classical step that T and T' both take. -/
theorem Draw.step {β : Type} {p : β → Prop} {P : Prog X Y β} {m n : Nat} {k k' : β → QP R X Y Bool}
    (hP : Prog.Budget (fun _ => 1) P m) (hp : ∀ h g g', (∀ b, p b → g b ≤ g' b) → pv h g P ≤ pv h g' P)
    (hk : ∀ b, p b → Draw uY π L a κ n (k b) (k' b)) :
    Draw uY π L a κ (m + n) ((QP.ofProg P).bind k) ((QP.ofProg P).bind k') := by
  classical
  refine .le (Nat.le_refl _) (fun h w => ?_)
    (Draw.all (k := fun b => if p b then k b else .coin (Dist.zero : Dist Empty) Empty.elim) hP fun b => ?_) fun _ _ => Rat.le_refl
  · rw [ev_ofProg_bind, ev_ofProg_bind]
    exact hp h _ _ fun b hb => by rw [if_pos hb]; exact Rat.le_refl
  · by_cases hb : p b
    · rw [if_pos hb]; exact hk b hb
    · rw [if_neg hb]; exact .stop n _

/-- The weight of T on a family of states. -/
def wt (uY : List Y) (zs : List X) (T : QP R X Y Bool) (Ψ : Fam R) : Rat := (tabs uY R.y0 zs).E fun h => ev h ind T (Ψ h)
def Bd (uY : List Y) (e a κ C : Rat) (zs : List X) (n : Nat) (T T' : QP R X Y Bool) : Prop :=
  ∀ Ψ : Fam R, wt uY zs T Ψ ≤ e * (a * wt uY zs T' Ψ + κ * Nf uY zs Ψ) + C * (Df uY zs Ψ + 4 * n * Nf uY zs Ψ)
theorem wt_nonneg (zs : List X) (T : QP R X Y Bool) (Ψ : Fam R) : 0 ≤ wt uY zs T Ψ :=
  E_nonneg _ fun h => ev_nonneg h ind_nonneg T _
theorem sum_bd {β : Type} (l : List β) {f g N D : β → Rat} {e a κ C n N0 D0 : Rat} (he : 0 ≤ e) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hn : 0 ≤ n) (h : ∀ o ∈ l, f o ≤ e * (a * g o + κ * N o) + C * (D o + 4 * n * N o)) (hN : lsum l N ≤ N0) (hD : lsum l D ≤ D0) :
    lsum l f ≤ e * (a * lsum l g + κ * N0) + C * (D0 + 4 * n * N0) := by
  refine Rat.le_trans (lsum_le h) ?_
  simp only [lsum_add, lsum_mul_left]
  have a1 := Rat.mul_le_mul_of_nonneg_left hN (Rat.mul_nonneg he hκ)
  have a2 := Rat.mul_le_mul_of_nonneg_left hD hC
  have a3 := Rat.mul_le_mul_of_nonneg_left hN (Rat.mul_nonneg hC (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) hn))
  grind
theorem cast_succ (n : Nat) : ((n + 1 : Nat) : Rat) = n + 1 := Rat.natCast_add ..

theorem draw_bd (hY : Full uY) {η : Rat} (hη : 0 < η) (hπ : 0 ≤ π) (ha : 1 ≤ a) (hκ : 0 ≤ κ) {n} {T T' : QP R X Y Bool}
    (H : Draw uY π L a κ n T T') : ∃ need : List X, ∀ zs : List X, zs.Nodup → (∀ x ∈ need, x ∈ zs) →
      Bd uY (1 + η) a κ ((1 + η⁻¹) * (L * π)) zs n T T' := by
  classical
  have he : 0 ≤ 1 + η := by grind
  have hi := inv_add_nn hη
  have hC : 0 ≤ (1 + η⁻¹) * (L * π) := Rat.mul_nonneg hi (Rat.mul_nonneg Rat.natCast_nonneg hπ)
  have rest : ∀ (zs : List X) (n : Nat) (Ψ : Fam R), 0 ≤ 4 * (n : Rat) * Nf uY zs Ψ := fun zs n Ψ =>
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) (Nf_nonneg Ψ)
  have mean : ∀ (zs : List X) (T' : QP R X Y Bool) (Ψ : Fam R), ((tabs uY R.y0 zs).E fun h =>
      a * ev h ind T' (Ψ h) + κ * R.nrm (Ψ h)) = a * wt uY zs T' Ψ + κ * Nf uY zs Ψ := fun zs T' Ψ => by
    rw [E_add, E_mul_left, E_mul_left]; rfl
  have pos : ∀ (zs : List X) (T' : QP R X Y Bool) (Ψ : Fam R), 0 ≤ a * wt uY zs T' Ψ + κ * Nf uY zs Ψ := fun zs T' Ψ =>
    Rat.add_nonneg (Rat.mul_nonneg (by grind) (wt_nonneg zs T' Ψ)) (Rat.mul_nonneg hκ (Nf_nonneg Ψ))
  induction H with
  | @done n T T' h =>
    refine ⟨[], fun zs _ _ Ψ => ?_⟩
    have a1 : wt uY zs T Ψ ≤ _ := Rat.le_trans (E_mono _ fun g => h g (Ψ g)) (le_of_eq' (mean zs T' Ψ))
    have a2 := Rat.mul_nonneg (Rat.le_of_lt hη) (pos zs T' Ψ)
    have a3 := Rat.mul_nonneg hC (Rat.add_nonneg (Df_nonneg (uY := uY) (zs := zs) Ψ) (rest zs n Ψ))
    generalize a * wt uY zs T' Ψ + κ * Nf uY zs Ψ = x at *
    grind
  | @draw n γ S pts K T' hL hp h =>
    refine ⟨S.atoms.flatMap fun p => pts p.1, fun zs hn hz Ψ => ?_⟩
    have a1 : wt uY zs (.coin S K) Ψ ≤ S.E fun c => (1 + η) * ((tabs uY R.y0 zs).E fun g =>
        (fill uY (pts c) []).E fun u => ev (over u g) ind (K c) (Ψ g)) + (1 + η⁻¹) * L * Ds uY zs (pts c) Ψ := by
      refine Rat.le_trans (le_of_eq' (E_comm _ S fun g c => ev g ind (K c) (Ψ g))) (E_mono_supp fun c hc => ?_)
      refine Rat.le_trans (resample_list hY hn (fun x hx => hz x (hc.elim fun w hw => List.mem_flatMap.2 ⟨(c, w), hw.1, hx⟩))
        hη (K c) Ψ) (Rat.add_le_add_left.2 ?_)
      rw [Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (hL c hc)) (Ds_nonneg ..)) hi
    rw [E_add, E_mul_left, E_mul_left, E_comm] at a1
    have a2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (E_mono _ fun g => h g (Ψ g)) (le_of_eq' (mean zs T' Ψ))) he
    have a3 := Rat.mul_le_mul_of_nonneg_left (Ds_mean (uY := uY) (zs := zs) S pts hp Ψ) (Rat.mul_nonneg hi (Rat.natCast_nonneg (a := L)))
    have a4 := Rat.mul_nonneg hC (rest zs n Ψ)
    refine Rat.le_trans a1 (Rat.le_trans (Rat.add_le_add_right.2 a2) (Rat.add_le_add_left.2 (Rat.le_trans a3 ?_)))
    generalize 4 * (n : Rat) * Nf uY zs Ψ = x at *
    clear a1 a2 a3
    grind
  | @ask n x k k' _ ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    refine ⟨uY.flatMap f, fun zs hn hz Ψ => ?_⟩
    have e : ∀ k : Y → QP R X Y Bool, wt uY zs (.ask x k) Ψ = lsum uY fun y => wt uY zs (k y) (cut (fun h => h x) y Ψ) := fun k =>
      E_cut hY.nodup (fun h => h x) (fun h => hY.all _) _ (fun y h v => ev h ind (k y) v) (fun y h => ev_zero h ind _) Ψ
    have b := sum_bd uY he hκ hC (Rat.natCast_nonneg (a := n))
      (fun y hy => hf y zs hn (fun z m => hz z (List.mem_flatMap.2 ⟨y, hy, m⟩)) (cut (fun h => h x) y Ψ))
      (Nf_cut hY.nodup _ Ψ) (Df_cut hY.nodup _ hY hn [x] (fun h z y m => setAt_ne _ _ fun (c : x = z) => m (by rw [c]; exact List.mem_cons_self)) Ψ)
    rw [e, e, cast_succ]
    have o : ((([x] : List X).length : Nat) : Rat) = 1 := rfl
    rw [o] at b
    refine Rat.le_trans b (le_of_eq' ?_)
    grind
  | @coin n β d k k' _ ih =>
    have ih' : ∀ b, ∃ need : List X, d.Supp b → ∀ zs : List X, zs.Nodup → (∀ x ∈ need, x ∈ zs) →
        Bd uY (1 + η) a κ ((1 + η⁻¹) * (L * π)) zs n (k b) (k' b) := fun b => by
      by_cases hb : d.Supp b
      · exact (ih b hb).imp fun _ h _ => h
      · exact ⟨[], fun h => absurd h hb⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih'
    refine ⟨d.atoms.flatMap fun p => f p.1, fun zs hn hz Ψ => ?_⟩
    have e : ∀ k : β → QP R X Y Bool, wt uY zs (.coin d k) Ψ = d.E fun b => wt uY zs (k b) Ψ := fun k =>
      E_comm _ d fun g b => ev g ind (k b) (Ψ g)
    have b := E_mono_supp (d := d) fun b hb => hf b hb zs hn
      (fun z m => hz z (hb.elim fun w hw => List.mem_flatMap.2 ⟨(b, w), hw.1, m⟩)) Ψ
    rw [E_add, E_mul_left, E_add, E_mul_left] at b
    have c1 := Rat.mul_le_mul_of_nonneg_left (d.E_le_const (f := fun _ => κ * Nf uY zs Ψ)
      (Rat.mul_nonneg hκ (Nf_nonneg Ψ)) fun _ _ => Rat.le_refl) he
    have c2 := d.E_le_const (f := fun _ => (1 + η⁻¹) * (L * π) * (Df uY zs Ψ + 4 * n * Nf uY zs Ψ))
      (Rat.mul_nonneg hC (Rat.add_nonneg (Df_nonneg Ψ) (rest zs n Ψ))) fun _ _ => Rat.le_refl
    rw [e, e]
    refine Rat.le_trans b ?_
    rw [Rat.mul_add, Rat.mul_add (1 + η)]
    exact Rat.le_trans (Rat.add_le_add_left.2 c2) (Rat.add_le_add_right.2 (Rat.add_le_add_left.2 c1))
  | @meas n β I k k' _ ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    refine ⟨I.l.flatMap f, fun zs hn hz Ψ => ?_⟩
    have e : ∀ k : β → QP R X Y Bool, wt uY zs (.meas I k) Ψ = lsum I.l fun o => wt uY zs (k o) fun h => R.app (I.M o) (Ψ h) :=
      fun k => E_lsum _ I.l fun o h => ev h ind (k o) (R.app (I.M o) (Ψ h))
    rw [e, e]
    exact sum_bd I.l he hκ hC (Rat.natCast_nonneg (a := n))
      (fun o ho => hf o zs hn (fun z m => hz z (List.mem_flatMap.2 ⟨o, ho, m⟩)) _) (Nf_meas I Ψ) (Df_meas I Ψ)
  | @qry n ov k k' _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f, fun zs hn hz Ψ => ?_⟩
    have b := hf zs hn hz fun h => R.orc (over ov h) (Ψ h)
    rw [Nf_qry] at b
    have c := Rat.mul_le_mul_of_nonneg_left (Df_qry (tb := fun h => over ov h) hY hn (fun h x y z m => over_set_ne ov h y m) Ψ) hC
    rw [cast_succ]
    refine Rat.le_trans b (Rat.add_le_add_left.2 ?_)
    clear b
    grind
  | @le n m T T₁ T₁' T' hnm h1 _ h2 ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f, fun zs hn hz Ψ => ?_⟩
    have b := hf zs hn hz Ψ
    have c1 : wt uY zs T Ψ ≤ wt uY zs T₁ Ψ := E_mono _ fun g => h1 g _
    have c2 : wt uY zs T₁' Ψ ≤ wt uY zs T' Ψ := E_mono _ fun g => h2 g _
    have c3 := Rat.mul_le_mul_of_nonneg_left c2 (Rat.mul_nonneg he (show 0 ≤ a by grind))
    have c4 := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 hnm)
      (Rat.mul_nonneg hC (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (Nf_nonneg (uY := uY) (zs := zs) Ψ)))
    generalize (1 + η⁻¹) * (L * π) = C at *
    grind

theorem fresh (hY : Full uY) {η : Rat} (hη : 0 < η) (hπ : 0 ≤ π) (ha : 1 ≤ a) (hκ : 0 ≤ κ) {n} {T T' : QP R X Y Bool}
    (H : Draw uY π L a κ n T T') :
    val uY [] T ≤ (1 + η) * (a * val uY [] T' + κ) + (1 + η⁻¹) * (4 * L * n * π) := by
  obtain ⟨need, h⟩ := draw_bd hY hη hπ ha hκ H
  obtain ⟨z', c'⟩ := Br.some_cov hY T'
  obtain ⟨zs, hn, hp, hm, c⟩ := exists_cov hY T (need ++ z')
  have b := h zs hn (fun x m => hm x (List.mem_append_left _ m)) fun _ => R.v0
  rw [Nf_v0 hY, Df_const] at b
  rw [val_eq hY hn hp T c, val_eq hY hn hp T' (c'.mono fun x m => hm x (List.mem_append_right _ m))]
  refine Rat.le_trans b (le_of_eq' ?_)
  show _ = (1 + η) * (a * wt uY zs T' (fun _ => R.v0) + κ) + _
  grind
end MlDsa.Quant
