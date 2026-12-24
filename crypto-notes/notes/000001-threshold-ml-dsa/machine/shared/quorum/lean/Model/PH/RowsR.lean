import Model.PH.Rows
import Model.PH.Names
import Model.SK.Cuts
/-! While each session is tolerated, honest rows agree. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {α β : Type}

theorem Rowed.grow {p name a v} (h : Rowed c s x p name a y) (g : Grow y v) : Rowed c s x p name a v :=
  h.imp_right fun ⟨D, m, e, o, f⟩ => ⟨D, m, e, o, fun l a b => (f l a b).grow g⟩
theorem Rowed.back {p name a v} (R : RInv c s x σ z) (g : Grow x y) (h : Rowed c s y p name a v) : Rowed c s x p name a v :=
  h.imp_right fun ⟨D, m, e, o, f⟩ => ⟨D, m, e, o, fun l a b => g.name (R.inv.toInv0.base.keys p D m l a b).1 ▸ f l a b⟩
theorem rows_le {d name} {fin : β → RWorld K → BP K Bool} : ∀ (L : List (Fin 128)) {x z} (k : _ → Prog (RCmd K) (RAns K) β), RInv c s x σ z →
    (∀ r y v, RInv c s y σ v → Grow x y → (∀ e ∈ r, Rowed c s x (d, e.1) name e.2 y) → En.valL c fin (k r) s y ≤ 0) →
    En.valL c fin ((rowsAt d name L).bind k) s x ≤ 0
  | [], _, _, _, R, H => H _ _ _ R (.refl _) nofun
  | l :: L, x, _, k, R, H => by
    refine hear_le R (P := Rowed c s x (d, l) name) (.inl rfl) (fun D hD e g =>
      ⟨_, (go_row R hD).mono fun _ _ _ _ _ h => .inr ⟨D, hD, e, g, e ▸ h⟩⟩) fun a y v R1 g1 h1 => ?_
    show En.valL c fin (((rowsAt d name L).bind _).bind k) s y ≤ 0
    rw [SK.T.assoc]
    exact rows_le L _ R1 fun r y' v' R2 g2 h2 => H _ _ _ R2 (g1.trans g2)
      (List.forall_mem_cons.2 ⟨h1.grow g2, fun e m => (h2 e m).back R g1⟩)
theorem all_le (R : RInv c s x σ z) (o) : En.valL c (asSaid c.E) (pleadAll c.U o) s x ≤ 0 := by
  refine rows_le _ _ R fun r y _ _ _ h => ?_
  dsimp only
  rw [decide_eq_false]
  · simp only [En.valL, via, run, E_pure, asSaid, ite_self]; exact Rat.le_refl
  rintro ⟨⟨i, a⟩, m1, ⟨l, b⟩, m2, ne, n1, n2, df⟩
  obtain ⟨D, hD, e, o1, f⟩ := (h _ m1).resolve_left n1
  obtain ⟨D', hD', e', o2, f'⟩ := (h _ m2).resolve_left n2
  have hv := R.hidden hD o2.1 (Ne.symm ne) (by rw [Cmt.bad, o2.2, Bool.and_false])
  have u := f' i o1.1 ne
  rw [← R.inv.toInv0.base.pair (o.1, i) (o.1, l) D hD D' hD' (e.trans e'.symm) rfl ne] at u
  obtain ⟨v1, b1, c1⟩ := (f l o2.1 (Ne.symm ne)).2 hv
  obtain ⟨v2, b2, c2⟩ := u.2 hv
  rw [(lo_hi _ _).1, (lo_hi _ _).2] at b2
  cases b1.symm.trans b2
  exact df (c1.trans c2.symm)
/-- A tail that never wins from a state of the relation never wins after a play. -/
theorem tail_zero {fin : β → RWorld K → BP K Bool} {k : α → Prog (RCmd K) (RAns K) β}
    (h : ∀ o s x σ z, RInv c s x σ z → En.valL c fin (k o) s x ≤ 0) (T : Prog (RCmd K) (RAns K) α) :
    ∀ s x σ z, RInv c s x σ z → En.valL c fin (T.bind k) s x ≤ 0 := by
  induction T with
  | ret o => exact h o
  | coin d k ih =>
    intro s x σ z R
    simp only [En.valL, Prog.bind, via, run, E_bind]
    exact E_le_const _ Rat.le_refl fun b _ => ih b s x σ z R
  | ask q k ih =>
    intro s x σ z R
    rw [Prog.bind, En.valL_ask]
    exact Rat.le_trans (keeps c q _ x _ z (R.wake q) _ (fun _ => 0) (fun _ _ h => ih _ _ _ _ _ h.2) (fun _ d => En.lost c _ _ _ _ d)
      (fun _ => Rat.le_refl) fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _))
theorem play_zero (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (hp : np ≤ 2 ^ 120) (A : RAdv K α) (k : α → Prog (RCmd K) (RAns K) β)
    (fin : Env → β → RWorld K → BP K Bool) (h : ∀ E o s x σ z, RInv ⟨cd, U, cap, E, np, nk, cm, false, hp⟩ s x σ z →
      En.valL ⟨cd, U, cap, E, np, nk, cm, false, hp⟩ (fin E) (k o) s x ≤ 0) :
    rplay U cap np false (Borne U) (fun E => (A E).bind k) fin (boxESys K cd nk cm) ≤ 0 := by
  unfold rplay rprog
  refine E_le_const _ Rat.le_refl fun E _ => ?_
  have i1 : ∀ F : SB K → Rat, (boxESys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := tail_zero (h E) (A E) {} ({}, {}) {} (En.z0 cap) (En.rinv0 _)
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact Rat.le_trans (le_of_eq' ((i1 _).trans (E_run_bind ..))) a
theorem rows_ref (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (hp : np ≤ 2 ^ 120) (A : RAdv K (Nat × Y)) :
    rplay U cap np false (Borne U) (fun E => (A E).bind (pleadAll U)) asSaid (boxESys K cd nk cm) ≤ 0 :=
  play_zero cd U cap np nk cm hp A _ _ fun _ o _ _ _ _ R => all_le R o
theorem rows_budget (U : Setup) {f : RCmd K → Nat} {m : Nat} (h : ∀ p n y, f (.hear p n y) = m) (o) : Budget f (pleadAll U o) (m * 128) := by
  have mp : ∀ {α β : Type} {T : Prog (RCmd K) (RAns K) α} {n}, Budget f T n → ∀ g : α → β, Budget f (T.map g) n := fun b _ =>
    b.bind (m := 0) fun _ => trivial
  have a : ∀ L, Budget f (rowsAt (K := K) o.1 o.2 L) (m * L.length) := fun L => by
    induction L with
    | nil => trivial
    | cons l L ih =>
      rw [List.length_cons, Nat.mul_succ]
      exact ⟨by rw [h]; omega, fun _ => (mp ih _).mono (by rw [h]; omega)⟩
  exact (mp (a _) _).mono (by rw [List.length_finRange]; omega)
end E2E.SR
