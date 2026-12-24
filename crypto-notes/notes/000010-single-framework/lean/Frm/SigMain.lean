import Frm.SigOpn
namespace Frm.Sig
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {K X Y In HX HY Pt α : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY}
  {P : Pol Pt} {uY : List HY} {n : Nat} {h0 : HY} {pr : Rat}

theorem step_all {p : PP Pt X Y In HX HY} {e G G'} (q : Qy Pt In HX) (N : Next S uY n h0 p (cH q + cS q) e G G') (I : Inv S p n)
    (F : S.Fit pr) (hY : uY ≠ []) (he : 0 ≤ e) (hp : 0 ≤ pr) :
    Step S P uY n h0 p q G G' (e + (cS q * p.b.τ.length : Nat) * pr) := by
  have z : ∀ {q'}, Step S P uY n h0 p q' G G' e → Step S P uY n h0 p q' G G' (e + (0 * p.b.τ.length : Nat) * pr) := fun h => by
    simpa using h
  rcases q with (x | a | i) | (_ | ⟨i, g⟩ | ⟨a, m⟩ | ⟨a, m⟩) | (_ | i | ⟨g, W⟩ | ⟨g, i⟩) | x
  · exact z (s_hash N I (Nat.le_refl 1) x (fun y => .inl (.y y)) (fun _ => l_hash ..) (fun _ => rfl) hY)
  · exact z (s_approve N I a)
  · exact z (s_key N I i)
  · exact z (s_appr N I)
  · exact z (s_hold N I i g)
  · exact z (s_bind N I a m)
  · simpa [cS] using s_opn (P := P) N I F hY (Nat.le_refl 1) he hp a m
  · exact z (s_pub N I)
  · exact z (s_give N I i)
  · exact z (s_new N I F hY g W)
  · exact z (s_hand N I g i)
  · exact z (s_hash N I (Nat.le_refl 1) x (fun y => .inr (.inr (.inr y))) (fun _ => l_hash' ..) (fun _ => rfl) hY)

theorem loss_le {a b : Nat} (hp : 0 ≤ pr) (h : a ≤ b) : (a : Rat) * pr ≤ b * pr :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hp
theorem ar2 {x y e z w : Rat} (h : x ≤ y + (e + z)) (h' : e + z ≤ w) : x ≤ y + w := by grind

theorem run_le (F : S.Fit pr) (hY : uY ≠ []) (hp : 0 ≤ pr) {g : α → Rat} (hg : Test g) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) α) :
    ∀ (h s : Nat) (p : PP Pt X Y In HX HY), Budget cH T h → Budget cS T s → Inv S p n →
      EL S n p (fun u => (T.run (stL S P uY n) u).E fun r => g r.1) ≤
        ER S uY n h0 p (fun u => (T.run (stR S P uY n (S.φ p.x)) u).E fun r => g r.1) + (s * (p.b.τ.length + h + s) : Nat) * pr := by
  have mI : ∀ {β : Type} {u : List β}, u ≠ [] → (iid (unif u) n).mass = 1 := fun {_ u} hu => by
    have := mass_unif hu
    induction n with
    | zero => simp [iid, mass]
    | succ k ih => simp only [iid, mass, E_bind, E_map] at ih this ⊢; rw [E_congr _ fun _ => ih]; exact this
  induction T with
  | ret x =>
    intro h s p _ _ _
    simp only [EL, ER, Prog.run, E_pure, E_const, mI F.ne, mI hY, Rat.one_mul]
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := s * (p.b.τ.length + h + s))) hp
    grind
  | coin d k ih =>
    intro h s p bh bs I
    simp only [EL, ER, Prog.run, E_bind]
    rw [E_comm, E_comm (iid (unif uY) n)]
    refine Rat.le_trans (E_mono_supp fun b hb => ih b h s p (bh b hb) (bs b hb) I) ?_
    rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right d.mass_le_one
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := s * (p.b.τ.length + h + s))) hp)
    simp only [ER]; grind
  | ask q k ih =>
    intro h s p bh bs I
    have N : Next S uY n h0 p (cH q + cS q) (((s - cS q) * (p.b.τ.length + h + s) : Nat) * pr)
        (fun r => ((k r.1).run (stL S P uY n) r.2).E fun r => g r.1)
        (fun r => ((k r.1).run (stR S P uY n (S.φ p.x)) r.2).E fun r => g r.1) := by
      refine ⟨fun a p' I' hx hτ => ?_, fun _ => E_le_const _ (by decide) fun _ _ => (hg _).2, fun _ => E_nonneg _ fun _ => (hg _).1,
        fun a t u τ x => ghost (exec (seeded S) P 0) (src S even n) uY hY (k a) t u τ g x⟩
      have := ih a _ _ p' (bh.2 a) (bs.2 a) I'
      rw [hx] at this
      have b := loss_le hp (Nat.mul_le_mul_left (s - cS q)
        (show p'.b.τ.length + (h - cH q) + (s - cS q) ≤ p.b.τ.length + h + s by have := bh.1; have := bs.1; omega))
      grind
    have := step_all (P := P) q N I F hY (Rat.mul_nonneg Rat.natCast_nonneg hp) hp
    simp only [Step, EL, ER] at this
    simp only [EL, ER, Prog.run, E_bind]
    refine ar2 this ?_
    rw [← Rat.add_mul, ← Rat.natCast_add]
    refine loss_le hp ?_
    have b := bs.1
    calc _ ≤ (s - cS q) * (p.b.τ.length + h + s) + cS q * (p.b.τ.length + h + s) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by rw [← Nat.add_mul]; congr 1; omega

theorem over_none {β : Type} (l : List β) : over (fun _ => none) l = l :=
  List.ext_getElem? fun j => by simp [over, List.getElem?_mapIdx]

theorem seeded_close (F : S.Fit pr) (hY : uY ≠ []) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) α) {qH qS : Nat}
    (bH : Budget cH T qH) (bS : Budget cS T qS) {g : α → Rat} (hg : Test g) :
    (T.out (idl S (seeded S) P uY even n).sys).E g ≤
      S.gen.E (fun x => (T.run (stR S P uY n (S.φ x)) ({}, [])).E fun r => g r.1) + (qS * (qH + qS) : Nat) * pr := by
  have hp : 0 ≤ pr := Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (F.spread 0)
  obtain ⟨h0, -⟩ := List.exists_mem_of_ne_nil _ hY
  let p : X → PP Pt X Y In HX HY := fun x => ⟨x, {}, fun _ => false, fun _ => none, fun _ => none, []⟩
  have I : ∀ x, Inv S (p x) n := fun x => ⟨fun _ h => absurd rfl h, fun _ _ h => (by cases h), fun _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => (by cases h), fun _ _ => rfl⟩
  have L : (T.out (idl S (seeded S) P uY even n).sys).E g =
      S.gen.E fun x => EL S n (p x) fun u => (T.run (stL S P uY n) u).E fun r => g r.1 := by
    rw [E_out]
    refine (E_map _ _ _).trans ?_
    show (Dist.bind (S.gen.bind fun x => (iid (unif S.uX) n).map fun ks => ({ x := x, ks := ks } : SSt Pt X))
      fun s => (Dist.pure ([] : Table HX HY)).map fun t => (s, t)).E _ = _
    refine (E_bind _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun x => (E_map _ _ _).trans (E_congr _ fun l => ?_)))
    refine (E_map _ _ _).trans ((E_pure _ _).trans ?_)
    show _ = (T.run _ (mkL S (p x) (over (fun _ => none) l))).E _
    rw [over_none]; rfl
  rw [L]
  refine Rat.le_trans (E_mono _ fun x => run_le (P := P) (h0 := h0) F hY hp hg T qH qS (p x) bH bS (I x)) ?_
  have c : ∀ x, (p x).b.τ.length + qH + qS = qH + qS := fun _ => by simp [p]
  simp only [c]
  rw [E_add, E_const]
  have a : S.gen.E (fun x => ER S uY n h0 (p x) fun u => (T.run (stR S P uY n (S.φ (p x).x)) u).E fun r => g r.1) ≤
      S.gen.E fun x => (T.run (stR S P uY n (S.φ x)) ({}, [])).E fun r => g r.1 :=
    E_mono _ fun x => E_le_const _ (E_nonneg _ fun _ => (hg _).1) fun _ _ => Rat.le_refl
  have b := Rat.mul_le_mul_of_nonneg_right S.gen.mass_le_one (Rat.mul_nonneg (Rat.natCast_nonneg (a := qS * (qH + qS))) hp)
  grind

end Frm.Sig
