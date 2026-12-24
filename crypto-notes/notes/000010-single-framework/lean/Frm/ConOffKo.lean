import Frm.ConOffStep
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Con.Off
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY} {P : Pol Pt} (uY : List HY) {p : Rat}

namespace Off
noncomputable def last (S : Sigma K X Y In HX HY) (P : Pol Pt) (r : (Pt × In × Y × X) × List (Appr Pt In)) :
    Prog (OQ Pt In Y HX) (OB Pt In X Y HY) Bool := .ask (.inl (.key r.1.1)) fun a => match a with
  | .inl (.key (some k)) => if P.Signed true r.2 r.1.2.1 then .ret false else viaHash (S.vf k r.1.2.1 r.1.2.2)
  | _ => .ret false
noncomputable def gL (S : Sigma K X Y In HX HY) (P : Pol Pt) (r : (Pt × In × Y × X) × LS Pt In X HX HY) : Rat :=
  ((last S P (r.1, r.2.1)).run (sL S P uY) r.2.2).E fun z => ind z.1
noncomputable def gR (S : Sigma K X Y In HX HY) (y : Y) (r : (Pt × In × Y × X) × (OSt Pt In HX HY × Table HX HY)) : Rat :=
  ((S.vf (Pt := Unit) (.key y) r.1.2.1 r.1.2.2).run (lazy uY) r.2.2).E fun z => ind z.1
theorem gL_le r : gL uY S P r ≤ 1 := E_le_const _ zero_le_one' fun _ _ => ind_le_one _
theorem gR_nn y r : 0 ≤ gR (Pt := Pt) uY S y r := E_nonneg _ fun _ => ind_nonneg _

theorem last_le (F : S.Fit p) (x : X) {τ τe : Table HX HY} {ap : List (Appr Pt In)} (gv : List Pt) (h : Tab S P (S.φ x) τ τe ap) (o) :
    gL uY S P (o, (ap, (x, τ, ap, gv))) ≤ gR uY S (S.φ x) (o, ((τ, ap, gv), τe)) := by
  obtain ⟨i, m, r, z⟩ := o
  have n := gR_nn uY (S := S) (S.φ x) ((i, m, r, z), ((τ, ap, gv), τe))
  simp only [gL, last, E_ask, E_sL]
  by_cases c : i ∈ gv
  · simp only [c, if_true]
    by_cases g : P.Signed true ap m
    · rw [if_pos g, E_ret]; exact n
    · rw [if_neg g]
      simp only [gR, Sigma.vf, viaHash, E_ask, E_sL, E_ret]
      cases e : look τ (S.enc (S.φ x) r m) with
      | none => rw [E_lazy_none e, E_lazy_none (h.none _ e)]; exact Rat.le_refl
      | some a =>
        rcases h.some _ _ e with e' | ⟨r', m', e', g'⟩
        · rw [E_lazy_some e, E_lazy_some e']; exact Rat.le_refl
        · exact absurd ((F.inj _ _ _ _ _ e').2 ▸ g') g
  · simp only [c, if_false, E_ret]; exact n

theorem ar_pot {s s' l l' h h' : Nat} (a b : Nat) (hp : 0 ≤ p) (e1 : s = s' + b) (e2 : h = h' + a) (e3 : l' ≤ l + (a + b)) :
    ((s' * (l' + h' + s') : Nat) : Rat) * p + b * (l * p) ≤ ((s * (l + h + s) : Nat) : Rat) * p := by
  have : s' * (l' + h' + s') + b * l ≤ s * (l + h + s) := by
    subst e1 e2
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 this) hp
  rw [Rat.natCast_add, Rat.natCast_mul b l] at this
  grind
theorem ar4 {a b c d e : Rat} (h : a ≤ b + c + d) (h' : c + d ≤ e) : a ≤ b + e := by grind
theorem ar5 {a b c d : Rat} (h : a ≤ b + c) (h' : c ≤ d) : a ≤ b + d := by grind

theorem run_le (F : S.Fit p) (x : X) (T : Prog (OQ Pt In Y HX) (OB Pt In X Y HY) (Pt × In × Y × X)) :
    ∀ (τ τe : Table HX HY) (ap : List (Appr Pt In)) (gv : List Pt) (h s l : Nat), Tab S P (S.φ x) τ τe ap → τ.length ≤ l →
      Budget oH T h → Budget oS T s → (T.run (wL S P uY) (ap, (x, τ, ap, gv))).E (gL uY S P) ≤
        (T.run (wR S uY (S.φ x)) ((τ, ap, gv), τe)).E (gR uY S (S.φ x)) + ((s * (l + h + s) : Nat) : Rat) * p := by
  have nn : ∀ n : Nat, (0 : Rat) ≤ n * p := fun n => Rat.mul_nonneg Rat.natCast_nonneg (p_nonneg F)
  induction T with
  | ret o =>
    intro τ τe ap gv h s l t _ _ _
    rw [E_ret, E_ret]
    exact ar5 (c := 0) (by rw [Rat.add_zero]; exact last_le uY F x gv t o) (nn _)
  | coin d k ih =>
    intro τ τe ap gv h s l t hl b1 b2
    rw [E_coin, E_coin]
    have a := E_mono_supp (d := d) fun b hb => ih b τ τe ap gv h s l t hl (b1 b hb) (b2 b hb)
    rw [E_add] at a
    exact ar5 a (d.E_le_const (nn _) fun _ _ => Rat.le_refl)
  | ask q k ih =>
    intro τ τe ap gv h s l t hl b1 b2
    rw [E_ask, E_ask]
    refine ar4 (step_le uY F x gv t q (nn ((s - oS q) * (l + (oH q + oS q) + (h - oH q) + (s - oS q)))) _ _
      (fun r => E_le_const _ zero_le_one' fun _ _ => gL_le uY _) (fun r => E_nonneg _ (gR_nn uY _))
      fun a τ' τe' ap' gv' t' l' => ih a τ' τe' ap' gv' _ _ _ t' (by omega) (b1.2 a) (b2.2 a)) ?_
    refine Rat.le_trans ?_ (ar_pot (oH q) (oS q) (p_nonneg F) (Nat.sub_add_cancel b2.1).symm (Nat.sub_add_cancel b1.1).symm (Nat.le_refl _))
    exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hl) (p_nonneg F)) Rat.natCast_nonneg)
end Off

theorem Off.forge_eq (P : Pol Pt) (T : Prog (OQ Pt In Y HX) (OB Pt In X Y HY) (Pt × In × Y × X)) :
    forge P true S.vf (offs S P uY) T = S.gen.E fun x => (T.run (wL S P uY) ([], (x, [], [], []))).E (gL uY S P) := by
  have a := E_map (fun x : X => ((x, [], [], []) : St Pt In X HX HY)) S.gen fun s =>
    ((game P true S.vf T).run (sL S P uY) s).E fun r => ind (id r.1)
  refine (Comp.E_out (game P true S.vf T) (offs S P uY).sys fun b => ind (id b)).trans (a.trans (E_congr _ fun x => ?_))
  have e : game P true S.vf T = (T.via note []).bind (last S P) :=
    congrArg (Prog.bind _) (funext fun r => congrArg (Prog.ask _) (funext fun a => by rcases a with (_ | _ | _ | k) | _ <;> rfl))
  rw [e]
  exact (E_run_bind (sL S P uY) (T.via note []) (last S P) _ _).trans (E_run_via note (sL S P uY) T [] (x, [], [], []) (gL uY S P))
theorem Off.ko_eq (T : Prog (OQ Pt In Y HX) (OB Pt In X Y HY) (Pt × In × Y × X)) :
    ko S uY (toKoO S uY T) = S.gen.E fun x => (T.run (wR S uY (S.φ x)) (([], [], []), [])).E (gR uY S (S.φ x)) := by
  unfold ko Dist.Pr
  refine E_congr _ fun x => ?_
  rw [Comp.E_out, E_pure, E_run_bind, toKoO, E_run_map]
  exact E_run_via (implO S uY (S.φ x)) (lazy uY) T ([], [], []) [] (gR uY S (S.φ x))

/-- **Commit and reveal, the scheme reduction.** With at most qH calls of H and qS calls of sign, a forgery against the signer with
an offset is a key-only forgery, up to qS (qH + qS) p, where p bounds the probability of each image of a nonce. -/
theorem offs_ko (F : S.Fit p) (P : Pol Pt) {qH qS : Nat} (T : Prog (OQ Pt In Y HX) (OB Pt In X Y HY) (Pt × In × Y × X))
    (h1 : Budget oH T qH) (h2 : Budget oS T qS) :
    forge P true S.vf (offs S P uY) T ≤ ko S uY (toKoO S uY T) + ((qS * (qH + qS) : Nat) : Rat) * p := by
  rw [forge_eq, ko_eq]
  refine le_add _ (Rat.mul_nonneg Rat.natCast_nonneg (p_nonneg F)) fun x => ?_
  have a := run_le uY (P := P) F x T [] [] [] [] qH qS 0 ⟨fun _ _ => rfl, fun _ _ e => by cases e⟩ (Nat.le_refl _) h1 h2
  rwa [Nat.zero_add] at a

end Frm.Con
