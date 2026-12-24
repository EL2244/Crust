import Model.QM.Alg
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y α : Type} [DecidableEq X] {R : Reg X Y} {uY : List Y}

theorem Cov.mono {zs zs' : List X} (h : ∀ x ∈ zs, x ∈ zs') {G : QP R X Y α} (c : Cov zs G) : Cov zs' G := by
  induction G with
  | ret x => trivial
  | ask x k ih => exact ⟨h x c.1, fun y => ih y (c.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (c b hb)
  | meas I k ih => exact fun o ho => ih o (c o ho)
  | qry ov k ih => exact ih c

namespace Br
theorem some_cov (hY : Full uY) (G : QP R X Y α) : ∃ zs : List X, Cov zs G := by
  induction G with
  | ret x => exact ⟨[], trivial⟩
  | ask x k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨x :: uY.flatMap f, List.mem_cons_self, fun y =>
      (hf y).mono fun z hz => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨y, hY.all y, hz⟩)⟩
  | coin d k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨d.atoms.flatMap fun p => f p.1, fun b hb =>
      (hf b).mono fun z hz => hb.elim fun w hw => List.mem_flatMap.2 ⟨(b, w), hw.1, hz⟩⟩
  | meas I k ih =>
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice ih
    exact ⟨I.l.flatMap f, fun o ho => (hf o).mono fun z hz => List.mem_flatMap.2 ⟨o, ho, hz⟩⟩
  | qry ov k ih => exact ih
theorem unif_mass (hY : Full uY) (y0 : Y) : (unif uY).mass = 1 := mass_unif (List.ne_nil_of_mem (hY.all y0))
theorem unif_const (hY : Full uY) (y0 : Y) (c : Rat) : (unif uY).E (fun _ => c) = c := by
  rw [E_const, unif_mass hY y0, Rat.one_mul]
end Br

theorem exists_cov (hY : Full uY) (G : QP R X Y α) (more : List X) :
    ∃ zs : List X, zs.Nodup ∧ (∀ x ∈ R.pts, x ∈ zs) ∧ (∀ x ∈ more, x ∈ zs) ∧ Cov zs G := by
  obtain ⟨z, hz⟩ := Br.some_cov hY G
  obtain ⟨u, hn, hu⟩ := exists_cover (R.pts ++ (more ++ z))
  exact ⟨u, hn, fun x hx => hu x (List.mem_append_left _ hx),
    fun x hx => hu x (List.mem_append_right _ (List.mem_append_left _ hx)),
    hz.mono fun x hx => hu x (List.mem_append_right _ (List.mem_append_right _ hx))⟩
theorem tabs_mass (hY : Full uY) (y0 : Y) (zs : List X) : (tabs uY y0 zs).mass = 1 :=
  prodF_mass _ (fun _ => Br.unif_mass hY y0) zs
theorem tabs_resample (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (F : (X → Y) → Rat) :
    (tabs uY y0 zs).E F = (tabs uY y0 zs).E fun h => (unif uY).E fun y => F (setAt h x y) := by
  unfold tabs
  rw [prodF_extract _ _ hn hx y0 F, prodF_extract _ _ hn hx y0 fun h => (unif uY).E fun y => F (setAt h x y)]
  simp only [setAt_setAt]
  rw [Br.unif_const hY y0]
  exact E_comm _ _ _
theorem tabs_swap (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (F : (X → Y) → (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun h => (unif uY).E fun y => F h (setAt h x y)) =
      (tabs uY y0 zs).E fun h => (unif uY).E fun y => F (setAt h x y) h := by
  have _ := hY
  unfold tabs
  rw [prodF_extract _ _ hn hx y0 fun h => (unif uY).E fun y => F h (setAt h x y),
    prodF_extract _ _ hn hx y0 fun h => (unif uY).E fun y => F (setAt h x y) h]
  simp only [setAt_setAt]
  rw [E_comm (unif uY), E_comm (unif uY)]
  exact E_congr _ fun e => E_comm _ _ _

namespace Br
def PCov (zs : List X) {α : Type} : Prog X Y α → Prop
  | .ret _ => True
  | .ask x k => x ∈ zs ∧ ∀ y, PCov zs (k y)
  | .coin d k => ∀ b, d.Supp b → PCov zs (k b)
theorem PCov.bind {β : Type} {zs : List X} {P : Prog X Y α} {f : α → Prog X Y β} (h : PCov zs P) (hf : ∀ a, PCov zs (f a)) :
    PCov zs (P.bind f) := by
  induction P with
  | ret x => exact hf x
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
theorem pcov_read {zs : List X} (y0 : Y) (l : List X) (h : ∀ x ∈ l, x ∈ zs) : PCov zs (readAll y0 l) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨h x List.mem_cons_self, fun y => (ih fun z hz => h z (List.mem_cons_of_mem _ hz)).bind fun _ => trivial⟩
theorem law_supp {β : Type} (I : Ins R β) (v : R.V) {o : β} (h : (I.law v).Supp o) : o ∈ I.l := by
  obtain ⟨w, hw, _⟩ := h
  obtain ⟨o', ho, e⟩ := List.mem_map.1 hw
  have e' : o' = o := congrArg Prod.fst e
  exact e' ▸ ho
theorem pcov_born {zs : List X} (h : X → Y) (G : QP R X Y α) (c : Cov zs G) (v : R.V) : PCov zs (G.born h v) := by
  induction G generalizing v with
  | ret x => trivial
  | ask x k ih => exact ⟨c.1, fun y => ih y (c.2 y) v⟩
  | coin d k ih => exact fun b hb => ih b (c b hb) v
  | meas I k ih => exact fun o ho => ih o (c o (law_supp I v ho)) _
  | qry ov k ih => exact ih c _

theorem over_some {τ : Table X Y} {x : X} {y : Y} (e : look τ x = some y) (h : X → Y) : over τ h x = y := by
  simp only [over, e, Option.getD_some]
theorem over_none {τ : Table X Y} {x : X} (e : look τ x = none) (h : X → Y) : over τ h x = h x := by
  simp only [over, e, Option.getD_none]
theorem over_set {τ : Table X Y} {x : X} (e : look τ x = none) (y : Y) (h : X → Y) :
    over τ (setAt h x y) = over ((x, y) :: τ) h := funext fun z => by
  by_cases c : z = x
  · subst c; simp only [over, e, look, if_true, Option.getD_none, Option.getD_some, setAt_self]
  · have c' : ¬ x = z := fun a => c a.symm
    simp only [over, look, c', if_false, setAt_ne h y c]

theorem run_pv (hY : Full uY) (y0 : Y) {zs : List X} (hn : zs.Nodup) (g : α → Rat) (P : Prog X Y α) (c : PCov zs P)
    (τ : Table X Y) : (P.run (lazy uY) τ).E (fun r => g r.1) = (tabs uY y0 zs).E fun h => pv (over τ h) g P := by
  induction P generalizing τ with
  | ret x => simp only [run, E_pure, pv]; rw [E_const, tabs_mass hY, Rat.one_mul]
  | ask x k ih =>
    simp only [run, E_bind, pv]
    cases e : look τ x with
    | some y =>
      rw [E_lazy_some e, ih y (c.2 y)]
      exact E_congr _ fun h => by rw [over_some e]
    | none =>
      rw [E_lazy_none e, tabs_resample hY y0 hn c.1, E_comm (tabs uY y0 zs)]
      refine E_congr _ fun y => ?_
      rw [ih y (c.2 y)]
      refine E_congr _ fun h => ?_
      rw [over_set e, over_some (τ := (x, y) :: τ) (y := y) (by simp only [look, if_true])]
  | coin d k ih =>
    simp only [run, E_bind, pv]
    rw [E_comm (tabs uY y0 zs)]
    exact E_congr_supp fun b hb => ih b (c b hb) τ

theorem pv_bind' {β : Type} (h : X → Y) (g : β → Rat) (P : Prog X Y α) (f : α → Prog X Y β) :
    pv h g (P.bind f) = pv h (fun x => pv h g (f x)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
def rd (y0 : Y) (h : X → Y) : List X → X → Y
  | [] => fun _ => y0
  | x :: l => setAt (rd y0 h l) x (h x)
theorem pv_read (y0 : Y) (h : X → Y) (l : List X) (g : (X → Y) → Rat) : pv h g (readAll y0 l) = g (rd y0 h l) := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    show pv h g ((readAll y0 l).bind _) = _
    rw [pv_bind', ih]; rfl
theorem rd_mem (y0 : Y) (h : X → Y) {l : List X} {x : X} (hx : x ∈ l) : rd y0 h l x = h x := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    by_cases c : x = z
    · subst c; exact setAt_self _ _ _
    · exact (setAt_ne _ _ c).trans (ih ((List.mem_cons.1 hx).resolve_left c))
theorem born_congr {Q A : Type} {h h' : X → Y} (e : ∀ x ∈ R.pts, h x = h' x) (G : QP R Q A α) (v : R.V) :
    G.born h v = G.born h' v := by
  induction G generalizing v with
  | ret x => rfl
  | ask q k ih => exact congrArg (Prog.ask q) (funext fun a => ih a v)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b v)
  | meas I k ih => exact congrArg (Prog.coin (I.law v)) (funext fun o => ih o _)
  | qry ov k ih =>
    have : R.orc (over ov h) v = R.orc (over ov h') v := funext fun b => by
      simp only [Reg.orc, over, e (R.pt b) (List.mem_map.2 ⟨b, R.all b, rfl⟩)]
    simp only [QP.born, this, ih]
end Br

theorem run_den (hY : Full uY) {zs : List X} (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (G : QP R X Y α) (c : Cov zs G)
    (τ : Table X Y) (g : α → Rat) :
    ((G.den id).run (lazy uY) τ).E (fun r => g r.1) = (tabs uY R.y0 zs).E fun h => ev (over τ h) g G R.v0 := by
  have pc : Br.PCov zs (G.den id) := (Br.pcov_read R.y0 R.pts hp).bind fun h => Br.pcov_born h G c _
  rw [Br.run_pv hY R.y0 hn g _ pc τ]
  refine E_congr _ fun h => ?_
  show pv _ g ((readAll R.y0 R.pts).bind _) = _
  rw [Br.pv_bind', Br.pv_read, Br.born_congr (fun x hx => Br.rd_mem R.y0 (over τ h) hx), ev_born, Reg.nrm_v0, Rat.one_mul]
theorem val_eq (hY : Full uY) {zs : List X} (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (G : QP R X Y Bool) (c : Cov zs G)
    (τ : Table X Y) : val uY τ G = (tabs uY R.y0 zs).E fun h => ev (over τ h) ind G R.v0 := run_den hY hn hp G c τ ind
theorem val_nonneg (τ : Table X Y) (G : QP R X Y Bool) : 0 ≤ val uY τ G := E_nonneg _ fun _ => ind_nonneg _
theorem val_le_one (τ : Table X Y) (G : QP R X Y Bool) : val uY τ G ≤ 1 := E_test_le_one _ (test_ind _)
theorem run_den_coin {Q A β σ : Type} (lift : Prog X Y (X → Y) → Prog Q A (X → Y)) (d : Dist β) (k : β → QP R Q A α)
    (st : Step σ Q A) (s : σ) (g : α × σ → Rat) :
    (((QP.coin d k).den lift).run st s).E g = d.E fun b => (((k b).den lift).run st s).E g := by
  simp only [QP.den, QP.born, E_run_bind, run, E_bind]
  exact E_comm _ _ _
theorem val_coin {β : Type} (τ : Table X Y) (d : Dist β) (k : β → QP R X Y Bool) :
    val uY τ (.coin d k) = d.E fun b => val uY τ (k b) := run_den_coin id d k (lazy uY) τ fun r => ind r.1
theorem val_ask (hY : Full uY) (x : X) (k : Y → QP R X Y Bool) :
    val uY [] (.ask x k) = (unif uY).E fun y => val uY [(x, y)] (k y) := by
  obtain ⟨zs, hn, hp, _, c⟩ := exists_cov hY (QP.ask x k : QP R X Y Bool) []
  rw [val_eq hY hn hp _ c, E_congr _ fun y => val_eq hY hn hp (k y) (c.2 y) [(x, y)], tabs_resample hY R.y0 hn c.1,
    E_comm (tabs uY R.y0 zs)]
  refine E_congr _ fun y => E_congr _ fun h => ?_
  rw [Br.over_set (τ := []) rfl]
  show ev _ ind (k (over [(x, y)] h x)) _ = _
  rw [Br.over_some (τ := [(x, y)]) (y := y) (by simp only [look, if_true])]

end Skel.Q
