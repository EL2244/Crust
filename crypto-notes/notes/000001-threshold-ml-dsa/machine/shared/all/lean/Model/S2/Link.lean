import Model.S2.LinkB
import Model.S2.Game
import Model.QM.Bridge
import Model.QM.Up
namespace E2E.S2.Lk
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
set_option linter.unusedSectionVars false
variable {K : Kem1} [Tb K] {α β : Type} (cd : Codec) (nk cm : Nat)

noncomputable def gst : Step (RS K) (BQ K) (BA K) := Prog.wrap (boxG cd true) (kst K nk cm)
theorem gst_E (x : RS K) (q : BQ K) (F : BA K × RS K → Rat) :
    (gst cd nk cm x q).E F = ((boxG cd true x.1 q).run (kst K nk cm) x.2).E fun r => F (r.1.1, (r.1.2, r.2)) := by
  simp only [gst, Prog.wrap, E_map]
theorem gst_tru {x : RS K} {q : BQ K} (T : Tru x.1) {r} (h : (gst cd nk cm x q).Supp r) : Tru r.2.1 := by
  obtain ⟨z, hz, rfl⟩ := supp_map h
  exact (boxG_tru cd T q).supp hz
theorem peek_tru {s : ISt K} (T : Tru s) (c : Call K) : s.peek c = (look s.ro c).getD (Tb.g c) := by
  unfold ISt.peek
  split
  · rfl
  · next v =>
    cases e : look s.ro c with
    | none => rfl
    | some b => exact (T c b (mem_look e) v).symm
theorem step_le (x : RS K) (T : Tru x.1) (q : BQ K) {F : BA K × RS K → Rat} (hF : ∀ r, 0 ≤ F r) :
    Skel.Q.pv Tb.g F (idealO true cd nk cm x q) ≤ (gst cd nk cm x q).E F := by
  rw [gst_E]
  unfold idealO
  split
  · next h =>
    have p := choose_spec h
    generalize choose h = c at p
    obtain ⟨rfl, p⟩ := p
    simp only [boxG, if_pos p, Prog.run, E_pure, peek_tru T]
    cases look x.1.ro c <;> exact Rat.le_refl
  · next h =>
    refine Rat.le_trans (le_of_eq' ?_) (box_le _ _ cd x.1 q h fun _ => hF _)
    rw [pv_bind]
    refine congrArg (fun G => Skel.Q.pv Tb.g G _) (funext fun s => ?_)
    simp only [Skel.Q.pv, istep, Prog.wrap, E_map]

attribute [local irreducible] idealO gst
theorem prog_le {S : OReg K} (P : BP K β) (κ : β → QP S (BQ K) (BA K) Bool) (L : β → RS K → Rat) (v : S.V)
    (hL : ∀ b hs x, Tru x.1 → ev Tb.g ind (idealT cd nk cm true (κ b) hs x) v ≤ L b x) (hs : BH K) (x : RS K) (T : Tru x.1) :
    ev Tb.g ind (idealT cd nk cm true ((QP.ofProg P).bind κ) hs x) v ≤ (P.run (gst cd nk cm) x).E fun r => L r.1 r.2 := by
  induction P generalizing hs x with
  | ret a => simp only [QP.ofProg, QP.bind, Prog.run, E_pure]; exact hL a hs x T
  | coin d k ih => simp only [QP.ofProg, QP.bind, idealT, ev, Prog.run, E_bind]; exact E_mono _ fun b => ih b hs x T
  | ask q k ih =>
    simp only [QP.ofProg, QP.bind, idealT, Prog.run, E_bind]
    rw [ev_ofProg_bind]
    have a := step_le cd nk cm x T q
      (F := fun r => ev Tb.g ind (idealT cd nk cm true ((QP.ofProg (k r.1)).bind κ) ((q, r.1) :: hs) r.2) v)
      fun _ => ev_nonneg _ ind_nonneg _ _
    have b := Rat.le_trans a (E_mono_supp fun r hr => ih r.1 _ r.2 (gst_tru cd nk cm T hr))
    unfold guard
    split
    · rw [Prog.map, pv_bind]; exact b
    · rw [pv_fail0]
      exact Rat.le_trans (E_nonneg _ fun _ => ev_nonneg _ ind_nonneg _ _)
        (E_mono_supp fun r hr => ih r.1 ((q, r.1) :: hs) r.2 (gst_tru cd nk cm T hr))

theorem fill_spec (l : List (Call K)) {s t : ISt K} (h : (fillL l s).Supp t) :
    More s t ∧ t.ro = s.ro ∧ ∀ c ∈ l, ∀ x, own s c = some x → look t.priv x ≠ none := by
  induction l generalizing s with
  | nil => rw [supp_pure h]; exact ⟨.refl _, rfl, fun _ m => nomatch m⟩
  | cons c l ih =>
    unfold fillL at h
    split at h
    · next x o =>
      obtain ⟨r, hr, h⟩ := supp_bind h
      have m : More s { s with priv := r.2 } := ⟨⟨s.ro, s.seen, _, rfl⟩, fun _ _ q => q, (lazy_spec hr).2⟩
      obtain ⟨a, b, d⟩ := ih h
      refine ⟨m.trans a, b, fun c' hc x' o' => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [o] at o'; cases o'; rw [a.2.2 _ _ (lazy_spec hr).1]; exact nofun
      · exact d c' hc x' ((m.own c').trans o')
    · next o =>
      obtain ⟨a, b, d⟩ := ih h
      refine ⟨a, b, fun c' hc x' o' => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [o] at o'; cases o'
      · exact d c' hc x' o'
theorem own_apart (s : ISt K) {c : Call K} (h : isApart c) : own s c = none := by
  cases c with
  | pub c => rfl
  | key v c => cases c <;> first | exact h.elim | exact own_plain s v ⟨nofun, nofun, nofun⟩
theorem fill_filter (l : List (Call K)) (s : ISt K) : fillL (l.filter fun c => ¬ isApart c) s = fillL l s := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
    by_cases a : isApart c
    · rw [List.filter_cons_of_neg (by simpa using a), ih, fillL, own_apart s a]
    · rw [List.filter_cons_of_pos (by simpa using a), fillL, fillL]
      simp only [ih]
noncomputable def ansOf (s : ISt K) (c : Call K) : Big := (((own s c).bind (look s.priv)).getD (s.peek c))
variable {U : Setup} {cap : Caps} {E : Env} {np : Nat} {named : Bool}
theorem read_run (l : List (Call K)) (hl : ∀ c ∈ l, ¬ isApart c) (w : RWorld K) (x : RS K) (F : (Tab K × RWorld K) × RS K → Rat) :
    (((readRo l).via (rctrl U cap E np named) w).run (gst cd nk cm) x).E F =
      (fillL l x.1).E fun s => F ((l.map fun c => (c, ansOf s c), w), (s, x.2)) := by
  induction l generalizing x F with
  | nil => simp only [readRo, Prog.via, Prog.run, fillL, E_pure, List.map_nil]
  | cons c l ih =>
    have e : rctrl U cap E np named w (.ro c) = (getBig (.ro c)).map fun b => (.big b, w) := rfl
    have na := hl c List.mem_cons_self
    have rest : ∀ (b : Big) (y : RS K), ((((readRo l).map ((c, b) :: ·)).via (rctrl U cap E np named) w).run (gst cd nk cm) y).E F =
        (fillL l y.1).E fun s => F (((c, b) :: l.map fun c => (c, ansOf s c), w), (s, y.2)) := fun b y => by
      rw [Prog.map, pvia_bind, E_run_bind, ih fun c hc => hl c (List.mem_cons_of_mem _ hc)]
      simp only [Prog.via, Prog.run, E_pure]
    rw [readRo, Prog.via, e, E_run_bind]
    simp only [getBig, Prog.map, Prog.bind, Prog.run, E_bind]
    rw [gst_E, fillL]
    cases o : own x.1 c with
    | none =>
      simp only [boxG, if_pos (And.intro na o), Prog.run, E_pure, Prog.bind]
      refine (rest _ _).trans (E_congr_supp fun s hs => ?_)
      obtain ⟨m, ro, _⟩ := fill_spec l hs
      have : ansOf s c = x.1.peek c := by unfold ansOf ISt.peek; rw [m.own, o, ro]; rfl
      rw [List.map_cons, this]
    | some y =>
      have : ¬ (¬ isApart c ∧ own x.1 c = none) := fun z => by rw [o] at z; cases z.2
      simp only [boxG]
      rw [if_neg this]
      simp only [ISt.callG, o, ISt.under, Prog.run, E_pure, Prog.bind, E_bind]
      refine E_congr_supp fun r hr => (rest _ _).trans (E_congr_supp fun s hs => ?_)
      obtain ⟨m, _, _⟩ := fill_spec l hs
      have : ansOf s c = r.1 := by
        have o' : own s c = some y := (m.own c).trans o
        unfold ansOf; rw [o', Option.bind_some, m.2.2 _ _ (lazy_spec hr).1]; rfl
      rw [List.map_cons, this]
theorem look_fm {X Z : Type} [DecidableEq X] (φ : X → Option Z) (l : List X) (x : X) :
    look (l.filterMap fun c => (φ c).map fun b => (c, b)) x = if x ∈ l then φ x else none := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases e : φ c with
    | none =>
      rw [List.filterMap_cons_none (by rw [e]; rfl), ih]
      by_cases a : x = c
      · subst a; simp [e]
      · simp [a]
    | some b =>
      rw [List.filterMap_cons_some (b := (c, b)) (by rw [e]; rfl)]
      by_cases a : c = x
      · subst a; simp [look, e]
      · have : ¬ x = c := fun z => a z.symm
        simp [look, a, ih, this]
theorem look_mp {X Z : Type} [DecidableEq X] (ψ : X → Z) (l : List X) (x : X) :
    look (l.map fun c => (c, ψ c)) x = if x ∈ l then some (ψ x) else none := by
  rw [← look_fm (fun c => some (ψ c))]; congr 1; simp
theorem orc_eq {S : OReg K} {s : ISt K} (T : Tru s) (u : Tab K) (v : S.V) : S.orc (Q.over (u ++ ovl S.pts s) Tb.g) v =
    S.orc (Q.over (u ++ (S.pts.filter fun c => ¬ isApart c).map fun c => (c, ansOf s c)) Tb.g) v := by
  funext b
  have m : S.pt b ∈ S.pts := List.mem_map.2 ⟨b, S.all b, rfl⟩
  have e : Q.over (ovl S.pts s) Tb.g (S.pt b) = Q.over ((S.pts.filter fun c => ¬ isApart c).map fun c => (c, ansOf s c)) Tb.g (S.pt b) := by
    generalize S.pt b = c at m
    unfold Q.over ovl
    rw [look_append, look_fm, look_mp, if_pos m]
    by_cases a : isApart c
    · rw [if_neg fun z => by simp [a] at z, own_apart s a, Option.getD_none]
      show (look s.ro c).getD _ = _
      rw [← peek_tru T]
      refine if_neg fun z => ?_
      cases c with
      | pub c => exact z
      | key v c => cases c <;> first | exact z | exact a
    · rw [if_pos (List.mem_filter.2 ⟨m, by simpa using a⟩), Option.getD_some, ansOf, peek_tru T]
      cases (own s c).bind (look s.priv) <;> rfl
  unfold Reg.orc
  rw [over_append, over_append]
  unfold Q.over at e ⊢
  rw [e]

variable {R : Reg' K} (h : Bytes → Y)
attribute [local irreducible] rctrl fillL ovl readRo in
theorem tree_le (fin : α → RWorld K → BP K Bool) (T : QP2 R (RCmd K) (RAns K) α) (w : RWorld K) (hs : BH K) (x : RS K) (v : R.toReg.V)
    (tr : Tru x.1) : ev Tb.g ind (idealT cd nk cm true
      (((T.fixFst h).via (rctrl U cap E np named) (fun _ => []) w).bind fun r => .ofProg (fin r.1 r.2)) hs x) v ≤
    R.toReg.nrm v * ((((unf Tb.g T).born h v).via (rctrl U cap E np named) w).run (gst cd nk cm) x).E fun r =>
      ((fin r.1.1 r.1.2).run (gst cd nk cm) r.2).E fun z => ind z.1 := by
  induction T generalizing w hs x v with
  | ret a =>
    simp only [QP2.fixFst, QP.via, QP.bind, unf, QP.born, Prog.via, Prog.run, E_pure]
    have e : (QP.ofProg (fin a w) : QP R.snd _ _ _) = (QP.ofProg (fin a w)).bind .ret := by
      generalize fin a w = P
      induction P with
      | ret b => rfl
      | ask q k ih => exact congrArg _ (funext ih)
      | coin d k ih => exact congrArg _ (funext ih)
    rw [e, ← E_mul_left]
    exact prog_le cd nk cm (S := R.snd) (fin a w) QP.ret (fun b _ => R.toReg.nrm v * ind b) v
      (fun _ _ _ _ => by simp only [idealT, ev]; exact Rat.le_refl) hs x tr
  | ask q k ih =>
    simp only [QP2.fixFst, QP.via, QP.bind_assoc, unf, QP.born, Prog.via, E_run_bind]
    rw [← E_mul_left]
    exact prog_le cd nk cm (S := R.snd) (rctrl U cap E np named w q)
      (fun r => (((k r.1).fixFst h).via (rctrl U cap E np named) (fun _ => []) r.2).bind fun r => .ofProg (fin r.1 r.2)) _ v
      (fun r hs x t => ih r.1 r.2 hs x v t) hs x tr
  | coin d k ih =>
    simp only [QP2.fixFst, QP.via, QP.bind, idealT, ev, unf, QP.born, Prog.via, Prog.run, E_bind]
    rw [← E_mul_left]
    exact E_mono _ fun b => ih b w hs x v tr
  | meas I k ih =>
    simp only [QP2.fixFst, QP.via, QP.bind, idealT, ev, unf, QP.born, Prog.via, Prog.run, E_bind]
    rw [Ins.E_law]
    exact lsum_le fun o _ => ih o w hs x _ tr
  | qry u k ih =>
    simp only [QP2.fixFst, QP.via, QP.bind, idealT, ev, unf, QP.born]
    show Skel.lsum [()] _ ≤ _
    rw [Skel.lsum_cons, Skel.lsum_nil, Rat.add_zero, ← Reg.nrm_orc (Q.over u h) v, ← Reg.app_permM]
    exact ih w hs x _ tr
  | qry' u k ih =>
    simp only [QP2.fixFst, QP.via, QP.bind, idealT, ev, unf, List.append_nil]
    rw [QP.born_ofProg_bind, pvia_bind, E_run_bind, read_run cd nk cm _ (fun c hc => by simpa using (List.mem_filter.1 hc).2),
      fill_filter, ← E_mul_left]
    refine E_mono_supp fun s hs' => ?_
    have t : Tru s := fun c b m => tr c b ((fill_spec _ hs').2.1 ▸ m)
    simp only [QP.born, Prog.via, Prog.run, E_bind]
    rw [Ins.E_law]
    show _ ≤ Skel.lsum [()] _
    rw [Skel.lsum_cons, Skel.lsum_nil, Rat.add_zero, orc_eq (S := R.snd) t, ← Reg.app_permM]
    exact ih w hs (s, x.2) _ t

theorem lift_run (P : Prog Bytes Y β) (w : RWorld K) (x : RS K) (F : (β × RWorld K) × RS K → Rat) :
    (((QT.liftR P).via (rctrl U cap E np named) w).run (gst cd nk cm) x).E F =
      (P.run (lazy (univ Y)) x.1.τ).E fun u => F ((u.1, w), ({ x.1 with τ := u.2 }, x.2)) := by
  induction P generalizing x with
  | ret a => simp only [QT.liftR, Prog.via, Prog.run, E_pure]
  | coin d k ih => simp only [QT.liftR, Prog.via, Prog.run, E_bind, ih]
  | ask y k ih =>
    have e : rctrl U cap E np named w (.hash y) = (getY (.hash y)).map fun b => (.y b, w) := rfl
    rw [QT.liftR, Prog.via, e, E_run_bind]
    simp only [getY, Prog.map, Prog.bind, Prog.run, E_bind]
    rw [gst_E]
    simp only [boxG, Prog.run, E_bind, E_pure, Prog.bind, ih]
end E2E.S2.Lk

namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SB E2E.S2.Lk
theorem hopLinkQ (K : Kem1) : StmtLinkQ K := fun R pr cd U cap c named α A fin g => by
  letI : Tb K := ⟨g⟩
  unfold idealVal around rplay rprog
  refine E_mono _ fun E => ?_
  have i1 : ∀ F : RS K → Rat, (boxGSys K cd c.nk c.cm true false).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have s1 : (boxGSys K cd c.nk c.cm true false).step = gst cd c.nk c.cm := by unfold gst; rfl
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  refine Rat.le_trans ?_ (le_of_eq' (i1 _).symm)
  rw [s1]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_bind (gst cd c.nk c.cm) _ _ (({}, {}) : RS K) _).symm)
  unfold QT.QRAdv.den QP.den
  rw [pvia_bind]
  refine Rat.le_trans ?_ (le_of_eq' (E_run_bind (gst cd c.nk c.cm) _ _ (({}, {}) : RS K) _).symm)
  refine Rat.le_trans ?_ (le_of_eq' (lift_run cd c.nk c.cm _ {} (({}, {}) : RS K) _).symm)
  refine E_mono _ fun u => ?_
  have := tree_le cd c.nk c.cm (U := U) (cap := cap) (E := E) (np := c.np) (named := named) u.1
    (fun a s => if pr s then fin E a s else .ret false) (A E) {} [] ({ τ := u.2 }, {}) R.toReg.v0 fun _ _ m => nomatch m
  rw [Reg.nrm_v0, Rat.one_mul] at this
  exact this

end E2E.S2
