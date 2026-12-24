import Model.QM.FamPick
import Model.Skel.FSHop1
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {Msg X Y W1 J I O KQ B F σ : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J] {R : Reg X Y}
variable (P : Pubs Msg X Y W1 I B F) (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat)

def Rv (g : X → Y) (T : FA R Msg J I O KQ B F) (s : PS Msg Y J σ KR.σ) (v : R.V) : Rat :=
  ev g ind ((T.via (P.realImpl KR.step Bk) (fun _ => []) s).bind fun r =>
    if P.msg r.1 ∈ r.2.1 then .ret false else .ofProg (verP P [] r.1)) v
def Po (g : X → Y) (T : FA R Msg J I O KQ B F) (ov : Table X Y) (s : PS Msg Y J σ KR.σ) (v : R.V) : Rat :=
  ev g ind ((T.via (P.implKO (par (P.liftK KR) (vec (P.inner (P.told Bk)) n))) (fun t => t.1.1) ((ov, s.1), s.2)).bind fun r =>
    if P.msg r.1 ∈ r.2.1.2 then .ret false else .ofProg (verP P r.2.1.1 r.1)) v
def Pv (g : X → Y) (T : FA R Msg J I O KQ B F) (s : PS Msg Y J σ KR.σ) (v : R.V) : Rat := Po P KR Bk n g T [] s v

theorem Rv_start (g : X → Y) (T : FA R Msg J I O KQ B F) (ls) (v : R.V) :
    ev g ind (realG P KR Bk T ls) v = Rv P KR Bk g T ([], ls) v := rfl
theorem Pv_start (g : X → Y) (T : FA R Msg J I O KQ B F) (ls) (v : R.V) :
    ev g ind (progG P (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)) T ls) v = Pv P KR Bk n g T ([], ls) v := rfl
theorem Rv_zero (g : X → Y) (T : FA R Msg J I O KQ B F) (s) : Rv P KR Bk g T s (fun _ => 0) = 0 := ev_zero ..
theorem Pv_zero (g : X → Y) (T : FA R Msg J I O KQ B F) (s) : Pv P KR Bk n g T s (fun _ => 0) = 0 := ev_zero ..
theorem Pv_nonneg (g : X → Y) (T : FA R Msg J I O KQ B F) (s) (v : R.V) : 0 ≤ Pv P KR Bk n g T s v :=
  ev_nonneg _ (fun _ => ind_nonneg _) ..
theorem Pv_le (g : X → Y) (T : FA R Msg J I O KQ B F) (s) (v : R.V) : Pv P KR Bk n g T s v ≤ R.nrm v :=
  ev_le _ (test_ind id) ..
theorem Pv_quad {η : Rat} (hη : 0 < η) (T : FA R Msg J I O KQ B F) (s : Option Y → PS Msg Y J σ KR.σ) :
    Quad η fun g o v => Pv P KR Bk n g T (s o) v :=
  ⟨fun _ _ _ _ => ev_near _ hη (test_ind id) .., fun _ _ _ => Pv_le .., fun _ _ _ => Pv_nonneg .., fun _ _ => Pv_zero ..⟩

def opened (s : PS Msg Y J σ KR.σ) (i : Nat) (j : J) (m : Msg) (e : σ × (J → Option Y)) (w : B × σ) (o : Option Y) :
    PS Msg Y J σ KR.σ :=
  (if P.opened w.1 then m :: s.1 else s.1, (s.2.1, s.2.2.set i (w.2, if P.opened w.1 then upd e.2 j o else e.2)))

section pvs
variable {α β : Type} (g : X → Y)
theorem pv_askH (G : α → Rat) (ov : Table X Y) (x : X) (k : Y → Prog X Y α) :
    pv g G (Pubs.askH ov x k) = pv g G (k (over ov g x)) := by
  unfold Pubs.askH over
  cases look ov x <;> rfl
theorem pv_bind' (G : β → Rat) (T : Prog X Y α) (f : α → Prog X Y β) : pv g G (T.bind f) = pv g (fun x => pv g G (f x)) T := by
  induction T with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
theorem ev_ofProg' (G : α → Rat) (T : Prog X Y α) (v : R.V) : ev g G (QP.ofProg T : QP R X Y α) v = R.nrm v * pv g G T := by
  rw [ev_born, QP.born_ofProg]
theorem pv_verP (ov : Table X Y) (f : F) :
    pv g ind (verP P ov f) = ind (P.ok f (over ov g (P.chPt (over ov g (P.muPt (P.msg f))) (P.w1 f)))) := by
  unfold verP
  rw [pv_askH, pv_askH]; rfl
end pvs

section steps
variable (g : X → Y) (s : PS Msg Y J σ KR.σ) (v : R.V)
theorem Rv_ask (q : AQ Msg X J I O KQ) (k : Y ⊕ B → FA R Msg J I O KQ B F) : Rv P KR Bk g (.ask q k) s v =
    pv g (fun r => Rv P KR Bk g (k r.1) r.2 v) (P.realImpl KR.step Bk s q) := by
  unfold Rv
  rw [QP.via, QP.bind_assoc, ev_ofProg_bind]
theorem Po_ask (q : AQ Msg X J I O KQ) (k : Y ⊕ B → FA R Msg J I O KQ B F) (ov : Table X Y) : Po P KR Bk n g (.ask q k) ov s v =
    pv g (fun r => Po P KR Bk n g (k r.1) r.2.1.1 (r.2.1.2, r.2.2) v)
      (P.implKO (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)) ((ov, s.1), s.2) q) := by
  unfold Po
  rw [QP.via, QP.bind_assoc, ev_ofProg_bind]
theorem Po_ret (f : F) (ov : Table X Y) : Po P KR Bk n g (.ret f) ov s v = R.nrm v *
    (if P.msg f ∈ s.1 then 0 else ind (P.ok f (over ov g (P.chPt (over ov g (P.muPt (P.msg f))) (P.w1 f))))) := by
  show ev g ind (if P.msg f ∈ s.1 then .ret false else .ofProg (verP P ov f)) v = _
  split
  · rfl
  · rw [ev_ofProg', pv_verP]
theorem Po_hash (x : X) (k : Y ⊕ B → FA R Msg J I O KQ B F) (ov : Table X Y) :
    Po P KR Bk n g (.ask (.hash x) k) ov s v = Po P KR Bk n g (k (.inl (over ov g x))) ov s v := by
  rw [Po_ask]
  simp only [Pubs.implKO]
  rw [pv_askH]; rfl
theorem Po_kg (q : KQ) (k : Y ⊕ B → FA R Msg J I O KQ B F) (ov : Table X Y) : Po P KR Bk n g (.ask (.kg q) k) ov s v =
    (KR.step s.2.1 q).E fun r => Po P KR Bk n g (k (.inr r.1)) ov (s.1, (r.2, s.2.2)) v := by
  rw [Po_ask]
  simp only [Pubs.implKO, pv, E_map]
theorem Po_oth (i : Nat) (o : O) (k : Y ⊕ B → FA R Msg J I O KQ B F) (ov : Table X Y) : Po P KR Bk n g (.ask (.oth i o) k) ov s v =
    (vecStep (P.told Bk).step s.2.2 (i, .oth o)).E fun r => Po P KR Bk n g (k (.inr r.1)) ov (s.1, (s.2.1, r.2)) v := by
  rw [Po_ask]
  simp only [Pubs.implKO, pv, E_map, vecStep]
  cases s.2.2[i]? <;> simp
theorem Po_opn_none (i : Nat) (j : J) (m : Msg) (inp : I) (k : Y ⊕ B → FA R Msg J I O KQ B F) (ov : Table X Y)
    (h : s.2.2[i]? = none) : Po P KR Bk n g (.ask (.opn i j m inp) k) ov s v = 0 := by
  rw [Po_ask]
  simp only [Pubs.implKO]
  rw [pv_askH]
  simp only [pv, Pubs.implOpen, run, E_bind, E_map, vecStep, h, E_zero_dist]
theorem Po_opn (i : Nat) (j : J) (m : Msg) (inp : I) (k : Y ⊕ B → FA R Msg J I O KQ B F) (ov : Table X Y) {e}
    (h : s.2.2[i]? = some e) : Po P KR Bk n g (.ask (.opn i j m inp) k) ov s v =
    (Bk.opn e.1 j inp).E fun w => (condPass P.uY P.pass).E fun cs =>
      (pickSim P.uY P.pass cs (P.pts (over ov g (P.muPt m)) inp w.1) []).E fun u =>
        Po P KR Bk n g (k (.inr w.1)) (u.2 ++ ov) (opened P KR s i j m e w (if u.1 then some cs else none)) v := by
  rw [Po_ask]
  simp only [Pubs.implKO]
  rw [pv_askH]
  exact P.E_implOpen_real KR Bk n ov s.1 i j m inp (over ov g (P.muPt m)) s.2.1 s.2.2 e h
    fun r => Po P KR Bk n g (k r.1.1) r.1.2.1 (r.1.2.2, r.2) v
theorem Po_eff (T : FA R Msg J I O KQ B F) (u ov : Table X Y) :
    Po P KR Bk n g T (u ++ ov) s v = Po P KR Bk n (over ov g) T u s v := by
  induction T generalizing u s v with
  | ret f => rw [Po_ret, Po_ret, over_append]
  | coin d k ih => exact E_congr _ fun b => ih b s v u
  | meas M k ih => exact lsum_congr fun o _ => ih o s _ u
  | qry w k ih =>
    show Po P KR Bk n g k (u ++ ov) s (R.orc (over (w ++ (u ++ ov)) g) v) =
      Po P KR Bk n (over ov g) k u s (R.orc (over (w ++ u) (over ov g)) v)
    rw [ih, ← List.append_assoc, over_append (w ++ u)]
  | ask q k ih =>
    cases q with
    | hash x => rw [Po_hash, Po_hash, ih, over_append]
    | kg q => rw [Po_kg, Po_kg]; exact E_congr _ fun r => ih _ _ _ _
    | oth i o => rw [Po_oth, Po_oth]; exact E_congr _ fun r => ih _ _ _ _
    | opn i j m inp =>
      cases h : s.2.2[i]? with
      | none => rw [Po_opn_none P KR Bk n g s v i j m inp k _ h, Po_opn_none P KR Bk n _ s v i j m inp k _ h]
      | some e =>
        rw [Po_opn P KR Bk n g s v i j m inp k _ h, Po_opn P KR Bk n _ s v i j m inp k _ h, over_append]
        exact E_congr _ fun w => E_congr _ fun cs => E_congr _ fun r => by rw [← List.append_assoc, ih]
theorem ret_eq (f : F) : Rv P KR Bk g (.ret f) s v = Pv P KR Bk n g (.ret f) s v := rfl
theorem Rv_coin {β : Type} (d : Dist β) (k) : Rv P KR Bk g (.coin d k) s v = d.E fun b => Rv P KR Bk g (k b) s v := rfl
theorem Pv_coin {β : Type} (d : Dist β) (k) : Pv P KR Bk n g (.coin d k) s v = d.E fun b => Pv P KR Bk n g (k b) s v := rfl
theorem Rv_meas {β : Type} (M : Ins R β) (k) :
    Rv P KR Bk g (.meas M k) s v = lsum M.l fun o => Rv P KR Bk g (k o) s (R.app (M.M o) v) := rfl
theorem Pv_meas {β : Type} (M : Ins R β) (k) :
    Pv P KR Bk n g (.meas M k) s v = lsum M.l fun o => Pv P KR Bk n g (k o) s (R.app (M.M o) v) := rfl
theorem Rv_qry (u) (k) : Rv P KR Bk g (.qry u k) s v = Rv P KR Bk g k s (R.orc (over (u ++ []) g) v) := rfl
theorem Pv_qry (u) (k) : Pv P KR Bk n g (.qry u k) s v = Pv P KR Bk n g k s (R.orc (over (u ++ []) g) v) := rfl
variable (k : Y ⊕ B → FA R Msg J I O KQ B F)
theorem Rv_hash (x : X) : Rv P KR Bk g (.ask (.hash x) k) s v = Rv P KR Bk g (k (.inl (g x))) s v := by
  rw [Rv_ask]; rfl
theorem Pv_hash (x : X) : Pv P KR Bk n g (.ask (.hash x) k) s v = Pv P KR Bk n g (k (.inl (g x))) s v := by
  unfold Pv; rw [Po_hash]; rfl
theorem Rv_kg (q : KQ) : Rv P KR Bk g (.ask (.kg q) k) s v =
    (KR.step s.2.1 q).E fun r => Rv P KR Bk g (k (.inr r.1)) (s.1, (r.2, s.2.2)) v := by
  rw [Rv_ask]; rfl
theorem Pv_kg (q : KQ) : Pv P KR Bk n g (.ask (.kg q) k) s v =
    (KR.step s.2.1 q).E fun r => Pv P KR Bk n g (k (.inr r.1)) (s.1, (r.2, s.2.2)) v := Po_kg P KR Bk n g s v q k []
theorem Rv_oth (i : Nat) (o : O) : Rv P KR Bk g (.ask (.oth i o) k) s v =
    (vecStep (P.told Bk).step s.2.2 (i, .oth o)).E fun r => Rv P KR Bk g (k (.inr r.1)) (s.1, (s.2.1, r.2)) v := by
  rw [Rv_ask]; rfl
theorem Pv_oth (i : Nat) (o : O) : Pv P KR Bk n g (.ask (.oth i o) k) s v =
    (vecStep (P.told Bk).step s.2.2 (i, .oth o)).E fun r => Pv P KR Bk n g (k (.inr r.1)) (s.1, (s.2.1, r.2)) v :=
  Po_oth P KR Bk n g s v i o k []
variable (i : Nat) (j : J) (m : Msg) (inp : I)
theorem Rv_opn_none (h : s.2.2[i]? = none) : Rv P KR Bk g (.ask (.opn i j m inp) k) s v = 0 := by
  rw [Rv_ask]
  simp only [Pubs.realImpl, h, Prog.fail, pv, E_zero_dist]
theorem Rv_opn {e} (h : s.2.2[i]? = some e) : Rv P KR Bk g (.ask (.opn i j m inp) k) s v =
    (Bk.opn e.1 j inp).E fun w =>
      Rv P KR Bk g (k (.inr w.1)) (opened P KR s i j m e w (pickH P.pass g (P.pts (g (P.muPt m)) inp w.1))) v := by
  rw [Rv_ask]
  simp only [Pubs.realImpl, h, pv, pv_bind', pv_pick]
  rfl
theorem Pv_opn (hne : P.uY.filter P.pass ≠ []) {e} (h : s.2.2[i]? = some e) : Pv P KR Bk n g (.ask (.opn i j m inp) k) s v =
    (Bk.opn e.1 j inp).E fun w => ((pickProg P.pass (P.pts (g (P.muPt m)) inp w.1)).run (lazy P.uY) []).E fun r =>
      Pv P KR Bk n (over r.2 g) (k (.inr w.1)) (opened P KR s i j m e w r.1) v := by
  unfold Pv
  rw [Po_opn P KR Bk n g s v i j m inp k [] h, over_nil]
  refine E_congr _ fun w => ?_
  rw [pick_law P.uY P.pass hne _ [] (by simp [look])]
  refine E_congr _ fun cs => E_congr _ fun u => ?_
  rw [List.append_nil]
  exact Po_eff P KR Bk n g _ v _ [] u.2
end steps

def CC (zs : List X) : FA R Msg J I O KQ B F → PS Msg Y J σ KR.σ → Prop
  | .ret _, _ => True
  | .coin d k, s => ∀ b, d.Supp b → CC zs (k b) s
  | .meas M k, s => ∀ o ∈ M.l, CC zs (k o) s
  | .qry _ k, s => CC zs k s
  | .ask (.hash _) k, s => ∀ y, CC zs (k (.inl y)) s
  | .ask (.kg q) k, s => ∀ r, (KR.step s.2.1 q).Supp r → CC zs (k (.inr r.1)) (s.1, (r.2, s.2.2))
  | .ask (.oth i o) k, s => ∀ r, (vecStep (P.told Bk).step s.2.2 (i, .oth o)).Supp r → CC zs (k (.inr r.1)) (s.1, (s.2.1, r.2))
  | .ask (.opn i j m inp) k, s => ∀ e, s.2.2[i]? = some e → ∀ w, (Bk.opn e.1 j inp).Supp w →
      (∀ μ, ∀ x ∈ P.pts μ inp w.1, x ∈ zs) ∧ ∀ o, CC zs (k (.inr w.1)) (opened P KR s i j m e w o)
theorem CC.mono {zs zs' : List X} (h : ∀ x ∈ zs, x ∈ zs') {T : FA R Msg J I O KQ B F} {s} (c : CC P KR Bk zs T s) :
    CC P KR Bk zs' T s := by
  induction T generalizing s with
  | ret f => trivial
  | coin d k ih => exact fun b hb => ih b (c b hb)
  | meas M k ih => exact fun o ho => ih o (c o ho)
  | qry u k ih => exact ih c
  | ask q k ih =>
    cases q with
    | hash x => exact fun y => ih _ (c y)
    | kg q => exact fun r hr => ih _ (c r hr)
    | oth i o => exact fun r hr => ih _ (c r hr)
    | opn i j m inp =>
      exact fun e he w hw => ⟨fun μ x hx => h x ((c e he w hw).1 μ x hx), fun o => ih _ ((c e he w hw).2 o)⟩
theorem cover_list {ι : Type} (C : ι → List X → Prop) (mono : ∀ i zs zs', (∀ x ∈ zs, x ∈ zs') → C i zs → C i zs')
    (h : ∀ i, ∃ zs, C i zs) (l : List ι) : ∃ zs, ∀ i ∈ l, C i zs := by
  induction l with
  | nil => exact ⟨[], fun _ hi => nomatch hi⟩
  | cons a l ih =>
    obtain ⟨u, hu⟩ := h a
    obtain ⟨w, hw⟩ := ih
    refine ⟨u ++ w, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with e | hi
    · exact e ▸ mono a u _ (fun x hx => List.mem_append_left _ hx) hu
    · exact mono i w _ (fun x hx => List.mem_append_right _ hx) (hw i hi)
theorem cover_supp {ι : Type} (C : ι → List X → Prop) (mono : ∀ i zs zs', (∀ x ∈ zs, x ∈ zs') → C i zs → C i zs')
    (h : ∀ i, ∃ zs, C i zs) (d : Dist ι) : ∃ zs, ∀ i, d.Supp i → C i zs := by
  obtain ⟨zs, hz⟩ := cover_list C mono h (d.atoms.map Prod.fst)
  exact ⟨zs, fun i ⟨w, hw, _⟩ => hz i (List.mem_map.2 ⟨(i, w), hw, rfl⟩)⟩
theorem exists_CC (hY : Full P.uY) (T : FA R Msg J I O KQ B F) (s) : ∃ zs, CC P KR Bk zs T s := by
  induction T generalizing s with
  | ret f => exact ⟨[], trivial⟩
  | coin d k ih => exact cover_supp (fun b zs => CC P KR Bk zs (k b) s) (fun _ _ _ h c => c.mono P KR Bk h) (fun b => ih b s) d
  | meas M k ih => exact cover_list (fun o zs => CC P KR Bk zs (k o) s) (fun _ _ _ h c => c.mono P KR Bk h) (fun o => ih o s) M.l
  | qry u k ih => exact ih s
  | ask q k ih =>
    cases q with
    | hash x =>
      obtain ⟨zs, hz⟩ := cover_list (fun y zs => CC P KR Bk zs (k (.inl y)) s) (fun _ _ _ h c => c.mono P KR Bk h)
        (fun y => ih _ s) P.uY
      exact ⟨zs, fun y => hz y (hY.all y)⟩
    | kg q =>
      exact cover_supp (fun (r : B × KR.σ) zs => CC P KR Bk zs (k (.inr r.1)) (s.1, (r.2, s.2.2)))
        (fun _ _ _ h c => c.mono P KR Bk h) (fun r => ih _ _) (KR.step s.2.1 q)
    | oth i o =>
      exact cover_supp (fun (r : B × List (σ × (J → Option Y))) zs => CC P KR Bk zs (k (.inr r.1)) (s.1, (s.2.1, r.2)))
        (fun _ _ _ h c => c.mono P KR Bk h) (fun r => ih _ _) (vecStep (P.told Bk).step s.2.2 (i, .oth o))
    | opn i j m inp =>
      cases h : s.2.2[i]? with
      | none => exact ⟨[], fun e he => by rw [h] at he; cases he⟩
      | some e =>
        obtain ⟨zs, hz⟩ := cover_supp (fun (w : B × σ) zs => (∀ μ, ∀ x ∈ P.pts μ inp w.1, x ∈ zs) ∧
            ∀ o, CC P KR Bk zs (k (.inr w.1)) (opened P KR s i j m e w o))
          (fun _ _ _ h c => ⟨fun μ x hx => h x (c.1 μ x hx), fun o => (c.2 o).mono P KR Bk h⟩) (fun w => by
            obtain ⟨u, hu⟩ := cover_list (fun o zs => CC P KR Bk zs (k (.inr w.1)) (opened P KR s i j m e w o))
              (fun _ _ _ h c => c.mono P KR Bk h) (fun o => ih _ _) (none :: P.uY.map some)
            refine ⟨P.uY.flatMap (fun μ => P.pts μ inp w.1) ++ u,
              fun μ x hx => List.mem_append_left _ (List.mem_flatMap.2 ⟨μ, hY.all μ, hx⟩), fun o => ?_⟩
            refine (hu o ?_).mono P KR Bk fun x hx => List.mem_append_right _ hx
            cases o with
            | none => exact List.mem_cons_self
            | some y => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hY.all y, rfl⟩)) (Bk.opn e.1 j inp)
        exact ⟨zs, fun e' he' w hw => by
          have : e' = e := by rw [h] at he'; exact (Option.some.inj he').symm
          subst this
          exact hz w hw⟩

end Skel.Q
