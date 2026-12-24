import Model.S2.BoxD
namespace E2E.S2.Bx
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
set_option linter.unusedSectionVars false
variable {K : Kem1} {R : OReg K} {zs : List (Call K)} {cd : Codec} {nk cm : Nat}
variable {q : BQ K} {f : BA K → TT R} {h : BH K} {Ψ : Fam R} {s : ISt K} {k : SB.KS K}

section Skel.Q.pv
variable {X Y α β : Type} (t : X → Y)
theorem pvI_bind (F : β → Rat) (P : Skel.Prog X Y α) (k : α → Skel.Prog X Y β) : Skel.Q.pv t F (P.bind k) = Skel.Q.pv t (fun x => Skel.Q.pv t F (k x)) P := by
  induction P with
  | ret x => rfl
  | ask x k' ih => exact ih _
  | coin d k' ih => exact E_congr _ ih
theorem pvI_zero (P : Skel.Prog X Y α) : Skel.Q.pv t (fun _ => 0) P = 0 := by
  induction P with
  | ret x => rfl
  | ask x k ih => exact ih _
  | coin d k ih => exact (E_congr _ ih).trans (E_zero _)
theorem pvI_nn {F : α → Rat} (hF : ∀ x, 0 ≤ F x) (P : Skel.Prog X Y α) : 0 ≤ Skel.Q.pv t F P := by
  induction P with
  | ret x => exact hF x
  | ask x k ih => exact ih _
  | coin d k ih => exact E_nonneg _ ih
end Skel.Q.pv

theorem XI_nonneg (T : TT R) (h : BH K) (Ψ : Fam R) (x : RS K) : 0 ≤ XI zs cd nk cm T h Ψ x := Wf_nonneg _ _ _
theorem XL_nonneg (l : List (Call K)) : 0 ≤ XL zs cd nk cm q f h Ψ l s k :=
  E_nonneg _ fun g => pvI_nn g (fun _ => ev_nonneg _ ind_nonneg _ _) _
theorem XI_ret (x : Bool) (y : RS K) : XI zs cd nk cm (.ret x : TT R) h Ψ y = Nf (univ Big) zs Ψ * ind x := Wf_ret x Ψ _
theorem XI_coin {β : Type} (d : Dist β) (c : β → TT R) (y : RS K) : XI zs cd nk cm (.coin d c) h Ψ y = d.E fun b => XI zs cd nk cm (c b) h Ψ y :=
  Wf_coin d (fun b => idealT cd nk cm false (c b) h y) Ψ _
theorem XI_meas {β : Type} (I : Ins R β) (c : β → TT R) (y : RS K) :
    XI zs cd nk cm (.meas I c) h Ψ y = Skel.lsum I.l fun o => XI zs cd nk cm (c o) h (fun t => R.app (I.M o) (Ψ t)) y :=
  Wf_meas I (fun o => idealT cd nk cm false (c o) h y) Ψ _
theorem XI_qry (u : Tab K) (T : TT R) : XI zs cd nk cm (.qry u T) h Ψ (s, k) =
    (fillL R.pts s).E fun s' => XI zs cd nk cm T h (fun t => R.orc (Q.over u (Q.over (ovl R.pts s') t)) (Ψ t)) (s', k) := by
  refine (Wf_coin (fillL R.pts s) (fun s' => .qry (u ++ ovl R.pts s') (idealT cd nk cm false T h (s', k))) Ψ []).trans
    (E_congr _ fun s' => ?_)
  unfold XI Wf
  refine E_congr _ fun g => ?_
  show ev g ind (idealT cd nk cm false T h (s', k)) (R.orc (Q.over (u ++ ovl R.pts s') g) (Ψ g)) = _
  rw [over_append]; rfl
theorem XI_step (hf : Fair cd h q) (x : RS K) : XI zs cd nk cm (.ask q f) h Ψ x = (tabs (univ Big) R.y0 zs).E fun g =>
    Skel.Q.pv g (fun y => ev g ind (idealT cd nk cm false (f y.1) ((q, y.1) :: h) y.2) (Ψ g)) (idealO false cd nk cm x q) := by
  unfold XI Wf
  refine E_congr _ fun g => ?_
  show ev g ind ((QP.ofProg (S2.guard cd (idealO false cd nk cm) (h, x) q)).bind _) (Ψ g) = _
  rw [ev_ofProg_bind]
  unfold S2.guard
  rw [if_pos hf]
  exact pvI_bind g _ _ _
theorem XI_ask (hf : Fair cd h q) (hp : ¬ ∃ c, Peek s q c) : XI zs cd nk cm (.ask q f) h Ψ (s, k) = XL zs cd nk cm q f h Ψ (need s q) s k := by
  rw [XI_step hf]
  unfold XL idealO
  rw [dif_neg hp]
theorem XL_nil : XL zs cd nk cm q f h Ψ [] s k = (istep cd nk cm (s, k) q).E fun y => XI zs cd nk cm (f y.1) ((q, y.1) :: h) Ψ y.2 :=
  E_comm _ (istep cd nk cm (s, k) q) fun g y => ev g ind (idealT cd nk cm false (f y.1) ((q, y.1) :: h) y.2) (Ψ g)
theorem XL_own {x : Call K} (l : List (Call K)) (ho : (own s x).isSome) :
    XL zs cd nk cm q f h Ψ (x :: l) s k = (fillL [x] s).E fun s' => XL zs cd nk cm q f h Ψ l s' k := by
  unfold XL
  rw [preO, if_pos ho]
  exact E_comm _ (fillL [x] s) fun g s' => Skel.Q.pv g (fun y => ev g ind (idealT cd nk cm false (f y.1) ((q, y.1) :: h) y.2) (Ψ g))
    ((preO false l s').bind fun s => .coin (istep cd nk cm (s, k) q) .ret)
theorem XL_held {x : Call K} (l : List (Call K)) (ho : own s x = none) (hx : look s.ro x ≠ none) :
    XL zs cd nk cm q f h Ψ (x :: l) s k = XL zs cd nk cm q f h Ψ l s k := by
  obtain ⟨b, e⟩ := Option.ne_none_iff_exists'.1 hx
  have e1 : preO false (x :: l) s = preO false l s := by
    rw [preO, if_neg (by rw [ho]; exact Bool.false_ne_true), e]
  unfold XL
  rw [e1]
theorem XL_new {x : Call K} (l : List (Call K)) (ho : own s x = none) (hx : look s.ro x = none) : XL zs cd nk cm q f h Ψ (x :: l) s k =
    Skel.lsum (univ Big) fun b => XL zs cd nk cm q f h (cut (fun g => g x) b Ψ) l (record s x b) k := by
  have e1 : preO false (x :: l) s = .ask x fun b => preO false l (record s x b) := by
    rw [preO, if_neg (by rw [ho]; exact Bool.false_ne_true), hx]
    exact congrArg (Skel.Prog.ask x) (funext fun b => if_neg fun z => nomatch z.1)
  have key := E_cut (R := R) (lβ := univ Big) nodup_univ (fun g : Call K → Big => g x) (fun _ => mem_univ _) (tabs (univ Big) R.y0 zs)
    (fun b g v => Skel.Q.pv g (fun y => ev g ind (idealT cd nk cm false (f y.1) ((q, y.1) :: h) y.2) v)
      ((preO false l (record s x b)).bind fun s => .coin (istep cd nk cm (s, k) q) .ret))
    (fun b g => (congrArg (fun F => Skel.Q.pv g F _) (funext fun y => ev_zero g ind _)).trans (pvI_zero g _)) Ψ
  unfold XL
  rw [e1]
  exact key
theorem peek_eq {x : Call K} (hp : Peek s (.ro x) x) : idealO false cd nk cm (s, k) (.ro x) =
    match look s.ro x with | some b => .ret (.big b, (s, k)) | none => .ask x fun b => .ret (.big b, (s, k)) := by
  have ex : ∃ c, Peek s (.ro x) c := ⟨x, hp⟩
  have e : choose ex = x := (BQ.ro.inj (choose_spec ex).1).symm
  unfold idealO
  rw [dif_pos ex]
  show (match look s.ro (choose ex) with
    | some b => (Skel.Prog.ret (BA.big b, (s, k)) : OP K (BA K × RS K)) | none => .ask (choose ex) fun b => .ret (.big b, (s, k))) = _
  rw [e]
theorem XI_peek_some {x : Call K} {b : Big} (hp : Peek s (.ro x) x) (hx : look s.ro x = some b) :
    XI zs cd nk cm (.ask (.ro x) f) h Ψ (s, k) = XI zs cd nk cm (f (.big b)) ((.ro x, .big b) :: h) Ψ (s, k) := by
  rw [XI_step (q := .ro x) trivial, peek_eq hp, hx]
  rfl
theorem XI_peek_none {x : Call K} (hp : Peek s (.ro x) x) (hx : look s.ro x = none) : XI zs cd nk cm (.ask (.ro x) f) h Ψ (s, k) =
    Skel.lsum (univ Big) fun b => XI zs cd nk cm (f (.big b)) ((.ro x, .big b) :: h) (cut (fun g => g x) b Ψ) (s, k) := by
  rw [XI_step (q := .ro x) trivial, peek_eq hp, hx]
  exact E_cut (R := R) (lβ := univ Big) nodup_univ (fun g : Call K → Big => g x) (fun _ => mem_univ _) (tabs (univ Big) R.y0 zs)
    (fun b g v => ev g ind (idealT cd nk cm false (f (.big b)) ((.ro x, .big b) :: h) (s, k)) v) (fun b g => ev_zero g ind _) Ψ

end E2E.S2.Bx
