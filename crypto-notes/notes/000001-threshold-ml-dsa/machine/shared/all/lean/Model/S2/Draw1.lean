import Model.S2.Store
namespace E2E.S2.Dr
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2
variable {K : Kem1} {R : OReg K} {α β σ : Type}

noncomputable def EG (γ : Call K → Big) (st : KStep K) (ok : Call K → Prop) (F : α → Tab K → S2.KS K → Rat) : OK K α → Tab K → S2.KS K → Rat
  | .ret a, t, k => F a t k
  | .ask (.inl c) f, t, k => if ¬ ok c then 0 else match look t c with
    | some b => EG γ st ok F (f (.inl b)) t k
    | none => EG γ st ok F (f (.inl (γ c))) ((c, γ c) :: t) k
  | .ask (.inr q) f, t, k => (st k q).E fun r => EG γ st ok F (f (.inr r.1)) t r.2
  | .coin d f, t, k => d.E fun b => EG γ st ok F (f b) t k
noncomputable def EP (γ : Call K → Big) (ok : Call K → Prop) (F : α → Tab K → Rat) : OP K α → Tab K → Rat
  | .ret a, t => F a t
  | .ask c f, t => if ¬ ok c then 0 else match look t c with
    | some b => EP γ ok F (f b) t
    | none => EP γ ok F (f (γ c)) ((c, γ c) :: t)
  | .coin d f, t => d.E fun b => EP γ ok F (f b) t
def upO (fin : β → α) : OP K β → OK K α
  | .ret b => .ret (fin b)
  | .ask c f => rd c fun b => upO fin (f b)
  | .coin d f => .coin d fun b => upO fin (f b)
variable {γ γ' : Call K → Big} {st : KStep K} {ok : Call K → Prop}
theorem EG_upO (F : α → Tab K → S2.KS K → Rat) (fin : β → α) (P : OP K β) (t : Tab K) (k : S2.KS K) :
    EG γ st ok F (upO fin P) t k = EP γ ok (fun b t' => F (fin b) t' k) P t := by
  induction P generalizing t with
  | ret b => rfl
  | ask c f ih => simp only [upO, rd, EG, EP, ih]
  | coin d f ih => simp only [upO, EG, EP, ih]
theorem EG_fail (F : α → Tab K → S2.KS K → Rat) (t : Tab K) (k : S2.KS K) : EG γ st ok F Prog.fail t k = 0 := by
  simp [Prog.fail, EG]
theorem EG_upK (F : α → Tab K → S2.KS K → Rat) (T : KP K α) (t : Tab K) (k : S2.KS K) :
    EG γ st ok F (upK T) t k = D.V st T k fun y => F y.1 t y.2 := by
  induction T generalizing k with
  | ret a => rw [D.V_ret]; rfl
  | ask q f ih => rw [D.V_ask]; simp only [upK, EG, ih]
  | coin d f ih => rw [D.V_coin]; simp only [upK, EG, ih]

theorem pk_bind (F : β × S2.KS K → Rat) (P : OK K α) (f : α → OK K β) (k : S2.KS K) :
    Skel.Q.pv γ F ((P.bind f).via (kemIn st) k) = Skel.Q.pv γ (fun r => Skel.Q.pv γ F ((f r.1).via (kemIn st) r.2)) (P.via (kemIn st) k) := by
  induction P generalizing k with
  | ret a => rfl
  | ask q g ih => simp only [Prog.bind, Prog.via, pv_bind, ih]
  | coin d g ih => simp only [Prog.bind, Prog.via, Skel.Q.pv, ih]
theorem pk_fail (F : β × S2.KS K → Rat) (k : S2.KS K) : Skel.Q.pv γ F ((Prog.fail : OK K β).via (kemIn st) k) = 0 := by
  simp [Prog.fail, Prog.via, Skel.Q.pv]
theorem pk_rec (F : (α × Tab K) × S2.KS K → Rat) (P : OK K α) (t : Tab K) (k : S2.KS K) :
    Skel.Q.pv γ F ((P.via (recT ok) t).via (kemIn st) k) = EG γ st ok (fun a t' k' => F ((a, t'), k')) P t k := by
  induction P generalizing t k with
  | ret a => rfl
  | coin d g ih => simp only [Prog.via, Skel.Q.pv, EG, ih]
  | ask q g ih =>
    rw [Prog.via, pk_bind]
    simp only [ih]
    cases q with
    | inr q => simp only [recT, Prog.via, kemIn, Prog.bind, Skel.Q.pv, EG]
    | inl c =>
      simp only [recT, EG]
      split
      · exact pk_fail _ _
      · cases look t c with
        | some b => rfl
        | none => rfl

noncomputable def TV (cd : Codec) (P : σ → BQ K → OK K (BA K × σ)) (ro : σ → Tab K) (put : σ → Tab K → σ) (st : KStep K) (ok : Call K → Prop)
    (γ : Call K → Big) : QP R (BQ K) (BA K) Bool → BH K → σ → S2.KS K → R.V → Rat
  | .ret b, _, _, _, v => R.nrm v * ind b
  | .ask q f, h, s, k, v => if Fair cd h q then
      EG γ st ok (fun y t k' => TV cd P ro put st ok γ (f y.1) ((q, y.1) :: h) (put y.2 t) k' v) (P s q) (ro s) k else 0
  | .coin d f, h, s, k, v => d.E fun b => TV cd P ro put st ok γ (f b) h s k v
  | .meas I f, h, s, k, v => Skel.lsum I.l fun o => TV cd P ro put st ok γ (f o) h s k (R.app (I.M o) v)
  | .qry u T, h, s, k, v => TV cd P ro put st ok γ T h s k (R.orc (Q.over (u ++ ro s) γ) v)
theorem ev_map' {X Y : Type} [DecidableEq X] {R : Reg X Y} (h : X → Y) (g : β → Rat) (T : QP R X Y α) (f : α → β) (v : R.V) :
    ev h g (T.map f) v = ev h (fun x => g (f x)) T v := ev_bind_ofProg h g T (fun x => .ret (f x)) v
section
variable {cd : Codec} {P : σ → BQ K → OK K (BA K × σ)} {ro : σ → Tab K} {put : σ → Tab K → σ}
theorem TV_via (T : QP R (BQ K) (BA K) Bool) (h : BH K) (s : σ) (k : S2.KS K) (v : R.V) :
    ev γ (fun r => ind r.1.1) ((T.via (guard cd fun s q => ((P s q).via (recT ok) (ro s)).map fun r => (r.1.1, put r.1.2 r.2))
      (fun x => ro x.2) (h, s)).via (kemIn st) (fun _ => []) k) v = TV cd P ro put st ok γ T h s k v := by
  induction T generalizing h s k v with
  | ret b => rfl
  | coin d f ih => simp only [QP.via, ev, TV, ih]
  | meas I f ih => simp only [QP.via, ev, TV, ih]
  | qry u T ih => simp only [QP.via, ev, TV, ih, List.append_nil]
  | ask q f ih =>
    rw [QP.via, QP.via_bind, QP.via_ofProg, ev_ofProg_bind]
    simp only [TV, guard]
    split
    · simp only [Prog.map, pk_bind]
      rw [pk_rec]
      refine congrArg (fun F => EG γ st ok F _ _ _) (funext fun y => funext fun t => funext fun k' => ?_)
      exact ih y.1 _ _ _ _
    · exact pk_fail _ _
theorem TV_ev (T : QP R (BQ K) (BA K) Bool) (h : BH K) (s : σ) (k : S2.KS K) (v : R.V) :
    ev γ ind (shut st ((T.via (guard cd fun s q => ((P s q).via (recT ok) (ro s)).map fun r => (r.1.1, put r.1.2 r.2))
      (fun x => ro x.2) (h, s)).map Prod.fst) k) v = TV cd P ro put st ok γ T h s k v := by
  rw [← TV_via]; unfold shut
  rw [ev_map', QP.map, QP.via_bind]
  exact ev_bind_ofProg γ _ _ (fun r : (Bool × (BH K × σ)) × S2.KS K => .ret (r.1.1, r.2)) v
theorem TV_nn (T : QP R (BQ K) (BA K) Bool) (h s k v) : 0 ≤ TV cd P ro put st ok γ T h s k v := by
  rw [← TV_ev]; exact ev_nonneg γ ind_nonneg _ _
theorem TV_le (T : QP R (BQ K) (BA K) Bool) (h s k v) : TV cd P ro put st ok γ T h s k v ≤ R.nrm v := by
  rw [← TV_ev]; exact ev_le γ (fun b => ⟨ind_nonneg b, ind_le_one b⟩) _ _
theorem TV_near {e : Rat} (he : 0 < e) (T : QP R (BQ K) (BA K) Bool) (h s k v w) : TV cd P ro put st ok γ T h s k v ≤
    (1 + e) * TV cd P ro put st ok γ T h s k w + (1 + e⁻¹) * R.nrm (fun b => v b - w b) := by
  rw [← TV_ev, ← TV_ev]; exact ev_near γ he (fun b => ⟨ind_nonneg b, ind_le_one b⟩) _ _ _

theorem eff_keep {t : Tab K} {x : Call K} (h : look t x ≠ none) (c b) : look ((c, b) :: t) x ≠ none := by
  rw [D.look_cons]; split
  · exact Option.some_ne_none _
  · exact h
theorem EG_ins {x : Call K} {y : Big} {F F' : α → Tab K → S2.KS K → Rat} (hF : ∀ a t k, look t x ≠ none → F a t k = F' a t k)
    (Q : OK K α) (t : Tab K) (k : S2.KS K) (ht : look t x ≠ none) : EG (setAt γ x y) st ok F Q t k = EG γ st ok F' Q t k := by
  induction Q generalizing t k with
  | ret a => exact hF a t k ht
  | coin d g ih => exact E_congr _ fun b => ih b t k ht
  | ask q g ih =>
    cases q with
    | inr q => exact E_congr _ fun r => ih _ t _ ht
    | inl c =>
      simp only [EG]
      split
      · rfl
      · cases e : look t c with
        | some b => exact ih _ t k ht
        | none =>
          have n : c ≠ x := fun z => ht (z ▸ e)
          simp only [setAt_ne _ _ n]
          exact ih _ _ k (eff_keep ht _ _)
theorem TV_ins (hp : ∀ s t, ro (put s t) = t) {x : Call K} (y : Big) (T : QP R (BQ K) (BA K) Bool) (h s k v)
    (ht : look (ro s) x ≠ none) : TV cd P ro put st ok (setAt γ x y) T h s k v = TV cd P ro put st ok γ T h s k v := by
  induction T generalizing h s k v with
  | ret b => rfl
  | coin d f ih => exact E_congr _ fun b => ih b h s k v ht
  | meas I f ih => exact lsum_congr fun o _ => ih o h s k _ ht
  | ask q f ih =>
    simp only [TV]; split
    · exact EG_ins (fun a t k' z => ih _ _ _ _ _ (by rw [hp]; exact z)) _ _ _ ht
    · rfl
  | qry u T ih =>
    have e : Q.over (u ++ ro s) (setAt γ x y) = Q.over (u ++ ro s) γ := by
      rw [over_append, over_append]; congr 1; funext z
      by_cases c : z = x
      · subst c; unfold Q.over; cases e : look (ro s) z with
        | none => exact absurd e ht
        | some b => rfl
      · exact over_set_ne _ _ _ c
    simp only [TV]; rw [e]; exact ih h s k _ ht
end
theorem EP_congr {F F' : α → Tab K → Rat} (hF : ∀ a t t', (∀ c, look t c = look t' c) → F a t = F' a t') (Q : OP K α) (t t' : Tab K)
    (ht : ∀ c, look t c = look t' c) : EP γ ok F Q t = EP γ ok F' Q t' := by
  induction Q generalizing t t' with
  | ret a => exact hF a t t' ht
  | coin d g ih => exact E_congr _ fun b => ih b t t' ht
  | ask c g ih =>
    simp only [EP]
    rw [show look t c = look t' c by rw [ht]]
    split
    · rfl
    · cases look t' c with
      | some b => exact ih _ t t' ht
      | none => exact ih _ _ _ fun z => by rw [D.look_cons, D.look_cons, ht]

end E2E.S2.Dr
