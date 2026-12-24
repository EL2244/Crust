import Model.PB.RBDef
namespace E2E.PB.Rf
open Skel Skel.Dist Skel.Prog Classical MM

variable {α β : Type}

/-- From τ, the program ends with chance 1 in a result and a table that meet Q. -/
def Sure (P : PH β) (τ : Tb) (Q : β → Tb → Prop) : Prop := 1 ≤ ex P τ fun x τ' => ind (decide (Q x τ'))

theorem ex_le_one (P : PH β) (τ : Tb) {f : β → Tb → Rat} (h : ∀ x τ, f x τ ≤ 1) : ex P τ f ≤ 1 :=
  E_le_const _ (by decide) fun _ _ => h _ _

theorem Sure.ret {x : β} {τ} {Q : β → Tb → Prop} (h : Q x τ) : Sure (.ret x) τ Q := by
  unfold Sure; rw [ex_ret]; simp [h]
theorem Sure.mass {P : PH β} {τ Q} (h : Sure P τ Q) : ex P τ (fun _ _ => 1) = 1 :=
  Rat.le_antisymm (ex_le_one _ _ fun _ _ => Rat.le_refl) (Rat.le_trans h (ex_mono _ _ fun _ _ => ind_le_one _))
theorem Sure.supp {P : PH β} {τ Q} (h : Sure P τ Q) {r} (hr : (P.run lz τ).Supp r) : Q r.1 r.2 := by
  have e : ((P.run lz τ).E fun r => ind (decide (Q r.1 r.2))) = 1 :=
    Rat.le_antisymm (ex_le_one P τ (f := fun x τ' => ind (decide (Q x τ'))) fun _ _ => ind_le_one _) h
  have := mass_one_supp (m := fun r : β × Tb => ind (decide (Q r.1 r.2))) (fun _ => ind_le_one _) e hr
  by_cases c : Q r.1 r.2
  · exact c
  · simp [c] at this
theorem Sure.bind' {P : PH α} {τ Q} (h : Sure P τ Q) {F : α → Tb → Rat} (hF : ∀ x τ', Q x τ' → 1 ≤ F x τ') :
    1 ≤ ex P τ F := by
  rw [← h.mass]; exact ex_mono _ _ fun r hr => hF _ _ (h.supp hr)
theorem Sure.bind {P : PH α} {k : α → PH β} {τ Q Q'} (h : Sure P τ Q) (hk : ∀ x τ', Q x τ' → Sure (k x) τ' Q') :
    Sure (P.bind k) τ Q' := by
  unfold Sure; rw [ex_bind]; exact h.bind' hk
theorem Sure.mono {P : PH β} {τ} {Q Q' : β → Tb → Prop} (h : Sure P τ Q) (hq : ∀ x τ', Q x τ' → Q' x τ') : Sure P τ Q' :=
  h.bind' fun x τ' c => by simp [hq x τ' c]
theorem Sure.map {P : PH α} {k : α → β} {τ Q} {Q' : β → Tb → Prop} (h : Sure P τ Q) (hk : ∀ x τ', Q x τ' → Q' (k x) τ') :
    Sure (P.map k) τ Q' := h.bind fun x τ' c => Sure.ret (hk x τ' c)
theorem Sure.coin_pure {d : Dist α} {x : α} (hd : Eqv d (Dist.pure x)) {k : α → PH β} {τ Q} (h : Sure (k x) τ Q) :
    Sure (.coin d k) τ Q := by
  unfold Sure; rw [ex_coin, hd, E_pure]; exact h
theorem Sure.le {P : PH β} {τ Q} (h : Sure P τ Q) {f : Tb → Rat} (hf : Stable f) {F : β → Tb → Rat}
    (hF : ∀ x τ', Q x τ' → f τ' ≤ F x τ') : f τ ≤ ex P τ F := by
  rw [← ghost hf P τ h.mass]; exact ex_mono _ _ fun r hr => hF _ _ (h.supp hr)

def Ext (τ τ' : Tb) : Prop := ∀ x y, look τ x = some y → look τ' x = some y
theorem Ext.refl (τ : Tb) : Ext τ τ := fun _ _ h => h
theorem Ext.trans {a b c : Tb} (h : Ext a b) (h' : Ext b c) : Ext a c := fun x y e => h' x y (h x y e)

theorem Sure.ask {x : Bytes} {k : Y → PH β} {τ Q}
    (h : ∀ y τ', Ext τ τ' → look τ' x = some y → Sure (k y) τ' Q) : Sure (.ask x k) τ Q := by
  unfold Sure; rw [ex_ask]
  cases e : look τ x with
  | some y => rw [E_lazy_some e]; exact h y τ (Ext.refl τ) e
  | none =>
    rw [E_lazy_none e, ← mass_unif univY_ne]
    refine E_mono _ fun y => h y _ (fun x' y' e' => ?_) (by simp [look])
    have : x ≠ x' := fun c => by rw [c, e'] at e; cases e
    simp [look, this, e']
theorem Sure.ask_known {x : Bytes} {y : Y} {k : Y → PH β} {τ Q} (e : look τ x = some y) (h : Sure (k y) τ Q) :
    Sure (.ask x k) τ Q := by
  unfold Sure; rw [ex_ask, E_lazy_some e]; exact h

theorem looks_ext {τ τ' : Tb} (h : Ext τ τ') {l : List Bytes} {ys : List Y} (e : l.map (look τ) = ys.map some) :
    l.map (look τ') = ys.map some := by
  induction l generalizing ys with
  | nil => exact e
  | cons x l ih =>
    cases ys with
    | nil => cases e
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at e ⊢
      exact ⟨h _ _ e.1, ih e.2⟩
theorem map_some_inj {γ : Type} {a b : List γ} (e : a.map some = b.map some) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases e
  | cons x a ih =>
    cases b with
    | nil => cases e
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at e
      rw [e.1, ih e.2]
theorem sure_all (l : List Bytes) (τ : Tb) : Sure (askAll l) τ fun ys τ' => Ext τ τ' ∧ l.map (look τ') = ys.map some := by
  induction l generalizing τ with
  | nil => exact Sure.ret ⟨Ext.refl τ, rfl⟩
  | cons x l ih =>
    rw [askAll]
    refine Sure.ask fun y τ' he hy => ?_
    exact (ih τ').map fun ys τ'' c => ⟨he.trans c.1, by rw [List.map_cons, List.map_cons, c.1 x y hy, c.2]⟩

variable {σ Q A : Type} (impl : σ → Q → PH (A × σ))
theorem ex_via_bind (P : Prog Q A α) (K : α → Prog Q A β) (s : σ) (τ : Tb) (F : β × σ → Tb → Rat) :
    ex ((P.bind K).via impl s) τ F = ex (P.via impl s) τ fun r τ' => ex ((K r.1).via impl r.2) τ' F := by
  induction P generalizing s τ with
  | ret x => simp only [Prog.bind, via, ex_ret]
  | ask q k ih => simp only [Prog.bind, via, ex_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, ex_coin, ih]
theorem Sure.via_bind {P : Prog Q A α} {K : α → Prog Q A β} {s τ R R'} (h : Sure (P.via impl s) τ R)
    (hk : ∀ r τ', R r τ' → Sure ((K r.1).via impl r.2) τ' R') : Sure ((P.bind K).via impl s) τ R' := by
  unfold Sure; rw [ex_via_bind]; exact h.bind' hk
theorem Sure.via_map {P : Prog Q A α} {k : α → β} {s τ R} {R' : β × σ → Tb → Prop} (h : Sure (P.via impl s) τ R)
    (hk : ∀ r τ', R r τ' → R' (k r.1, r.2) τ') : Sure ((P.map k).via impl s) τ R' :=
  Sure.via_bind impl h fun r τ' c => Sure.ret (hk r τ' c)

theorem ex_via_liftH (E : Env) (k : FKey) (n : Nat) (P : PH α) (ps : FS) (τ : Tb) (F : α × FS → Tb → Rat) :
    ex ((liftHH P).via (funH E k n) ps) τ F = ex P τ fun x τ' => F (x, ps) τ' := by
  induction P generalizing τ with
  | ret x => simp only [liftHH, via, ex_ret]
  | ask x c ih => simp only [liftHH, via, funH, askH, Prog.map, Prog.bind, ex_ask]; exact E_congr _ fun r => ih _ _
  | coin d c ih => simp only [liftHH, via, ex_coin, ih]
theorem ex_ext (P : PH α) (τ : Tb) {f f' : α → Tb → Rat} (h : ∀ x τ', Ext τ τ' → f x τ' ≤ f' x τ') : ex P τ f ≤ ex P τ f' := by
  induction P generalizing τ with
  | ret x => rw [ex_ret, ex_ret]; exact h x τ (Ext.refl τ)
  | coin d c ih => rw [ex_coin, ex_coin]; exact E_mono _ fun b => ih b τ h
  | ask x c ih =>
    rw [ex_ask, ex_ask]
    cases e : look τ x with
    | some y => rw [E_lazy_some e, E_lazy_some e]; exact ih y τ h
    | none =>
      rw [E_lazy_none e, E_lazy_none e]
      refine E_mono _ fun y => ih y _ fun b τ' c => h b τ' (Ext.trans (fun z w a => ?_) c)
      have : x ≠ z := fun c => by rw [c, a] at e; cases e
      simp [look, this, a]

theorem SeedT.ext {E : Env} {τ τ' : Tb} {A μ ψ ws o} (e : Ext τ τ') (h : SeedT E τ A μ ψ ws o) : SeedT E τ' A μ ψ ws o :=
  ⟨h.1, fun j w y a b => let ⟨d, ys, c1, c2, c3⟩ := h.2 j w y a b; ⟨d, ys, e _ _ c1, looks_ext e c2, c3⟩⟩
theorem SeedT.unique {E : Env} {τ : Tb} {A μ ψ ws o o'} (h : SeedT E τ A μ ψ ws o) (h' : SeedT E τ A μ ψ ws o') : o = o' := by
  refine List.ext_getElem (h.1.trans h'.1.symm) fun j a b => ?_
  have c : j < ws.length := h.1 ▸ a
  obtain ⟨d, ys, c1, c2, c5⟩ := h.2 j _ _ (List.getElem?_eq_getElem c) (List.getElem?_eq_getElem a)
  obtain ⟨d', ys', c3, c4, c6⟩ := h'.2 j _ _ (List.getElem?_eq_getElem c) (List.getElem?_eq_getElem b)
  cases Option.some.inj (c1.symm.trans c3)
  cases map_some_inj (c2.symm.trans c4)
  exact c5.symm.trans c6
theorem sure_seed0 (E : Env) (A : Mat) (μ : Y) (ψ : List Fields.FP) (ws : List (Nat → Fields.Fq)) (m : Nat) (τ : Tb) :
    Sure (pickSeed E A μ ψ (ws.zipIdx m)) τ fun o τ' => Ext τ τ' ∧ o.length = ws.length ∧
      ∀ j w y, ws[j]? = some w → o[j]? = some y → ∃ d ys, look τ' (gPt ψ (m + j)) = some d ∧
        (pickPts A μ (wShift A w d)).map (look τ') = ys.map some ∧ selOf E (pickPts A μ (wShift A w d)) ys = y := by
  induction ws generalizing m τ with
  | nil => exact Sure.ret ⟨Ext.refl τ, rfl, fun j w y a => nomatch a⟩
  | cons w ws ih =>
    rw [List.zipIdx_cons, pickSeed]
    refine Sure.ask fun d τ1 e1 l1 => ?_
    refine (sure_all _ τ1).bind fun o τ2 ⟨e2, p2⟩ => (ih (m + 1) τ2).map fun os τ3 ⟨e3, n3, p3⟩ =>
      ⟨e1.trans (e2.trans e3), by simp [n3], fun j w' y a b => ?_⟩
    cases j with
    | zero => cases a; cases b; exact ⟨d, o, e3 _ _ (e2 _ _ l1), looks_ext e3 p2, rfl⟩
    | succ j => rw [show m + (j + 1) = m + 1 + j by omega]; exact p3 j w' y a b
theorem sure_seed (E : Env) (A : Mat) (μ : Y) (ψ : List Fields.FP) (ws : List (Nat → Fields.Fq)) (τ : Tb) :
    Sure (pickSeed E A μ ψ ws.zipIdx) τ fun o τ' => Ext τ τ' ∧ SeedT E τ' A μ ψ ws o :=
  (sure_seed0 E A μ ψ ws 0 τ).mono fun o τ' ⟨a, b, c⟩ => ⟨a, b, fun j w y x z => by have := c j w y x z; rwa [Nat.zero_add] at this⟩
theorem sure_mu (k : Key) (M : Bytes) (τ : Tb) :
    Sure (muProg k M) τ fun μ τ' => Ext τ τ' ∧ ∃ tr, look τ' k.pk = some tr ∧ look τ' (bytesOf tr ++ M) = some μ :=
  Sure.ask fun tr _ e0 l0 => Sure.ask fun _ _ e l => Sure.ret ⟨e0.trans e, tr, e _ _ l0, l⟩
theorem mapM_some {α : Type} (o : List α) : (o.map some).mapM id = some o := by
  induction o with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, ih]

end E2E.PB.Rf
