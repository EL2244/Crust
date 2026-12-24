import Model.S2.PubA
import Model.QM.Coll
import Model.QM.Bridge
namespace E2E.S2.Pb
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2

set_option linter.unusedSectionVars false
section generic
variable {X Z α β : Type} [DecidableEq X] (g : X → Z)
def AllG (p : α → Prop) : Prog X Z α → Prop
  | .ret x => p x
  | .ask c k => AllG p (k (g c))
  | .coin d k => ∀ b, d.Supp b → AllG p (k b)
theorem pvB (F : β → Rat) (P : Prog X Z α) (f : α → Prog X Z β) : Skel.Q.pv g F (P.bind f) = Skel.Q.pv g (fun x => Skel.Q.pv g F (f x)) P := by
  induction P with
  | ret x => rfl
  | ask c k ih => exact ih _
  | coin d k ih => exact E_congr _ ih
theorem pvF (F : α → Rat) : Skel.Q.pv g F (Prog.fail : Prog X Z α) = 0 := E_zero_dist _
theorem pvN {F : α → Rat} (h : ∀ x, 0 ≤ F x) (P : Prog X Z α) : 0 ≤ Skel.Q.pv g F P := by
  induction P with
  | ret x => exact h x
  | ask c k ih => exact ih _
  | coin d k ih => exact E_nonneg _ ih
variable {g}
theorem AllG.le {p : α → Prop} {P : Prog X Z α} (h : AllG g p P) {F F' : α → Rat} (hF : ∀ x, p x → F x ≤ F' x) :
    Skel.Q.pv g F P ≤ Skel.Q.pv g F' P := by
  induction P with
  | ret x => exact hF x h
  | ask c k ih => exact ih _ h
  | coin d k ih => exact E_mono_supp fun b hb => ih b (h b hb)
theorem AllG.mono {p p' : α → Prop} (hp : ∀ x, p x → p' x) {P : Prog X Z α} (h : AllG g p P) : AllG g p' P := by
  induction P with
  | ret x => exact hp x h
  | ask c k ih => exact ih _ h
  | coin d k ih => exact fun b hb => ih b (h b hb)
end generic

variable {K : Kem1}
def Tru (g : Call K → Big) (s : ISt K) : Prop := ∀ c z, isApart c → look s.ro c = some z → z = g c
def Col (s : ISt K) : Prop := ∃ o : Call K × Call K, o.1 ≠ o.2 ∧ isApart o.1 ∧ isApart o.2 ∧
  ∃ z z', look s.ro o.1 = some z ∧ look s.ro o.2 = some z' ∧ z.y = z'.y
theorem ApEq.tru {g : Call K → Big} {s t : ISt K} (h : ApEq s t) (a : Tru g s) : Tru g t := fun c z x e => a c z x (h c x ▸ e)
theorem ApEq.col {s t : ISt K} (h : ApEq s t) (a : Col s) : Col t :=
  let ⟨o, n, x, x', z, z', e, e', y⟩ := a; ⟨o, n, x, x', z, z', (h _ x).trans e, (h _ x').trans e', y⟩
def Sib (s t : ISt K) : Prop := t.names = s.names ∧ t.opened = s.opened
theorem Sib.own {s t : ISt K} (h : Sib s t) : own t = own s := funext fun c => by
  cases c with
  | pub _ => rfl
  | key v u => simp only [S2.own, ISt.owner, h.2]
theorem Sib.need {s t : ISt K} (h : Sib s t) (q : BQ K) : need t q = need s q := by
  have a : t.name = s.name := funext fun i => by unfold ISt.name; rw [h.1]
  have b : t.bytes = s.bytes := funext fun n => by cases n <;> simp only [ISt.bytes, h.2]
  cases q <;> simp only [S2.need, a, b, h.own]
theorem record_ro (s : ISt K) (c : Call K) (b : Big) : (record s c b).ro = (c, b) :: s.ro := by unfold record; split <;> rfl
theorem record_sib (s : ISt K) (c : Call K) (b : Big) : Sib s (record s c b) := by unfold record; split <;> exact ⟨rfl, rfl⟩
theorem fill_spec (l : List (Call K)) {s t : ISt K} (h : (fillL l s).Supp t) : Sib s t ∧ t.ro = s.ro := by
  induction l generalizing s with
  | nil => rw [supp_pure h]; exact ⟨⟨rfl, rfl⟩, rfl⟩
  | cons c l ih =>
    unfold fillL at h; split at h
    · obtain ⟨r, _, h⟩ := supp_bind h; exact ih (s := { s with priv := r.2 }) h
    · exact ih h
theorem keep_rec {s : ISt K} {c x : Call K} {z : Big} (hc : look s.ro c = none) (b : Big) (e : look s.ro x = some z) :
    look (record s c b).ro x = some z := by
  rw [record_ro, SB.look_cons, if_neg fun h => by rw [h, e] at hc; cases hc]; exact e
theorem tru_rec {g : Call K → Big} {s : ISt K} (h : Tru g s) (c : Call K) : Tru g (record s c (g c)) := fun x z a e => by
  rw [record_ro, SB.look_cons] at e
  split at e
  · next a => rw [← a]; exact (Option.some.inj e).symm
  · exact h x z a e
theorem col_rec {s : ISt K} {c : Call K} (hc : look s.ro c = none) (b : Big) (h : Col s ∨ clash s c b) : Col (record s c b) := by
  rcases h with ⟨o, n, x, x', z, z', e, e', y⟩ | ⟨p, c', z, p', e, y⟩
  · exact ⟨o, n, x, x', z, z', keep_rec hc b e, keep_rec hc b e', y⟩
  · refine ⟨(c', c), fun (a : c' = c) => ?_, p', p, z, b, keep_rec hc b e, ?_, y⟩
    · rw [a, hc] at e; cases e
    · rw [record_ro, SB.look_cons, if_pos rfl]

section pre
variable {g : Call K → Big}
def Next (g : Call K → Big) (l : List (Call K)) (s t : ISt K) : Prop :=
  Tru g t ∧ Sib s t ∧ (∀ c, look s.ro c ≠ none → look t.ro c ≠ none) ∧ (∀ c ∈ l, (own s c).isSome ∨ look t.ro c ≠ none) ∧ (Col s → Col t)
theorem Next.skip {l : List (Call K)} {c : Call K} {s t : ISt K} (e : look s.ro c ≠ none) (h : Next g l s t) : Next g (c :: l) s t :=
  ⟨h.1, h.2.1, h.2.2.1, fun x a => (List.mem_cons.1 a).elim (fun a => .inr (h.2.2.1 x (a ▸ e))) (h.2.2.2.1 x), h.2.2.2.2⟩
theorem Next.fill {l : List (Call K)} {c : Call K} {s u t : ISt K} (e : (own s c).isSome) (hu : (fillL [c] s).Supp u) (h : Next g l u t) :
    Next g (c :: l) s t := by
  obtain ⟨a, b⟩ := fill_spec _ hu
  refine ⟨h.1, ⟨h.2.1.1.trans a.1, h.2.1.2.trans a.2⟩, fun x y => h.2.2.1 x (b ▸ y), fun x y => ?_, fun y => h.2.2.2.2 ?_⟩
  · rcases List.mem_cons.1 y with y | y
    · exact .inl (y ▸ e)
    · exact a.own ▸ h.2.2.2.1 x y
  · unfold Col at *; rwa [b]
theorem Next.add {l : List (Call K)} {c : Call K} {s t : ISt K} {b : Big} (e : look s.ro c = none)
    (h : Next g l (record s c b) t) : Next g (c :: l) s t := by
  have a := record_sib s c b
  refine ⟨h.1, ⟨h.2.1.1.trans a.1, h.2.1.2.trans a.2⟩, fun x y => h.2.2.1 x ?_, fun x y => ?_, fun y => h.2.2.2.2 (col_rec e b (.inl y))⟩
  · obtain ⟨z, y⟩ := Option.ne_none_iff_exists'.1 y
    rw [keep_rec e b y]; exact nofun
  · rcases List.mem_cons.1 y with y | y
    · exact .inr (h.2.2.1 x (by rw [y, record_ro, SB.look_cons, if_pos rfl]; exact nofun))
    · exact a.own ▸ h.2.2.2.1 x y
theorem Next.nil {s : ISt K} (h : Tru g s) : Next g [] s s := ⟨h, ⟨rfl, rfl⟩, fun _ a => a, nofun, id⟩
theorem tru_fill {l : List (Call K)} {s u : ISt K} (h : Tru g s) (hu : (fillL l s).Supp u) : Tru g u := by
  unfold Tru at *; rwa [(fill_spec _ hu).2]
theorem col_fill {l : List (Call K)} {s u : ISt K} (h : Col s) (hu : (fillL l s).Supp u) : Col u := by
  unfold Col at *; rwa [(fill_spec _ hu).2]
theorem pre_all (l : List (Call K)) (s : ISt K) (h : Tru g s) : AllG g (Next g l s) (preO false l s) := by
  induction l generalizing s with
  | nil => exact Next.nil h
  | cons c l ih =>
    unfold preO
    by_cases o : (own s c).isSome
    · rw [if_pos o]; exact fun u hu => (ih u (tru_fill h hu)).mono fun t a => a.fill o hu
    rw [if_neg o]
    cases e : look s.ro c with
    | some z => exact (ih s h).mono fun t a => a.skip (by rw [e]; exact nofun)
    | none =>
      show AllG g _ (if _ then _ else _)
      rw [if_neg fun a => nomatch a.1]
      exact (ih _ (tru_rec h c)).mono fun t a => a.add e
theorem pre_split (l : List (Call K)) (s : ISt K) (h : Tru g s) {G G₁ G₂ : ISt K → Rat}
    (h₁ : ∀ t, Next g l s t → G t ≤ G₁ t + G₂ t) (h₂ : ∀ t, Next g l s t → Col t → G t ≤ G₂ t) :
    Skel.Q.pv g G (preO false l s) ≤ Skel.Q.pv g G₁ (preO true l s) + Skel.Q.pv g G₂ (preO false l s) := by
  induction l generalizing s with
  | nil => exact h₁ s (Next.nil h)
  | cons c l ih =>
    unfold preO
    by_cases o : (own s c).isSome
    · simp only [if_pos o]
      exact Rat.le_trans (E_mono_supp fun u hu => ih u (tru_fill h hu) (fun t a => h₁ t (a.fill o hu)) fun t a => h₂ t (a.fill o hu))
        (le_of_eq' (E_add _ _ _))
    simp only [if_neg o]
    cases e : look s.ro c with
    | some z =>
      have e' : look s.ro c ≠ none := by rw [e]; exact nofun
      exact ih s h (fun t a => h₁ t (a.skip e')) fun t a => h₂ t (a.skip e')
    | none =>
      show Skel.Q.pv g G (if _ then _ else _) ≤ Skel.Q.pv g G₁ (if _ then _ else _) + Skel.Q.pv g G₂ (if _ then _ else _)
      rw [if_neg fun a => nomatch a.1]
      by_cases x : clash s c (g c)
      · rw [if_pos ⟨by trivial, x⟩, pvF, Rat.zero_add]
        exact (pre_all l _ (tru_rec h c)).le fun t a => h₂ t (a.add e) (a.2.2.2.2 (col_rec e _ (.inr x)))
      · rw [if_neg fun a => x a.2]
        exact ih _ (tru_rec h c) (fun t a => h₁ t (a.add e)) fun t a => h₂ t (a.add e)
end pre

section step
variable {g : Call K → Big} {cd : Codec} {nk cm : Nat} {s : ISt K} (k : SB.KS K) (q : BQ K)
theorem pv_peek (ab : Bool) (h : ∃ c, Peek s q c) : ∃ b, ∀ ab F, Skel.Q.pv g F (idealO ab cd nk cm (s, k) q) = F (.big b, (s, k)) := by
  have _ := ab
  cases e : look s.ro (choose h) with
  | some b => exact ⟨b, fun ab F => by unfold idealO; rw [dif_pos h]; simp only [e]; rfl⟩
  | none => exact ⟨g (choose h), fun ab F => by unfold idealO; rw [dif_pos h]; simp only [e]; rfl⟩
theorem pv_ideal (ab : Bool) (h : ¬ ∃ c, Peek s q c) (F : BA K × RS K → Rat) :
    Skel.Q.pv g F (idealO ab cd nk cm (s, k) q) = Skel.Q.pv g (fun t => (istep cd nk cm (t, k) q).E F) (preO ab (need s q) s) := by
  unfold idealO; rw [dif_neg h]; exact pvB g F _ _
theorem after {t : ISt K} (a : Next g (need s q) s t) {y : BA K × RS K} (hy : (istep cd nk cm (t, k) q).Supp y) :
    Tru g y.2.1 ∧ (Col t → Col y.2.1) :=
  have p := istep_ap (fun c hc => a.2.1.own ▸ a.2.2.2.1 c (a.2.1.need q ▸ hc)) hy
  ⟨p.tru a.1, p.col⟩
theorem step_col (h : Tru g s) (hc : Col s) {F F₂ : BA K × RS K → Rat} (h₂ : ∀ y, Tru g y.2.1 → Col y.2.1 → F y ≤ F₂ y) :
    Skel.Q.pv g F (idealO false cd nk cm (s, k) q) ≤ Skel.Q.pv g F₂ (idealO false cd nk cm (s, k) q) := by
  by_cases c : ∃ c, Peek s q c
  · obtain ⟨b, e⟩ := pv_peek (g := g) (cd := cd) (nk := nk) (cm := cm) k q false c
    rw [e, e]; exact h₂ _ h hc
  rw [pv_ideal k q _ c, pv_ideal k q _ c]
  exact (pre_all _ s h).le fun t a => E_mono_supp fun y hy => h₂ y (after k q a hy).1 ((after k q a hy).2 (a.2.2.2.2 hc))
theorem step_split (h : Tru g s) {F F₁ F₂ : BA K × RS K → Rat} (h₁ : ∀ y, Tru g y.2.1 → F y ≤ F₁ y + F₂ y)
    (h₂ : ∀ y, Tru g y.2.1 → Col y.2.1 → F y ≤ F₂ y) : Skel.Q.pv g F (idealO false cd nk cm (s, k) q) ≤
      Skel.Q.pv g F₁ (idealO true cd nk cm (s, k) q) + Skel.Q.pv g F₂ (idealO false cd nk cm (s, k) q) := by
  by_cases c : ∃ c, Peek s q c
  · obtain ⟨b, e⟩ := pv_peek (g := g) (cd := cd) (nk := nk) (cm := cm) k q false c
    rw [e, e, e]; exact h₁ _ h
  rw [pv_ideal k q _ c, pv_ideal k q _ c, pv_ideal k q _ c]
  refine pre_split _ s h (fun t a => ?_) fun t a c =>
    E_mono_supp fun y hy => h₂ y (after k q a hy).1 ((after k q a hy).2 c)
  rw [← E_add]
  exact E_mono_supp fun y hy => h₁ y (after k q a hy).1
end step

noncomputable def pick (s : ISt K) : Call K × Call K := if h : Col s then choose h else (.key [] .wide, .key [] .wide)
theorem pick_wins {g : Call K → Big} {s : ISt K} (h : Tru g s) (c : Col s) : Skel.Q.pv g ind (collF Big.y (pick s)) = 1 := by
  obtain ⟨n, x, x', z, z', e, e', y⟩ := choose_spec c
  unfold pick; rw [dif_pos c]
  show ind (decide (_ ∧ _)) = 1
  rw [decide_eq_true ⟨n, by rw [← h _ _ x e, ← h _ _ x' e']; exact y⟩, ind_true]

section tree
variable {R : OReg K} (cd : Codec) (nk cm : Nat)
noncomputable def finder : QP R (BQ K) (BA K) Bool → BH K → RS K → QP R (Call K) Big (Call K × Call K)
  | .ret _, _, x => .ret (pick x.1)
  | .ask q k, h, x => (QP.ofProg (guard cd (idealO false cd nk cm) (h, x) q)).bind fun r => finder (k r.1) r.2.1 r.2.2
  | .coin d k, h, x => .coin d fun b => finder (k b) h x
  | .meas I k, h, x => .meas I fun o => finder (k o) h x
  | .qry u k, h, x => .coin (fillL R.pts x.1) fun s => .qry (u ++ ovl R.pts s) (finder k h (s, x.2))
variable (g : Call K → Big)
noncomputable def pay (o : Call K × Call K) : Rat := Skel.Q.pv g ind (collF Big.y o)
theorem pv_guard (ab : Bool) (F : BA K × (BH K × RS K) → Rat) (h : BH K) (x : RS K) (q : BQ K) :
    Skel.Q.pv g F (guard cd (idealO ab cd nk cm) (h, x) q) =
      if Fair cd h q then Skel.Q.pv g (fun y => F (y.1, ((q, y.1) :: h, y.2))) (idealO ab cd nk cm x q) else 0 := by
  unfold guard
  split
  · exact pvB g _ _ _
  · exact pvF g _
theorem col_le (T : QP R (BQ K) (BA K) Bool) (h : BH K) (x : RS K) (v : R.V) (ht : Tru g x.1) (hc : Col x.1) :
    ev g ind (idealT cd nk cm false T h x) v ≤ ev g (pay g) (finder cd nk cm T h x) v := by
  induction T generalizing h x v with
  | ret b =>
    show R.nrm v * ind b ≤ R.nrm v * Skel.Q.pv g ind (collF Big.y (pick x.1))
    rw [pick_wins ht hc]; exact Rat.mul_le_mul_of_nonneg_left (ind_le_one b) (R.nrm_nonneg v)
  | ask q f ih =>
    rw [idealT, finder, ev_ofProg_bind, ev_ofProg_bind, pv_guard, pv_guard]; split
    · exact step_col x.2 q ht hc fun y a b => ih y.1 _ y.2 v a b
    · exact Rat.le_refl
  | coin d f ih => exact E_mono _ fun b => ih b h x v ht hc
  | meas J f ih => exact lsum_le fun o _ => ih o h x _ ht hc
  | qry u f ih => exact E_mono_supp fun s hs => ih h (s, x.2) _ (tru_fill ht hs) (col_fill hc hs)
theorem split_le (T : QP R (BQ K) (BA K) Bool) (h : BH K) (x : RS K) (v : R.V) (ht : Tru g x.1) :
    ev g ind (idealT cd nk cm false T h x) v ≤ ev g ind (idealT cd nk cm true T h x) v + ev g (pay g) (finder cd nk cm T h x) v := by
  induction T generalizing h x v with
  | ret b =>
    have := ev_nonneg g (fun o => pvN g ind_nonneg (collF Big.y o)) (finder cd nk cm (.ret b) h x) v
    exact Rat.le_trans (le_of_eq' (Rat.add_zero _).symm) (Rat.add_le_add_left.2 this)
  | ask q f ih =>
    rw [idealT, idealT, finder, ev_ofProg_bind, ev_ofProg_bind, ev_ofProg_bind, pv_guard, pv_guard, pv_guard]; split
    · exact step_split x.2 q ht (fun y a => ih y.1 _ y.2 v a) fun y a b => col_le cd nk cm g _ _ y.2 v a b
    · exact le_of_eq' (Rat.add_zero _).symm
  | coin d f ih => exact Rat.le_trans (E_mono _ fun b => ih b h x v ht) (le_of_eq' (E_add _ _ _))
  | meas J f ih => exact Rat.le_trans (lsum_le fun o _ => ih o h x _ ht) (le_of_eq' (Skel.lsum_add _ _ _))
  | qry u f ih => exact Rat.le_trans (E_mono_supp fun s hs => ih h (s, x.2) _ (tru_fill ht hs)) (le_of_eq' (E_add _ _ _))
end tree

theorem pre_bud (ab : Bool) (l : List (Call K)) (s : ISt K) : Prog.Budget (fun _ => 1) (preO ab l s) l.length := by
  induction l generalizing s with
  | nil => trivial
  | cons c l ih =>
    unfold preO; split
    · exact fun u _ => (ih u).mono (Nat.le_succ _)
    cases look s.ro c with
    | some z => exact (ih s).mono (Nat.le_succ _)
    | none =>
      refine ⟨Nat.le_add_left _ _, fun b => ?_⟩
      dsimp only; split
      · exact budget_fail _ _
      · exact ih _
theorem valPt_len (n : KN K) (c : KCall K) : (valPt n c).length ≤ 1 := by unfold valPt; split <;> simp
theorem need_le (s : ISt K) (q : BQ K) : (need s q).length ≤ 0 + 2 * q.isCall := by
  cases q with
  | vkey th i w l =>
    have : (need s (.vkey th i w l)).length ≤ l.length := by
      simp only [need]
      induction l with
      | nil => exact Nat.le_refl _
      | cons x l ih => have := valPt_len (s.name x.2) (.vtag x.1 i th w); simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    simp only [BQ.isCall]; omega
  | pair a b i j cx lo hi =>
    have := valPt_len (s.name a) (.pair i j cx lo hi); have := valPt_len (s.name b) (.pair j i cx lo hi)
    simp only [need, BQ.isCall, List.length_append]; omega
  | derive a c => have := valPt_len (s.name a) c; simp only [need, BQ.isCall]; omega
  | check a c n t => have := valPt_len (s.name a) c; simp only [need, BQ.isCall]; omega
  | _ => simp only [need, BQ.isCall] <;> (repeat' split) <;> simp <;> omega
theorem guard_bud (cd : Codec) (nk cm : Nat) (x : BH K × RS K) (q : BQ K) :
    Prog.Budget (fun _ => 1) (guard cd (idealO false cd nk cm) x q) (0 + 2 * q.isCall) := by
  unfold guard; split
  · refine Prog.Budget.bind (m := 0) ?_ fun _ => trivial
    unfold idealO; split
    · next h =>
      have e : q.isCall = 1 := by rw [(choose_spec h).1]; rfl
      split
      · trivial
      · exact ⟨show 1 ≤ 0 + 2 * q.isCall by omega, fun _ => trivial⟩
    · exact ((pre_bud false _ _).bind (m := 0) (f := fun s => .coin (istep cd nk cm (s, x.2.2) q) .ret) fun _ _ _ => trivial).mono
        (need_le x.2.1 q)
  · exact budget_fail _ _
theorem finder_bud {R : OReg K} (cd : Codec) (nk cm : Nat) (T : QP R (BQ K) (BA K) Bool) (h : BH K) (x : RS K) {n : Nat}
    (hT : T.Budget (fun q => 0 + 2 * q.isCall) (1 + 2 * 0) n) : (finder cd nk cm T h x).Budget (fun _ => 1) 1 n := by
  induction T generalizing h x n with
  | ret b => trivial
  | ask q f ih =>
    have a := hT.1
    exact ((QP.Budget.ofProg (guard_bud cd nk cm (h, x) q)).bind fun r => ih r.1 _ _ (hT.2 r.1)).mono (by dsimp only at a ⊢; omega)
  | coin d f ih => exact fun b hb => ih b h x (hT b hb)
  | meas J f ih => exact fun o => ih o h x (hT o)
  | qry u f ih => exact fun s _ => ⟨hT.1, ih h _ hT.2⟩
theorem y_chance (y' : Big) : (unif (univ Big)).E (fun y => if y.y = y'.y then 1 else 0) ≤ (1 / 2 ^ 512 : Rat) := by
  have a := E_y fun z => I (z = y'.y)
  have b := point_fun 64 y'.y
  have c : (unif (univ Big)).E (fun y => if y.y = y'.y then 1 else 0) = (unifT Big).E fun y => I (y.y = y'.y) := by
    rw [SB.unifT_eq]
    exact E_congr _ fun y => by unfold I; congr
  rw [c, a]
  exact le_of_eq' (b.trans SB.w64)
end E2E.S2.Pb

namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E E2E.RO E2E.SB E2E.S2.Pb
theorem hopPubQ (K : Kem1) : StmtPubQ K := fun cd R nk cm q n T hq hn τ => by
  have hY : Skel.Q.Full (univ Big) := ⟨nodup_univ, mem_univ⟩
  have b := collφ (R := R) Big.y hY y_chance _ _ (finder_bud cd nk cm T [] ({ τ := τ }, {}) (hq.add (hn.scale 2)))
  obtain ⟨zs₀, _, hp, _, cov⟩ := exists_cov hY ((finder cd nk cm T [] ({ τ := τ }, {})).bind fun o => .ofProg (collF Big.y o)) []
  refine ⟨zs₀, fun zs hz sub => ?_⟩
  rw [val_eq hY hz (fun x a => sub x (hp x a)) _ (cov.mono sub)] at b
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 b)
  unfold mean
  rw [← E_add]
  refine E_mono _ fun g => ?_
  rw [over_nil, ev_bind_ofProg]
  exact split_le cd nk cm g T [] _ _ fun _ _ _ e => nomatch e

end E2E.S2
