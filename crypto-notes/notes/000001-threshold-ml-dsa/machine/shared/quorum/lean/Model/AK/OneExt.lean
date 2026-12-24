import Model.AK.OneLedger
namespace E2E.AK
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB
variable {K : Kem1} {h : HA K} {s s' : NSt K} {t t' : Tab (Slot K)} {u u' : List (Slot K)} {κ : Nat → Made K} {r : D.RS K} {o o' : OSt K}

theorem sumT_congr (l : List (Slot K)) (e : ∀ j ∈ l, t' j = t j) (v) : sumT t' l v = sumT t l v := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumT, List.foldr_cons] at ih ⊢; rw [ih fun j z => e j (List.mem_cons_of_mem _ z), e a List.mem_cons_self]
/-- True values of names stay when the table grows. -/
theorem Full1.tv_eq (H : Full1 h s t u κ r o) (e : ∀ j, t j ≠ none → t' j = t j) {n} (hn : n ∈ s.names ∨ isVal n) : tv s t' κ n = tv s t κ n := by
  rcases hn.elim (H.ledger.form n) .inl with y | ⟨m, _, _, rfl, _⟩ | y
  · cases n <;> first | rfl | exact y.elim
  · rfl
  · have a : Nm s n := ⟨.inl (hn.resolve_right fun z => by cases n <;> first | exact y.1 rfl | exact z), y.1⟩
    rw [tv_named y.1, tv_named y.1, sumT_congr _ fun j z => e j ((H.core.drawn n a).2 j z)]
theorem tree_cls {n : KN K} (y : isTree n) : ncls n ≠ none := by
  cases n with
  | hedge p => nofun
  | der m e => cases e <;> first | exact y.2.elim | nofun
  | _ => exact y.elim
theorem Ledger.secret (B : Ledger h s κ o) {j} (c : Cold s j) : Secret s j := by
  cases j <;> first | exact trivial | exact c.elim | skip
  rename_i n d
  exact c.imp (fun w => ⟨w.1, Classical.byContradiction fun z => w.2.2 ((B.hot n ⟨.inr z, tree_cls w.2.1⟩).1 z)⟩) id
/-- Rows that calls of honest parties draw under names. -/
def Plainly (_ : KN K) (c : KCall K) : Prop := ¬ treeCall c ∧ ¬ D.isCoins c
theorem Ext.hedge {X ro ro'} (E : Ext X s t u ro o s' t' u' ro' o') (p : Party) : t' (.hedge p) = t (.hedge p) :=
  (E.new _).elim id fun y => y.elim (fun ⟨_, z⟩ => nomatch z) fun ⟨_, _, _, _, z⟩ => z.elim (fun w => nomatch w) fun w => nomatch w.1
/-- All but the clause row of Drawn, which the caller gives. -/
theorem Full1.ext' {X ro'} (H : Full1 h s t u κ r o) (C : Core s' t' u' κ ro' o') (E : Ext X s t u r.1.ro o s' t' u' ro' o')
    (row : ∀ n c, X n c → ¬ treeCall c ∧ ∀ tk i j e, c = .coins tk i j e →
      ∃ sv a, sv < s.names.length ∧ s.name sv = n ∧ (.encTo sv tk i j e, a) ∈ base h) : Full1 h s' t' u' κ ({ r.1 with ro := ro' }, r.2) o' := by
  have e1 := E.st; have e2 := E.kem
  generalize s'.ks = ks at e1; generalize s'.apart = ap at e1; generalize o'.tests = ts at e2
  subst e1 e2
  have B := H.ledger; have W := H.drawn
  have tv' : ∀ {n}, n ∈ s.names ∨ isVal n → tv { s with ks := ks, apart := ap } t' κ n = tv s t κ n := fun y => H.tv_eq E.tab y
  refine ⟨C, { B with hot := fun n y => (B.hot n y).trans (hot_eq (s := s) (s' := { s with ks := ks, apart := ap }) rfl rfl n).symm }, ⟨⟨W.wf.half, fun m c y => W.wf.back m c ?_⟩,
    ⟨fun c z y => by rw [E.tab _ (by rw [W.src.pub c z y]; nofun), W.src.pub c z y], W.src.rows, W.src.uniq⟩, fun n c y => ?_, fun n c y => ?_,
    fun p y => W.hedge p (E.hedge p ▸ y), fun n y j z w => ?_, fun e y z => E.sec _ (W.rows e y z) (.inr z)⟩, fun a b i j cx lo hi m y => ?_,
    H.τ, H.vals.trans (List.map_congr_left fun n y => (tv' (.inl y)).symm), fun p => by rw [E.hedge]; exact H.hedges p, H.cnt, H.kem⟩
  · rcases E.new (.row (.base m) c) with z | ⟨_, z⟩ | ⟨n, d, z, _, w | w⟩
    · exact z ▸ y
    · cases z
    · cases w; exact absurd rfl z.2
    · cases w.1
  · rcases E.new (.row n c) with z | ⟨_, z⟩ | ⟨n, d, z, g, w | w⟩
    · exact W.row n c (z ▸ y)
    · cases z
    · cases w; exact .inr ⟨z, g.imp id fun v => ⟨fun k => absurd k (row _ _ v).1, (row _ _ v).2⟩⟩
    · cases w.1
  · rcases E.new (.junk n c) with z | ⟨_, z⟩ | ⟨n, d, z, g, w | w⟩
    · exact W.junk n c (z ▸ y)
    · cases z
    · cases w
    · cases w.1; exact ⟨z, .inr w.2⟩
  · have w := (cold_eq (s := s) (s' := { s with ks := ks, apart := ap }) rfl rfl j).1 w
    exact E.sec j (W.cold n y j z w) (B.secret w)
  · obtain ⟨p1, p2, p3, x, z, p4, p5, p6⟩ := H.memo a b i j cx lo hi m y
    exact ⟨p1, p2, p3, x, z, by rw [tv' (.inl p1)]; exact E.ro _ _ p4, by rw [tv' (.inl p2)]; exact E.ro _ _ p5,
      by rw [tv' (p3.symm.imp (·.1) id)]; exact p6⟩
theorem Full1.ext {ro'} (H : Full1 h s t u κ r o) (C : Core s' t' u' κ ro' o') (E : Ext Plainly s t u r.1.ro o s' t' u' ro' o') :
    Full1 h s' t' u' κ ({ r.1 with ro := ro' }, r.2) o' := H.ext' C E fun _ _ y => ⟨y.1, fun _ _ _ _ z => absurd (by rw [z]; trivial) y.2⟩
variable {cd : Codec} {nk cm : Nat}
theorem RA_q (x : BQ K) (Φ : BAA K × D.RS K → Rat) :
    (stepRA cd nk cm r (.q x)).E Φ = D.V (D.kst K nk 0) (box cd cm r.1 x) r.2 fun y => Φ (.a y.1.1, y.1.2, y.2) := by
  simp only [stepRA, boxRA, boxSys, over, Prog.wrap, E_map, D.V, D.kst]; rfl
theorem V_roL {α : Type} (b : BSt K) (c : Call K) (f : BSt K → Big → KP K α) (k) (Ψ : α × D.KS K → Rat) :
    D.V (D.kst K nk 0) (roAt b c f) k Ψ = L b.ro c fun x ro => D.V (D.kst K nk 0) (f { b with ro := ro } x) k Ψ := D.V_roAt ..
theorem V_ret {α : Type} {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} (x : α) : V nk cm F (.ret x) t u o = F x t u o := rfl
theorem V_draw_off {α : Type} {F : α → Tab (Slot K) → List (Slot K) → OSt K → Rat} (j) (f : Big → NP K α) :
    V nk cm F (sask (.draw false j) f) t u o = V nk cm F (f big0) t u o := by simp [V, sask, von]

end E2E.AK
