import Model.PR.Rows
namespace E2E.PR
open Lean.Grind MM Fields Classical Skel
set_option linter.unusedSectionVars false
attribute [local irreducible] Par.Form Par.test Par.send Par.out XP' XQ' view

def Listed (R : Par) (t : RunSt) : Prop := ∃ i ∈ R.hon R.S, 3 ≤ (t.tr i).length
theorem Listed.mono {R : Par} {t T : RunSt} (h : Listed R t) (hE : Grows t T) : Listed R T :=
  let ⟨i, a, b⟩ := h; ⟨i, a, Nat.le_trans b (hE.len i)⟩
def keyOf (t : RunSt) (j : Id) : Vec := ((t.join j).map Join.key).getD .nil
theorem rekey_self (t : RunSt) : Par.rekey t (keyOf t) = t := by
  unfold Par.rekey keyOf; congr 1; funext j; cases t.join j <;> rfl
theorem keysOn_self {t u : RunSt} (h : Grows t u) : keysOn t (keyOf t) u = u := by
  unfold keysOn keyOf; congr 1; funext j
  cases e : t.join j with
  | none => cases u.join j <;> rfl
  | some J => rw [h.jn j J e]; rfl
theorem first_hit {Ω σ Q A : Type} (M : Mach Ω σ Q A) (ω : Ω) (P : σ → Prop) {s : σ} {l : List Q} (h0 : ¬ P s)
    (h1 : P (M.after ω s l)) : ∃ l₁ y l₂, l = l₁ ++ y :: l₂ ∧ ¬ P (M.after ω s l₁) ∧ P (M.step ω (M.after ω s l₁) y).2 := by
  induction l generalizing s with
  | nil => exact absurd h1 h0
  | cons q l ih =>
    by_cases c : P (M.step ω s q).2
    · exact ⟨[], q, l, rfl, h0, c⟩
    · obtain ⟨l₁, y, l₂, e, a, b⟩ := ih c h1
      exact ⟨q :: l₁, y, l₂, by rw [e]; rfl, a, b⟩

variable {R : Par} {ω : Om} (hR : R.Ok) (hk : R.kind = .reshare)
include hk
theorem step_tr2 (ω' : Om) (t : RunSt) (i : Id) (y : Reply) (h : (t.tr i).length = 2) :
    (R.step ω' t (.reply i y)).2.tr = (R.step ω t (.reply i y)).2.tr := by
  have l2 : R.lst 2 = none := by simp [Par.lst, hk, npk hk]
  have own : ∀ w J, R.Own w J i (t.tr i) y := fun w J L e => by rw [h, l2] at e; cases e
  simp only [Par.step]
  cases t.join i with
  | none => rfl
  | some J =>
    simp only [own, and_true]
    split; rfl
    split; rfl
    split; rfl
    split
    · rw [emit_tr, emit_tr]
    · rfl
attribute [local irreducible] Par.step
theorem listing {t : RunSt} {y : RunIn} (h0 : ¬ Listed R t) (h1 : Listed R (R.step ω t y).2) :
    ∃ i z, y = .reply i z ∧ i ∈ R.hon R.S ∧ (t.tr i).length = 2 ∧ (R.step ω t y).2.tr i = t.tr i ++ [z] := by
  have c := step_case (ω := ω) hk t y
  generalize R.step ω t y = r at c h1
  obtain ⟨j, hj, h3⟩ := h1
  have hn : ¬ 3 ≤ (t.tr j).length := fun c => h0 ⟨j, hj, c⟩
  cases c with
  | idle => exact absurd h3 hn
  | peek => exact absurd h3 hn
  | drop => exact absurd h3 hn
  | join i J =>
    rw [emit_tr] at h3; by_cases e : j = i
    · subst e; rw [upd_self] at h3; cases h3
    · rw [upd_ne _ _ e] at h3; exact absurd h3 hn
  | acc i z J =>
    rw [emit_tr] at h3 ⊢; by_cases e : j = i
    · subst e; rw [upd_self, List.length_append] at h3
      exact ⟨j, z, rfl, hj, by simp at h3; omega, upd_self _ _ _⟩
    · rw [upd_ne _ _ e] at h3; exact absurd h3 hn
include hR
theorem listed_of {t : RunSt} (hI : Inv R ω t) {i : Id} (h : 4 ≤ (t.tr i).length) : Listed R t := by
  obtain ⟨J, hJ⟩ := joined hI (i := i) (by omega)
  obtain ⟨tr, x, rest, e, hl⟩ := cut (t.tr i) (n := 3) (by omega)
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (l := R.hon R.S) (by have := (hon_len hR hk).1; omega)
  obtain ⟨J', tr', rest', _, b, c, _⟩ := hI.peer hJ e (hl ▸ lst3 hk) (hI.jn i J hJ).1 (mem_hon.1 hj).1 (mem_hon.1 hj).2
  have := congrArg List.length c
  exact ⟨j, hj, by rw [b, List.length_append]; simp only [List.length_map] at this; omega⟩
theorem step_C (a b) {t : RunSt} (hI : Inv R ω t) (x : RunIn) (h : ¬ Listed R (R.step ω t x).2) :
    R.step (mvC R a b ω) t x = R.step ω t x := by
  have hE := step_ext hk hI x
  have n3 : ∀ {u : RunSt} {i J}, Inv R ω u → ¬ Listed R u → u.join i = some J → i ∈ R.S → (u.tr i).length ≠ 3 :=
    fun hu hn hJ hi c => hn ⟨_, mem_hon.2 ⟨hi, (hu.jn _ _ hJ).2⟩, by omega⟩
  have := step_congr hk (ω := ω) (ω' := mvC R a b ω) t (keyOf t) x (fun J hJ _ => by
      rw [show keyOf t (Par.actor x) = J.key by simp [keyOf, hJ]]
      exact send_C hR hk a b hI hJ (n3 hI (fun c => h (c.mono hE)) hJ))
    (fun J hJ => by
      rw [← send_C hR hk a b (step_inv hk hI x) hJ (n3 (step_inv hk hI x) h hJ)]
      by_cases c : 0 < ((R.step ω t x).2.tr (Par.actor x)).length
      · rw [show keyOf t (Par.actor x) = J.key by simp [keyOf, ← step_join hk t x c, hJ]]
      · exact send_congr hk (fun _ _ => rfl) (fun e => by omega) (fun e => by omega) (fun e => by omega))
    fun i hi J => deal_move hR hk (adm_C hR hk a) (adm_C hR hk b) _ _ hi J
  rw [rekey_self, keysOn_self hE] at this
  rw [this]
  refine Prod.ext ?_ rfl
  cases e : (R.step ω t x).1 with
  | pass o cs f =>
    obtain ⟨i, _, _, _, _, _, hl, _⟩ := pass_case hk e
    exact absurd ((listed_of hR hk hI (i := i) (by omega)).mono hE) h
  | _ => rfl

omit hR hk in
def IsPass (R : Par) (ω : Om) (t : RunSt) (x : RunIn) : Prop := ∃ o cs f, (R.step ω t x).1 = .pass o cs f
theorem link {D : Det RunIn RunOut} {l₁ r₁ l r : List RunIn} {i z x cs o f} (e₁ : (mR R).path ω D .init = l₁ ++ .reply i z :: r₁)
    (e : (mR R).path ω D .init = l ++ x :: r) (hn : ¬ Listed R ((mR R).after ω .init l₁)) (hi : i ∈ R.hon R.S)
    (h2 : (((mR R).after ω .init l₁).tr i).length = 2)
    (ht : (R.step ω ((mR R).after ω .init l₁) (.reply i z)).2.tr i = ((mR R).after ω .init l₁).tr i ++ [z])
    (hp : (R.step ω ((mR R).after ω .init l) x).1 = .pass o cs f) :
    let t₁ := (mR R).after ω .init l₁; let t := (mR R).after ω .init l
    Pass R ptP XP' 2944 16 (shP R ω t₁) (fun j => (Par.keyAt t₁ j).p) z.com.sum.p (coinOf R ptP XP' (shP R ω t₁)) ∧
    Pass R ptQ XQ' 1280 32 (shQ R ω t₁) (fun j => (Par.keyAt t₁ j).q) z.com.sum.q (coinOf R ptQ XQ' (shQ R ω t₁)) ∧
    R.kappa t = R.kappa t₁ ∧ (∀ j ∈ R.hon R.S, Par.keyAt t j = Par.keyAt t₁ j) ∧ (cs.getD 2 .nil).sum = z.com.sum ∧
    ∀ j ∈ R.hon R.places, shP R ω (R.step ω t x).2 j = shP R ω t₁ j ∧ shQ R ω (R.step ω t x).2 j = shQ R ω t₁ j := by
  intro t₁ t
  change (t₁.tr i).length = 2 at h2
  change (R.step ω t₁ _).2.tr i = t₁.tr i ++ [z] at ht
  change (R.step ω t x).1 = _ at hp
  have I₁ : Inv R ω t₁ := (after_inv hk inv_init l₁).1
  have It : Inv R ω t := (after_inv hk inv_init l).1
  obtain ⟨i', y, J, rfl, hJ, hi', hl, e1, e2, e3, _⟩ := pass_case hk hp
  have L : Listed R t := listed_of hR hk It (i := i') (by omega)
  have G : Grows (R.step ω t₁ (.reply i z)).2 t := by
    rw [e₁] at e
    rcases List.append_eq_append_iff.1 e with ⟨a, h1, h3⟩ | ⟨a, h1, _⟩
    · cases a with
      | nil => rw [List.append_nil] at h1; exact absurd (by show Listed R ((mR R).after ω .init l₁); rw [← h1]; exact L) hn
      | cons q a =>
        cases (List.cons.inj h3).1
        show Grows _ ((mR R).after ω .init l)
        rw [h1, Mach.after_append]; exact (after_inv hk (step_inv hk I₁ _) a).2
    · exact absurd (by show Listed R ((mR R).after ω .init l₁); rw [h1, Mach.after_append]; exact L.mono (after_inv hk It a).2) hn
  have G1 : Grows t₁ t := (step_ext hk I₁ _).trans G
  have G2 := step_ext hk It (.reply i' y)
  have IT := step_inv hk It (.reply i' y)
  generalize (R.step ω t (.reply i' y)).2 = T at *
  have fx := fun j hj => sh_fixed hR hk I₁ (G1.trans G2) (i := i) (by omega) ω (j := j) hj
  have fx' := fun j hj => sh_fixed hR hk I₁ G1 (i := i) (by omega) ω (j := j) hj
  obtain ⟨p1, p2, p3⟩ := pass_of hR hk IT hi' (by rw [e1, List.length_append, hl]; rfl)
  have ez : ((T.tr i').getD 2 .nil).com = z.com := by
    rw [← p3 i (hon_places hi)]
    obtain ⟨a, ea⟩ := (G.trans G2).tr i
    rw [ea, ht, List.append_assoc, ← h2]; simp
  have hN : ∀ j ∈ R.hon R.N, j ∈ R.hon R.places := fun j hj =>
    mem_hon.2 ⟨List.mem_append_right _ (mem_hon.1 hj).1, (mem_hon.1 hj).2⟩
  have cP : coinOf R ptP XP' (shP R ω T) = coinOf R ptP XP' (shP R ω t₁) :=
    XP'.ofCoords_congr fun m _ => interp_congr (fun j hj => by rw [(fx j (hon_places hj)).1]) _
  have cQ : coinOf R ptQ XQ' (shQ R ω T) = coinOf R ptQ XQ' (shQ R ω t₁) :=
    XQ'.ofCoords_congr fun m _ => interp_congr (fun j hj => by rw [(fx j (hon_places hj)).2.1]) _
  rw [ez, cP] at p1; rw [ez, cQ] at p2
  refine ⟨?_, ?_, (kappa_congr fun j hj => join_fixed hk I₁ G1 (i := i) (by omega) j (hon_places hj)).symm,
    fun j hj => (fx' j (hon_places hj)).2.2, ?_, fun j hj => ⟨(fx j hj).1, (fx j hj).2.1⟩⟩
  · obtain ⟨vo, vn, a, b, c⟩ := p1
    exact ⟨vo, vn, a.congr fun j hj => by simp only [(fx j (hon_places hj)).1, (fx j (hon_places hj)).2.2],
      b.congr fun j hj => by rw [(fx j (hN j hj)).1], c⟩
  · obtain ⟨vo, vn, a, b, c⟩ := p2
    exact ⟨vo, vn, a.congr fun j hj => by simp only [(fx j (hon_places hj)).2.1, (fx j (hon_places hj)).2.2],
      b.congr fun j hj => by rw [(fx j (hN j hj)).2.1], c⟩
  · rw [← ez, e3, ← e1]
    have : 2 < (T.tr i').length := by rw [e1, List.length_append]; omega
    simp [this]

theorem core {D : Det RunIn RunOut} {l r : List RunIn} {x cs o f} (e : (mR R).path ω D .init = l ++ x :: r)
    (hp : (R.step ω ((mR R).after ω .init l) x).1 = .pass o cs f) : ∃ (t₁ : RunSt) (z : Vec),
    (let t := (mR R).after ω .init l
     R.kappa t = R.kappa t₁ ∧ (∀ j ∈ R.hon R.S, Par.keyAt t j = Par.keyAt t₁ j) ∧ (cs.getD 2 .nil).sum = z ∧
      ∀ j ∈ R.hon R.places, shP R ω (R.step ω t x).2 j = shP R ω t₁ j ∧ shQ R ω (R.step ω t x).2 j = shQ R ω t₁ j) ∧
    ∀ a b, (mR R).Hit (IsPass R) (mvC R a b ω) .init ((mR R).path (mvC R a b ω) D .init) →
      Pass R ptP XP' 2944 16 (shP R ω t₁) (fun j => (Par.keyAt t₁ j).p) z.p (coinOf R ptP XP' (shP R ω t₁) + a) ∧
      Pass R ptQ XQ' 1280 32 (shQ R ω t₁) (fun j => (Par.keyAt t₁ j).q) z.q (coinOf R ptQ XQ' (shQ R ω t₁) + b) := by
  have It := (after_inv (ω := ω) hk inv_init l).1
  obtain ⟨i', _, _, _, _, _, hl, _⟩ := pass_case hk hp
  obtain ⟨l₁, y, l₂, el, hn, hy⟩ := first_hit (mR R) ω (Listed R) (s := .init) (l := l)
    (fun ⟨_, _, c⟩ => nomatch c) (listed_of hR hk It (i := i') (by omega))
  obtain ⟨i, z, rfl, hi, h2, ht⟩ := listing hk hn hy
  have e₁ : (mR R).path ω D .init = l₁ ++ .reply i z :: (l₂ ++ x :: r) := by rw [e, el]; simp
  refine ⟨(mR R).after ω .init l₁, z.com.sum, (link hR hk e₁ e hn hi h2 ht hp).2.2, ?_⟩
  rintro a b ⟨l', x', r', e', o', cs', f', hp'⟩
  obtain ⟨⟨r₁, e₁'⟩, ea⟩ := (mR R).path_congr (ω' := mvC R a b ω) e₁ fun p q s ep => by
    have Ip := (after_inv (ω := ω) hk inv_init p).1
    refine step_C hR hk a b Ip q fun c => hn ?_
    rw [ep, Mach.after_append]; exact c.mono (after_inv hk (step_inv hk Ip q) s).2
  have := link hR hk e₁' e' (ea ▸ hn) hi (ea ▸ h2) (by rw [ea, step_tr2 (ω := ω) hk _ _ _ _ h2, ht]) hp'
  rw [ea] at this
  obtain ⟨p1, p2, _⟩ := this
  obtain ⟨s1, s2, s3, s4⟩ := sh_C (ω := ω) hR hk a b ((mR R).after ω .init l₁)
  have hh := (hon_len hR hk).1
  rw [coin_shift dimP (ptsP hR hk).ne ((ptsP hR hk).S.filter _) hh hR.S_cor
    fun j hj m hm => by rw [s1 j hj m (by omega), if_pos hm]] at p1
  rw [coin_shift dimQ (ptsQ hR hk).ne ((ptsQ hR hk).S.filter _) hh hR.S_cor
    fun j hj m hm => by rw [s2 j hj m (by omega), if_pos hm]] at p2
  exact ⟨p1.congr _ _ _ dimP (fun j hj m h1 h2 => by rw [s1 j hj m (by omega), if_neg (by omega)]; grind)
      fun j hj m hm => (s3 j hj m hm).symm,
    p2.congr _ _ _ dimQ (fun j hj m h1 h2 => by rw [s2 j hj m (by omega), if_neg (by omega)]; grind)
      fun j hj m hm => (s4 j hj m hm).symm⟩

end E2E.PR
