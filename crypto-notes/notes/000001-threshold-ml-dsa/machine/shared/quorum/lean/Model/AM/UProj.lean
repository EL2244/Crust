import Model.AM.UView
namespace E2E.AD.UB
open Lean.Grind MM Fields Classical
attribute [local irreducible] Par.send Par.out Par.test Par.conv

def frz (D C : Id → Bool) (ω : Om) (j : Id) (J : Join) : Join :=
  { J with known := ⟨fun l a b n => if D a || D b then (view C ω j J).s.p l a b n else J.known.p l a b n,
      fun l a b n => if D a || D b then (view C ω j J).s.q l a b n else J.known.q l a b n⟩ }
def pT (D : Id → Bool) (R : Par) (ω : Om) (t : RunSt) : RunSt := (projTo D (R, ω, t)).2.2
variable {D C : Id → Bool} {R : Par} {ω ω' : Om} {t : RunSt} {j : Id} {J : Join}
theorem proj_eq : projTo D (R, ω, t) = (withC R D, wipe D ω, pT D R ω t) := rfl
theorem pT_join (k : Id) : (pT D R ω t).join k = if D k then none else (t.join k).map (frz D R.C ω k) := rfl
theorem pT_tr (k : Id) : (pT D R ω t).tr k = if D k then [] else t.tr k := rfl
theorem pT_dead (k : Id) : (pT D R ω t).dead k = (!D k && t.dead k) := rfl
theorem pT_tags : (pT D R ω t).tags = t.tags.filter fun g => !D g.i := rfl
theorem other_or {a b : Id} (d : D (if a = j then b else a) = true) : (D a || D b) = true := by
  by_cases e : a = j
  · rw [if_pos e] at d; simp [d]
  · rw [if_neg e] at d; simp [d]
theorem view_frz (hs : Sub C D) (hj : D j = false) : view D (wipe D ω) j (frz D C ω j J) = view C ω j J :=
  view_over hs hj ω J _ (fun k hk => funext fun _ => by simp [altOf, hj, hk]) (fun _ _ _ _ _ d => if_pos (other_or d)) fun _ _ _ _ _ d => if_pos (other_or d)
theorem hon_pT : Hon (withC R D) (pT D R ω t) := fun k J e => by
  rw [pT_join] at e
  cases d : D k
  · exact d
  · rw [d] at e; cases e
theorem frz_agree (h : Agree D ω ω') : frz D C ω j J = frz D C ω' j J := by
  unfold frz
  congr 2 <;> funext l a b n <;> split
  · exact mix_agree (fun x hx => (h.1 x hx).1) ‹_›
  · rfl
  · exact mix_agree (fun x hx => (h.1 x hx).2) ‹_›
  · rfl

noncomputable def okFix (F : List Id) (y : Reply) : Reply :=
  { y with prv := { y.prv with ok := fun k => y.prv.ok k && !decide (k ∈ F) } }
theorem okFix_nil (y : Reply) : okFix [] y = y := by
  unfold okFix; simp
noncomputable def trTo (D : Id → Bool) (R : Par) (ω : Om) (t : RunSt) : RunIn → RunIn
  | .join j J => .join j (frz D R.C ω j J)
  | .reply j y => match t.join j with
    | some J => .reply j (okFix (R.falseTags t.tags J j (t.tr j) y) y)
    | none => .reply j y
  | .fin j => .fin j
  | .peek j J => .peek j (frz D R.C ω j J)
theorem trTo_agree (h : Agree D ω ω') (x : RunIn) : trTo D R ω t x = trTo D R ω' t x := by
  cases x <;> simp only [trTo, frz_agree h]

theorem false_proj (hs : Sub R.C D) (tags : List Tag) (J' : Join) (tr : List Reply) (y : Reply) (hl : J'.link = J.link)
    (F : List Id) (hF : F = R.falseTags tags J j tr y) :
    (withC R D).falseTags (tags.filter fun g => !D g.i) J' j tr (okFix F y) = F := by
  unfold Par.falseTags at hF ⊢
  rw [wc_lst]
  generalize R.lst tr.length = o at hF ⊢
  match o with
  | none => exact hF.symm
  | some ⟨none, _, _, _⟩ => exact hF.symm
  | some ⟨some nm, snd, rcv, _⟩ =>
    dsimp only at hF ⊢
    by_cases hr : j ∈ rcv
    · rw [if_pos hr] at hF ⊢
      refine Eq.trans (List.filter_congr fun k hk => decide_eq_decide.2 ?_) hF.symm
      have m : k ∈ F ↔ k ≠ j ∧ ¬ R.Valid tags J j tr y nm k := by rw [hF]; simp [hk]
      refine and_congr_right fun ne => not_congr ⟨fun v => ?_, fun v => ?_⟩
      · have a : (y.prv.ok k && !decide (k ∈ F)) = true := v.1
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at a
        exact byContradiction fun z => a.2 (m.2 ⟨ne, z⟩)
      · have a : k ∉ F := fun z => (m.1 z).2 v
        refine ⟨show (y.prv.ok k && !decide (k ∈ F)) = true by simp [v.1, a], ?_⟩
        cases d : D k
        · rcases v.2 with c | c
          · rw [hs k c] at d; cases d
          · exact .inr ⟨hl ▸ c.1, List.mem_filter.2 ⟨c.2, by simp [d]⟩⟩
        · exact .inl d
    · rw [if_neg hr] at hF ⊢; exact hF.symm

theorem upd_tr (hj : D j = false) (g : Id → List Reply) (l : List Reply) :
    upd (fun k => if D k then [] else g k) j l = fun k => if D k then [] else upd g j l k := by
  funext k; by_cases e : k = j <;> simp [upd, e, hj]
theorem drop_proj (hj : D j = false) :
    { pT D R ω t with dead := upd (pT D R ω t).dead j true } = pT D R ω { t with dead := upd t.dead j true } :=
  st_ext rfl rfl (by funext k; rw [pT_dead]; by_cases e : k = j <;> simp [upd, e, hj, pT_dead]) rfl
theorem emit_proj (hs : Sub R.C D) (hj : D j = false) (tr : List Reply) :
    (withC R D).emit (wipe D ω) (pT D R ω t) (frz D R.C ω j J) j tr = ((R.emit ω t J j tr).1, pT D R ω (R.emit ω t J j tr).2) := by
  unfold Par.emit; dsimp only
  rw [wc_C, view_frz hs hj, wc_out, wc_conv, wc_send, wc_newTags]
  by_cases c : tr.length = R.stop j ∧ R.keeps j
  · rw [if_pos (show tr.length = (withC R D).stop j ∧ (withC R D).keeps j from c), if_pos c]
    exact Prod.ext rfl (st_ext rfl (upd_tr hj _ _) rfl rfl)
  · rw [if_neg (show ¬ (tr.length = (withC R D).stop j ∧ (withC R D).keeps j) from c), if_neg c]
    refine Prod.ext rfl (st_ext rfl (upd_tr hj _ _) rfl ?_)
    show R.newTags J j tr _ ++ _ = List.filter _ (_ ++ _)
    rw [List.filter_append, List.filter_eq_self.2 fun g hg => by rw [(PE.newTags_spec hg).1, hj]; rfl]
    rfl
theorem step_reply (e : t.join j = some J) (y : Reply) : R.step ω t (.reply j y) =
    if t.dead j ∨ R.stop j ≤ (t.tr j).length then (.quiet, t)
    else if ¬ (R.Form j (t.tr j).length y ∧ R.Own ω J j (t.tr j) y) then (.quiet, { t with dead := upd t.dead j true })
    else match R.falseTags t.tags J j (t.tr j) y with
      | k :: _ => (if R.kind = .batch then .complaint k else .quiet, { t with dead := upd t.dead j true })
      | [] => if R.test ((t.tr j).map (·.com)) y.com then R.emit ω t J j (t.tr j ++ [y])
          else (.quiet, { t with dead := upd t.dead j true }) := by
  simp only [Par.step, e]
  cases R.falseTags t.tags J j (t.tr j) y <;> rfl
theorem form_fix (F : List Id) (n : Nat) (y : Reply) : (withC R D).Form j n (okFix F y) = R.Form j n y := by
  rw [wc_Form]; rfl

theorem step_proj (hs : Sub R.C D) (x : RunIn) (hj : D (Par.actor x) = false) :
    (withC R D).step (wipe D ω) (pT D R ω t) (trTo D R ω t x) = ((R.step ω t x).1, pT D R ω (R.step ω t x).2) := by
  cases x with
  | join j J =>
    have hj : D j = false := hj
    have n : ((pT D R ω t).join j).isNone = (t.join j).isNone := by rw [pT_join, hj]; simp
    simp only [trTo, Par.step]
    by_cases c : j ∈ R.places ∧ R.C j = false ∧ (t.join j).isNone
    · rw [if_pos c, if_pos (show j ∈ (withC R D).places ∧ (withC R D).C j = false ∧ _ from ⟨c.1, hj, n ▸ c.2.2⟩),
        ← emit_proj hs hj]
      congr 1
      exact st_ext (by funext k; rw [pT_join]; by_cases e : k = j <;> simp [upd, e, hj, pT_join]) rfl rfl rfl
    · rw [if_neg c, if_neg fun z => c ⟨z.1, hs.false hj, n ▸ z.2.2⟩]
  | peek j J =>
    have hj : D j = false := hj
    simp only [trTo, Par.step]
    by_cases c : j ∈ R.places ∧ R.C j = false
    · rw [if_pos c, if_pos (show j ∈ (withC R D).places ∧ (withC R D).C j = false from ⟨c.1, hj⟩), wc_C, view_frz hs hj, wc_send]
    · rw [if_neg c, if_neg fun z => c ⟨z.1, hs.false hj⟩]
  | fin j =>
    have hj : D j = false := hj
    have a := pT_join (D := D) (R := R) (ω := ω) (t := t) j
    have b := pT_tr (D := D) (R := R) (ω := ω) (t := t) j
    have d := pT_dead (D := D) (R := R) (ω := ω) (t := t) j
    rw [hj] at a b d
    cases e : t.join j with
    | none => rw [e] at a; simp only [trTo, Par.step, e, show (pT D R ω t).join j = none from a]
    | some J =>
      rw [e] at a
      simp only [trTo, Par.step, e, show (pT D R ω t).join j = some (frz D R.C ω j J) from a,
        show (pT D R ω t).tr j = t.tr j from b, show (pT D R ω t).dead j = t.dead j from d]
      by_cases c : R.kind = .batch ∧ ¬ t.dead j ∧ (t.tr j).length < R.k + 6
      · rw [if_pos c, if_pos (show (withC R D).kind = .batch ∧ ¬ t.dead j ∧ (t.tr j).length < (withC R D).k + 6 from c),
          wc_C, view_frz hs hj, drop_proj hj]
      · rw [if_neg c, if_neg (show ¬ ((withC R D).kind = .batch ∧ ¬ t.dead j ∧ (t.tr j).length < (withC R D).k + 6) from c)]
  | reply j y =>
    have hj : D j = false := hj
    have a := pT_join (D := D) (R := R) (ω := ω) (t := t) j
    have b := pT_tr (D := D) (R := R) (ω := ω) (t := t) j
    have d := pT_dead (D := D) (R := R) (ω := ω) (t := t) j
    rw [hj] at a b d
    replace b : (pT D R ω t).tr j = t.tr j := b
    replace d : (pT D R ω t).dead j = t.dead j := d
    cases e : t.join j with
    | none => rw [e] at a; simp only [trTo, Par.step, e, show (pT D R ω t).join j = none from a]
    | some J =>
      rw [e] at a
      replace a : (pT D R ω t).join j = some (frz D R.C ω j J) := a
      simp only [trTo, e]
      have fp : (withC R D).falseTags (pT D R ω t).tags (frz D R.C ω j J) j (t.tr j)
          (okFix (R.falseTags t.tags J j (t.tr j) y) y) = R.falseTags t.tags J j (t.tr j) y :=
        false_proj hs t.tags _ (t.tr j) y rfl _ rfl
      rw [step_reply a, step_reply e, drop_proj hj, b, d, fp, form_fix, wc_stop, wc_test, wc_kind]
      have own : ∀ F, (withC R D).Own (wipe D ω) (frz D R.C ω j J) j (t.tr j) (okFix F y) = R.Own ω J j (t.tr j) y := fun F => by
        unfold Par.Own; rw [wc_lst, wc_C, view_frz hs hj, wc_send]; rfl
      rw [own]
      split
      · rfl
      · split
        · rfl
        · cases R.falseTags t.tags J j (t.tr j) y with
          | cons k l => rfl
          | nil =>
            rw [okFix_nil]; dsimp only
            split
            · exact emit_proj hs hj _
            · rfl
theorem trTo_pass {x : RunIn} (p : PE.IsPass (R.step ω t x).1) : trTo D R ω t x = x := by
  have c := PE.step_case R ω t x
  generalize R.step ω t x = r at c p
  obtain ⟨o, cs, f, p⟩ := p
  cases c with
  | idle => cases p
  | join i J =>
    unfold Par.emit at p; dsimp only at p
    split at p
    · rename_i z; exfalso; have := z.1; unfold Par.stop at this; simp only [List.length_nil] at this
      repeat' split at this
      all_goals omega
    · cases p
  | drop i y o h => rcases h with rfl | ⟨_, rfl⟩ <;> cases p
  | take i y J e _ _ _ _ h => simp only [trTo, e, h, okFix_nil]
  | «show» => cases p
  | peek => cases p
theorem own_proj (x : RunIn) (hj : D (Par.actor x) = true) (ω' : Om) : pT D R ω (R.step ω' t x).2 = pT D R ω t := by
  have em : ∀ s J i tr, D i = true → pT D R ω (R.emit ω' s J i tr).2 = pT D R ω s := fun s J i tr hi => by
    refine st_ext (by funext k; rw [pT_join, pT_join, PE.emit_join]) ?_ (by funext k; rw [pT_dead, pT_dead, PE.emit_dead]) ?_
    · funext k; rw [pT_tr, pT_tr, PE.emit_tr]; by_cases e : k = i <;> simp [upd, e, hi]
    · rw [pT_tags, pT_tags]
      rcases PE.emit_tags (R := R) (ω := ω') s J i tr with e | e <;> rw [e]
      rw [List.filter_append, List.filter_eq_nil_iff.2 fun g hg => by rw [(PE.newTags_spec hg).1, hi]; decide]
      rfl
  have dr : ∀ i, D i = true → pT D R ω { t with dead := upd t.dead i true } = pT D R ω t := fun i hi =>
    st_ext rfl rfl (by funext k; rw [pT_dead, pT_dead]; by_cases e : k = i <;> simp [upd, e, hi]) rfl
  have c := PE.step_case R ω' t x
  generalize R.step ω' t x = r at c
  cases c with
  | idle => rfl
  | join i J =>
    have hj : D i = true := hj
    rw [em _ _ _ _ hj]
    exact st_ext (by funext k; rw [pT_join, pT_join]; by_cases e : k = i <;> simp [upd, e, hj]) rfl rfl rfl
  | drop i => exact dr i hj
  | take => exact em _ _ _ _ hj
  | «show» i => exact dr i hj
  | peek => rfl

end E2E.AD.UB
