import Model.AM.View
import Model.AM.Guard
namespace E2E.AD
open Lean.Grind MM Fields Classical
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.out Par.conv Par.test Par.Form view
  Par.sendKB Par.sendP Par.dealMsg

theorem stop_pos (R : Par) (i : Id) : 4 ≤ R.stop i := by
  unfold Par.stop; repeat' split
  all_goals omega
theorem hopAdv : StmtAdv := fun R ω t x => by
  cases x with
  | join i J =>
    simp only [Par.step]; split
    · unfold Par.emit; rw [if_neg (fun z => by have := stop_pos R i; have := z.1; simp at this; omega)]; rfl
    · rfl
  | peek i J => simp only [Par.step]; split <;> rfl
  | fin i =>
    simp only [Par.step]; split
    · rfl
    · split <;> rfl
  | reply i y =>
    simp only [Par.step]; split
    · rename_i e; simp only [adv, e]
    · rename_i J e
      split
      · rename_i c; simp only [adv, e, if_pos c]
      · rename_i c
        split
        · simp only [adv, e, if_neg c]
        · split
          · split <;> simp only [adv, e, if_neg c]
          · split
            · unfold Par.emit; split <;> simp only [adv, e]
            · simp only [adv, e, if_neg c]

theorem send_key {R : Par} (k : R.kind ≠ .reshare) (v : View) (a b : Vec) (i tr) : R.send v a i tr = R.send v b i tr := by
  unfold Par.send; rw [if_neg k, if_neg k]
theorem send_key' {R : Par} (v : View) (a b : Vec) {i : Id} {tr : List Reply} (h : i ∉ R.S ∨ (tr.length ≠ 2 ∧ tr.length ≠ 4)) :
    R.send v a i tr = R.send v b i tr := by
  unfold Par.send; split
  · unfold Par.sendR
    rcases h with h | h
    · simp only [h, if_false, not_false_eq_true, if_true]
    · simp only [h.1, h.2, if_false]
  · rfl
theorem send_key_nil (R : Par) (v : View) (a b : Vec) (i : Id) : R.send v a i [] = R.send v b i [] := send_key' v a b (.inr (by simp))

theorem step_out_congr {R : Par} {C' : Id → Bool} {ω ω' : Om} {t t' : RunSt} {j : Id} {J J' : Join} {y y' : Reply}
    (e : t.join j = some J) (e' : t'.join j = some J') (hv : view C' ω' j J' = view R.C ω j J)
    (hs : ∀ v tr, R.send v J'.key j tr = R.send v J.key j tr) (ht : t'.tr j = t.tr j) (hd : t'.dead j = t.dead j)
    (hc : y'.com = y.com) (hf : R.Form j (t.tr j).length y' ↔ R.Form j (t.tr j).length y)
    (hg : (withC R C').falseTags t'.tags J' j (t.tr j) y' = R.falseTags t.tags J j (t.tr j) y)
    (hy : R.falseTags t.tags J j (t.tr j) y = [] → y' = y) :
    ((withC R C').step ω' t' (.reply j y')).1 = (R.step ω t (.reply j y)).1 := by
  have own : (withC R C').Own ω' J' j (t.tr j) y' ↔ R.Own ω J j (t.tr j) y := by
    unfold Par.Own; rw [wc_lst, wc_send, wc_C, hv, hs, hc]
  simp only [Par.step, e, e', ht, hd, wc_stop, wc_Form, own, hf, hg, wc_test, wc_kind, hc]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rename_i z
    rw [hy z]
    split
    · unfold Par.emit; simp only [wc_stop, wc_keeps, wc_C, hv, wc_out, wc_conv, wc_send, hs]; split <;> rfl
    · rfl
theorem join_out_congr {R : Par} {C' : Id → Bool} {ω ω' : Om} {t t' : RunSt} {j : Id} {J J' : Join}
    (e : (t'.join j).isNone = (t.join j).isNone) (hc : C' j = R.C j) (hv : R.C j = false → view C' ω' j J' = view R.C ω j J) :
    ((withC R C').step ω' t' (.join j J')).1 = (R.step ω t (.join j J)).1 := by
  simp only [Par.step, wc_places, wc_C, e, hc]
  split
  · rename_i z
    unfold Par.emit; simp only [wc_stop, wc_keeps, wc_C, hv z.2.1, wc_out, wc_conv, wc_send, send_key_nil R _ J'.key J.key]
    split <;> rfl
  · rfl
theorem fin_out_congr {R : Par} {C' : Id → Bool} {ω ω' : Om} {t t' : RunSt} {j : Id} {J J' : Join}
    (e : t.join j = some J) (e' : t'.join j = some J') (hv : view C' ω' j J' = view R.C ω j J) (ht : t'.tr j = t.tr j)
    (hd : t'.dead j = t.dead j) : ((withC R C').step ω' t' (.fin j)).1 = (R.step ω t (.fin j)).1 := by
  simp only [Par.step, e, e', ht, hd, wc_kind, wc_k, wc_C, hv]
  split <;> rfl
theorem peek_out_congr {R : Par} {C' : Id → Bool} {ω ω' : Om} {t t' : RunSt} {j : Id} {J J' : Join}
    (hc : C' j = R.C j) (hv : R.C j = false → view C' ω' j J' = view R.C ω j J) :
    ((withC R C').step ω' t' (.peek j J')).1 = (R.step ω t (.peek j J)).1 := by
  simp only [Par.step, wc_places, wc_C, hc]
  split
  · rename_i z; simp only [hv z.2, wc_send]
  · rfl
theorem reply_none {R : Par} {ω : Om} {t : RunSt} {j : Id} (e : t.join j = none) (y) : R.step ω t (.reply j y) = (.quiet, t) := by
  simp only [Par.step, e]
theorem fin_none {R : Par} {ω : Om} {t : RunSt} {j : Id} (e : t.join j = none) : R.step ω t (.fin j) = (.quiet, t) := by
  simp only [Par.step, e]
theorem hon_adv {R : Par} {ω : Om} {t : RunSt} (h : Hon R t) (x : RunIn) : Hon R (R.step ω t x).2 := by
  have c := PE.step_case R ω t x
  generalize R.step ω t x = r at c
  cases c with
  | join i J _ b => intro j J' e; rw [PE.emit_join] at e; dsimp only at e; unfold upd at e; split at e
                    · rename_i z; rw [z]; exact b
                    · exact h j J' e
  | take => intro j J' e; rw [PE.emit_join] at e; exact h j J' e
  | _ => exact h
theorem step_of_wipe_eq {R : Par} {ω ω' : Om} (e : wipe R.C ω' = wipe R.C ω) {t : RunSt} (h : Hon R t) (x : RunIn) :
    R.step ω' t x = R.step ω t x := by
  have o : (R.step ω' t x).1 = (R.step ω t x).1 := by
    cases x with
    | join j J => exact join_out_congr (C' := R.C) rfl rfl fun c => view_of_wipe_eq e J c
    | peek j J => exact peek_out_congr (C' := R.C) rfl fun c => view_of_wipe_eq e J c
    | reply j y =>
      cases z : t.join j with
      | none => rw [reply_none z, reply_none z]
      | some J => exact step_out_congr (C' := R.C) z z (view_of_wipe_eq e J (h j J z)) (fun _ _ => rfl) rfl rfl rfl .rfl rfl fun _ => rfl
    | fin j =>
      cases z : t.join j with
      | none => rw [fin_none z, fin_none z]
      | some J => exact fin_out_congr (C' := R.C) z z (view_of_wipe_eq e J (h j J z)) rfl rfl
  exact Prod.ext o (by rw [hopAdv, hopAdv, o])
theorem step_wipe {R : Par} (ω : Om) {t : RunSt} (h : Hon R t) (x : RunIn) : R.step (wipe R.C ω) t x = R.step ω t x :=
  step_of_wipe_eq (wipe_idem _ _) h x
def blankT (t : RunSt) : RunSt := Par.rekey t fun _ => .nil
def blankIn : RunIn → RunIn | .join j J => .join j { J with key := .nil } | x => x
theorem rekey_join (t : RunSt) (g : Id → Vec) (j : Id) : (Par.rekey t g).join j = (t.join j).map fun J => { J with key := g j } := rfl
theorem blankT_rekey (t : RunSt) (g : Id → Vec) : blankT (Par.rekey t g) = blankT t := by
  unfold blankT Par.rekey; congr 1; funext j; dsimp only; cases t.join j <;> rfl
theorem falseTags_key (R : Par) (tags) (J : Join) (k : Vec) (j tr y) :
    R.falseTags tags { J with key := k } j tr y = R.falseTags tags J j tr y := rfl
theorem blankT_adv (R : Par) (t : RunSt) (x : RunIn) (o : RunOut) : blankT (adv R t x o) = adv R (blankT t) (blankIn x) o := by
  cases x with
  | join j J =>
    cases o <;> try rfl
    simp only [adv, blankIn, blankT, Par.rekey]; congr 1; funext k; unfold upd; split <;> rfl
  | fin j => cases o <;> rfl
  | peek j J => cases o <;> rfl
  | reply j y =>
    cases z : t.join j with
    | none => have : (blankT t).join j = none := by rw [blankT, rekey_join, z]; rfl
              simp only [adv, blankIn, z, this]
    | some J =>
      have : (blankT t).join j = some { J with key := .nil } := by rw [blankT, rekey_join, z]; rfl
      have d : (blankT t).dead = t.dead := rfl
      have r : (blankT t).tr = t.tr := rfl
      cases o <;> simp only [adv, blankIn, z, this, d, r] <;> first | rfl | (split <;> rfl)
theorem step_blank {R : Par} (ω : Om) {t t' : RunSt} {x x' : RunIn} (e : blankT t' = blankT t) (ex : blankIn x' = blankIn x)
    (hk : R.kind ≠ .reshare ∨ Par.actor x ∉ R.S ∨ (t'.join (Par.actor x)).map Join.key = (t.join (Par.actor x)).map Join.key) :
    (R.step ω t' x').1 = (R.step ω t x).1 ∧ blankT (R.step ω t' x').2 = blankT (R.step ω t x).2 := by
  have j0 : ∀ j, (t'.join j).map (fun J => ({ J with key := .nil } : Join)) = (t.join j).map fun J => { J with key := .nil } :=
    fun j => congrFun (congrArg RunSt.join e) j
  have tr : t'.tr = t.tr := (congrArg RunSt.tr e :)
  have dd : t'.dead = t.dead := (congrArg RunSt.dead e :)
  have tg : t'.tags = t.tags := (congrArg RunSt.tags e :)
  have o : (R.step ω t' x').1 = (R.step ω t x).1 := by
    cases x <;> cases x' <;> simp only [blankIn, reduceCtorEq, RunIn.join.injEq, RunIn.reply.injEq, RunIn.fin.injEq, RunIn.peek.injEq] at ex
    · rename_i j J j' J'
      obtain ⟨rfl, e2⟩ := ex
      refine join_out_congr (C' := R.C) ?_ rfl fun _ => ?_
      · have := j0 j'; cases a : t'.join j' <;> cases b : t.join j' <;> simp_all
      · rw [← view_key _ _ _ J' .nil, ← view_key _ _ _ J .nil, e2]
    · rename_i j y j' y'
      obtain ⟨rfl, rfl⟩ := ex
      have := j0 j'
      cases a : t'.join j' <;> cases b : t.join j' <;> simp only [a, b, Option.map_none, Option.map_some, reduceCtorEq] at this
      · rw [reply_none a, reply_none b]
      · rename_i J' J
        have eJ := Option.some.inj this
        refine step_out_congr (C' := R.C) b a ?_ (fun v l => ?_) (by rw [tr]) (by rw [dd]) rfl .rfl ?_ fun _ => rfl
        · rw [← view_key _ _ _ J' .nil, ← view_key _ _ _ J .nil, eJ]
        · rcases hk with hk | hk | hk
          · exact send_key hk _ _ _ _ _
          · exact send_key' _ _ _ (.inl hk)
          · simp only [Par.actor, a, b, Option.map_some, Option.some.injEq] at hk; rw [hk]
        · show R.falseTags _ _ _ _ _ = _
          rw [tg, ← falseTags_key R _ J' .nil, ← falseTags_key R _ J .nil, eJ]
    · rename_i j j'
      subst ex
      have := j0 j'
      cases a : t'.join j' <;> cases b : t.join j' <;> simp only [a, b, Option.map_none, Option.map_some, reduceCtorEq] at this
      · rw [fin_none a, fin_none b]
      · rename_i J' J
        have eJ := Option.some.inj this
        exact fin_out_congr (C' := R.C) b a (by rw [← view_key _ _ _ J' .nil, ← view_key _ _ _ J .nil, eJ]) (by rw [tr]) (by rw [dd])
    · obtain ⟨rfl, rfl⟩ := ex
      exact peek_out_congr (C' := R.C) rfl fun _ => rfl
  exact ⟨o, by rw [hopAdv, hopAdv, blankT_adv, blankT_adv, o, e, ex]⟩

end E2E.AD
