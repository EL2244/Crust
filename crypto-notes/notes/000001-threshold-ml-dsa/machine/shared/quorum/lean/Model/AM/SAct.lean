import Model.AM.SBack
set_option linter.unusedSectionVars false
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.AD.UB
open E2E.PE (Inv Le mem_hon upd_eq emit_tr emit_join step_le take_prefix viewAt_eq)
theorem priv_split {R : Par} (h : R.Ok) (lt u) {j : Id} {J : Join} (lk : ∀ d ∈ R.hon R.S, d ≠ j → J.link d = true) :
    R.priv (view R.C (lt, u) j J) j = if R.kind = .batch then
      (R.priv (view R.C (fun _ => 0, u) j J) j).add ⟨privAt (rdS lt (.inl ())) (R.hon R.S) j, fun _ => 0⟩ else .zero := by
  have a : ∀ d ∈ R.S, d ≠ j → ∀ n, ((view R.C (lt, u) j J).s.p .late j d n = (view R.C (fun _ => 0, u) j J).s.p .late j d n +
      if R.C d then 0 else rdS lt (.inl ()) .late j d n) ∧ (view R.C (lt, u) j J).s.p .late d j n =
      (view R.C (fun _ => 0, u) j J).s.p .late d j n + if R.C d then 0 else rdS lt (.inl ()) .late d j n := fun d hd ne n => by
    cases c : R.C d
    · simp only [view, mix, c, ne, lk d (mem_hon.2 ⟨hd, c⟩) ne, rdS, ne_eq, _root_.not_true, false_and, and_false, if_true, if_false,
        Bool.false_eq_true, dite_eq_ite, ite_self]
      exact ⟨by grind, by grind⟩
    · simp only [view, mix, c, ne, ne_eq, _root_.not_true, false_and, and_false, if_true, if_false]
      exact ⟨by grind, by grind⟩
  split
  · rename_i b
    refine secx (fun n => ?_) fun n => (Semiring.add_zero _).symm
    simp only [Par.priv, b, if_true, Sec.add, privAt, keyAmong]
    generalize (Fin.ofNat 256 ((n - pd) % 8192 / 60) : Id) = d
    split
    · grind
    split
    · rw [Par.hon, lsum_filter, ← lsum_add]
      refine lsum_congr fun d hd => ?_
      by_cases e : d = j
      · subst e; simp only [Fin.lt_irrefl, if_false, ite_self]; grind
      · rw [(a d hd e _).1, (a d hd e _).2]; cases R.C d <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] <;>
          (repeat' split) <;> grind
    split
    · rename_i c
      simp only [rowAt, (a d c.2.1 c.2.2 _).1, (a d c.2.1 c.2.2 _).2, mem_hon, c, true_and, ne_eq, not_false_eq_true, and_true]
      cases R.C d <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] <;> (repeat' split) <;> grind
    · rename_i c
      rw [if_neg fun z => c ⟨z.1, (mem_hon.1 z.2.1).1, z.2.2⟩]; grind
  · rename_i b; simp only [Par.priv, b, if_false]; rfl
attribute [local irreducible] Par.send Par.conv view Par.test Par.Form Par.task Par.out Par.falseTags secOf FitS Par.outAt Par.priv
variable {R : Par} {ω v : Om} {t t₁ : RunSt} {x : FixS} {i0 : Id}

theorem stop_facts (h : R.Ok) (k : R.kind ≠ .reshare) (i : Id) : R.stop i ≤ R.k + 7 ∧ (¬ R.keeps i → R.stop i ≤ R.k + 6) := by
  by_cases p : R.pk
  · rw [PP.k_eq p, PP.keeps_iff p]
    by_cases s : i ∈ R.S
    · rw [PP.stop_S p s]; exact ⟨by omega, fun n => absurd s n⟩
    · rw [PP.stop_N p s]; exact ⟨by omega, fun _ => by omega⟩
  · have : PE.Plain R := .of_ok h p
    rw [PE.stop_eq k]; exact ⟨by omega, fun n => absurd ((PE.keeps_plain R _).2 (.inl k)) n⟩
theorem sec_of_fit (h : R.Ok) {o : Id → Sec} {a : Sec} (f : FitS R.f (R.hon R.S) o a) : secOf (R.hon R.S) o = a := by
  unfold FitS at f; unfold secOf
  exact secx (fun n => ((f.1 n).eq_interp (honS_facts h big_P).1 (honS_facts h big_P).2).symm)
    fun n => ((f.2 n).eq_interp (honS_facts h big_q).1 (honS_facts h big_q).2).symm
def Cmp (R : Par) (t₁ u : RunSt) : Prop := ∀ j J, u.join j = some J → t₁.join j = some J ∧ j ∈ R.hon R.places ∧
  ∀ r, r ≤ R.k + 6 → r ≤ (u.tr j).length → (u.tr j).take r = (t₁.tr j).take r
structure Same (R : Par) (t : RunSt) (ω v : Om) : Prop where
  send : ∀ j ∈ R.hon R.places, ∀ r, r ≤ R.k + 6 →
    R.send (R.viewAt v t j) .nil j ((t.tr j).take r) = R.send (R.viewAt ω t j) .nil j ((t.tr j).take r)
  peek : ∀ j ∈ R.hon R.places, ∀ J, R.send (view R.C v j J) .nil j [] = R.send (view R.C ω j J) .nil j []
theorem Link.same (L : Link R t ω v x i0) : Same R t ω v := ⟨L.send, L.peek⟩
variable (h : R.Ok) (k : R.kind ≠ .reshare) (s : StructKB R t₁ x.cs) (L : Same R t₁ ω v)
include h k s
theorem cmp_of {u : RunSt} (hu : Inv R ω u) (le : Le u t₁ ∨ Le t₁ u) : Cmp R t₁ u := fun j J e => by
  have hj : j ∈ R.hon R.places := mem_hon.2 (hu.hon j J e)
  rcases le with le | le
  · exact ⟨le.join j J e, hj, fun r _ b => (take_prefix (le.tr j) b).symm⟩
  · have f := (s.facts h k).2 j hj
    obtain ⟨J', z⟩ := Option.isSome_iff_exists.1 f.1
    have := le.join j J' z; rw [e] at this; cases this
    exact ⟨z, hj, fun r a _ => take_prefix (le.tr j) (by omega)⟩
theorem link_le {u : RunSt} (le : Le t₁ u) : Link R t₁ ω v x i0 ↔ Link R u ω v x i0 := by
  have a := fun w j hj => s.alike h k le w (j := j) hj
  have SP : ∀ {j}, j ∈ R.hon R.S → j ∈ R.hon R.places := fun z => FB.hon_mono (FB.S_places R) z
  have b : ∀ j ∈ R.hon R.places, ∀ r, r ≤ R.k + 6 → (u.tr j).take r = (t₁.tr j).take r := fun j hj r hr =>
    take_prefix (le.tr j) (by have := ((s.facts h k).2 j hj).2.2; omega)
  have f : ∀ j ∈ R.hon R.S, ∀ y, firstOf R v u i0 y j = firstOf R v t₁ i0 y j := fun j hj y => by
    unfold firstOf; rw [(a v j (SP hj)).1, (a v j (SP hj)).outAt]
  exact ⟨fun L => ⟨fun j hj r hr => by rw [(a v j hj).1, (a ω j hj).1, b j hj r hr]; exact L.send j hj r hr, L.peek,
      fun j hj => by rw [(a v j (SP hj)).outAt, (a ω j (SP hj)).outAt]; exact L.out j hj,
      fun j hj => by rw [(a _ j (SP hj)).1, (a ω j (SP hj)).1]; exact L.priv j hj,
      fun j hj => by rw [f j hj, (a ω j (SP hj)).1, (a ω j (SP hj)).outAt]; exact L.first j hj⟩,
    fun L => ⟨fun j hj r hr => by rw [← (a v j hj).1, ← (a ω j hj).1, ← b j hj r hr]; exact L.send j hj r hr, L.peek,
      fun j hj => by rw [← (a v j (SP hj)).outAt, ← (a ω j (SP hj)).outAt]; exact L.out j hj,
      fun j hj => by rw [← (a _ j (SP hj)).1, ← (a ω j (SP hj)).1]; exact L.priv j hj,
      fun j hj => by rw [← f j hj, ← (a ω j (SP hj)).1, ← (a ω j (SP hj)).outAt]; exact L.first j hj⟩⟩
omit k s in
theorem data_tab {u : RunSt} {v' cs a xk yk w} (al : ∀ j ∈ R.hon R.S, FB.Alike R v t₁ v' u j) (D : Data R v' u cs a xk yk w) :
    Data R v t₁ cs a xk yk w := by
  have H : ∀ j ∈ R.H0, j ∈ R.hon R.S := fun j hj => FB.hon_mono (FB.D_subS R) (List.mem_of_mem_take hj)
  have ft := D.fit
  unfold FitS at ft
  refine ⟨by unfold FitS; exact ⟨fun n => (ft.1 n).congr fun j hj => by rw [(al j hj).outAt], fun n => (ft.2 n).congr fun j hj => by
    rw [(al j hj).outAt]⟩, Eq.trans ?_ D.xk, Eq.trans ?_ D.yk, fun kg => by rw [← (al _ (PE.i0_mem h)).1]; exact D.wide kg⟩
  all_goals
    funext n
    first | unfold xkOf | unfold ykOf
    exact ite_congr rfl (fun _ => congrArg _ (lsum_congr fun j hj => by rw [(al j (H j hj)).1, (al j (H j hj)).xsh])) fun _ => rfl
theorem data_le {u : RunSt} (le : Le t₁ u) {a xk yk w} : Data R v t₁ x.cs a xk yk w ↔ Data R v u x.cs a xk yk w :=
  have al := fun j (hj : j ∈ R.hon R.S) => s.alike h k le v (j := j) (FB.hon_mono (FB.S_places R) hj)
  ⟨data_tab h fun j hj => (al j hj).symm, data_tab h al⟩
include L
theorem send_link {u : RunSt} (c : Cmp R t₁ u) {i J} (e : u.join i = some J) {tr : List Reply} (p : tr <+: u.tr i) (l : tr.length ≤ R.k + 6) :
    R.send (view R.C v i J) J.key i tr = R.send (view R.C ω i J) J.key i tr := by
  obtain ⟨a1, a2, a3⟩ := c i J e
  have := L.send i a2 tr.length l
  rw [← a3 _ l p.length_le, take_prefix p (Nat.le_refl _), List.take_length, viewAt_eq a1, viewAt_eq a1] at this
  rw [send_key k _ _ .nil, send_key k _ J.key .nil, this]
theorem emit_link {u : RunSt} (c : Cmp R t₁ u) (z : RunSt) {i J} (e : u.join i = some J) {tr : List Reply} (p : tr <+: u.tr i)
    (l : tr.length ≤ R.stop i) : R.emit v z J i tr = R.emit ω z J i tr ∨ ∃ o f o' f' cs, (R.emit ω z J i tr).1 = .pass o cs f ∧
      (R.emit v z J i tr).1 = .pass o' cs f' ∧ (R.emit v z J i tr).2 = (R.emit ω z J i tr).2 := by
  unfold Par.emit
  by_cases w : tr.length = R.stop i ∧ R.keeps i
  · simp only [w, and_self, if_true]; exact .inr ⟨_, _, _, _, _, rfl, rfl, trivial⟩
  · have f := stop_facts h k i
    have : tr.length ≤ R.k + 6 := by
      by_cases kp : R.keeps i
      · have : tr.length ≠ R.stop i := fun y => w ⟨y, kp⟩
        omega
      · have := f.2 kp; omega
    simp only [w, if_false, send_link h k s L c e p this]; exact .inl trivial
theorem step_link (hi : Inv R ω t) (y : RunIn) (le : Le (R.step ω t y).2 t₁ ∨ Le t₁ t) :
    R.step v t y = R.step ω t y ∨ ∃ o f o' f' cs, (R.step ω t y).1 = .pass o cs f ∧
      (R.step v t y).1 = .pass o' cs f' ∧ (R.step v t y).2 = (R.step ω t y).2 := by
  have l1 := step_le hi ω y
  have c : Cmp R t₁ (R.step ω t y).2 := cmp_of h k s (hi.step y) (le.imp id fun z => z.trans l1)
  have nd : ∀ u, (R.step ω t y).1 ≠ .disclose u := by
    have s' := s; unfold StructKB at s'
    by_cases p : R.pk
    · rw [if_pos p] at s'; exact PP.no_disclose p hi s' le
    · rw [if_neg p] at s'; have : PE.Plain R := .of_ok h p
      exact PE.no_disclose h k hi s' le
  cases y with
  | peek i J =>
    simp only [Par.step]; split
    · rename_i z; rw [L.peek i (mem_hon.2 z) J]; exact .inl rfl
    · exact .inl rfl
  | join i J =>
    simp only [Par.step] at c ⊢; split
    · rename_i z; rw [if_pos z] at c
      exact emit_link h k s L c _ (by rw [emit_join]; exact upd_eq _ _ _) List.nil_prefix (Nat.zero_le _)
    · exact .inl rfl
  | fin i =>
    simp only [Par.step] at nd ⊢; split
    · exact .inl rfl
    · rename_i J z; simp only [z] at nd
      split
      · rename_i w; rw [if_pos w] at nd; exact absurd rfl (nd _)
      · exact .inl rfl
  | reply i y =>
    have jn := l1.join i; have tp := l1.tr i
    simp only [Par.step] at c jn tp ⊢; split
    · exact .inl rfl
    · rename_i J z; simp only [z] at c jn tp
      split
      · exact .inl rfl
      · rename_i w; simp only [w, if_false] at c jn tp
        have l : (t.tr i).length ≤ R.k + 6 := by have := (stop_facts h k i).1; omega
        have o : R.Own v J i (t.tr i) y = R.Own ω J i (t.tr i) y := by
          unfold Par.Own; rw [send_link h k s L c (jn J rfl) tp l]
        rw [o]
        split
        · exact .inl rfl
        · rename_i w2; simp only [w2, if_false] at c
          split
          · exact .inl rfl
          · rename_i w3; simp only [w3] at c
            split
            · rename_i w4; simp only [w4, if_true] at c
              exact emit_link h k s L c _ (by rw [emit_join]; exact z) (by rw [emit_tr, upd_eq]; exact List.prefix_rfl)
                (by simp; omega)
            · exact .inl rfl
attribute [local irreducible] Par.step
omit L in
theorem kept_holds (hi : Inv R ω t₁) (L : Link R t₁ ω v x R.i0) : Holds R t₁ ω x.cs (kept R v t₁ x) := fun j hj =>
  ⟨by
    rw [← L.out j hj]
    exact secx (fun n => by simp only [kept, extS, Sec.add, interp_pt (honS_facts h big_P).1 _ hj])
      fun n => by simp only [kept, extS, Sec.add, interp_pt (honS_facts h big_q).1 _ hj], by
    have f := (s.facts h k).2
    have jP := FB.hon_mono (FB.S_places R) hj
    obtain ⟨J, e⟩ := Option.isSome_iff_exists.1 (f j jP).1
    rw [← L.priv j hj, kept, viewAt_eq e]
    simp only [viewAt_eq e]
    exact (priv_split h x.lt v.2 fun d hd ne => (FB.links_two h hi (mem_hon.1 jP).1 (fun _ => (mem_hon.1 hj).1)
      (by have := (f j jP).2.2; omega) (FB.hon_mono (FB.S_places R) hd) ne e).1).symm, L.first j hj⟩
theorem pass_link {g : Kept} (H : Holds R t₁ ω x.cs g) (hi : Inv R ω t) {y : RunIn} (le : Le (R.step ω t y).2 t₁ ∨ Le t₁ t)
    (le' : Le t₁ (R.step ω t y).2) (p : PE.IsPass (R.step ω t y).1) :
    ∃ o cs f, R.step v t y = (.pass o cs f, (R.step ω t y).2) ∧ cs.take (R.k + 6) = x.cs ∧
      g.pass (Par.actor y) cs = (R.step ω t y).1 ∧ Joined R (R.step ω t y).2 ∧ Par.actor y ∈ R.hon R.S := by
  obtain ⟨o, cs, f, e⟩ := p
  have q : ∃ o' f', (R.step v t y).1 = .pass o' cs f' ∧ (R.step v t y).2 = (R.step ω t y).2 := by
    rcases step_link h k s L hi y le with z | ⟨o1, f1, o', f', cs', z1, z2, z3⟩
    · exact ⟨o, f, by rw [z, e], by rw [z]⟩
    · rw [e] at z1; cases z1; exact ⟨o', f', z2, z3⟩
  obtain ⟨o', f', e', e2⟩ := q
  obtain ⟨s2, iS⟩ := FB.first_passKB h k hi e
  have iP := FB.hon_mono (FB.S_places R) iS
  have c : cs.take (R.k + 6) = x.cs := (((s2.facts h k).2 _ iP).2.1).symm.trans (((s.le le').facts h k).2 _ iP).2.1
  obtain ⟨i, _, _, rfl, _, _, _, _, a5, a6⟩ := FB.pass_shapeKB h k e
  have al := s.alike h k le' ω iP
  refine ⟨o', cs, f', Prod.ext e' e2, c, ?_, fun j hj => ((s2.facts h k).2 j hj).1, iS⟩
  simp only [Par.actor] at iS al ⊢
  rw [e, a6, a5, c, al.1, al.outAt, Kept.pass, (H i iS).1, (H i iS).2.1, (H i iS).2.2]
omit h k s L in
theorem act_plain {fx} {y : RunIn} (p : ¬ PE.IsPass (R.step v t y).1) (new) :
    actS (R, v, t, fx) y new = some ((R.step v t y).1, R, v, (R.step v t y).2, fx) := by
  simp only [actS]
  generalize R.step v t y = r at p
  obtain ⟨o, u⟩ := r
  cases o <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ p
omit h k s L in
theorem hopAct : StAct := fun R t t₁ ω v x y h k hi s le L g new H => by
  by_cases p : PE.IsPass (R.step ω t y).1
  · obtain ⟨o, cs, f, q1, q2, q3, q4⟩ := pass_link h k s L.same H hi (.inr le) (le.trans (step_le hi _ _)) p
    simp only [actS, q1]
    rw [if_pos ⟨q4, q2⟩, q3]
  · rcases step_link h k s L.same hi y (.inr le) with q | ⟨_, _, _, _, _, q, _⟩
    · rw [act_plain (q ▸ p), q]
    · exact absurd ⟨_, _, _, q⟩ p
omit h k s L in
theorem pT_agree {C : Id → Bool} (a : Agree C v ω) : pT C R v t = pT C R ω t :=
  st_ext (funext fun j => by rw [pT_join, pT_join, show frz C R.C v j = frz C R.C ω j from funext fun _ => frz_agree a]) rfl rfl rfl
omit h k s L in
theorem hopEarly : StEarly := fun R C t t₁ ω v x y h hs k hi s le a L p => by
  cases c : C (Par.actor y)
  case true => exact step_view y fun J => a.vw R.C c J
  have jn : ∀ j ∈ (withC R C).hon (withC R C).places, (t₁.join j).isSome := fun j hj => ((s.facts h k).2 j hj).1
  have sω := seen_proj (R := withC R C) (D := C) (ω := ω) (fun _ z => z) jn
  have sv := seen_proj (R := withC R C) (D := C) (ω := v) (fun _ z => z) jn
  rw [pT_agree a] at sv
  have e1 := step_proj (ω := ω) (t := t) hs y c
  have e2 := step_proj (ω := v) (t := t) hs y c
  rw [pT_agree a, trTo_agree a] at e2
  have S : Same (withC R C) (pT C (withC R C) ω t₁) (wipe C ω) (wipe C v) := ⟨fun j hj r hr => by
      have m := mem_hon.1 hj
      have a1 : (withC R C).viewAt (wipe C v) _ j = _ := (sv j m.1 m.2).1
      have a2 : (withC R C).viewAt (wipe C ω) _ j = _ := (sω j m.1 m.2).1
      rw [a1, a2, (sω j m.1 m.2).2.1]; exact L.send j hj r hr,
    fun j hj J => by
      have m : C j = false := (mem_hon.1 hj).2
      rw [wc_C, UB.view_wipe m, UB.view_wipe m]; exact L.peek j hj J⟩
  have o : (R.step v t y).1 = (R.step ω t y).1 := by
    rcases step_link (x := x) h k (struct_up (R := withC R C) (fun _ z => z) sω s) S (inv_projTo (s := (R, ω, t)) hi hs)
      (trTo C R ω t y) (.inl (by have : ((withC R C).step (wipe C ω) (pT C R ω t) (trTo C R ω t y)).2 = _ := congrArg Prod.snd e1
                                 exact this ▸ le)) with q | ⟨_, _, _, _, _, q, _⟩
    · exact (Prod.mk.inj (e2.symm.trans (q.trans e1))).1
    · exact absurd ⟨_, _, _, (congrArg Prod.fst e1).symm.trans q⟩ p
  exact Prod.ext o (by rw [hopAdv, hopAdv, o])

end E2E.AD
