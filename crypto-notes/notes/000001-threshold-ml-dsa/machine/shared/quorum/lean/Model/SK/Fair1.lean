import Model.RO.Stmt2
import Model.SK.Shape
namespace E2E.SK.F
open MM Classical Skel Skel.Dist Skel.Prog E2E.RO
variable {K : Kem1} {α β : Type} {cd : Codec} {U : Setup} {m : Prop} {md : Bool}

def All {Q A : Type} (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, All p (k a)
  | .coin _ k => ∀ b, All p (k b)
theorem All.fail {Q A : Type} (p : α → Prop) : All p (Prog.fail : Prog Q A α) := fun b => b.elim
theorem All.E_le {Q A σ : Type} {p : α → Prop} {T : Prog Q A α} (hT : All p T) (st : Step σ Q A) (s : σ) {g g' : α × σ → Rat}
    (h : ∀ x t, p x → g (x, t) ≤ g' (x, t)) : (T.run st s).E g ≤ (T.run st s).E g' := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact h x s hT
  | ask q k ih => simp only [run, E_bind]; exact E_mono _ fun r => ih r.1 (hT r.1) r.2
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ fun b => ih b (hT b) s

abbrev BH (K : Kem1) := List (BQ K × BA K)
def Ans (h : BH K) : BA K → Prop
  | .h n => n = (makers h).length
  | .ct _ n => n = (makers h).length
  | _ => True
def TidyQ (U : Setup) : BQ K → Prop
  | .enc _ tk _ j p => (U.par tk.1).C j = false ∧ p = partyAt tk.1 j
  | .encTo _ tk _ j _ => (U.par tk.1).C j = true
  | _ => True
def Loc (cd : Codec) (U : Setup) (h : BH K) : BQ K → Prop
  | .enc sv tk i j p => kindAt h sv = some .sv ∧ TidyQ U (K := K) (.enc sv tk i j p)
  | .encTo sv tk i j e => kindAt h sv = some .sv ∧ K.ok e = true ∧ TidyQ U (.encTo sv tk i j e)
  | q => Fair cd h q
def gc (md : Bool) (q : BQ K) : Nat := if md then q.isCall else q.isOwn
theorem gc_le (q : BQ K) : gc md q ≤ q.isCall := by
  cases md
  · cases q <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  · exact Nat.le_refl _
def FB (cd : Codec) (U : Setup) (m : Prop) (md : Bool) (post : BH K → α → Prop) : BP K α → BH K → Nat → Nat → Nat → Prop
  | .ret x, h, _, _, _ => post h x
  | .ask q k, h, e, c, g => (m → Loc cd U h q) ∧ (¬ m → q.isDec ≤ e ∧ q.isCheck ≤ c ∧ gc md q ≤ g) ∧
      ∀ a, (m → Ans h a) → FB cd U m md post (k a) ((q, a) :: h) (e - q.isDec) (c - q.isCheck) (g - gc md q)
  | .coin d k, h, e, c, g => ∀ b, d.Supp b → FB cd U m md post (k b) h e c g
def Ext (h h' : BH K) : Prop := ∃ l, h' = l ++ h
theorem Ext.refl (h : BH K) : Ext h h := ⟨[], rfl⟩
theorem Ext.trans {a b c : BH K} (x : Ext a b) (y : Ext b c) : Ext a c :=
  let ⟨l, e⟩ := x; let ⟨l', e'⟩ := y; ⟨l' ++ l, by rw [e', e, List.append_assoc]⟩
theorem Ext.cons (x : BQ K × BA K) (h : BH K) : Ext h (x :: h) := ⟨[x], rfl⟩
theorem Ext.mem {h h' : BH K} (x : Ext h h') {y} (hy : y ∈ h) : y ∈ h' := let ⟨_, e⟩ := x; e ▸ List.mem_append_right _ hy
theorem Ext.mk {h h' : BH K} (x : Ext h h') : ∃ t, makers h' = makers h ++ t := by
  obtain ⟨l, rfl⟩ := x
  induction l with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons y l ih =>
    obtain ⟨q, b⟩ := y
    obtain ⟨t, e⟩ := ih
    exact ⟨_, show makers (l ++ h) ++ _ = _ by rw [e, List.append_assoc]⟩
theorem at_app {γ : Type} {l t : List γ} {n : Nat} {q : γ} (h : l[n]? = some q) : (l ++ t)[n]? = some q := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
def Mk (m : Prop) (h : BH K) (k : Nat) (q : BQ K) : Prop := m → (makers h)[k]? = some q
def Kd (m : Prop) (h : BH K) (k : Nat) (x : HK) : Prop := m → kindAt h k = some x
theorem Mk.kd {h : BH K} {k q x} (a : Mk m h k q) (e : q.hk = some x) : Kd m h k x := fun hm => by
  unfold kindAt; rw [a hm]; exact e
theorem Kd.ext {h h' : BH K} {k x} (a : Kd m h k x) (e : Ext h h') : Kd m h' k x := fun hm => by
  have b := a hm
  obtain ⟨t, z⟩ := e.mk
  unfold kindAt at b ⊢
  cases y : (makers h)[k]? with
  | none => rw [y] at b; cases b
  | some q => rw [z, at_app y, ← y]; exact b
def Tidy (U : Setup) (h : BH K) : Prop := ∀ q a, (q, a) ∈ h → TidyQ U q
theorem Tidy.fair {h : BH K} {q} (t : Tidy U h) (l : Loc cd U h q) : Fair cd h q := by
  cases q <;> try exact l
  · exact ⟨l.1, fun _ _ _ x _ => Bool.noConfusion ((show _ = true from t _ _ x).symm.trans l.2.1), fun _ _ _ x _ =>
      (show _ ∧ _ from t _ _ x).2.trans l.2.2.symm⟩
  · exact ⟨l.1, l.2.1, fun _ _ _ x _ => Bool.noConfusion ((show _ = true from l.2.2).symm.trans (show _ ∧ _ from t _ _ x).1)⟩
theorem Tidy.cons {h : BH K} {q} (t : Tidy U h) (l : Loc cd U h q) (a : BA K) : Tidy U ((q, a) :: h) := fun q' a' x => by
  rcases List.mem_cons.1 x with x | x
  · cases x
    cases q <;> first | trivial | exact l.2 | exact l.2.2
  · exact t _ _ x

theorem FB.mono {p : BH K → α → Prop} {T : BP K α} {h e c g e' c' g'} (H : FB cd U m md p T h e c g)
    (le : ¬ m → e ≤ e' ∧ c ≤ c' ∧ g ≤ g') : FB cd U m md p T h e' c' g' := by
  induction T generalizing h e c g e' c' g' with
  | ret x => exact H
  | ask q k ih =>
    exact ⟨H.1, fun n => by have := H.2.1 n; have := le n; omega,
      fun a ha => ih a (H.2.2 a ha) fun n => by have := le n; omega⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) le
theorem FB.fail {p : BH K → α → Prop} {h e c g} : FB cd U m md p (Prog.fail : BP K α) h e c g := fun b _ => b.elim
theorem FB.bind {p : BH K → α → Prop} {p' : BH K → β → Prop} {T : BP K α} {f : α → BP K β} {h e c g E C G}
    (H : FB cd U m md p T h e c g) (hf : ∀ h' x, Ext h h' → p h' x → FB cd U m md p' (f x) h' (E - e) (C - c) (G - g))
    (le : ¬ m → e ≤ E ∧ c ≤ C ∧ g ≤ G := by omega) : FB cd U m md p' (T.bind f) h E C G := by
  induction T generalizing h e c g E C G with
  | ret x => exact (hf h x (.refl h) H).mono fun _ => by omega
  | ask q k ih =>
    refine ⟨H.1, fun n => by have := H.2.1 n; have := le n; omega, fun a ha => ?_⟩
    refine ih a (H.2.2 a ha) (fun h' x x1 x2 => (hf h' x ((Ext.cons _ h).trans x1) x2).mono fun n => ?_) fun n => ?_
    · have := H.2.1 n; have := le n; omega
    · have := le n; omega
  | coin d k ih => exact fun b hb => ih b (H b hb) hf le
theorem FB.map {p : BH K → α → Prop} {p' : BH K → β → Prop} {T : BP K α} {f : α → β} {h e c g}
    (H : FB cd U m md p T h e c g) (hf : ∀ h' x, Ext h h' → p h' x → p' h' (f x)) : FB cd U m md p' (T.map f) h e c g :=
  H.bind (f := fun x => .ret (f x)) hf
theorem FB.imp {p p' : BH K → α → Prop} {T : BP K α} {h e c g} (H : FB cd U m md p T h e c g)
    (hf : ∀ h' x, Ext h h' → p h' x → p' h' x) : FB cd U m md p' T h e c g := by
  induction T generalizing h e c g with
  | ret x => exact hf h x (.refl h) H
  | ask q k ih => exact ⟨H.1, H.2.1, fun a ha => ih a (H.2.2 a ha) fun h' x e => hf h' x ((Ext.cons _ h).trans e)⟩
  | coin d k ih => exact fun b hb => ih b (H b hb) hf
theorem fb_ite {p : BH K → α → Prop} {c : Prop} [Decidable c] {a b : BP K α} {h E C G} (ha : c → FB cd U m md p a h E C G)
    (hb : ¬ c → FB cd U m md p b h E C G) : FB cd U m md p (if c then a else b) h E C G := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem FB.each {γ : Type} {f : γ → BP K β} {Q : γ → BH K → β → Prop} {e c g : Nat}
    (mono : ∀ a h h' b, Q a h b → Ext h h' → Q a h' b) {l : List γ} {L : Nat} (hl : l.length ≤ L) {h : BH K}
    (H : ∀ h', Ext h h' → ∀ a ∈ l, FB cd U m md (Q a) (f a) h' e c g) :
    FB cd U m md (fun h' bs => bs.length = l.length ∧ (∀ b ∈ bs, ∃ a ∈ l, Q a h' b) ∧ ∀ a ∈ l, ∃ b ∈ bs, Q a h' b)
      (each f l) h (L * e) (L * c) (L * g) := by
  induction l generalizing L h with
  | nil => exact ⟨rfl, fun _ x => (nomatch x), fun _ x => (nomatch x)⟩
  | cons a l ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by simp at hl; omega⟩
    refine (H h (.refl h) a List.mem_cons_self).bind (fun h' b x1 x2 => ?_) fun _ => by simp only [Nat.succ_mul]; omega
    refine ((ih (L := L) (by simpa using hl) fun h2 y a' ha' => H h2 (x1.trans y) a' (List.mem_cons_of_mem _ ha')).map
      fun h2 bs y z => ⟨by simp [z.1], fun b' hb' => ?_, fun a' ha' => ?_⟩).mono fun _ => by simp only [Nat.succ_mul]; omega
    · rcases List.mem_cons.1 hb' with r | r
      · exact ⟨a, List.mem_cons_self, r ▸ mono _ _ _ _ x2 y⟩
      · let ⟨a', u, v⟩ := z.2.1 b' r; exact ⟨a', List.mem_cons_of_mem _ u, v⟩
    · rcases List.mem_cons.1 ha' with r | r
      · exact ⟨b, List.mem_cons_self, r ▸ mono _ _ _ _ x2 y⟩
      · let ⟨b', u, v⟩ := z.2.2 a' r; exact ⟨b', List.mem_cons_of_mem _ u, v⟩
theorem FB.each' {γ : Type} {f : γ → BP K β} {e c g : Nat} {l : List γ} {L : Nat} (hl : l.length ≤ L) {h : BH K}
    (H : ∀ h', Ext h h' → ∀ a ∈ l, FB cd U m md (fun _ _ => True) (f a) h' e c g) :
    FB cd U m md (fun _ _ => True) (RO.each f l) h (L * e) (L * c) (L * g) :=
  (FB.each (Q := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) hl H).imp fun _ _ _ _ => trivial

section
variable {h : BH K} {q : BQ K} (hq : m → Loc cd U h q)
include hq
theorem fb_getY : FB cd U m md (fun _ _ => True) (getY q) h q.isDec q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getBig : FB cd U m md (fun _ _ => True) (getBig q) h q.isDec q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getBit : FB cd U m md (fun _ _ => True) (getBit q) h q.isDec q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getBytes : FB cd U m md (fun _ _ => True) (getBytes q) h q.isDec q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_getH : FB cd U m md (fun h' n => Mk m h' n q ∧ (q, .h n) ∈ h') (getH q) h q.isDec q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a ha => by
    cases a <;> first | exact FB.fail | skip
    exact ⟨fun hm => by
      show (makers h ++ [q])[_]? = _
      rw [show _ = (makers h).length from ha hm]; simp, List.mem_cons_self⟩⟩
theorem fb_getCt : FB cd U m md (fun h' r => Mk m h' r.2 q ∧ (q, .ct r.1 r.2) ∈ h') (getCt q) h q.isDec q.isCheck q.isCall :=
  ⟨hq, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le q⟩, fun a ha => by
    cases a <;> first | exact FB.fail | skip
    exact ⟨fun hm => by
      show (makers h ++ [q])[_]? = _
      rw [show _ = (makers h).length from ha hm]; simp, List.mem_cons_self⟩⟩
end
theorem fb_getEk {h : BH K} (p : Party) : FB cd U m md (fun _ _ => True) (getEk p) h 0 0 1 :=
  ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun a _ => by cases a <;> first | exact FB.fail | trivial⟩
theorem fb_ro {h : BH K} (c : Call K) : FB cd U m md (fun _ _ => True) (getBig (.ro c)) h 0 0 1 :=
  fb_getBig (q := .ro c) fun _ => trivial
theorem fb_hashP {h : BH K} (c : PCall) : FB cd U m md (fun _ _ => True) (hashP c) h 0 0 1 :=
  (fb_ro _).map fun _ _ _ _ => trivial
theorem fb_liftB {h : BH K} (T : Prog Bytes Y α) : FB cd U m md (fun _ _ => True) (liftB T) h 0 0 0 := by
  induction T generalizing h with
  | ret x => trivial
  | ask x k ih =>
    exact FB.bind (e := 0) (c := 0) (g := 0) (fb_getY (q := .hash x) fun _ => trivial) fun _ y _ _ => ih y
  | coin d k ih => exact fun b _ => ih b
theorem fb_note {h : BH K} (y : Y) : FB cd U m md (fun _ _ => True) (note y) h 0 0 1 :=
  ⟨fun _ => trivial, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun _ _ => trivial⟩

theorem FB.budgets {p : BH K → α → Prop} {T : BP K α} {h e c g} (H : FB cd U False md p T h e c g) :
    Budget BQ.isDec T e ∧ Budget BQ.isCheck T c ∧ Budget (gc md) T g := by
  induction T generalizing h e c g with
  | ret x => exact ⟨trivial, trivial, trivial⟩
  | ask q k ih =>
    have a := H.2.1 id; have b := fun x => ih x (H.2.2 x False.elim)
    exact ⟨⟨a.1, fun x => (b x).1⟩, ⟨a.2.1, fun x => (b x).2.1⟩, ⟨a.2.2, fun x => (b x).2.2⟩⟩
  | coin d k ih => exact ⟨fun b x => (ih b (H b x)).1, fun b x => (ih b (H b x)).2.1, fun b x => (ih b (H b x)).2.2⟩

theorem tagsAt_all {p : α → Prop} {th i w} {v : List Bytes} (l : List (Id × Nat)) (s : BSt K) (f : BSt K → List Bytes → KP K α)
    (e : s.vals = v) (H : ∀ s' r, s'.vals = v → All p (f s' r)) : All p (tagsAt th i w l s f) := by
  induction l generalizing s f with
  | nil => exact H s [] e
  | cons x l ih => exact fun _ => ih _ _ e fun s' r e' => H s' _ e'
theorem box_all (cm : Nat) (s : BSt K) (h : BH K) (hl : (makers h).length = s.vals.length) (q : BQ K) :
    All (fun r => Ans h r.1 ∧ (makers ((q, r.1) :: h)).length = r.2.vals.length) (box cd cm s q) := by
  have one : ∀ v, (makers h ++ [q]).length = (s.vals ++ [v]).length := fun _ => by simp [hl]
  have nil : (makers h ++ []).length = s.vals.length := by simp [hl]
  cases q with
  | hash x => exact fun _ => ⟨trivial, nil⟩
  | ro c => exact fun _ => ⟨trivial, nil⟩
  | ek p => intro a; cases a <;> first | exact All.fail _ | exact ⟨trivial, nil⟩
  | hedge p => exact fun _ => ⟨hl.symm, one _⟩
  | derive k c => exact fun _ => ⟨hl.symm, one _⟩
  | enc cv tk i j p =>
    intro a; cases a <;> first | exact All.fail _ | skip
    dsimp only
    split
    · exact fun _ => ⟨hl.symm, one _⟩
    · split
      · exact All.fail _
      · exact fun _ => ⟨hl.symm, one _⟩
  | encTo cv tk i j e => exact fun _ => ⟨hl.symm, one _⟩
  | dec p ct => intro a; cases a <;> first | exact All.fail _ | exact ⟨hl.symm, one _⟩
  | pair a b i j cx lo hi => exact fun _ _ => ⟨hl.symm, one _⟩
  | eval k c => exact fun _ => ⟨trivial, nil⟩
  | check k c n t => exact fun _ => ⟨trivial, nil⟩
  | vkey th i w l =>
    refine tagsAt_all l s _ rfl fun s' r e => ⟨?_, ?_⟩
    · exact (congrArg List.length e).trans hl.symm
    · exact (one _).trans (congrArg (fun z => (z ++ [_]).length) e.symm)
  | «seal» sk th i w x hs => exact fun _ => ⟨trivial, nil⟩
  | sum sk b => exact ⟨trivial, nil⟩
  | mention y => exact ⟨trivial, nil⟩
  | tell k => exact ⟨trivial, nil⟩

theorem FB.run {p : BH K → α → Prop} {T : BP K α} {h e c g} (H : FB cd U True md p T h e c g) (S : Sys (BQ K) (BA K))
    (I : BH K → S.σ → Prop) (hS : ∀ h s q (f f' : BA K × S.σ → Rat), I h s →
      (∀ a t, Ans h a → I ((q, a) :: h) t → f (a, t) ≤ f' (a, t)) → (S.step s q).E f ≤ (S.step s q).E f')
    (s : S.σ) (hl : I h s) (td : Tidy U h) (v : α → Rat) :
    (T.run S.step s).E (fun r => v r.1) ≤ (T.run (fair cd S).step (h, s)).E fun r => v r.1 := by
  induction T generalizing h e c g s with
  | ret x => simp only [Prog.run, E_pure]; exact Rat.le_refl
  | ask q k ih =>
    have e1 : (fair cd S).step (h, s) q = (S.step s q).map fun r => (r.1, ((q, r.1) :: h, r.2)) := if_pos (td.fair (H.1 trivial))
    simp only [Prog.run, E_bind]
    rw [e1]
    refine Rat.le_trans ?_ (le_of_eq' (E_map _ (S.step s q) _).symm)
    exact hS h s q _ _ hl fun a t ha ht => ih a (H.2.2 a fun _ => ha) t ht (td.cons (H.1 trivial) a)
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_mono_supp fun b x => ih b (H b x) s hl td

attribute [local irreducible] box in
theorem box_step (cm : Nat) (L : Sys (KemQ K.toKem) (KemA K.toKem)) (h : BH K) (s : BSt K × L.σ) (q : BQ K)
    (f f' : BA K × (BSt K × L.σ) → Rat) (hl : (makers h).length = s.1.vals.length)
    (H : ∀ a t, Ans h a → (makers ((q, a) :: h)).length = t.1.vals.length → f (a, t) ≤ f' (a, t)) :
    (Prog.wrap (box cd cm) L.step s q).E f ≤ (Prog.wrap (box cd cm) L.step s q).E f' := by
  unfold Prog.wrap
  rw [E_map, E_map]
  exact (box_all cm s.1 h hl q).E_le _ _ fun x t hx => H x.1 (x.2, t) hx.1 hx.2

theorem FB.out {p : BH K → Bool → Prop} {T : BP K Bool} {e c g} (H : FB cd U True md p T [] e c g) (cm : Nat)
    (L : Sys (KemQ K.toKem) (KemA K.toKem)) :
    (T.out (over (box cd cm) {} L)).Pr id ≤ (T.out (fair cd (over (box cd cm) {} L))).Pr id := by
  unfold Dist.Pr Prog.out
  rw [E_map, E_map, E_bind, E_bind]
  refine Rat.le_trans (le_of_eq' (E_map _ L.init _)) (Rat.le_trans ?_
    (le_of_eq' ((E_map _ (over (box cd cm) {} L).init _).trans (E_map _ L.init _)).symm))
  exact E_mono _ fun s => H.run (over (box cd cm) {} L) (fun h s => (makers h).length = s.1.vals.length)
    (box_step cm L) (({} : BSt K), s) rfl (fun _ _ x => nomatch x) fun b => ind b

end E2E.SK.F
