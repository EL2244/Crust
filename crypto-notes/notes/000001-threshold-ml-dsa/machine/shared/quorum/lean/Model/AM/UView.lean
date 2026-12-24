import Model.AM.Guard
namespace E2E.AD.UB
open Lean.Grind MM Fields Classical
attribute [local irreducible] Par.Form Par.send Par.out Par.test Par.conv

theorem view_ext {v w : View} (hp : v.s.p = w.s.p) (hq : v.s.q = w.s.q) (hb : v.blk = w.blk) : v = w := by
  obtain ⟨⟨a, b⟩, c⟩ := v; obtain ⟨⟨a', b'⟩, c'⟩ := w
  simp only at hp hq hb; subst hp hq hb; rfl
theorem st_ext {s t : RunSt} (h1 : s.join = t.join) (h2 : s.tr = t.tr) (h3 : s.dead = t.dead) (h4 : s.tags = t.tags) : s = t := by
  cases s; cases t; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
def Sub (C D : Id → Bool) : Prop := ∀ j, C j = true → D j = true
theorem Sub.false {C D : Id → Bool} (h : Sub C D) {j : Id} (e : D j = false) : C j = false := by
  cases c : C j
  · rfl
  · rw [h j c] at e; cases e

theorem mix_over {F : Type} [Field F] {C D link : Id → Bool} {alt alt' : Id → Alt} {j : Id} {t t' : Ix → F} {kn kn' : Lab → Id → Id → Nat → F}
    (hs : Sub C D) (ha : ∀ k, D k = false → alt' k = alt k) (l : Lab) (a b : Id) (n : Nat)
    (ht : ∀ x : Ix, x.2.2.1 = a → x.2.2.2.1 = b → (a = j ∨ b = j) → D (if a = j then b else a) = false → t' x = t x)
    (hk : (a = j ∨ b = j) → D (if a = j then b else a) = true → kn' l a b n = mix C link alt j t kn l a b n) :
    mix D link alt' j t' kn' l a b n = mix C link alt j t kn l a b n := by
  by_cases e : a ≠ j ∧ b ≠ j
  · simp only [mix, if_pos e]
  · have o : a = j ∨ b = j := by grind
    cases d : D (if a = j then b else a)
    · have c := hs.false d
      simp only [mix, if_neg e, c, d, Bool.false_eq_true, if_false, rdS, ha _ d]
      split
      · exact ht _ rfl rfl o d
      · rfl
    · rw [← hk o d]; simp only [mix, if_neg e, d, if_true]
theorem mix_known {F : Type} [Field F] {C link : Id → Bool} {alt : Id → Alt} {j : Id} {t : Ix → F} {kn : Lab → Id → Id → Nat → F} {l a b n}
    (o : a = j ∨ b = j) (c : C (if a = j then b else a) = true) : mix C link alt j t kn l a b n = kn l a b n := by
  have e : ¬ (a ≠ j ∧ b ≠ j) := by grind
  simp only [mix, if_neg e, c, if_true]

def Agree (D : Id → Bool) (ω ω' : Om) : Prop :=
  (∀ x : Ix, (D x.2.2.1 || D x.2.2.2.1) = true → ω.1 x = ω'.1 x ∧ ω.2.1 x = ω'.2.1 x) ∧ ∀ b : Bx, D b.1 = true → ω.2.2 b = ω'.2.2 b
theorem mix_agree {F : Type} [Field F] {C D link : Id → Bool} {alt : Id → Alt} {j : Id} {t t' : Ix → F} {kn} {l a b n}
    (h : ∀ x : Ix, (D x.2.2.1 || D x.2.2.2.1) = true → t x = t' x) (o : (D a || D b) = true) :
    mix C link alt j t kn l a b n = mix C link alt j t' kn l a b n :=
  mix_over (fun _ x => x) (fun _ _ => rfl) l a b n (fun x e1 e2 _ _ => h x (by rw [e1, e2]; exact o)) fun o c => (mix_known o c).symm
theorem Agree.vw {D : Id → Bool} {ω ω' : Om} (h : Agree D ω ω') (C : Id → Bool) {i : Id} (hi : D i = true) (J : Join) :
    view C ω i J = view C ω' i J := by
  refine view_ext ?_ ?_ ?_
  · funext l a b n
    refine mix_over (fun _ x => x) (fun _ _ => rfl) l a b n (fun x e1 e2 o _ => (h.1 x ?_).1) fun o c => (mix_known o c).symm
    rw [e1, e2]; rcases o with rfl | rfl <;> simp [hi]
  · funext l a b n
    refine mix_over (fun _ x => x) (fun _ _ => rfl) l a b n (fun x e1 e2 o _ => (h.1 x ?_).2) fun o c => (mix_known o c).symm
    rw [e1, e2]; rcases o with rfl | rfl <;> simp [hi]
  · funext c n k; simp only [view]; split
    · rw [h.2 _ hi]
    · rfl

theorem view_over {C D : Id → Bool} (hs : Sub C D) {j : Id} (hj : D j = false) (ω : Om) (J : Join) (kn : Strm)
    (ha : ∀ k, D k = false → altOf kn j k = altOf J.known j k)
    (hp : ∀ l a b n, (a = j ∨ b = j) → D (if a = j then b else a) = true → kn.p l a b n = (view C ω j J).s.p l a b n)
    (hq : ∀ l a b n, (a = j ∨ b = j) → D (if a = j then b else a) = true → kn.q l a b n = (view C ω j J).s.q l a b n) :
    view D (wipe D ω) j { J with known := kn } = view C ω j J := by
  have w : ∀ x : Ix, (x.2.2.1 = j ∨ x.2.2.2.1 = j) → D (if x.2.2.1 = j then x.2.2.2.1 else x.2.2.1) = false →
      (D x.2.2.1 || D x.2.2.2.1) = false := fun x o d => by
    by_cases e : x.2.2.1 = j
    · rw [if_pos e] at d; rw [e, hj, d]; rfl
    · rw [if_neg e] at d; rw [o.resolve_left e, hj, d]; rfl
  refine view_ext ?_ ?_ ?_
  · funext l a b n
    refine mix_over hs ha l a b n (fun x e1 e2 o d => ?_) (hp l a b n)
    subst e1 e2; simp only [wipe, w x o d, Bool.false_eq_true, if_false]
  · funext l a b n
    refine mix_over hs ha l a b n (fun x e1 e2 o d => ?_) (hq l a b n)
    subst e1 e2; simp only [wipe, w x o d, Bool.false_eq_true, if_false]
  · funext c n k; simp only [view, wipe, hj, Bool.false_eq_true, if_false]
theorem view_wipe {C : Id → Bool} {j : Id} (hj : C j = false) (ω : Om) (J : Join) : view C (wipe C ω) j J = view C ω j J :=
  view_over (fun _ x => x) hj ω J J.known (fun _ _ => rfl) (fun _ _ _ _ o c => (mix_known o c).symm) fun _ _ _ _ o c => (mix_known o c).symm

variable {R : Par} {ω ω' : Om} {t : RunSt}
theorem step_view (x : RunIn) (h : ∀ J, view R.C ω (Par.actor x) J = view R.C ω' (Par.actor x) J) :
    R.step ω t x = R.step ω' t x := by
  have e1 : ∀ J tr y, R.Own ω J (Par.actor x) tr y = R.Own ω' J (Par.actor x) tr y := fun J tr y => by
    unfold Par.Own; rw [h]
  have e2 : ∀ s J tr, R.emit ω s J (Par.actor x) tr = R.emit ω' s J (Par.actor x) tr := fun s J tr => by
    unfold Par.emit; rw [h]
  cases x <;> simp only [Par.actor] at h e1 e2 <;> simp only [Par.step, e1, e2, h]
def SameV (C : Id → Bool) (ω ω' : Om) : Prop := ∀ j, C j = false → ∀ J, view C ω j J = view C ω' j J
theorem sameV_wipe (C : Id → Bool) (ω : Om) : SameV C (wipe C ω) ω := fun _ hj J => view_wipe hj ω J
theorem SameV.symm {C : Id → Bool} (h : SameV C ω ω') : SameV C ω' ω := fun j hj J => (h j hj J).symm
theorem step_same (h : SameV R.C ω ω') (H : Hon R t) (x : RunIn) : R.step ω t x = R.step ω' t x := by
  cases c : R.C (Par.actor x)
  · exact step_view x (h _ c)
  · have z : t.join (Par.actor x) = none := by
      cases e : t.join (Par.actor x) with
      | none => rfl
      | some J => rw [H _ J e] at c; cases c
    cases x <;> simp only [Par.actor] at c z <;> simp [Par.step, c, z]
theorem hon_step (H : Hon R t) (ω : Om) (x : RunIn) : Hon R (R.step ω t x).2 := by
  have c := PE.step_case R ω t x
  generalize R.step ω t x = r at c
  cases c with
  | idle => exact H
  | join i J _ h2 _ =>
    intro j J' e
    rw [PE.emit_join] at e
    by_cases z : j = i
    · rw [z]; exact h2
    · exact H j J' (by simpa [upd, z] using e)
  | drop => exact H
  | take => intro j J' e; rw [PE.emit_join] at e; exact H j J' e
  | «show» => exact H
  | peek => exact H

section Bad
variable (h : SameV R.C ω ω')
include h
theorem viewAt_same (u : RunSt) {l : List Id} {j : Id} (hj : j ∈ R.hon l) : R.viewAt ω u j = R.viewAt ω' u j :=
  h j (PE.mem_hon.1 hj).2 _
attribute [local irreducible] PP.TrueOn PE.TrueOn Par.onS Par.onW Par.onQ Par.viewAt Par.task Par.shP Par.shQ interp Cons Fit
theorem goodE {u : RunSt} {c : List Common} (g : PE.Good R ω u c) : PE.Good R ω' u c := by
  have v : ∀ x j, j ∈ PE.rcvH R x → R.viewAt ω' u j = R.viewAt ω u j := fun x j hj => by
    cases x <;> exact (viewAt_same h u hj).symm
  have e : PE.secP R ω' u = PE.secP R ω u := funext fun x => by
    unfold PE.secP; split
    · exact interp_congr (fun j hj => by unfold PE.shAtP; rw [v x j hj]) _
    · rfl
  exact ⟨fun x hx => (g.consP x hx).congr fun j hj => by unfold PE.shAtP; rw [v x j hj],
    fun x hx => (g.consQ x hx).congr fun j hj => by unfold PE.shAtQ; rw [v x j hj], by rw [e]; exact g.rel⟩
theorem goodP {u : RunSt} {c : List Common} (g : PP.Good R ω u c) : PP.Good R ω' u c := by
  have v : ∀ {l j}, j ∈ R.hon l → R.viewAt ω' u j = R.viewAt ω u j := fun hj => (viewAt_same h u hj).symm
  have e1 : PP.secS R ω' u = PP.secS R ω u := funext fun x => funext fun y => by
    unfold PP.secS; split
    · exact interp_congr (fun j hj => by unfold PP.atS; rw [v hj]) _
    · rfl
  have e2 : PP.secW R ω' u = PP.secW R ω u := funext fun x => by
    unfold PP.secW; split
    · exact interp_congr (fun j hj => by unfold PP.atW; rw [v hj]) _
    · rfl
  exact ⟨fun x hx => (g.consS x hx).congr fun j hj => by unfold PP.atS; rw [v hj],
    fun x hx => (g.consW x hx).congr fun j hj => by unfold PP.atW; rw [v hj],
    fun x hx => (g.consQ x hx).congr fun j hj => by unfold PP.atQ; rw [v hj], by rw [e1, e2]; exact g.rel⟩
theorem bad_same (H : Hon R t) (x : RunIn) (b : BadAt (R, ω, t) x) : BadAt (R, ω', t) x := by
  have e := step_same h H x
  unfold BadAt at b ⊢
  simp only at b ⊢
  split
  · rename_i k; rw [if_pos k] at b
    obtain ⟨o, cs, f, b1, b2, b3⟩ := b
    refine ⟨o, cs, f, e ▸ b1, b2, fun z => b3 ?_⟩
    have v : ∀ j ∈ R.hon R.N, PR.newSh R ω (R.step ω t x).2 cs j = PR.newSh R ω' (R.step ω' t x).2 cs j := fun j hj => by
      rw [← e]; unfold PR.newSh Par.outAt; rw [viewAt_same h _ hj]
    exact ⟨fun n => (z.1 n).congr fun j hj => by rw [v j hj], fun n => (z.2 n).congr fun j hj => by rw [v j hj]⟩
  · rename_i k; rw [if_neg k] at b
    split
    · rename_i p; rw [if_pos p] at b
      obtain ⟨o, cs, f, b1, b2, b3⟩ := b
      exact ⟨o, cs, f, e ▸ b1, b2, fun z => b3 (e ▸ goodP h.symm z)⟩
    · rename_i p; rw [if_neg p] at b
      obtain ⟨o, cs, f, b1, b2, b3⟩ := b
      exact ⟨o, cs, f, e ▸ b1, b2, fun z => b3 (e ▸ goodE h.symm z)⟩
end Bad

end E2E.AD.UB
