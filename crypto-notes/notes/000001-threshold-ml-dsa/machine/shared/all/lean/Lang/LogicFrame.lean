import Lang.LogicVal
import Lang.Arrays
/-! Weakest preconditions of computations, and what a statement leaves unchanged. -/
namespace Threshold.Lang

abbrev Comp := OptionT (StateM Events)

/-- x yields a value in Q or ends early in H. -/
def Wp {α : Type} (x : Comp α) (tr : Events) (Q : α → Events → Prop) (H : Events → Prop) : Prop :=
  match x.run.run tr with
  | (some a, t) => Q a t
  | (none, t) => H t

section
variable {α β : Type} {tr : Events} {H : Events → Prop}

theorem Wp.pure {a : α} {Q : α → Events → Prop} (h : Q a tr) : Wp (pure a) tr Q H := h
theorem Wp.fail {Q : α → Events → Prop} (h : H tr) : Wp failure tr Q H := h
theorem Wp.bind {x : Comp α} {f : α → Comp β} {Q : β → Events → Prop} (h : Wp x tr (fun a t => Wp (f a) t Q H) H) :
    Wp (x >>= f) tr Q H := by
  unfold Wp at h
  have e : (x >>= f).run.run tr = match x.run.run tr with
      | (some a, t) => (f a).run.run t
      | (none, t) => (none, t) := by
    show (fun r : Option α × Events => ((match r.1 with | some a => f a | none => Pure.pure none : StateM Events (Option β))).run r.2)
      (x.run.run tr) = _
    rcases x.run.run tr with ⟨_ | a, t⟩ <;> rfl
  unfold Wp
  rw [e]
  rcases hx : x.run.run tr with ⟨_ | a, t⟩ <;> rw [hx] at h <;> exact h
theorem Wp.mono {x : Comp α} {Q Q' : α → Events → Prop} {H' : Events → Prop} (h : Wp x tr Q' H') (hQ : ∀ a t, Q' a t → Q a t)
    (hH : ∀ t, H' t → H t) : Wp x tr Q H := by
  unfold Wp at h ⊢
  rcases hx : x.run.run tr with ⟨_ | a, t⟩ <;> rw [hx] at h
  · exact hH _ h
  · exact hQ _ _ h
theorem Wp.leak {l : List Nat} {Q : Unit → Events → Prop} (h : Q () tr) : Wp (monadLift (keepMarks (.leak l))) tr Q H := h
theorem Wp.hash {d l n} {Q : Unit → Events → Prop} (h : Q () tr) : Wp (monadLift (keepMarks (.hash d l n))) tr Q H := h
theorem Wp.mark {e : Ev Store} {Q : Unit → Events → Prop} (he : e.isLeak = false) (h : Q () (tr ++ [e])) :
    Wp (monadLift (keepMarks e)) tr Q H := by
  unfold keepMarks; rw [he]; exact h
theorem Wp.check {b : Bool} {Q : Unit → Events → Prop} (hb : b = true) (h : Q () tr) : Wp (check keepMarks b) tr Q H := by
  subst hb; exact h
theorem Wp.value {s : St} {e : Expr} {v : Nat} {Q : Nat → Events → Prop} (he : e.eval s = some v) (h : Q v tr) :
    Wp (value keepMarks s e) tr Q H := by
  unfold Threshold.Lang.value; refine Wp.bind (Wp.leak ?_); rw [he]; exact h
theorem Wp.shown {s : St} {e : Expr} {v : Nat} {Q : Nat → Events → Prop} (he : e.eval s = some v) (h : Q v tr) :
    Wp (shown keepMarks s e) tr Q H :=
  Wp.bind (Wp.value he (Wp.bind (Wp.leak (Wp.pure h))))
theorem Wp.xof {O : Oracle} {d x n} {Q : Bytes → Events → Prop} (h : Q (stream O d x n) tr) :
    Wp (OptionT.lift (xof (askO O) d x n)) tr Q H := by
  have e : (OptionT.lift (Threshold.xof (askO O) d x n) : Comp Bytes).run.run tr = (some (stream O d x n), tr) := by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((Threshold.xof (askO O) d x n).run tr) = _
    rw [xof_askO]
  unfold Wp; rw [e]; exact h

/-- Every value that x yields is in P. -/
def Ends (x : Comp α) (P : α → Prop) : Prop := ∀ tr, Wp x tr (fun a _ => P a) fun _ => True
theorem Ends.any (x : Comp α) : Ends x fun _ => True := fun tr => by
  unfold Wp; rcases x.run.run tr with ⟨_ | a, t⟩ <;> trivial
theorem Ends.bind {x : Comp α} {f : α → Comp β} {R : α → Prop} {P : β → Prop} (h : Ends x R) (hf : ∀ a, R a → Ends (f a) P) :
    Ends (x >>= f) P := fun tr => Wp.bind ((h tr).mono (fun a t r => hf a r t) fun _ h => h)
theorem Ends.skip {x : Comp α} {f : α → Comp β} {P : β → Prop} (hf : ∀ a, Ends (f a) P) : Ends (x >>= f) P :=
  (Ends.any x).bind fun a _ => hf a
theorem Ends.pure {a : α} {P : α → Prop} (h : P a) : Ends (pure a) P := fun _ => h
theorem Wp.and {x : Comp α} {Q : α → Events → Prop} {P : α → Prop} (h : Wp x tr Q H) (hp : Ends x P) :
    Wp x tr (fun a t => P a ∧ Q a t) H := by
  have := hp tr
  unfold Wp at h this ⊢
  rcases hx : x.run.run tr with ⟨_ | a, t⟩ <;> rw [hx] at h this
  · exact h
  · exact ⟨this, h⟩
end

theorem Ends.region (s : St) (x : Slice) : Ends (region keepMarks s x) fun r => r.a = x.a :=
  Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.pure rfl
theorem Ends.regions (s : St) : ∀ xs : List Slice, Ends (xs.mapM (Threshold.Lang.region keepMarks s)) fun rs => rs.map (·.a) = xs.map (·.a)
  | [] => Ends.pure rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact (Ends.region s x).bind fun r hr => (Ends.regions s xs).bind fun rs hrs => Ends.pure (by simp [hr, hrs])

/-- s' has the shape of s, and agrees with it outside X and Y. -/
structure Same (X Y : Nat → Prop) (s s' : St) : Prop where
  nv : s'.vars.size = s.vars.size
  na : s'.arrs.size = s.arrs.size
  var : ∀ x, ¬X x → s'.var x = s.var x
  size : ∀ a, (s'.arr a).size = (s.arr a).size
  arr : ∀ a, ¬Y a → s'.arr a = s.arr a

variable {X Y : Nat → Prop} {s s' s'' : St}
theorem Same.refl (s : St) : Same X Y s s := ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem Same.trans (h : Same X Y s s') (h' : Same X Y s' s'') : Same X Y s s'' :=
  ⟨h'.nv.trans h.nv, h'.na.trans h.na, fun x hx => (h'.var x hx).trans (h.var x hx), fun a => (h'.size a).trans (h.size a),
    fun a ha => (h'.arr a ha).trans (h.arr a ha)⟩
theorem Same.set {x : Nat} (hx : X x) (s : St) (v : Nat) : Same X Y s (s.set x v) :=
  ⟨size_wr, rfl, fun y hy => rd_wr_ne fun e => hy (e ▸ hx), fun _ => rfl, fun _ _ => rfl⟩
theorem arr_change (s : St) (a b : Nat) (f : Vec → Vec) :
    (s.change a f).arr b = if a = b ∧ a < s.arrs.size then f (s.arr a) else s.arr b := by
  simp only [St.change, St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : a = b
  · subst h
    by_cases h' : a < s.arrs.size <;> simp [h']
  · simp [h]
theorem Same.change {a : Nat} (ha : Y a) (s : St) {f : Vec → Vec} (hf : ∀ b, (f b).size = b.size) : Same X Y s (s.change a f) := by
  refine ⟨rfl, Array.size_modify .., fun _ _ => rfl, fun b => ?_, fun b hb => ?_⟩ <;> rw [arr_change] <;> split
  · rename_i h; rw [hf, h.1]
  · rfl
  · rename_i h; exact absurd (h.1 ▸ ha) hb
  · rfl
theorem Same.write {r : Region} (ha : Y r.a) (s : St) (b : Vec) : Same X Y s (s.write r b) := Same.change ha s fun _ => size_splice
theorem Same.back (t : St) : ∀ (j : Nat) (ps : List Arr) (rs : List Region) (s : St),
    (∀ x ∈ ps.zip (rs.map (·.a)), x.1.out = true → Y x.2) → Same X Y s (back t j ps rs s)
  | _, [], _, s, _ => Same.refl s
  | _, _ :: _, [], s, _ => Same.refl s
  | j, p :: ps, r :: rs, s, h => by
    refine Same.trans ?_ (Same.back t (j + 1) ps rs _ fun x hx => h x (List.mem_cons_of_mem _ hx))
    split
    · rename_i hp; exact Same.write (h (p, r.a) (List.mem_cons_self ..) hp) s _
    · exact Same.refl s
theorem Ends.loop {f : Nat → St → Comp St} (hf : ∀ k s, Ends (f k s) (Same X Y s)) : ∀ n k s, Ends (loop f n k s) (Same X Y s)
  | 0, _, s => Ends.pure (Same.refl s)
  | n + 1, k, s => (hf k s).bind fun s' h tr => (Ends.loop hf n (k + 1) s' tr).mono (fun _ _ h' => h.trans h') fun _ h => h

def Stmt.Writes (X Y : Nat → Prop) : Stmt → Prop
  | .skip | .stop | .reply .. => True
  | .seq a b | .ite _ a b => a.Writes X Y ∧ b.Writes X Y
  | .set x _ | .reveal x _ => X x
  | .put a .. => Y a
  | .for i _ _ b => X i ∧ b.Writes X Y
  | .call h _ _ x _ arrs => (∀ y, x = some y → X y) ∧ ∀ z ∈ h.params.zip (arrs.map (·.a)), z.1.out = true → Y z.2
  | .xof _ dst _ | .reveals dst _ | .commit dst .. => Y dst.a

theorem writes_all (c : Stmt) : c.Writes (fun _ => True) fun _ => True := by
  induction c <;> simp_all [Stmt.Writes]

theorem writes_of_setsIn {xs ys : List Nat} (c : Stmt) (h : c.setsIn xs ys = true) : c.Writes (· ∈ xs) (· ∈ ys) := by
  induction c with
  | call hd _ _ x _ arrs _ =>
    simp only [Stmt.setsIn, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun y hy => by subst hy; simpa using h.1, fun z hz ho => ?_⟩
    rw [List.zip_map_right] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    have := h.2 w hw
    simp only [Prod.map] at ho ⊢
    simpa [show w.1.out = true from ho] using this
  | _ => simp_all [Stmt.Writes, Stmt.setsIn]

theorem exec_same (O : Oracle) (c : Stmt) (h : c.Writes X Y) (s : St) : Ends (exec (askO O) keepMarks c s) (Same X Y s) := by
  induction c generalizing s with
  | skip => exact Ends.pure (Same.refl s)
  | stop => exact fun _ => trivial
  | seq a b iha ihb => exact (iha h.1 s).bind fun s' h' tr => (ihb h.2 s' tr).mono (fun _ _ e => h'.trans e) fun _ h => h
  | set x e => exact Ends.skip fun v => Ends.pure (Same.set h s v)
  | put a i e => exact Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.pure (Same.change h s fun _ => size_wr)
  | ite c a b iha ihb =>
    refine Ends.skip fun v => ?_
    split
    · exact ihb h.2 s
    · exact iha h.1 s
  | «for» i lo hi b ih =>
    exact Ends.skip fun _ => Ends.skip fun _ => Ends.loop (fun k s tr =>
      (ih h.2 (s.set i k) tr).mono (fun _ _ e => (Same.set h.1 s k).trans e) fun _ h => h) _ _ s
  | call hd body res x args arrs _ =>
    refine Ends.skip fun _ => (Ends.regions s arrs).bind fun rs hrs => Ends.skip fun _ => Ends.skip fun t => Ends.skip fun v =>
      Ends.pure ?_
    have hb : Same X Y s (back t 0 hd.params rs s) := Same.back t 0 _ rs s (hrs ▸ h.2)
    cases x with
    | none => exact hb
    | some x => exact hb.trans (Same.set (h.1 x rfl) _ v)
  | xof d dst parts =>
    exact Ends.skip fun _ => (Ends.region s dst).bind fun r hr => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.pure (Same.write (hr ▸ h) s _)
  | reveal x e => exact Ends.skip fun v => Ends.skip fun _ => Ends.pure (Same.set h s v)
  | reveals dst src =>
    exact (Ends.region s dst).bind fun r hr => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.pure (Same.write (hr ▸ h) s _)
  | commit dst src b =>
    exact (Ends.region s dst).bind fun r hr => Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ =>
      Ends.pure (Same.write (hr ▸ h) s _)
  | reply a b => exact Ends.skip fun _ => Ends.skip fun _ => Ends.skip fun _ => Ends.pure (Same.refl s)

/-! States as lists. -/
variable {vs vs' : List Nat} {as as' : List Vec}
theorem of_toList (s : St) : St.of s.vars.toList s.arrs.toList = s := rfl
theorem of_var (x : Nat) : (St.of vs as).var x = vs.getD x 0 := by simp [St.of, St.var, rd]
theorem of_arr (a : Nat) : (St.of vs as).arr a = as.getD a #[] := by simp [St.of, St.arr]
theorem of_set (x v : Nat) : (St.of vs as).set x v = St.of (vs.set x v) as := by simp [St.of, St.set, wr]
theorem of_change (a : Nat) (f : Vec → Vec) : (St.of vs as).change a f = St.of vs (as.set a (f (as.getD a #[]))) := by
  simp only [St.of, St.change, St.mk.injEq, true_and]
  apply Array.ext'
  apply List.ext_getElem?
  intro i
  simp only [Array.toList_modify, List.getElem?_modify, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : a = i
  · subst h
    by_cases h' : a < as.length <;> simp [h']
  · simp [h]
theorem of_write (r : Region) (b : Vec) :
    (St.of vs as).write r b = St.of vs (as.set r.a (splice (as.getD r.a #[]) r.off b)) := of_change ..

theorem getD_set' {α : Type} (l : List α) (x y : Nat) (v d : α) :
    (l.set x v).getD y d = if x = y ∧ x < l.length then v else l.getD y d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : x = y
  · subst h
    by_cases h' : x < l.length <;> simp [h']
  · simp [h]
theorem ext_getD {α : Type} {l l' : List α} (d : α) (hl : l'.length = l.length) (h : ∀ i, l'.getD i d = l.getD i d) : l' = l := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this
theorem getD_set_self {α : Type} {l l' : List α} (d : α) (hl : l'.length = l.length) (x : Nat) :
    l'.getD x d = (l.set x (l'.getD x d)).getD x d := by
  rw [getD_set']; split
  · rfl
  · rename_i h
    have : ¬x < l.length := fun e => h ⟨rfl, e⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt this),
      List.getElem?_eq_none (hl ▸ Nat.le_of_not_lt this : l'.length ≤ x)]

theorem HavocV.elim {P : List Nat → Prop} : ∀ {xs vs : List Nat}, HavocV xs vs P → vs'.length = vs.length →
    (∀ x, x ∉ xs → vs'.getD x 0 = vs.getD x 0) → P vs'
  | [], _, h, hl, he => ext_getD 0 hl (fun i => he i (List.not_mem_nil)) ▸ h
  | x :: xs, vs, h, hl, he => HavocV.elim (h (vs'.getD x 0)) (by simpa using hl) fun y hy => by
    by_cases e : x = y
    · subst e; exact getD_set_self 0 hl x
    · rw [getD_set', if_neg fun h => e h.1]; exact he y (by simp [hy, Ne.symm e])
theorem HavocA.elim {P : List Vec → Prop} : ∀ {ys : List Nat} {as : List Vec}, HavocA ys as P → as'.length = as.length →
    (∀ a, (as'.getD a #[]).size = (as.getD a #[]).size) → (∀ a, a ∉ ys → as'.getD a #[] = as.getD a #[]) → P as'
  | [], _, h, hl, _, he => ext_getD #[] hl (fun i => he i (List.not_mem_nil)) ▸ h
  | y :: ys, as, h, hl, hs, he => HavocA.elim (h (as'.getD y #[]) (hs y)) (by simpa using hl)
    (fun a => by
      rw [getD_set']; split
      · rename_i e; rw [e.1]
      · exact hs a)
    fun a ha => by
      by_cases e : y = a
      · subst e; exact getD_set_self #[] hl y
      · rw [getD_set', if_neg fun h => e h.1]; exact he a (by simp [ha, Ne.symm e])
theorem havoc_elim {xs ys : List Nat} {P : List Nat → List Vec → Prop} {s : St}
    (h : HavocV xs vs fun vs' => HavocA ys as fun as' => P vs' as') (hs : Same (· ∈ xs) (· ∈ ys) (St.of vs as) s) :
    P s.vars.toList s.arrs.toList := by
  have h1 := HavocV.elim (vs' := s.vars.toList) h hs.nv fun x hx =>
    (of_var (as := s.arrs.toList) x).symm.trans ((hs.var x hx).trans (of_var x))
  exact HavocA.elim h1 hs.na
    (fun a => (congrArg Array.size (of_arr (vs := s.vars.toList) a)).symm.trans ((hs.size a).trans (congrArg Array.size (of_arr a))))
    fun a ha => (of_arr (vs := s.vars.toList) a).symm.trans ((hs.arr a ha).trans (of_arr a))

end Threshold.Lang
