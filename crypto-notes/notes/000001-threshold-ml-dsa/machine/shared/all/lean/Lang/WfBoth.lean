import Lang.WfExpr
/-! Two runs side by side, and what keeps states typed. -/
namespace Threshold.Lang
variable {α β γ δ : Type} {h g : Head} {sc sc' : List Nat} {s t : St}

/-- x and y emit the same events, all made of words, and end alike, with values in P. -/
def Both (x : Comp α) (y : Comp β) (P : α → β → Prop) : Prop :=
  ∀ tr : Events, (∀ e ∈ tr, e.Words) → (x.run.run tr).2 = (y.run.run tr).2 ∧ (∀ e ∈ (y.run.run tr).2, e.Words) ∧
    match (x.run.run tr).1, (y.run.run tr).1 with
    | some a, some b => P a b
    | none, none => True
    | _, _ => False

theorem comp_bind (x : Comp α) (f : α → Comp β) (tr : Events) : (x >>= f).run.run tr = match x.run.run tr with
    | (some a, t) => (f a).run.run t
    | (none, t) => (none, t) := by
  show (fun r : Option α × Events => ((match r.1 with | some a => f a | none => Pure.pure none : StateM Events (Option β))).run r.2)
    (x.run.run tr) = _
  rcases x.run.run tr with ⟨_ | a, t⟩ <;> rfl
theorem Both.pure {a : α} {b : β} {P : α → β → Prop} (hp : P a b) : Both (pure a) (pure b) P := fun _ ht => ⟨rfl, ht, hp⟩
theorem Both.fail {P : α → β → Prop} : Both failure failure P := fun _ ht => ⟨rfl, ht, trivial⟩
theorem Both.bind {x : Comp α} {y : Comp β} {f : α → Comp γ} {f' : β → Comp δ} {R : α → β → Prop} {P : γ → δ → Prop}
    (hx : Both x y R) (hf : ∀ a b, R a b → Both (f a) (f' b) P) : Both (x >>= f) (y >>= f') P := fun tr ht => by
  have h1 := hx tr ht
  rw [comp_bind, comp_bind]
  rcases e1 : x.run.run tr with ⟨_ | a, t1⟩ <;> rcases e2 : y.run.run tr with ⟨_ | b, t2⟩ <;> rw [e1, e2] at h1
  · exact ⟨h1.1, h1.2.1, trivial⟩
  · exact h1.2.2.elim
  · exact h1.2.2.elim
  · obtain ⟨rfl, h2, h3⟩ := h1; exact hf a b h3 _ h2
theorem Both.mono {x : Comp α} {y : Comp β} {R P : α → β → Prop} (hx : Both x y R) (hp : ∀ a b, R a b → P a b) : Both x y P :=
  fun tr ht => by
    obtain ⟨h1, h2, h3⟩ := hx tr ht
    refine ⟨h1, h2, ?_⟩
    revert h3; split <;> first | exact hp _ _ | exact id
theorem Both.emit {e : Ev Store} (he : e.Words) : Both (monadLift (keepAll e)) (monadLift (keepAll e)) fun _ _ => True := fun tr ht =>
  ⟨rfl, fun x hx => (List.mem_append.1 (show x ∈ tr ++ [e] from hx)).elim (ht x) fun m => List.mem_singleton.1 m ▸ he, trivial⟩
theorem Both.check (b : Bool) : Both (check keepAll b) (check keepAll b) fun _ _ => b = true := by
  cases b
  · exact (Both.emit (e := .fault) trivial).bind fun _ _ _ => Both.fail
  · exact Both.pure rfl
theorem Both.value {e' e : Expr} {L : Nat} (a : Alike s t e' e L) :
    Both (value keepAll s e') (value keepAll t e) fun v v' => v = v' ∧ v < L := by
  unfold Lang.value
  rw [a.leak, a.eval]
  refine (Both.emit (e := .leak _) trivial).bind fun _ _ _ => ?_
  cases hv : e.eval t with
  | none => exact (Both.emit (e := .fault) trivial).bind fun _ _ _ => Both.fail
  | some v => exact Both.pure ⟨rfl, a.lt v hv⟩
theorem Both.shown {e' e : Expr} {L : Nat} (a : Alike s t e' e L) :
    Both (shown keepAll s e') (shown keepAll t e) fun v v' => v = v' ∧ v < L :=
  (Both.value a).bind fun _ _ hv => by
    obtain ⟨rfl, hv⟩ := hv
    exact (Both.emit (e := .leak _) trivial).bind fun _ _ _ => Both.pure ⟨rfl, hv⟩
theorem Both.xof {O O' : Oracle} {d : Dom} {x : Bytes} {n : Nat} (hO : ∀ j, O' (d, x, j) = O (d, x, j)) :
    Both (OptionT.lift (xof (askO O') d x n)) (OptionT.lift (xof (askO O) d x n)) fun y y' => y = y' ∧ AllBelow 256 y := fun tr ht => by
  have e : ∀ O : Oracle, (OptionT.lift (Threshold.xof (askO O) d x n) : Comp Bytes).run.run tr = (some (stream O d x n), tr) := fun O => by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((Threshold.xof (askO O) d x n).run tr) = _
    rw [xof_askO]
  rw [e, e]
  exact ⟨rfl, ht, by simp only [stream, hO], stream_lt _ _ _ _⟩
theorem Both.loop {f f' : Nat → St → Comp St} {R : St → St → Prop} {B : Nat}
    (hf : ∀ k s t, k < B → R s t → Both (f k s) (f' k t) R) : ∀ (n k : Nat) {s t : St}, k + n ≤ B → R s t → Both (loop f n k s) (loop f' n k t) R
  | 0, _, _, _, _, hr => Both.pure hr
  | n + 1, k, s, t, hk, hr => (hf k s t (by omega) hr).bind fun _ _ hr => Both.loop hf n (k + 1) (by omega) hr

theorem slice_ok {w : W} {wr : Bool} {x : Slice} {u : Unit} (hx : x.wf h sc w wr = .ok u) :
    x.off.wf h sc = .ok () ∧ x.len.wf h sc = .ok () ∧ (h.arr x.a).w = w := by
  simp only [Slice.wf, bind_ok, exists_unit, need_ok, beq_iff_eq] at hx
  exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
theorem Both.region (ht : Typed h s) (hs : InScope sc s t) {x : Slice} (hx : x.off.wf h sc = .ok () ∧ x.len.wf h sc = .ok ()) :
    Both (region keepAll s (x.tight h)) (region keepAll t x) fun r r' => r = r' ∧ r.a = x.a ∧ r.off + r.len ≤ (s.arr r.a).size :=
  (Both.shown (Expr.alike ht hs hx.1)).bind fun _ _ e => (Both.shown (Expr.alike ht hs hx.2)).bind fun _ _ e' => by
    obtain ⟨rfl, -⟩ := e
    obtain ⟨rfl, -⟩ := e'
    rw [← hs.arr]
    exact (Both.check _).bind fun _ _ hb => Both.pure ⟨rfl, rfl, of_decide_eq_true hb⟩
theorem Both.regions (ht : Typed h s) (hs : InScope sc s t) : ∀ xs : List Slice, (∀ x ∈ xs, x.off.wf h sc = .ok () ∧ x.len.wf h sc = .ok ()) →
    Both ((xs.map (·.tight h)).mapM (Lang.region keepAll s)) (xs.mapM (Lang.region keepAll t)) fun rs rs' =>
      rs = rs' ∧ rs.map (·.a) = xs.map (·.a) ∧ ∀ r ∈ rs, r.off + r.len ≤ (s.arr r.a).size
  | [], _ => Both.pure ⟨rfl, rfl, fun _ h => nomatch h⟩
  | x :: xs, hx => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons]
    refine (Both.region ht hs (hx x (List.mem_cons_self ..))).bind fun r _ e =>
      (Both.regions ht hs xs fun y hy => hx y (List.mem_cons_of_mem _ hy)).bind fun rs _ e' => Both.pure ?_
    obtain ⟨rfl, e1, e2⟩ := e
    obtain ⟨rfl, e3, e4⟩ := e'
    exact ⟨rfl, by simp [e1, e3], fun y hy => (List.mem_cons.1 hy).elim (· ▸ e2) (e4 y)⟩
theorem Both.values (ht : Typed h s) (hs : InScope sc s t) : ∀ (es : List Expr) (vars : List Var), es.length ≤ vars.length →
    (∀ z ∈ es.zip vars, z.1.wf h sc = .ok () ∧ narrower h z.1 z.2.w = .ok ()) →
    Both (((es.zip vars).map fun (e, v) => Expr.fit v.w (e.tight h)).mapM (Lang.value keepAll s)) (es.mapM (Lang.value keepAll t))
      fun vs vs' => vs = vs' ∧ ∀ j d, vs.getD j 0 < (vars.getD j d).w.lim
  | [], _, _, _ => Both.pure ⟨rfl, fun _ _ => lim_pos _⟩
  | _ :: _, [], hl, _ => nomatch hl
  | e :: es, v :: vars, hl, hx => by
    rw [List.zip_cons_cons, List.map_cons, List.mapM_cons, List.mapM_cons]
    have h1 := hx (e, v) (List.mem_cons_self ..)
    refine (Both.value ((Expr.alike ht hs h1.1).mono (narrower_ok h1.2)).self).bind fun x _ e1 =>
      (Both.values ht hs es vars (Nat.le_of_succ_le_succ hl) fun z hz => hx z (List.mem_cons_of_mem _ hz)).bind fun xs _ e2 => Both.pure ?_
    obtain ⟨rfl, e1⟩ := e1
    obtain ⟨rfl, e2⟩ := e2
    exact ⟨rfl, fun j d => by cases j with | zero => exact e1 | succ j => exact e2 j d⟩

theorem Typed.set (ht : Typed h s) {x v : Nat} (hv : v < (h.var x).w.lim) : Typed h (s.set x v) :=
  ⟨fun y => by
    show rd (wr s.vars x v) y < _
    rw [rd_wr]; split
    · rename_i e; exact e.1 ▸ hv
    · exact ht.var y, ht.arr, ht.len, ht.size⟩
theorem Typed.change (ht : Typed h s) {a : Nat} {f : Vec → Vec} (hf : ∀ b, (f b).size = b.size)
    (hb : Bnd (f (s.arr a)) (h.arr a).w.lim) : Typed h (s.change a f) := by
  refine ⟨ht.var, fun b i => ?_, fun b => ?_, fun b n hn => ?_⟩ <;> rw [arr_change] <;> split
  · rename_i e; exact e.1 ▸ hb i
  · exact ht.arr b i
  · rw [hf]; exact ht.len a
  · exact ht.len b
  · rename_i e; rw [hf, e.1]; exact ht.size b n hn
  · exact ht.size b n hn
theorem Typed.write (ht : Typed h s) {r : Region} {b : Vec} (hb : Bnd b (h.arr r.a).w.lim) : Typed h (s.write r b) :=
  ht.change (fun _ => size_splice) (Bnd.splice (ht.arr r.a) hb)
theorem Typed.read (ht : Typed h s) (r : Region) : Bnd (s.read r) (h.arr r.a).w.lim := Bnd.slice (ht.arr r.a)
theorem Typed.back {u : St} : ∀ (j : Nat) (ps : List Arr) (rs : List Region) {s : St}, Typed h s →
    (∀ k p, ps[k]? = some p → Bnd (u.arr (j + k)) p.w.lim) → (∀ z ∈ (rs.map (·.a)).zip ps, (h.arr z.1).w = z.2.w) →
    Typed h (back u j ps rs s)
  | _, [], _, _, ht, _, _ => ht
  | _, _ :: _, [], _, ht, _, _ => ht
  | j, p :: ps, r :: rs, s, ht, hu, hw => by
    refine Typed.back (j + 1) ps rs ?_ (fun k q hq => Nat.add_right_comm j 1 k ▸ hu (k + 1) q hq) fun z hz => hw z (List.mem_cons_of_mem _ hz)
    split
    · exact ht.write (hw (r.a, p) (List.mem_cons_self ..) ▸ hu 0 p rfl)
    · exact ht

theorem InScope.refl (s : St) : InScope sc s s := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem InScope.mono (hs : InScope sc' s t) (hm : ∀ x ∈ sc, x ∈ sc') : InScope sc s t := ⟨hs.arrs, hs.nv, fun x hx => hs.var x (hm x hx)⟩
theorem InScope.set (hs : InScope sc s t) (x v : Nat) : InScope (x :: sc) (s.set x v) (t.set x v) :=
  ⟨hs.arrs, size_wr.trans (hs.nv.trans size_wr.symm), fun y hy => by
    show rd (wr s.vars x v) y = rd (wr t.vars x v) y
    rw [rd_wr, rd_wr, hs.nv]; split
    · rfl
    · rename_i e
      rcases List.mem_cons.1 hy with rfl | hy
      · have : t.vars.size ≤ y := Nat.le_of_not_lt fun l => e ⟨rfl, l⟩
        rw [rd_of_le this, rd_of_le (hs.nv ▸ this)]
      · exact hs.var y hy⟩
theorem InScope.change (hs : InScope sc s t) (a : Nat) (f : Vec → Vec) : InScope sc (s.change a f) (t.change a f) :=
  ⟨congrArg (·.modify a f) hs.arrs, hs.nv, hs.var⟩
theorem InScope.write (hs : InScope sc s t) (r : Region) (b : Vec) : InScope sc (s.write r b) (t.write r b) := hs.change ..
theorem InScope.read (hs : InScope sc s t) : s.read = t.read := funext fun r => by simp only [St.read, hs.arr]
theorem InScope.back {u v : St} (hu : u.arrs = v.arrs) : ∀ (j : Nat) (ps : List Arr) (rs : List Region) {s t : St}, InScope sc s t →
    InScope sc (back u j ps rs s) (back v j ps rs t)
  | _, [], _, _, _, hs => hs
  | _, _ :: _, [], _, _, hs => hs
  | j, p :: ps, r :: rs, s, t, hs => by
    refine InScope.back hu (j + 1) ps rs ?_
    split
    · rw [show u.arr j = v.arr j by simp only [St.arr, hu]]; exact hs.write ..
    · exact hs

/-- The frame of a call is typed. -/
theorem Typed.frame (hg : g.wf = .ok ()) {vs : List Nat} {as : List Vec} (hv : ∀ j d, vs.getD j 0 < (g.vars.getD j d).w.lim)
    (hf : g.fits vs.length (as.map (·.size)) = true) (ha : ∀ j p, g.params[j]? = some p → Bnd (as.getD j #[]) p.w.lim)
    (hl : ∀ a ∈ as, a.size < 2 ^ 64) : Typed g (g.frame vs as) := by
  simp only [Head.wf, bind_ok, exists_unit, need_ok, List.all_eq_true] at hg
  simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true] at hf
  have ea : ∀ a, (g.frame vs as).arr a = (as ++ g.locals.map fun l => zeros (l.size.getD 0)).getD a #[] := fun a => by
    simp [Head.frame, St.arr]
  have cases3 : ∀ a, (∃ p, g.params[a]? = some p ∧ g.arr a = p ∧ as[a]? = some ((g.frame vs as).arr a)) ∨
      (∃ l ∈ g.locals, g.arr a = l ∧ (g.frame vs as).arr a = zeros (l.size.getD 0)) ∨
      ((g.arr a).size = none ∧ (g.frame vs as).arr a = #[]) := fun a => by
    rw [ea]
    simp only [Head.arr, List.getD_eq_getElem?_getD, List.getElem?_append, hf.1.2, List.getElem?_map]
    by_cases h1 : a < g.params.length
    · exact .inl ⟨g.params[a], by simp [h1], by simp [h1], by simp [h1, hf.1.2]⟩
    · simp only [h1, if_false]
      cases e : g.locals[a - g.params.length]? with
      | none => exact .inr (.inr ⟨rfl, rfl⟩)
      | some l => exact .inr (.inl ⟨l, List.mem_of_getElem? e, rfl, rfl⟩)
  refine ⟨fun x => ?_, fun a i => ?_, fun a => ?_, fun a n hn => ?_⟩
  · have : (g.frame vs as).var x = vs.getD x 0 := by
      simp only [Head.frame, St.var, rd_toArray, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
      split
      · rfl
      · rw [List.getElem?_eq_none (by omega)]; split <;> rfl
    exact this ▸ hv x _
  · rcases cases3 a with ⟨p, h1, h2, h3⟩ | ⟨l, _, _, h3⟩ | ⟨_, h3⟩
    · have := ha a p h1 i
      rwa [List.getD_eq_getElem?_getD, h3, ← h2] at this
    · rw [h3, rd_zeros]; exact lim_pos _
    · rw [h3, rd_of_le (Nat.zero_le _)]; exact lim_pos _
  · rcases cases3 a with ⟨p, _, _, h3⟩ | ⟨l, h1, _, h3⟩ | ⟨_, h3⟩
    · exact hl _ (List.mem_of_getElem? h3)
    · have := hg.2.2 l h1
      rw [h3, size_zeros]
      cases e : l.size with
      | none => decide
      | some n => simp only [e, Option.any_some, decide_eq_true_eq] at this; show n < _; omega
    · rw [h3]; decide
  · rcases cases3 a with ⟨p, h1, h2, h3⟩ | ⟨l, _, h2, h3⟩ | ⟨h2, _⟩
    · have := hf.2 (p, ((g.frame vs as).arr a).size) (List.mem_of_getElem? (i := a) (by simp [List.getElem?_zip_eq_some, h1, h3]))
      rw [h2] at hn
      simp only [hn, Option.all_some, beq_iff_eq] at this
      exact this.symm
    · rw [h3, size_zeros, ← h2, hn]; rfl
    · rw [h2] at hn; cases hn

end Threshold.Lang
