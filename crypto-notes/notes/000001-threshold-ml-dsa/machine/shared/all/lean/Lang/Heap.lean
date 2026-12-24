import Lang.HeapCall
import Lang.WfSound
/-! For programs that pass the static check, passing arrays by reference gives the events of the semantics. -/
namespace Threshold.Lang
variable {α β γ δ : Type} {O : Oracle}

deriving instance ReflBEq, LawfulBEq for Table, Expr, Slice

/-- x and y emit the same events and end alike, with values in P. -/
def Twin (x : Comp α) (y : Comp β) (P : α → β → Prop) : Prop :=
  ∀ tr : Events, (x.run.run tr).2 = (y.run.run tr).2 ∧ match (x.run.run tr).1, (y.run.run tr).1 with
    | some a, some b => P a b
    | none, none => True
    | _, _ => False
theorem Twin.pure {a : α} {b : β} {P : α → β → Prop} (hp : P a b) : Twin (pure a) (pure b) P := fun _ => ⟨rfl, hp⟩
theorem Twin.bind {x : Comp α} {y : Comp β} {f : α → Comp γ} {f' : β → Comp δ} {R : α → β → Prop} {P : γ → δ → Prop}
    (hx : Twin x y R) (hf : ∀ a b, R a b → Twin (f a) (f' b) P) : Twin (x >>= f) (y >>= f') P := fun tr => by
  have h1 := hx tr
  rw [comp_bind, comp_bind]
  rcases e1 : x.run.run tr with ⟨_ | a, t1⟩ <;> rcases e2 : y.run.run tr with ⟨_ | b, t2⟩ <;> rw [e1, e2] at h1
  · exact ⟨h1.1, trivial⟩
  · exact h1.2.elim
  · exact h1.2.elim
  · obtain ⟨rfl, h3⟩ := h1; exact hf a b h3 _
theorem Twin.mono {x : Comp α} {y : Comp β} {R P : α → β → Prop} (hx : Twin x y R) (hp : ∀ a b, R a b → P a b) : Twin x y P :=
  fun tr => ⟨(hx tr).1, by have := (hx tr).2; revert this; split <;> first | exact hp _ _ | exact id⟩
theorem Twin.refl (x : Comp α) : Twin x x Eq := fun tr => ⟨rfl, by cases (x.run.run tr).1 <;> trivial⟩
/-- The same first step on both sides. -/
theorem Twin.both (x : Comp α) {f : α → Comp γ} {f' : α → Comp δ} {P : γ → δ → Prop} (hf : ∀ a, Twin (f a) (f' a) P) :
    Twin (x >>= f) (x >>= f') P := (Twin.refl x).bind fun a _ e => e ▸ hf a
theorem Twin.check (b : Bool) : Twin (check keepAll b) (check keepAll b) fun _ _ => b = true := by
  cases b
  · exact Twin.both _ fun _ _ => ⟨rfl, trivial⟩
  · exact Twin.pure rfl
/-- The region of the slice x in the state s. -/
def Of (s : St) (x : Slice) (r : Region) : Prop :=
  r = ⟨x.a, (x.off.eval s).getD 0, (x.len.eval s).getD 0⟩ ∧ r.off + r.len ≤ (s.arr r.a).size
theorem Twin.shown (s : St) (e : Expr) : Twin (shown keepAll s e) (shown keepAll s e) fun v v' => v = v' ∧ v = (e.eval s).getD 0 := by
  refine Twin.bind (R := fun v v' => v = v' ∧ v = (e.eval s).getD 0) (Twin.both _ fun _ => ?_) fun v _ h => ?_
  · cases e.eval s
    · exact Twin.both _ fun _ _ => ⟨rfl, trivial⟩
    · exact Twin.pure ⟨rfl, rfl⟩
  · obtain ⟨rfl, h⟩ := h
    exact Twin.both _ fun _ => Twin.pure ⟨rfl, h⟩
theorem Twin.region (s : St) (x : Slice) : Twin (region keepAll s x) (region keepAll s x) fun r r' => r = r' ∧ Of s x r :=
  (Twin.shown s _).bind fun _ _ e => (Twin.shown s _).bind fun _ _ e' => by
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := e'
    exact (Twin.check _).bind fun _ _ hb => Twin.pure ⟨rfl, rfl, of_decide_eq_true hb⟩
theorem Twin.regions (s : St) : ∀ xs : List Slice, Twin (xs.mapM (Lang.region keepAll s)) (xs.mapM (Lang.region keepAll s)) fun rs rs' =>
    rs = rs' ∧ rs.map (·.a) = xs.map (·.a) ∧ ∀ r ∈ rs, r.off + r.len ≤ (s.arr r.a).size
  | [] => Twin.pure ⟨rfl, rfl, nofun⟩
  | x :: xs => by
    rw [List.mapM_cons]
    refine (Twin.region s x).bind fun r _ e => (Twin.regions s xs).bind fun rs _ e' => Twin.pure ?_
    obtain ⟨rfl, e1, e2⟩ := e
    obtain ⟨rfl, e3, e4⟩ := e'
    exact ⟨rfl, by rw [List.map_cons, List.map_cons, e3, e1], fun y hy => (List.mem_cons.1 hy).elim (· ▸ e2) (e4 y)⟩
theorem Twin.loop {f f' : Nat → St → Comp St} {R : St → St → Prop} (hf : ∀ k s t, R s t → Twin (f k s) (f' k t) R) :
    ∀ (n k : Nat) {s t : St}, R s t → Twin (loop f n k s) (loop f' n k t) R
  | 0, _, _, _, hr => Twin.pure hr
  | n + 1, k, s, t, hr => (hf k s t hr).bind fun _ _ hr => Twin.loop hf n (k + 1) hr
theorem Twin.xof (d : Dom) (x : Bytes) (n : Nat) :
    Twin (OptionT.lift (xof (askO O) d x n)) (OptionT.lift (xof (askO O) d x n)) fun y y' => y = y' ∧ y.length = n := fun tr => by
  have e : (OptionT.lift (Threshold.xof (askO O) d x n) : Comp Bytes).run.run tr = (some (stream O d x n), tr) := by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((Threshold.xof (askO O) d x n).run tr) = _
    rw [xof_askO]
  rw [e]; exact ⟨rfl, rfl, length_stream ..⟩

theorem written_ok {h : Head} {sc : List Nat} {w : W} {b : Bool} {x : Slice} {u : Unit} (hx : x.wf h sc w b = .ok u) (hb : b = true) :
    h.writable x.a = true := by
  simp only [Slice.wf, bind_ok, exists_unit, need_ok, hb, Bool.not_true, Bool.false_or] at hx
  exact hx.2.2.2.2
theorem once_of_filter {l : List Slice} {i j : Nat} {x y : Slice} (h : (l.filter (·.a == x.a)).length = 1) (hx : l[j]? = some x)
    (hy : l[i]? = some y) (hn : i ≠ j) : y.a ≠ x.a := fun e => by
  induction l generalizing i j with
  | nil => cases hx
  | cons z l ih =>
    have pos : ∀ {k : Nat} {v : Slice}, l[k]? = some v → v.a = x.a → 0 < (l.filter (·.a == x.a)).length := fun a b =>
      List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_of_getElem? a, by simpa using b⟩)
    rw [List.filter_cons] at h
    cases i <;> cases j
    · exact hn rfl
    · cases hy; have := pos hx rfl; rw [if_pos (by simpa using e), List.length_cons] at h; omega
    · cases hx; have := pos hy e; rw [if_pos (by simp), List.length_cons] at h; omega
    · split at h
      · have := pos hx rfl; rw [List.length_cons] at h; omega
      · exact ih h hx hy fun q => hn (congrArg (· + 1) q)

theorem Kept.opens {W : Nat → Prop} {ρ : Places} {m m' : St} {a : Nat} (k : Kept (ρ.at a).has m m') (hw : W a) : Kept (Open W ρ) m m' :=
  k.mono fun _ _ p => ⟨a, hw, p⟩

theorem Stmt.twin (c : Stmt) : ∀ {h : Head} {top : Bool} {ix sc sc' : List Nat} {ρ : Places} {m : St}, c.wf h top ix sc = .ok sc' →
    Apart (h.writable · = true) ρ m → Twin (hexec (askO O) keepAll c ρ m) (exec (askO O) keepAll c (ρ.view m)) fun m' s' =>
      s' = ρ.view m' ∧ Kept (Open (h.writable · = true) ρ) m m' := by
  induction c with
  | skip => intro _ _ _ _ _ _ _ _ _; exact Twin.pure ⟨rfl, Kept.refl _⟩
  | stop => intro _ _ _ _ _ _ _ _ _ _; exact ⟨rfl, trivial⟩
  | seq a b iha ihb =>
    intro _ _ _ _ _ _ _ hc hm
    obtain ⟨_, h1, h2⟩ := bind_ok.1 hc
    refine (iha h1 hm).bind fun _ _ e => ?_
    obtain ⟨rfl, e⟩ := e
    exact (ihb h2 (hm.kept e)).mono fun _ _ k => ⟨k.1, e.trans k.2⟩
  | set x e => intro _ _ _ _ _ _ _ _ _; exact Twin.both _ fun _ => Twin.pure ⟨rfl, Kept.set ..⟩
  | reveal x e => intro _ _ _ _ _ _ _ _ _; exact Twin.both _ fun _ => Twin.both _ fun _ => Twin.pure ⟨rfl, Kept.set ..⟩
  | put a i e =>
    intro h _ _ _ _ ρ m hc hm
    simp only [Stmt.wf, bind_ok, exists_unit] at hc
    have hw := written_ok hc.1 rfl
    refine Twin.both _ fun j => Twin.both _ fun v => ?_
    rw [hm.size]
    exact (Twin.check _).bind fun _ _ hb => Twin.pure
      ⟨(hm.put hw (of_decide_eq_true hb)).2, (hm.put hw (of_decide_eq_true hb)).1.opens hw⟩
  | ite c a b iha ihb =>
    intro h _ _ _ _ ρ m hc hm
    simp only [Stmt.wf, bind_ok, exists_unit] at hc
    obtain ⟨-, _, h2, _, h3, -⟩ := hc
    refine Twin.both _ fun v => ?_
    split
    · exact ihb h3 hm
    · exact iha h2 hm
  | «for» i lo hi b ih =>
    intro h _ _ _ _ ρ m hc hm
    simp only [Stmt.wf, bind_ok, exists_unit] at hc
    obtain ⟨-, -, -, _, h4, -⟩ := hc
    refine Twin.both _ fun l => Twin.both _ fun u => Twin.loop (fun k t _ e => ?_) _ _ ⟨rfl, Kept.refl _⟩
    obtain ⟨rfl, e⟩ := e
    have e' := e.trans (Kept.set t i k)
    exact (ih h4 (hm.kept e')).mono fun _ _ q => ⟨q.1, e'.trans q.2⟩
  | call g body res x args arrs ih =>
    intro h _ ix sc sc' ρ m hc hm
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨-, sg, h1, -, h3, -, h5, -⟩ := hc
    have h5 := forIn_ok (P := fun z : Slice × Arr => z.2.out = true → h.writable z.1.a = true ∧ (arrs.filter (·.a == z.1.a)).length = 1)
      (fun z r e => by
        simp only [bind_ok, pure_ok, need_ok, exists_unit] at e
        exact ⟨e.2.2.symm, fun o => ⟨written_ok e.1 o, by simpa [o] using e.2.1⟩⟩) h5
    refine Twin.both _ fun vs => (Twin.regions _ arrs).bind fun rs _ e => ?_
    obtain ⟨rfl, e2, e3⟩ := e
    have hat : ∀ {j : Nat} {r : Region}, rs[j]? = some r → ∃ y, arrs[j]? = some y ∧ y.a = r.a := fun {j r} hr => by
      have := congrArg (·[j]?) e2
      simp only [List.getElem?_map, hr, Option.map_some] at this
      exact Option.map_eq_some_iff.1 this.symm
    have hp : Passes (h.writable · = true) ρ m g rs := by
      refine ⟨by rw [← h3.2, ← List.length_map (f := (·.a)), e2, List.length_map], e3, fun j p r a b o => ?_⟩
      obtain ⟨y, y1, y2⟩ := hat b
      obtain ⟨z1, z2⟩ := h5 (y, p) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, y1, a])) o
      refine ⟨y2 ▸ z1, fun i r' c n => ?_⟩
      obtain ⟨y', y3, y4⟩ := hat c
      exact y2 ▸ y4 ▸ once_of_filter z2 y1 y3 n
    refine Twin.both _ fun _ => ?_
    rw [← hm.enter_view (vs := vs) hp]
    refine (ih h1 (hm.enter hp)).bind fun t _ e => ?_
    obtain ⟨rfl, e⟩ := e
    obtain ⟨k1, k2⟩ := hm.leave hp e
    refine Twin.both _ fun v => Twin.pure ?_
    rw [k2]
    cases x with
    | none => exact ⟨rfl, k1⟩
    | some x => exact ⟨rfl, k1.trans (Kept.set ..)⟩
  | xof d dst parts =>
    intro h _ _ _ _ ρ m hc hm
    simp only [Stmt.wf, bind_ok, exists_unit] at hc
    refine (Twin.regions _ parts).bind fun rs _ e1 => (Twin.region _ dst).bind fun r _ e2 => ?_
    obtain ⟨rfl, -, e1⟩ := e1
    obtain ⟨rfl, e2, e3⟩ := e2
    have hw : h.writable r.a = true := e2 ▸ written_ok hc.1 rfl
    rw [show (rs.flatMap fun r => (m.read (ρ.ptr r)).toList) = rs.flatMap fun r => ((ρ.view m).read r).toList from
      congrArg List.flatten (List.map_congr_left fun q hq => by rw [hm.read (e1 q hq)])]
    refine Twin.both _ fun _ => (Twin.xof _ _ _).bind fun y _ e => ?_
    obtain ⟨rfl, e⟩ := e
    exact Twin.pure ⟨(hm.write hw e3 (B := y.toArray) e).2, (hm.write hw e3 (B := y.toArray) e).1.opens hw⟩
  | reveals y z =>
    intro h _ _ _ _ ρ m hc hm
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit, bne_iff_ne] at hc
    refine (Twin.region _ y).bind fun r _ e1 => (Twin.region _ z).bind fun r' _ e2 => ?_
    obtain ⟨rfl, e1, e3⟩ := e1
    obtain ⟨rfl, e2, e4⟩ := e2
    have hw : h.writable r.a = true := e1 ▸ written_ok hc.1 rfl
    refine (Twin.check _).bind fun _ _ hb => ?_
    have hl : r.len = r'.len := of_decide_eq_true hb
    obtain ⟨k1, k2⟩ := hm.copy hw e3 e4 hl (.inl (by rw [e1, e2]; exact hc.2.2.1))
    have k3 := hm.kept k1
    have : (copy (ρ.ptr r) (ρ.ptr r') m).read (ρ.ptr r) = (ρ.view m).read r' := by
      rw [k3.read (by rw [k3.size, ← hm.size]; exact e3), ← k2, St.read, St.write, arr_change]
      split
      · exact slice_splice_same ((size_slice e4).trans hl.symm) e3
      · rename_i q
        have z : r.len = 0 := Nat.eq_zero_of_not_pos fun p => q ⟨rfl, lt_of_size (by omega)⟩
        rw [St.read, ← hl, z, slice_zero, slice_zero]
    show Twin (monadLift (keepAll (.reveal ((copy (ρ.ptr r) (ρ.ptr r') m).read (ρ.ptr r)).toList)) >>= _) _ _
    rw [this]
    exact Twin.both _ fun _ => Twin.pure ⟨k2, k1.opens hw⟩
  | commit y z b =>
    intro h _ _ _ _ ρ m hc hm
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc
    refine (Twin.region _ y).bind fun r _ e1 => (Twin.region _ z).bind fun r' _ e2 => ?_
    obtain ⟨rfl, e1, e3⟩ := e1
    obtain ⟨rfl, e2, e4⟩ := e2
    have hw : h.writable r.a = true := e1 ▸ written_ok hc.1 rfl
    have hs : y.a ≠ z.a ∨ y = z := by grind
    refine (Twin.check _).bind fun _ _ hb => ?_
    obtain ⟨k1, k2⟩ := hm.copy hw e3 e4 (of_decide_eq_true hb) (hs.imp (by rw [e1, e2]; exact id) fun e => by rw [e1, e2, e])
    show Twin (monadLift (keepAll (.commit (((copy (ρ.ptr r) (ρ.ptr r') m).read (ρ.at r.a)).toList,
      ((copy (ρ.ptr r) (ρ.ptr r') m).read (ρ.at b)).toList))) >>= _) (monadLift (keepAll (.commit
        ((((ρ.view m).write r ((ρ.view m).read r')).arr r.a).toList, (((ρ.view m).write r ((ρ.view m).read r')).arr b).toList))) >>= _) _
    rw [k2, view_arr, view_arr]
    exact Twin.both _ fun _ => Twin.pure ⟨rfl, k1.opens hw⟩
  | reply y z =>
    intro h _ _ _ _ ρ m _ hm
    refine (Twin.region _ y).bind fun r _ e1 => (Twin.region _ z).bind fun r' _ e2 => ?_
    obtain ⟨rfl, -, e3⟩ := e1
    obtain ⟨rfl, -, e4⟩ := e2
    rw [hm.read e3, hm.read e4]
    exact Twin.both _ fun _ => Twin.pure ⟨rfl, Kept.refl _⟩

/-- **References.** For an entry that passes the static check, the semantics with arrays passed by reference, in-place copies and
a stack of local arrays emits the same events, leakage included. -/
theorem references_sound {es extra : List Proc} (hP : (Program.check es extra).isOk = true) {p : Proc} (hp : p ∈ es) (O : Oracle)
    (ins : List Bytes) : heapTrace O p ins = trace O p ins := by
  obtain ⟨-, -, -, sc, hc⟩ := entry_ok hP p hp
  let ρ : Places := ins.zipIdx.map (fun (b, k) => ⟨k, 0, b.length⟩) ++ fresh ins.length p.head.locals
  let m := p.head.frame [] (ins.map (·.toArray))
  have hat : ∀ a, ρ.at a = ⟨a, 0, (m.arr a).size⟩ ∨ ρ.at a = ⟨0, 0, 0⟩ ∧ m.arr a = #[] := fun a => by
    rw [frame_arr, List.getD_eq_getElem?_getD]
    rcases at_parts (ins.zipIdx.map fun (b, k) => ⟨k, 0, b.length⟩) ins.length p.head.locals a with ⟨r, h1, h2⟩ | ⟨k, x, rfl, h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a < ins.length := by simpa using (List.getElem?_eq_some_iff.1 h1).1
      refine .inl (h2.trans ?_)
      simp [ha] at h1
      simp [← h1, List.getElem?_append_left, ha]
    · exact .inl (h2.trans (by simp [List.getElem?_append_right, h1]))
    · exact .inr ⟨h2, by rw [List.getElem?_eq_none (by simpa using h1)]; rfl⟩
  have hm : Apart (p.head.writable · = true) ρ m := by
    refine ⟨fun a => ?_, fun a c b i _ n x y => ?_⟩
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e]
      · exact Nat.le_of_eq (Nat.zero_add _)
      · exact Nat.zero_le _
    · rcases hat a with e | ⟨e, -⟩ <;> rw [e] at x <;> rcases hat c with e' | ⟨e', -⟩ <;> rw [e'] at y <;>
        simp only [Region.has] at x y <;> omega
  have hv : ρ.view m = m := st_ext rfl (by simp [view_size, ρ, m, fresh, Head.frame]) fun a => by
    rw [view_arr]
    rcases hat a with e | ⟨e, e'⟩ <;> rw [e]
    · exact slice_all rfl
    · rw [e']; exact slice_zero
  have := (Twin.both (check keepAll (p.head.fits 0 (ins.map (·.length)))) fun _ => Stmt.twin (O := O) p.body hc hm) []
  rw [hv] at this
  exact this.1

end Threshold.Lang
