import Lang.CSound
import Lang.CToStmt
import Lang.CQuiet
import Lang.Heap
/-! A run of C beside a run of the semantics with references: the tools. -/
namespace Threshold.Lang.C
variable {α β γ δ : Type} {O : Oracle} {h : Head} {ix sc sc' : List Nat} {ρ : Places} {s t m : St}

/-- If y does not fault, then x emits its events without the leakage and ends alike, with values in P. -/
def Sim (x : Comp α) (y : Comp β) (P : α → β → Prop) : Prop :=
  ∀ tr : Events, .fault ∉ tr → match y.run.run tr with
    | (some b, u) => .fault ∉ u ∧ ∃ a, x.run.run (noLeak tr) = (some a, noLeak u) ∧ P a b
    | (none, u) => .fault ∈ u ∨ x.run.run (noLeak tr) = (none, noLeak u)
section
variable {x : Comp α} {y : Comp β} {P R : α → β → Prop}
theorem Sim.pure {a : α} {b : β} (hp : P a b) : Sim (pure a) (pure b) P := fun _ ht => ⟨ht, a, rfl, hp⟩
theorem Sim.bind {f : α → Comp γ} {g : β → Comp δ} {Q : γ → δ → Prop} (hx : Sim x y R) (hf : ∀ a b, R a b → Sim (f a) (g b) Q) :
    Sim (x >>= f) (y >>= g) Q := fun tr ht => by
  have h1 := hx tr ht
  rw [comp_bind, comp_bind]
  rcases e : y.run.run tr with ⟨_ | b, u⟩ <;> rw [e] at h1
  · exact h1.imp id fun k => by rw [k]
  · obtain ⟨h2, a, h3, h4⟩ := h1; rw [h3]; exact hf a b h4 u h2
theorem Sim.and {Q : β → Prop} (hx : Sim x y R) (hq : ∀ tr b u, y.run.run tr = (some b, u) → Q b) (hp : ∀ a b, R a b → Q b → P a b) :
    Sim x y P := fun tr ht => by
  have h1 := hx tr ht
  rcases e : y.run.run tr with ⟨_ | b, u⟩ <;> rw [e] at h1
  · exact h1
  · obtain ⟨h2, a, h3, h4⟩ := h1; exact ⟨h2, a, h3, hp a b h4 (hq tr b u e)⟩
theorem Sim.mono (hx : Sim x y R) (hp : ∀ a b, R a b → P a b) : Sim x y P := hx.and (Q := fun _ => True) (fun _ _ _ _ => trivial) fun a b r _ => hp a b r
theorem Sim.left {f : γ → Comp α} {z : Comp γ} {c : γ} (hz : z = Pure.pure c) (k : Sim (f c) y P) : Sim (z >>= f) y P := by rw [hz, pure_bind]; exact k
theorem Sim.post {f : γ → α} {z : Comp γ} {Q : γ → β → Prop} (k : Sim z y Q) (hp : ∀ c b, Q c b → P (f c) b) : Sim (z >>= fun c => Pure.pure (f c)) y P := by
  rw [← bind_pure y]; exact k.bind fun c b q => .pure (hp c b q)
/-- y emits only leakage and gives a value in Q, or faults. -/
def Quiet (y : Comp β) (Q : β → Prop) : Prop := Sim (Pure.pure ()) y fun _ b => Q b
theorem Sim.right {z : Comp γ} {g : γ → Comp β} {Q : γ → Prop} (hz : Quiet z Q) (k : ∀ c, Q c → Sim x (g c) P) : Sim x (z >>= g) P := by
  rw [← pure_bind () fun _ => x]; exact Sim.bind hz fun _ c q => k c q
theorem Sim.fault : Sim x (monadLift (keepAll .fault) >>= fun _ => failure) P := fun tr _ => .inl (show _ ∈ tr ++ [_] by simp)
theorem Sim.stop : Sim (failure : Comp α) (failure : Comp β) P := fun _ _ => .inr rfl
end
theorem Sim.mark {e : Ev Store} (h1 : e.isLeak = false) (h2 : e ≠ .fault) : Sim (monadLift (keepAll e)) (monadLift (keepAll e)) fun _ _ => True :=
  fun tr ht => ⟨show _ ∉ tr ++ [e] by simp [ht, h2.symm], (), show (_, noLeak tr ++ [e]) = (_, noLeak (tr ++ [e])) by simp [noLeak, h1], trivial⟩
theorem Sim.emit {e : Ev Store} {a : α} {b : β} {P : α → β → Prop} (h1 : e.isLeak = false) (h2 : e ≠ .fault) (hp : P a b) :
    Sim (monadLift (keepAll e) >>= fun _ => Pure.pure a) (monadLift (keepAll e) >>= fun _ => Pure.pure b) P := (Sim.mark h1 h2).bind fun _ _ _ => .pure hp
theorem Quiet.leak {e : Ev Store} (h1 : e.isLeak = true) : Quiet (monadLift (keepAll e)) fun _ => True := fun tr ht =>
  ⟨show _ ∉ tr ++ [e] from fun k => (List.mem_append.1 k).elim ht fun k => (by rw [← List.mem_singleton.1 k] at h1; cases h1), (), show (_, noLeak tr) = (_, noLeak (tr ++ [e])) by simp [noLeak, h1], trivial⟩
theorem Quiet.check (b : Bool) : Quiet (check keepAll b) fun _ => b = true := by
  cases b
  · exact Sim.fault
  · exact Sim.pure rfl
theorem Quiet.value (s : St) (e : Expr) : Quiet (value keepAll s e) fun v => e.eval s = some v := by
  refine Sim.right (Quiet.leak rfl) fun _ _ => ?_
  cases e.eval s
  · exact Sim.fault
  · exact Sim.pure rfl
theorem Quiet.shown (s : St) (e : Expr) : Quiet (shown keepAll s e) fun v => e.eval s = some v :=
  Sim.right (Quiet.value s e) fun _ hv => Sim.right (Quiet.leak rfl) fun _ _ => Sim.pure hv
def At (s : St) (y : Slice) (r : Region) : Prop :=
  r.a = y.a ∧ y.off.eval s = some r.off ∧ y.len.eval s = some r.len ∧ r.off + r.len ≤ (s.arr r.a).size
theorem Quiet.region (s : St) (y : Slice) : Quiet (region keepAll s y) (At s y) :=
  Sim.right (Quiet.shown s _) fun _ h1 => Sim.right (Quiet.shown s _) fun _ h2 => Sim.right (Quiet.check _) fun _ h3 =>
    Sim.pure ⟨rfl, h1, h2, of_decide_eq_true h3⟩
inductive Each {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Each R [] []
  | cons {a b l k} : R a b → Each R l k → Each R (a :: l) (b :: k)
theorem Quiet.mapM {f : α → Comp β} {R : α → β → Prop} (hf : ∀ a, Quiet (f a) (R a)) : ∀ l : List α, Quiet (l.mapM f) (Each R l)
  | [] => Sim.pure .nil
  | a :: l => by rw [List.mapM_cons]; exact Sim.right (hf a) fun _ p => Sim.right (Quiet.mapM hf l) fun _ q => Sim.pure (.cons p q)
theorem Each.get {R : α → β → Prop} {l : List α} {k : List β} (e : Each R l k) : l.length = k.length ∧ ∀ {j : Nat} {b}, k[j]? = some b → ∃ a, l[j]? = some a ∧ R a b := by
  induction e with
  | nil => exact ⟨rfl, nofun⟩
  | cons p _ ih => exact ⟨congrArg (· + 1) ih.1, fun {j b} hb => by cases j with | zero => cases hb; exact ⟨_, rfl, p⟩ | succ j => exact ih.2 hb⟩
theorem Sim.xof (d : Dom) (x : Bytes) (n : Nat) : Sim (OptionT.lift (xof (askO O) d x n)) (OptionT.lift (xof (askO O) d x n)) Eq := fun tr ht => by
  have e : ∀ tr, (OptionT.lift (Threshold.xof (askO O) d x n) : Comp Bytes).run.run tr = (some (stream O d x n), tr) := fun tr => by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((Threshold.xof (askO O) d x n).run tr) = _
    rw [xof_askO]
  rw [e]; exact ⟨ht, _, e _, rfl⟩
theorem defined_eq {o : Option α} {v : α} (e : o = some v) : defined keepAll o = (pure v : Comp α) := by rw [e]; rfl
theorem check_eq {b : Bool} (e : b = true) : check keepAll b = (pure () : Comp Unit) := by rw [e]; rfl

/-- The state t of C and the state m of the semantics, before a statement. -/
structure Pre (h : Head) (ix sc : List Nat) (ρ : Places) (t m : St) : Prop where
  ap : Apart (h.writable · = true) ρ m
  ty : Typed h (ρ.view m)
  eq : InScope sc t m
  nv : m.vars.size = h.vars.length
  sub : ∀ i ∈ ix, i ∈ sc
theorem view_scope (k : InScope sc t m) : InScope sc (ρ.view t) (ρ.view m) := ⟨by simp only [Places.view, k.read], k.nv, k.var⟩
theorem junk_scope (k : InScope sc t m) {x v : Nat} (hx : x ∉ sc) : InScope sc (t.set x v) m :=
  ⟨k.arrs, size_wr.trans k.nv, fun y hy => (rd_wr_ne (a := t.vars) (i := x) (j := y) fun e => hx (e ▸ hy)).trans (k.var y hy)⟩
theorem enter_scope {sc0 : List Nat} (k : InScope sc0 t m) (hs : ∀ y ∈ sc0, y ∈ sc) (x : Nat) : InScope sc0 ((obj h sc x).enter t) m := by
  unfold Obj.enter; split
  · rename_i e; exact junk_scope k fun q => by simp [obj, hs x q] at e
  · exact k
theorem Pre.val (p : Pre h ix sc ρ t m) {e : Expr} {pub : Bool} {v : Nat} (he : e.wf h sc = .ok ()) (hv : e.eval (ρ.view m) = some v) :
    defined keepAll ((toC h pub e).eval (ρ.view t)) = (pure (v : Int) : Comp Int) := defined_eq (toC_at p.ty (view_scope p.eq) he hv).u.ev
theorem Pre.at (p : Pre h ix sc ρ t m) {n : String} {b : Bool} {off len : E} {r : Region} (h1 : off.eval (ρ.view t) = some (r.off : Int))
    (h2 : len.eval (ρ.view t) = some (r.len : Int)) (h3 : r.off + r.len ≤ ((ρ.view m).arr r.a).size) :
    Span.run keepAll ρ t ⟨n, r.a, off, len, b⟩ = (pure (ρ.ptr r) : Comp Region) := by
  rw [p.ap.size] at h3
  simp only [Span.run, defined_eq h1, defined_eq h2, pure_bind, check_eq (decide_eq_true (show (0 : Int) ≤ r.off ∧ (0 : Int) ≤ r.len ∧
    (r.off : Int) + r.len ≤ (ρ.at r.a).len by omega)), Int.toNat_natCast]
theorem Pre.span (p : Pre h ix sc ρ t m) {y : Slice} {r : Region} {b : Bool} (hy : y.off.wf h sc = .ok () ∧ y.len.wf h sc = .ok ())
    (hr : At (ρ.view m) y r) : (span h b y).run keepAll ρ t = (pure (ρ.ptr r) : Comp Region) := by
  have := p.at (n := name (h.arr y.a).name) (b := b) (toC_at (pub := true) p.ty (view_scope p.eq) hy.1 hr.2.1).u.ev
    (toC_at (pub := true) p.ty (view_scope p.eq) hy.2 hr.2.2.1).u.ev hr.2.2.2
  rwa [hr.1] at this
theorem mapM_pure {f : α → Comp β} {l : List α} {k : List β} (e : Each (fun a b => f a = pure b) l k) : l.mapM f = pure k := by
  induction e with
  | nil => rfl
  | cons p _ ih => rw [List.mapM_cons, p, ih, pure_bind, pure_bind]
theorem apart_of {r q : Region} (k : ∀ b i, r.has b i → ¬q.has b i) : apart r q = true := by
  have := k r.a (max r.off q.off)
  simp only [Region.has, apart, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, true_and] at this ⊢
  omega

theorem grow_mem {x y : Nat} (k : y ∈ sc) : y ∈ grow sc x := by unfold grow; split <;> simp [k]
theorem toS_grows (c : Stmt) : ∀ {sc : List Nat} {y : Nat}, y ∈ sc → y ∈ (toS h sc c).2 := by
  induction c with
  | seq a b iha ihb => exact fun k => ihb (iha k)
  | set | reveal => exact grow_mem
  | call g b res x => cases x <;> first | exact id | exact grow_mem
  | _ => exact id
theorem leave_scope (c : Stmt) {sc0 : List Nat} : ∀ {sc : List Nat} {t : St}, InScope sc0 t m → (∀ y ∈ sc0, y ∈ sc) →
    InScope sc0 ((toS h sc c).1.leave t) m := by
  induction c with
  | seq a b iha ihb => exact fun k hs => iha (ihb k fun y hy => toS_grows a (hs y hy)) hs
  | set | reveal => exact fun k hs => enter_scope k hs _
  | call g b res x =>
    intro sc t k hs
    cases x with
    | none => exact k
    | some x => simp only [toS]; split <;> exact enter_scope k hs _
  | commit y z => intro sc t k _; simp only [toS]; split <;> exact k
  | _ => exact fun k _ => k
theorem assign_grow {x : Nat} {w : W} (ha : assign h ix sc x w = .ok sc') : sc' = grow sc x ∧ x < h.vars.length ∧ x ∉ ix ∧ w.bits ≤ (h.var x).w.bits := by
  simp only [assign, bind_ok, pure_ok, need_ok, exists_unit, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ⟨ha.2.symm, ha.1.1.1, by simpa using ha.1.1.2, ha.1.2⟩
theorem toS_scope (c : Stmt) {top : Bool} : ∀ {ix sc sc' : List Nat}, c.wf h top ix sc = .ok sc' → (toS h sc c).2 = sc' := by
  induction c with
  | seq a b iha ihb => intro _ _ _ hc; obtain ⟨_, h1, h2⟩ := bind_ok.1 hc; simp only [toS, iha h1, ihb h2]
  | set | reveal => intro _ _ _ hc; obtain ⟨_, _, h2⟩ := bind_ok.1 hc; exact (assign_grow h2).1.symm
  | call g b res x =>
    intro _ _ _ hc
    simp only [Stmt.wf, bind_ok, need_ok, exists_unit] at hc
    obtain ⟨-, _, -, -, -, -, -, h2⟩ := hc
    cases x with
    | none => exact pure_ok.1 h2
    | some x => exact (assign_grow h2).1.symm
  | _ => intro _ _ _ hc; simp only [Stmt.wf, bind_ok, pure_ok, need_ok, exists_unit] at hc; simp only [toS]; grind

/-- What is known of a run with references. -/
theorem hexec_keeps {c : Stmt} {top : Bool} (hc : c.wf h top ix sc = .ok sc') (p : Pre h ix sc ρ t m) (tr : Events) (m' : St) (u : Events)
    (e : (hexec (askO O) keepAll c ρ m).run.run tr = (some m', u)) : Apart (h.writable · = true) ρ m' ∧ Typed h (ρ.view m') := by
  have k := (Stmt.twin (O := O) c hc p.ap tr).2
  have q := (scopes_sound (O := O) hc p.ty (InScope.refl _)).2
  have f : (full O c (ρ.view m) []).1 = ((exec (askO O) keepAll c (ρ.view m)).run.run tr).1 := (congrArg Prod.fst (full_append O c _ tr)).symm
  rw [e] at k; rw [f] at q
  revert k q
  rcases ((exec (askO O) keepAll c (ρ.view m)).run.run tr).1 with _ | s'
  · exact fun k => k.elim
  · exact fun k q => ⟨p.ap.kept k.2, k.1 ▸ q.1⟩

end Threshold.Lang.C
