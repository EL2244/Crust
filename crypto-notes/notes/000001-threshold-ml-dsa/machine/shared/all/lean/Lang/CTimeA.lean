import Lang.CRun
import Lang.CShow
import Lang.Erase
/-! Two runs on the same public data: the tools. -/
namespace Threshold.Lang.C
variable {α β γ : Type} {O : Oracle} {f : Ev Store → Ev Bytes} {ρ : Places} {Γ : Levels}

def V (f : Ev Store → Ev Bytes) (u : Events) : Seen := (noLeak u).map f
theorem V_append (a b : Events) : V f (a ++ b) = V f a ++ V f b := by unfold V; rw [noLeak_append, List.map_append]
/-- y keeps earlier events and does not read them. -/
abbrev App (y : Comp β) : Prop := relAppend.opt.R y y
theorem App.run {y : Comp β} (k : App y) (b : Events) : y.run.run b = ((y.run.run []).1, b ++ (y.run.run []).2) := by
  have := k b []; rwa [List.append_nil] at this
theorem App.hexec (c : Stmt) (ρ : Places) (m : St) : App (hexec (askO O) keepAll c ρ m) :=
  rel_hexec relAppend relAppend_all (fun q => relAppend.pure (O q)) c ρ m

/-- Neither run faults, and what they show from outside can go on to the same list. -/
def Good (f : Ev Store → Ev Bytes) (y y' : Comp β) : Prop := ∃ (b b' : Events) (r r' : Seen), .fault ∉ b ∧ .fault ∉ b' ∧ V f b = V f b' ∧
  .fault ∉ (y.run.run b).2 ∧ .fault ∉ (y'.run.run b').2 ∧ V f (y.run.run b).2 ++ r = V f (y'.run.run b').2 ++ r'
theorem quiet_step {z : Comp γ} {Q : γ → Prop} (q : Quiet z Q) {g : γ → Comp β} {b : Events} (hb : .fault ∉ b)
    (hn : .fault ∉ ((z >>= g).run.run b).2) : ∃ c u, Q c ∧ .fault ∉ u ∧ V f u = V f b ∧ (z >>= g).run.run b = (g c).run.run u := by
  have k := q b hb
  rw [comp_bind] at hn ⊢
  rcases e : z.run.run b with ⟨_ | c, u⟩ <;> rw [e] at k hn
  · exact (k.elim hn fun k => nomatch (congrArg Prod.fst k)).elim
  · obtain ⟨k1, _, k2, k3⟩ := k
    exact ⟨c, u, k3, k1, congrArg (List.map f) (congrArg Prod.snd k2).symm, rfl⟩
theorem Good.right {z z' : Comp γ} {Q Q' : γ → Prop} {g g' : γ → Comp β} (q : Quiet z Q) (q' : Quiet z' Q') (k : Good f (z >>= g) (z' >>= g')) :
    ∃ c c', Q c ∧ Q' c' ∧ Good f (g c) (g' c') := by
  obtain ⟨b, b', r, r', h1, h2, h3, h4, h5, h6⟩ := k
  obtain ⟨c, u, k1, k2, k3, k4⟩ := quiet_step (f := f) q h1 h4
  obtain ⟨c', u', l1, l2, l3, l4⟩ := quiet_step (f := f) q' h2 h5
  rw [k4] at h4 h6; rw [l4] at h5 h6
  exact ⟨c, c', k1, l1, u, u', r, r', k2, l2, k3.trans (h3.trans l3.symm), h4, h5, h6⟩
theorem bind_more {y : Comp γ} {g : γ → Comp β} (a : ∀ c, App (g c)) (b : Events) : ∃ e, ((y >>= g).run.run b).2 = (y.run.run b).2 ++ e := by
  rw [comp_bind]
  rcases y.run.run b with ⟨_ | c, u⟩
  · exact ⟨[], (List.append_nil _).symm⟩
  · exact ⟨_, congrArg Prod.snd ((a c).run u)⟩
theorem Good.first {y y' : Comp γ} {g g' : γ → Comp β} (a : ∀ c, App (g c)) (a' : ∀ c, App (g' c)) (k : Good f (y >>= g) (y' >>= g')) :
    Good f y y' := by
  obtain ⟨b, b', r, r', h1, h2, h3, h4, h5, h6⟩ := k
  obtain ⟨e, k⟩ := bind_more (y := y) a b
  obtain ⟨e', k'⟩ := bind_more (y := y') a' b'
  rw [k] at h4 h6; rw [k'] at h5 h6
  rw [V_append, V_append, List.append_assoc, List.append_assoc] at h6
  exact ⟨b, b', _, _, h1, h2, h3, fun m => h4 (List.mem_append_left _ m), fun m => h5 (List.mem_append_left _ m), h6⟩
theorem Good.mark {e e' : Ev Store} {g g' : Unit → Comp β} (a : ∀ c, App (g c)) (a' : ∀ c, App (g' c)) (h1 : e.isLeak = false)
    (h2 : e'.isLeak = false) (k : Good f (monadLift (keepAll e) >>= g) (monadLift (keepAll e') >>= g')) : f e = f e' := by
  obtain ⟨b, b', r, r', -, -, h3, -, -, h6⟩ := k.first a a'
  have h6 : V f (b ++ [e]) ++ r = V f (b' ++ [e']) ++ r' := h6
  rw [V_append, V_append, h3, List.append_assoc, List.append_assoc, List.append_right_inj] at h6
  simp only [V, noLeak, List.filter, h1, h2, Bool.not_false, List.map_cons, List.cons_append, List.cons.injEq] at h6
  exact h6.1
/-- Both runs end, with these results and the same view. -/
structure Ran (f : Ev Store → Ev Bytes) (y y' : Comp β) (c c' : β) : Prop where
  r : (y.run.run []).1 = some c
  r' : (y'.run.run []).1 = some c'
  n : .fault ∉ (y.run.run []).2
  n' : .fault ∉ (y'.run.run []).2
  v : V f (y.run.run []).2 = V f (y'.run.run []).2
theorem Good.next {y y' : Comp γ} {g g' : γ → Comp β} {c c' : γ} (a : App y) (a' : App y') (q : Ran f y y' c c')
    (k : Good f (y >>= g) (y' >>= g')) : Good f (g c) (g' c') := by
  obtain ⟨b, b', r, r', h1, h2, h3, h4, h5, h6⟩ := k
  rw [comp_bind, a.run, q.r] at h4; rw [comp_bind, a'.run, q.r'] at h5
  rw [comp_bind, comp_bind, a.run, a'.run, q.r, q.r'] at h6
  exact ⟨_, _, r, r', fun m => (List.mem_append.1 m).elim h1 q.n, fun m => (List.mem_append.1 m).elim h2 q.n',
    by rw [V_append, V_append, h3, q.v], h4, h5, h6⟩
theorem Good.start {y y' : Comp β} (a : App y) (a' : App y') (k : Good f y y') :
    .fault ∉ (y.run.run []).2 ∧ .fault ∉ (y'.run.run []).2 ∧ ∃ r r', V f (y.run.run []).2 ++ r = V f (y'.run.run []).2 ++ r' := by
  obtain ⟨b, b', r, r', -, -, h3, h4, h5, h6⟩ := k
  rw [a.run] at h4 h6; rw [a'.run] at h5 h6
  rw [V_append, V_append, h3, List.append_assoc, List.append_assoc, List.append_right_inj] at h6
  exact ⟨fun m => h4 (List.mem_append_right _ m), fun m => h5 (List.mem_append_right _ m), r, r', h6⟩

theorem low_refl (s : St) : Low Γ s s := ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem low_symm {s t : St} (k : Low Γ s t) : Low Γ t s :=
  ⟨k.nv.symm, k.na.symm, fun a => (k.sz a).symm, fun x e => (k.var x e).symm, fun a e => (k.arr a e).symm⟩
theorem V_of_map (hf : Keeps f) {u u' : Events} (n : .fault ∉ u) (n' : .fault ∉ u') (e : u.map f = u'.map f) : V f u = V f u' := by
  unfold V; rw [← marks_map hf n, ← marks_map hf n', e]
/-- Two runs of a checked statement from states that agree on public data end alike. -/
theorem two_exec (hf : Keeps f) {c : Stmt} (ok : c.ok Γ = true) {s s' : St} (lo : Low Γ s s') {r r' : Seen}
    (n : .fault ∉ (full O c s []).2) (n' : .fault ∉ (full O c s' []).2) (v : V f (full O c s []).2 ++ r = V f (full O c s' []).2 ++ r') :
    V f (full O c s []).2 = V f (full O c s' []).2 ∧ match (full O c s []).1, (full O c s' []).1 with
      | some a, some a' => Low Γ a a' | none, none => True | _, _ => False := by
  obtain ⟨u, e, k⟩ := Sims.exec (O := O) hf c s s ok (low_refl s) []
  obtain ⟨u', e', k'⟩ := Sims.exec (O := O) hf c s' s ok (low_symm lo) []
  replace e : (full O c s []).2 = u := e
  replace e' : (full O c s' []).2 = u' := e'
  rw [e] at n v ⊢; rw [e'] at n' v ⊢
  let say (g : St → List Nat) : St → Lang.Sim := fun b => .leak (.words (g b)) .done
  unfold V at v
  rcases x : (full O c s []).1 with _ | a <;> rcases x' : (full O c s' []).1 with _ | a' <;>
    rw [show ((exec (askO O) keepAll c s).run []).1 = _ from x] at k <;> rw [show ((exec (askO O) keepAll c s').run []).1 = _ from x'] at k'
  · exact ⟨V_of_map hf n n' ((k n (fun _ => .done) r).symm.trans (v ▸ k' n' _ r')), trivial⟩
  · obtain ⟨b, -, k'⟩ := k'
    have p := congrArg List.length ((k n (fun _ => .done) r).symm.trans (v ▸ k' _ r'))
    have q := congrArg List.length ((k n (say fun _ => []) r).symm.trans (v ▸ k' _ r'))
    simp [say] at p q; omega
  · obtain ⟨b, -, k⟩ := k
    have p := congrArg List.length ((k (fun _ => .done) r).symm.trans (v ▸ k' n' _ r'))
    have q := congrArg List.length ((k (say fun _ => []) r).symm.trans (v ▸ k' n' _ r'))
    simp [say] at p q; omega
  · obtain ⟨b, l, k⟩ := k
    obtain ⟨b', l', k'⟩ := k'
    have key : ∀ j : St → Lang.Sim, u.map f ++ ((j b).feedO O r).1 = u'.map f ++ ((j b').feedO O r').1 := fun j => by
      rw [← k j r, ← k' j r', v]
    have p : u.map f = u'.map f := by simpa using key fun _ => .done
    have q : ∀ g : St → List Nat, g b = g b' := fun g => by
      have := key (say g)
      simpa only [say, p, Leak.ev, feedO_leak, feedO_done, List.append_right_inj, List.cons.injEq, Ev.leak.injEq, and_true] using this
    have qa : ∀ j, b.arr j = b'.arr j := fun j => Array.toList_inj.1 (q fun s => (s.arr j).toList)
    have q1 : ∀ g : St → Nat, g b = g b' := fun g => List.head_eq_of_cons_eq (q fun s => [g s])
    exact ⟨V_of_map hf n n' p, l.nv.trans ((q1 (·.vars.size)).trans l'.nv.symm), l.na.trans ((q1 (·.arrs.size)).trans l'.na.symm),
      fun j => (l.sz j).trans ((congrArg _ (qa j)).trans (l'.sz j).symm), fun x e => (l.var x e).trans ((q1 (·.var x)).trans (l'.var x e).symm),
      fun j e => (l.arr j e).trans ((qa j).trans (l'.arr j e).symm)⟩

/-- Two computations of C show the same and end alike. -/
def Same (f : Ev Store → Ev Bytes) (x x' : Comp α) (P : α → α → Prop) : Prop := ∀ a a' : Events, a.map f = a'.map f →
  (x.run.run a).2.map f = (x'.run.run a').2.map f ∧ match (x.run.run a).1, (x'.run.run a').1 with
    | some p, some p' => P p p' | none, none => True | _, _ => False
section
variable {x x' : Comp α} {P R : α → α → Prop}
theorem Same.pure {p p' : α} (k : P p p') : Same f (pure p) (pure p') P := fun _ _ e => ⟨e, k⟩
theorem Same.stop : Same f (failure : Comp α) failure P := fun _ _ e => ⟨e, trivial⟩
theorem Same.bind {g g' : α → Comp β} {Q : β → β → Prop} (k : Same f x x' R) (l : ∀ p p', R p p' → Same f (g p) (g' p') Q) :
    Same f (x >>= g) (x' >>= g') Q := fun a a' e => by
  have k := k a a' e
  rw [comp_bind, comp_bind]
  rcases e1 : x.run.run a with ⟨_ | p, u⟩ <;> rcases e2 : x'.run.run a' with ⟨_ | p', u'⟩ <;> rw [e1, e2] at k
  · exact k
  · exact k.2.elim
  · exact k.2.elim
  · exact l p p' k.2 u u' k.1
theorem Same.left {z z' : Comp γ} {c c' : γ} {g g' : γ → Comp α} (e : z = Pure.pure c) (e' : z' = Pure.pure c') (k : Same f (g c) (g' c') P) :
    Same f (z >>= g) (z' >>= g') P := by rw [e, e', pure_bind, pure_bind]; exact k
theorem Same.emit {e e' : Ev Store} (k : f e = f e') : Same f (monadLift (keepAll e) : Comp Unit) (monadLift (keepAll e')) fun _ _ => True :=
  fun a a' q => ⟨show (a ++ [e]).map f = (a' ++ [e']).map f by simp [q, k], trivial⟩
theorem Same.tell {l l' : List (Option Int)} (k : l = l') : Same f (tell keepAll l : Comp Unit) (tell keepAll l') fun _ _ => True := k ▸ Same.emit rfl
theorem Same.open {s s' : St} {e : E} {v : Int} (k : e.shows s = e.shows s') (h1 : e.eval s = some v) (h2 : e.eval s' = some v) :
    Same f (e.open keepAll s) (e.open keepAll s') fun p p' => p = v ∧ p' = v :=
  (Same.tell (by rw [k, h1, h2])).bind fun _ _ _ => by rw [defined_eq h1, defined_eq h2]; exact .pure ⟨rfl, rfl⟩
theorem Same.store {s s' : St} {e : E} {t : Ty} {o : Option B} {y y' : Nat} {v v' : Int} (k : e.shows s = e.shows s')
    (ko : ∀ p q x y, o.elim [] (·.shows p q x y) = []) (h1 : stored s t y o e = some v) (h2 : stored s' t y' o e = some v') :
    Same f (store keepAll s t y o e) (store keepAll s' t y' o e) fun p p' => p = v ∧ p' = v' :=
  (Same.tell (by rw [k, ko, ko])).bind fun _ _ _ => by rw [defined_eq h1, defined_eq h2]; exact .pure ⟨rfl, rfl⟩
theorem Same.mapM {g g' : γ → Comp α} {l : List γ} {k : List α} (e : Each (fun c p => Same f (g c) (g' c) fun a a' => a = p ∧ a' = p) l k) :
    Same f (l.mapM g) (l.mapM g') fun a a' => a = k ∧ a' = k := by
  induction e with
  | nil => exact .pure ⟨rfl, rfl⟩
  | cons p _ ih => rw [List.mapM_cons, List.mapM_cons]; exact p.bind fun _ _ q => ih.bind fun _ _ r => .pure ⟨by rw [q.1, r.1], by rw [q.2, r.2]⟩
theorem Same.xof (d : Dom) (y y' : Bytes) (n : Nat) :
    Same f (OptionT.lift (xof (askO O) d y n) : Comp Bytes) (OptionT.lift (xof (askO O) d y' n)) fun _ _ => True := fun a a' q => by
  have e : ∀ y tr, (OptionT.lift (Threshold.xof (askO O) d y n) : Comp Bytes).run.run tr = (some (stream O d y n), tr) := fun y tr => by
    show (fun r : Bytes × Events => (some r.1, r.2)) ((Threshold.xof (askO O) d y n).run tr) = _
    rw [xof_askO]
  rw [e, e]; exact ⟨q, trivial⟩
end

end Threshold.Lang.C
