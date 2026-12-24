import NistP.Models.Link.Replay
import NistP.Models.Link.Sound
/-! # Soundness of the checker without its search -/
namespace NistP.Link
open Isa.Sym NistP.FPoly
open NistP.Sched

variable {m : Nat} [Fact m.Prime] {A : Type} [AddCommGroup A]

section Alg
variable {s s' : Alg} {u : Nat → ZMod m} {W : (Nat → ZMod m) → Prop} {o : Mode}

theorem Alg.Ok.noteM (h : s.Ok u) {r a b : Terms} (e : val u r = val u a * val u b) : (s.noteM m o r a b).Ok u := by
  unfold Alg.noteM; cases o.notes
  exacts [h.addProd e, h.note e]

omit [Fact m.Prime] in
@[simp] theorem Alg.noteM_N (r a b : Terms) : (s.noteM m o r a b).N = s.N := by
  unfold Alg.noteM; cases o.notes <;> rfl

theorem Alg.Good.ghost (h : s.Good W) {q x y g : Terms} (hr : ∀ u, W u → val u q = val u x * val u y)
    (e : s.ghost m o q x y = some (s', g)) : s'.Ext W fun u => val u g = val u x * val u y := by
  unfold Alg.ghost at e
  rw [Bool.cond_eq_ite] at e
  split at e
  swap
  · cases e
  rename_i h3
  cases e
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
  have hK : s.N % K ≠ 0 := by
    intro h0; rw [h0] at h3; simp at h3
  refine ⟨fun u => W u ∧ u s.N = val u q, ⟨⟨?_, ?_⟩, fun u hu => ?_⟩, fun _ h => h.1, fun u hu => ?_⟩
  · obtain ⟨u, hu⟩ := h.free.ne
    exact ⟨_, h.free.upd u hu s.N (val u q) le_rfl hK, by rw [ok_update h3.2 le_rfl hK]; simp⟩
  · intro u hu g c hg hgK
    have hg' : s.N + 1 ≤ g := by simpa using hg
    refine ⟨h.free.upd u hu.1 g c (by omega) hgK, ?_⟩
    rw [ok_update h3.2 (by omega) hgK, Function.update_of_ne (by omega), hu.2]
  · refine Alg.Ok.noteM (Alg.Ok.addRel ((h.ok u hu.1).setDef hu.2 _ _) ?_) ?_
    · rw [val_sub, val_one, hu.2, sub_self]
    · rw [val_one, hu.2, hr u hu.1]
  · show val u [([s.N], 1)] = _
    rw [val_one, hu.2, hr u hu.1]

theorem Alg.Good.mulM (h : s.Good W) {x y q : Terms} (e : s.mulM m o x y = some (s', q)) :
    s'.Ext W fun u => val u q = val u x * val u y := by
  unfold Alg.mulM at e
  cases h1 : (isConst x || isConst y)
  swap
  · rw [h1] at e; cases e; exact ⟨W, h, fun _ h => h, fun u _ => val_mul' x y⟩
  rw [h1] at e
  simp only [cond] at e
  have hr : ∀ u, W u → val u (s.reduce m (mul m x y)) = val u x * val u y := fun u hu => by
    rw [(h.ok u hu).reduce, val_mul']
  generalize s.reduce m (mul m x y) = r at e hr
  split at e
  · split at e
    · cases e
      exact ⟨W, ⟨by simpa using h.free, fun u hu => (h.ok u hu).noteM (hr u hu)⟩, fun _ h => h, hr⟩
    · exact h.ghost hr e
  have hf : ∀ u, W u → val u x * val u y = ((s.facOf m x).1 * (s.facOf m y).1 % m : Nat) *
      valF u (merge (s.facOf m x).2 (s.facOf m y).2) := fun u hu => by
    rw [valF_merge, ZMod.natCast_mod, Nat.cast_mul, mul_mul_mul_comm, ← (h.ok u hu).facOf, ← (h.ok u hu).facOf]
  generalize (s.facOf m x).1 * (s.facOf m y).1 % m = c at e hf
  generalize merge (s.facOf m x).2 (s.facOf m y).2 = l at e hf
  split at e
  · rename_i t ht
    cases e
    have k : ∀ u, W u → val u (mulTerm m [] c t) = val u x * val u y := fun u hu => by
      rw [val_mulTerm', hf u hu, (h.ok u hu).prodOf ht]; simp [monVal]
    exact ⟨W, ⟨by simpa using h.free, fun u hu =>
      ((h.ok u hu).addRel (by rw [val_sub, hr u hu, k u hu, sub_self])).noteM (k u hu)⟩, fun _ h => h,
      fun u hu => ((h.ok u hu).reduce _).trans (k u hu)⟩
  split at e
  · cases e
    exact ⟨W, ⟨by simpa using h.free, fun u hu =>
      ((h.ok u hu).noteM (hr u hu)).addFac ((hr u hu).trans (hf u hu))⟩, fun _ h => h, hr⟩
  obtain ⟨⟨t, g⟩, hg, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  obtain ⟨W', gd, w1, w2⟩ := h.ghost hr hg
  exact ⟨W', ⟨by simpa using gd.free, fun u hu => (gd.ok u hu).addFac ((w2 u hu).trans (hf u (w1 u hu)))⟩, w1, w2⟩

theorem Alg.Good.evalM {env : List Terms} (ex : Expr) : ∀ {s s' : Alg} {W : (Nat → ZMod m) → Prop} {q : Terms},
    s.Good W → Alg.evalM m o env ex s = some (s', q) →
      s'.Ext W fun u => val u q = ex.eval (env.map (val u)) := by
  induction ex with
  | var i => intro s s' W q h e; cases e; exact ⟨W, h, fun _ h => h, fun u _ => val_getD env i⟩
  | const c => intro s s' W q h e; cases e; exact ⟨W, h, fun _ h => h, fun u _ => val_const' c⟩
  | add a b iha ihb | sub a b iha ihb =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    obtain ⟨W2, g2, s2, q2⟩ := ihb g1 hy
    exact ⟨W2, g2, fun u h => s1 u (s2 u h), fun u hu => by
      simp only [val_add', val_sub, Expr.eval, q1 u (s2 u hu), q2 u hu]⟩
  | neg a iha | smul c a iha =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    exact ⟨W1, g1, s1, fun u hu => by simp only [val_neg', val_mul', val_const', Expr.eval, q1 u hu]⟩
  | mul a b iha ihb =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    obtain ⟨W2, g2, s2, q2⟩ := ihb g1 hy
    obtain ⟨W3, g3, s3, q3⟩ := g2.mulM e
    exact ⟨W3, g3, fun u h => s1 u (s2 u (s3 u h)), fun u hu => by
      simp only [Expr.eval, q3 u hu, q1 u (s2 u (s3 u hu)), q2 u (s3 u hu)]⟩
  | sq a iha =>
    intro s s' W q h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨W1, g1, s1, q1⟩ := iha h hx
    obtain ⟨W3, g3, s3, q3⟩ := g1.mulM e
    exact ⟨W3, g3, fun u h => s1 u (s3 u h), fun u hu => by
      simp only [Expr.eval, q3 u hu, q1 u (s3 u hu)]⟩

theorem Alg.Good.linesM (es : List Expr) : ∀ {env r : List Terms} {s s' : Alg} {W : (Nat → ZMod m) → Prop},
    s.Good W → Alg.linesM m o es env s = some (s', r) →
      s'.Ext W fun u => r.map (val u) = Slp.runLines (env.map (val u)) es := by
  induction es with
  | nil => intro env r s s' W h e; cases e; exact ⟨W, h, fun _ h => h, fun _ _ => rfl⟩
  | cons ex es ih =>
    intro env r s s' W h e
    obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨W1, g1, s1, q1⟩ := Alg.Good.evalM ex h hx
    obtain ⟨W2, g2, s2, q2⟩ := ih g1 e
    exact ⟨W2, g2, fun u h => s1 u (s2 u h), fun u hu => by
      show r.map (val u) = _
      rw [q2 u hu, Slp.runLines, List.map_append, List.map_singleton, q1 u (s2 u hu)]⟩

theorem Alg.Good.progM (h : s.Good W) {p : Slp} {a r : List Terms} (e : s.linesM m o p.lines a = some (s', r)) :
    s'.Ext W fun u => p.eval (a.map (val u)) = (p.outs.map fun i => r.getD i []).map (val u) := by
  obtain ⟨W1, g1, s1, q1⟩ := Alg.Good.linesM _ h e
  refine ⟨W1, g1, s1, fun u hu => ?_⟩
  simp only [Slp.eval, ← q1 u hu, List.map_map]
  exact List.map_congr_left fun i _ => (val_getD _ i).symm

theorem Alg.Ok.defineM (h : s.Ok u) {q : List Terms} {b : Nat}
    (e : q.map (val u) = (outP b q.length).map (val u)) : (s.defineM m o q b).Ok u := by
  induction q generalizing s b with
  | nil => exact h
  | cons t q ih =>
    simp only [List.length_cons, outP, List.map_cons, List.cons.injEq, val_one] at e
    refine ih (Alg.Ok.addRel (h.setDef e.1.symm s.N _) ?_) e.2
    rw [val_sub, val_one, e.1, sub_self]

@[simp] theorem Alg.defineM_N (q : List Terms) (b : Nat) : (s.defineM m o q b).N = s.N := by
  induction q generalizing s b with
  | nil => rfl
  | cons t q ih => rw [Alg.defineM, ih, Alg.addRel_N]

theorem Alg.Ok.equal (h : s.Ok u) {p q : Terms} (e : s.equal m p q = true) : val u p = val u q := by
  simp only [Alg.equal, Bool.or_eq_true, List.isEmpty_iff] at e
  rcases e with ((e | e) | e) | e
  · rw [termsEq_eq e]
  · have := h.reduce (sub m p q)
    rw [e, val_sub] at this
    exact sub_eq_zero.1 this.symm
  · rw [h.facOf p, h.facOf q, facEq_val e]
  · have := zeroX_val h.defs _ _ e
    rwa [h.reduce, val_sub, sub_eq_zero] at this

theorem Alg.Ok.equals (h : s.Ok u) {p q : List Terms} (e : s.equals m p q = true) :
    p.map (val u) = q.map (val u) := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons _ _ => cases e
  | cons t p ih => cases q with
    | nil => cases e
    | cons t' q =>
      simp only [Alg.equals, Bool.and_eq_true] at e
      simp only [List.map_cons, h.equal e.1, ih e.2]

theorem Alg.clear_ok : s.clear.Ok u :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩

def Held.Ok (l : Held) (u : Nat → ZMod m) : Prop := ∀ e ∈ l, val u e.1 = val u e.2.1 * val u e.2.2

end Alg

theorem pairEq_eq : ∀ {a b : PLin}, pairEq a b = true → a = b
  | [], [], _ => rfl
  | (c, i) :: l, (d, j) :: r, h => by
    simp only [pairEq, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
    rw [h.1.1, h.1.2, pairEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem mem_of_drop {α : Type} {l r : List α} {i : Nat} {e : α} (h : l.drop i = e :: r) : e ∈ l :=
  List.mem_of_mem_drop (h ▸ List.mem_cons_self)

variable {c : Cfg} {I : Interp A (ZMod m)} {x : Nat} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
  {sc : Script} {fs : List Arith.Net.FStep} {res : List Arith.Net.Lin}

section State
variable {regs : List A} {u : Nat → ZMod m} {s s' : St} {v : Nat → ZMod m}

theorem St.At.hasAt (L : Laws c I) (h : s.At I x regs u) {r i : Nat} {f : Known} (e : s.hasAt m r f i = true) :
    f.Holds I x regs u r := by
  unfold St.hasAt at e
  split at e
  · rename_i a b ha
    rw [Known.Holds, ha]; exact (L.eq ..).2 (h.alg.equal e)
  · rename_i a ha
    rw [Known.Holds, ha]; exact (L.nz ..).2 (h.isNz L _ _ e)
  · split at e
    · cases e
    · rename_i k _ hk
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      rw [Known.Holds, ← pairEq_eq e.1.1, ← e.1.2, ← h.alg.equals e.2]
      exact h.facts _ k (mem_of_drop hk)

theorem St.At.hasAllAt (L : Laws c I) (h : s.At I x regs u) (hs : s.Sem c x regs) {abs bits pts env} :
    ∀ {l : List Pat} {at' : List Nat}, s.hasAllAt m abs bits pts env l at' = true →
    ∀ f ∈ l, f.Holds I (bitsOf x abs bits) (pts.map (Lin.eval regs)) (env.map (val u))
  | [], _, _ => nofun
  | f :: l, at', e => by
    rw [St.hasAllAt, Bool.and_eq_true, Bool.cond_eq_ite] at e
    refine List.forall_mem_cons.2 ⟨?_, h.hasAllAt L hs e.2⟩
    have e := e.1
    split at e
    · exact h.hasAll L hs (l := [f]) (by simp [St.hasAll, e]) f List.mem_cons_self
    · exact (St.inst_holds h.alg (hs.fold _)).1 (h.hasAt L e)

theorem St.applyAt_leads (L : Laws c I) {sp : Spec} {i : Inst} {at' : List Nat} {outs : List Terms} {Rr}
    (hsp : sp.Sound I x Rr) (h : s.applyAt c sp i at' outs = some s') :
    Leads c I x regs (fun u => s.alg.Ok u → Rr (i.args.map (val u)) (outs.map (val u))) s s' := by
  unfold St.applyAt at h
  rw [Bool.cond_eq_ite] at h
  split at h
  swap
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, hok⟩, k0⟩, k1⟩ := hc
  obtain ⟨⟨s₁, o⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Bool.cond_eq_ite, L.hm] at h
  split at h
  swap
  · cases h
  rename_i hpre
  cases h
  obtain ⟨a1, a2⟩ := St.lookAll_spec (I := I) (x := x) (regs := regs) h1
  obtain ⟨b1, b2⟩ := St.forbids_spec (x := x) (regs := regs) (fin := finPts c (i.pts ++ o) s₁ sp.pre) L
    (sp.forbid.map (substL (i.pts ++ o))) s₁
  generalize List.foldl _ s₁ _ = s₂ at *
  intro hs
  obtain ⟨c1, c2⟩ := St.learnAll_spec (x := x) (regs := regs) L (abs := sp.abs) (bits := i.bits) (pts := i.pts ++ o)
    (env := i.args ++ i.ghosts ++ outs ++ fresh s₂.alg.N sp.nH) sp.post
    { s₂ with alg := { s₂.alg with N := s₂.alg.N + sp.nH } }
  have hs₂ : s₂.Sem c x regs := (c2 hs).1
  have hs₁ := (b2 hs₂).1
  refine ⟨(a2 hs₁).1, fun W f a => ?_⟩
  have step : ∀ u, W u → s₂.At I x regs u ∧ ∃ g : List (ZMod m), g.length = sp.nH ∧ ∀ p ∈ sp.post,
      p.Holds I (bitsOf x sp.abs i.bits) ((i.pts ++ o).map (Lin.eval regs))
        ((i.args ++ i.ghosts ++ outs).map (val u) ++ g) := fun u w => by
    obtain ⟨d1, d2⟩ := (a2 hs₁).2 u (a u w).2
    have pre := d1.hasAllAt L hs₁ hpre
    obtain ⟨e1, e2⟩ := (b2 hs₂).2 u d1 (finPts_ne L hs₁ pre)
    refine ⟨e1, ?_⟩
    simp only [List.map_append, d2] at pre ⊢
    refine hsp _ _ _ _ _ (by simpa) (by simpa) (by simpa) (by simpa) (fun e => by rw [e]; rfl)
      ((a u w).1 (a u w).2.alg) pre fun l hl => ?_
    have := e2 _ (List.mem_map_of_mem hl)
    rwa [eval_substL, List.map_append, d2] at this
  rw [c1, b1, a1]
  refine ⟨_, f.fresh k0 k1 hok (Q := fun env => ∀ p ∈ sp.post,
    p.Holds I (bitsOf x sp.abs i.bits) ((i.pts ++ o).map (Lin.eval regs)) env) fun u w => (step u w).2,
    fun u w => ⟨w.1, ?_⟩⟩
  have := (c2 hs).2 u ⟨(step u w.1).1.alg.setN _, (step u w.1).1.facts, (step u w.1).1.looks⟩
    (by rw [b1, a1]; exact w.2)
  rwa [b1, a1] at this

theorem St.use_leads' (L : Laws c I) (hc : c.Sound I x R) {cur : Option Arith.Net.FStep}
    (hv : ∀ f, cur = some f → f.Holds R v) {o : Mode} {r : Nat} {i : Inst} {at' : List Nat} {y}
    (h : s.prepare c o cur r i = some y) (h' : y.2.2.2.applyAt c y.1 y.2.1 at' y.2.2.1 = some s') :
    Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s' := by
  unfold St.prepare at h
  simp only [L.hm] at h
  split at h
  · rename_i id sp _ f hr
    rw [Bool.cond_eq_ite] at h
    split at h
    swap
    · cases h
    rename_i hid
    cases h
    obtain rfl := Nat.beq_eq.mp hid
    refine (St.applyAt_leads L (hc.rules _ (mem_of_drop hr)) h').mono fun u hu ok => ?_
    rw [args_val ok hu, val_outP hu]
    exact hv f rfl
  · rename_i p sp _ hr
    obtain ⟨⟨g, out⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have := St.applyAt_leads (regs := regs) L (hc.rules _ (mem_of_drop hr)) h'
    refine fun hs => ⟨(this hs).1, fun W fr a => ?_⟩
    obtain ⟨W', gd, w1, w2⟩ := Alg.Good.progM ⟨fr, fun u w => (a u w).2.alg⟩ h1
    obtain ⟨W₂, f₂, a₂⟩ := (this hs).2 W' gd.free fun u w =>
      ⟨fun _ => w2 u w, gd.ok u w, (a u (w1 u w)).2.facts, (a u (w1 u w)).2.looks⟩
    exact ⟨W₂, f₂, fun u w => ⟨w1 u (a₂ u w).1, (a₂ u w).2⟩⟩
  · cases h

theorem St.inlineM_leads (L : Laws c I) (hc : c.Sound I x R) {f : Arith.Net.FStep} (hv : f.Holds R v) {o : Mode} {r}
    (h : s.inlineM c o f = some (s', r)) : Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s' := by
  unfold St.inlineM at h
  simp only [L.hm] at h
  split at h
  · cases h
  rename_i p hp
  obtain ⟨⟨g, out⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Bool.cond_eq_ite] at h
  split at h
  swap
  · cases h
  rename_i hl
  cases h
  refine fun hs => ⟨hs, fun W fr a => ?_⟩
  obtain ⟨W', gd, w1, w2⟩ := Alg.Good.progM (p := p) ⟨fr, fun u w => (a u w).2.alg⟩ h1
  refine ⟨W', by simpa using gd.free, fun u w => ⟨w1 u w, ?_, (a u (w1 u w)).2.facts, (a u (w1 u w)).2.looks⟩⟩
  refine (gd.ok u w).defineM ?_
  have hp' : (f.id, p) ∈ c.progs := by
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hp
    rw [e]; simp
  rw [← w2 u w, args_val (a u (w1 u w)).2.alg (a u (w1 u w)).1, val_outP (a u (w1 u w)).1, List.length_map,
    Nat.beq_eq.mp hl]
  exact hc.progs _ hp' _ _ hv

theorem St.At.kept (h : s.At I x regs u) {k : Keep} {e : Known} (he : s.kept m k = some e) : e.Holds I x regs u k.r := by
  unfold St.kept at he
  split at he
  · cases he
  · rename_i hd _; cases he; exact h.facts _ _ (mem_of_drop hd)
  · rename_i f _ a hd _
    rw [Bool.cond_eq_ite] at he
    split at he
    · rename_i g
      cases he
      have := h.facts _ _ (mem_of_drop hd)
      rwa [Known.Holds, h.alg.equals g] at this
    · cases he

/-- `Leads`, with the products that are noted and a property `P` that becomes `P'`. -/
def Run.Leads (c : Cfg) (I : Interp A (ZMod m)) (x : Nat) (regs : List A) (v : Nat → ZMod m) (t : Run)
    (P : (Nat → ZMod m) → Prop) (t' : Run) (P' : (Nat → ZMod m) → Prop) : Prop :=
  t'.s.Sem c x regs → t.s.Sem c x regs ∧ ∀ W, Free W t.s.alg.N →
    (∀ u, W u → (∀ i, u (K * i) = v i) ∧ t.s.At I x regs u ∧ t.held.Ok u ∧ P u) →
    ∃ W', Free W' t'.s.alg.N ∧ ∀ u, W' u → W u ∧ t'.s.At I x regs u ∧ t'.held.Ok u ∧ P' u

variable {t t' t'' : Run} {P P' P'' : (Nat → ZMod m) → Prop}

theorem Run.Leads.trans (h : t.Leads c I x regs v P t' P') (h' : t'.Leads c I x regs v P' t'' P'') :
    t.Leads c I x regs v P t'' P'' := fun e => by
  refine ⟨(h (h' e).1).1, fun W f a => ?_⟩
  obtain ⟨W₁, f₁, a₁⟩ := (h (h' e).1).2 W f a
  obtain ⟨W₂, f₂, a₂⟩ := (h' e).2 W₁ f₁ fun u w => ⟨(a u (a₁ u w).1).1, (a₁ u w).2⟩
  exact ⟨W₂, f₂, fun u w => ⟨(a₁ u (a₂ u w).1).1, (a₂ u w).2⟩⟩

theorem Run.Leads.of (h : Link.Leads c I x regs (fun u => ∀ i, u (K * i) = v i) t.s t'.s) (e : t'.held = t.held) :
    t.Leads c I x regs v P t' P := fun hs => by
  refine ⟨(h hs).1, fun W f a => ?_⟩
  obtain ⟨W', f', a'⟩ := (h hs).2 W f fun u w => ⟨(a u w).1, (a u w).2.1⟩
  exact ⟨W', f', fun u w => ⟨(a' u w).1, (a' u w).2, e ▸ (a u (a' u w).1).2.2⟩⟩

/-- A step that makes no ghost and writes nothing into the schedule. -/
theorem Run.Leads.same (a : t'.s.alg.N = t.s.alg.N) (b : t'.s.steps = t.s.steps) (d : t'.s.len = t.s.len)
    (h : ∀ u, t.s.At I x regs u → t.held.Ok u → P u → t'.s.At I x regs u ∧ t'.held.Ok u ∧ P' u) :
    t.Leads c I x regs v P t' P' := fun hs =>
  ⟨by rwa [St.Sem, b, d] at hs, fun W f w => ⟨W, a ▸ f, fun u hu => ⟨hu, h u (w u hu).2.1 (w u hu).2.2.1 (w u hu).2.2.2⟩⟩⟩

theorem Run.cmd_leads (L : Laws c I) (hc : c.Sound I x R) {notes : Bool} {a : Cmd}
    (hv : ∀ f, t.cur = some f → f.Holds R v) (ha : ∀ f ∈ stepsOf [a], f.Holds R v) (h : t.cmd c notes a = some t') :
    t.Leads c I x regs v P t' P ∧ ∀ f, t'.cur = some f → f.Holds R v := by
  cases a with
  | next f =>
    cases h
    exact ⟨.of (St.bump_leads _) rfl, fun g e => by cases e; exact ha f List.mem_cons_self⟩
  | inline l =>
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨.of (St.inlineM_leads L hc (hv f hf) hy) rfl, hv⟩
  | use r i at' l =>
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨.of (St.use_leads' L hc hv hy hs) rfl, hv⟩
  | again k =>
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [L.hm] at he ⊢
    obtain ⟨a1, a2, a3⟩ := St.learn_frame (m := m) (s := t.s) k.r e
    exact ⟨.same a1 a2 a3 fun u w k p => ⟨w.learn L (w.kept he), k, p⟩, hv⟩
  | hold r a b =>
    simp only [Run.cmd, L.hm, Bool.cond_eq_ite] at h
    split at h
    · rename_i g
      cases h
      exact ⟨.same rfl rfl rfl fun u w k p => ⟨w, List.forall_mem_cons.2 ⟨(w.alg.equal g).trans (val_mul' _ _), k⟩, p⟩, hv⟩
    · cases h
  | split n =>
    simp only [Run.cmd, L.hm] at h
    split at h
    · cases h
    rename_i e _ hd
    rw [Bool.cond_eq_ite] at h
    split at h
    swap
    · cases h
    rename_i g
    cases h
    obtain ⟨a1, a2, a3⟩ := St.learn_frame (m := m) (s := t.s) 1 ⟨[], [], [t.s.alg.reduce m e.2.1]⟩
    obtain ⟨b1, b2, b3⟩ := St.learn_frame (m := m) (s := t.s.learn m 1 ⟨[], [], [t.s.alg.reduce m e.2.1]⟩) 1
      ⟨[], [], [t.s.alg.reduce m e.2.2]⟩
    refine ⟨.same (b1.trans a1) (b2.trans a2) (b3.trans a3) fun u w k p => ⟨?_, k, p⟩, hv⟩
    · have nz := w.isNz L _ _ g
      rw [k e (mem_of_drop hd)] at nz
      have one {p : Terms} (h : val u p ≠ 0) : Known.Holds I x regs u 1 ⟨[], [], [t.s.alg.reduce m p]⟩ :=
        (L.nz ..).2 (by rwa [w.alg.reduce])
      exact (w.learn L (one (left_ne_zero_of_mul nz))).learn L (one (right_ne_zero_of_mul nz))

theorem stepsOf_cons (a : Cmd) (l : List Cmd) : stepsOf (a :: l) = stepsOf [a] ++ stepsOf l := by cases a <;> rfl

theorem Run.cmds_leads (L : Laws c I) (hc : c.Sound I x R) : ∀ {l : List Cmd} {t t' : Run},
    (∀ f, t.cur = some f → f.Holds R v) → (∀ f ∈ stepsOf l, f.Holds R v) → t.cmds c l = some t' →
    t.Leads c I x regs v P t' P ∧ ∀ f, t'.cur = some f → f.Holds R v
  | [], _, _, hv, _, h => by cases h; exact ⟨.of .refl rfl, hv⟩
  | a :: l, t, t', hv, hl, h => by
    obtain ⟨t₁, h1, h⟩ := Option.bind_eq_some_iff.1 h
    rw [stepsOf_cons, List.forall_mem_append] at hl
    obtain ⟨a1, a2⟩ := Run.cmd_leads (regs := regs) (P := P) L hc hv hl.1 h1
    obtain ⟨b1, b2⟩ := Run.cmds_leads L hc a2 hl.2 h
    exact ⟨a1.trans b1, b2⟩

theorem Cfg.Sound.only (hc : c.Sound I x R) (l : List Bool) : (c.only l).Sound I x R := by
  refine ⟨?_, hc.progs⟩
  have := hc.rules
  simp only [Cfg.only]
  generalize c.rules = rs at this
  induction rs generalizing l with
  | nil => simp [strike]
  | cons r rs ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [strike]
    · rw [List.forall_mem_cons] at this
      refine List.forall_mem_cons.2 ⟨?_, ih l this.2⟩
      cases b
      exacts [fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, nofun⟩, this.1]

def Filed.Holds (I : Interp A (ZMod m)) (x : Nat) (regs : List A) (u : Nat → ZMod m) : Filed → Prop
  | .fact r f => f.Holds I x regs u r
  | .prod r a b => val u r = val u a * val u b

def Aside (I : Interp A (ZMod m)) (x : Nat) (regs : List A) (a : Trie Filed) (u : Nat → ZMod m) : Prop :=
  ∀ i e, a.get i = some e → e.Holds I x regs u

theorem Run.put_ok (L : Laws c I) (h : t.s.At I x regs u) (k : t.held.Ok u) : ∀ {l : List (Nat × Put)} {a a'},
    t.put m l a = some a' → Aside I x regs a u → Aside I x regs a' u
  | [], _, _, e, w => by cases e; exact w
  | p :: l, a, a', e, w => by
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
    refine Run.put_ok L h k e fun i z hz => ?_
    rw [Trie.get_set] at hz
    split at hz
    swap
    · exact w i z hz
    cases hz
    rcases p with ⟨_, _ | q | n | ⟨n, b⟩⟩
    · obtain ⟨f, hf, hy⟩ := Option.bind_eq_some_iff.1 hy
      cases hy; exact h.kept hf
    · simp only [Run.stored, Bool.cond_eq_ite] at hy
      split at hy
      · rename_i g; cases hy; exact (L.eq ..).2 (h.alg.equal g)
      · cases hy
    · simp only [Run.stored] at hy
      split at hy
      · cases hy
      · rename_i hd; cases hy; exact k _ (mem_of_drop hd)
    · simp only [Run.stored, Bool.cond_eq_ite] at hy
      split at hy
      · rename_i r f hf
        split at hy
        · rename_i g
          cases hy
          have := w _ _ hf
          rwa [Filed.Holds, Known.Holds, h.alg.equals g] at this
        · cases hy
      · cases hy

theorem Run.fetch_spec (L : Laws c I) {a : Trie Filed} : ∀ (l : List Nat) (t : Run),
    (t.fetch m a l).cur = t.cur ∧ (t.fetch m a l).s.alg.N = t.s.alg.N ∧ (t.fetch m a l).s.steps = t.s.steps ∧
      (t.fetch m a l).s.len = t.s.len ∧ ∀ u, Aside I x regs a u → t.s.At I x regs u → t.held.Ok u →
        (t.fetch m a l).s.At I x regs u ∧ (t.fetch m a l).held.Ok u
  | [], _ => ⟨rfl, rfl, rfl, rfl, fun _ _ h k => ⟨h, k⟩⟩
  | i :: l, t => by
    unfold Run.fetch
    split
    · rename_i r f e
      obtain ⟨a1, a2, a3⟩ := St.learn_frame (m := m) (s := t.s) r f
      obtain ⟨b0, b1, b2, b3, b4⟩ := Run.fetch_spec L l { t with s := t.s.learn m r f }
      exact ⟨b0, b1.trans a1, b2.trans a2, b3.trans a3, fun u w h k => b4 u w (h.learn L (w _ _ e)) k⟩
    · rename_i r y z e
      obtain ⟨b0, b1, b2, b3, b4⟩ := Run.fetch_spec L l { t with held := (r, y, z) :: t.held }
      exact ⟨b0, b1, b2, b3, fun u w h k => b4 u w h (List.forall_mem_cons.2 ⟨w _ _ e, k⟩)⟩
    · exact Run.fetch_spec L l t

theorem mem_pick {α : Type} {l : List α} {e : α} : ∀ {r : List Nat}, e ∈ pick l r → e ∈ l
  | [], h => nomatch h
  | _ :: _, h => (List.mem_append.1 h).elim (fun h => List.mem_of_mem_drop (List.mem_of_mem_take h)) mem_pick

theorem Run.move_leads (L : Laws c I) {a a' : Trie Filed} {w : Move} (h : t.move m a w = some (t', a')) :
    t.Leads c I x regs v (Aside I x regs a) t' (Aside I x regs a') ∧ t'.cur = t.cur := by
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  obtain ⟨b0, b1, b2, b3, b4⟩ := Run.fetch_spec (x := x) (regs := regs) (a := a') L w.fetch ⟨t.cur,
    { t.s with alg := bif w.clear then t.s.alg.clear else t.s.alg, facts := .empty, looks := pick t.s.looks w.looks }, []⟩
  refine ⟨.same (b1.trans (by cases w.clear <;> rfl)) b2 b3 fun u h k p => ?_, b0⟩
  have p' := Run.put_ok L h k hb p
  obtain ⟨d1, d2⟩ := b4 u p' ⟨by cases w.clear; exacts [h.alg, Alg.clear_ok], fun _ _ h => (by cases h),
    fun e he => h.looks e (mem_pick he)⟩ nofun
  exact ⟨d1, d2, p'⟩

end State

/-! ## Whole computations -/

/-- Some commands go through the steps `l` and lead from `t`, with `a` put aside, to `t'`. -/
inductive Reach (c : Cfg) : Run → Trie Filed → List Arith.Net.FStep → Run → Prop
  | done (t a) : Reach c t a [] t
  | piece {t a t₁ t' l} (k : List Bool) (r : List Cmd) : t.cmds (c.only k) r = some t₁ → Reach c t₁ a l t' →
      Reach c t a (stepsOf r ++ l) t'
  | move {t a t₁ a₁ t' l} (w : Move) : t.move c.m a w = some (t₁, a₁) → Reach c t₁ a₁ l t' → Reach c t a l t'

theorem Reach.leads (L : Laws c I) (hc : c.Sound I x R) {regs : List A} {v : Nat → ZMod m} {t t' : Run} {a l}
    (h : Reach c t a l t') (hv : ∀ f, t.cur = some f → f.Holds R v) (hl : ∀ f ∈ l, f.Holds R v) :
    t.Leads c I x regs v (Aside I x regs a) t' fun _ => True := by
  induction h with
  | done t a => exact .same rfl rfl rfl fun _ h k _ => ⟨h, k, trivial⟩
  | piece k r h1 _ ih =>
    rw [List.forall_mem_append] at hl
    obtain ⟨a, b⟩ := Run.cmds_leads (c := c.only k) (regs := regs) ⟨L.1, L.2, L.3, L.4, L.5, L.6⟩ (hc.only k) hv hl.1 h1
    exact Run.Leads.trans a (ih b hl.2)
  | move w h1 _ ih =>
    obtain ⟨a, b⟩ := Run.move_leads (regs := regs) (v := v) L (L.hm ▸ h1)
    exact a.trans (ih (b ▸ hv) hl)

/-- Some commands go through the steps `fs` from the facts of the rule, and its conclusions hold at the end. -/
def Spec.Holds (sp : Spec) (c : Cfg) (fs : List Arith.Net.FStep) (res : List Arith.Net.Lin) : Prop :=
  ∃ t h at', Reach { c with name := false } (sp.start { c with name := false }) .empty fs t ∧ sp.finish c res t.s h at' = true

/-- Each of the rules about a single step holds of the step and its results, by the rules of `c`. -/
def Derived (c : Cfg) (more : List (Nat × Spec)) : Prop :=
  ∀ e ∈ more, e.2.abs = true ∧ e.2.Holds c (aloneAt e.1 e.2.nArg e.2.nOut) (outsOf e.2.nArg e.2.nOut)

omit [Fact m.Prime] in
theorem rel_aloneAt {R : Nat → List (ZMod m) → List (ZMod m) → Prop} {id : Nat} {a b : List (ZMod m)} (h : R id a b) :
    Arith.Net.Rel R (aloneAt id a.length b.length) (outsOf a.length b.length) a b := by
  have ha : a = (List.range a.length).map fun i => (a ++ b).getD i 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1]
  have hb : b = (List.range b.length).map fun i => (a ++ b).getD (a.length + i) 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 _
    simp [List.getD_eq_getElem?_getD, h1]
  refine ⟨fun i => (a ++ b).getD i 0, ha, fun f hf => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 hf
    simp only [Arith.Net.FStep.Holds, List.map_map, Function.comp_def, Arith.Net.Lin.eval_var, List.range'_eq_map_range]
    rwa [← ha, ← hb]
  · simpa only [outsOf, List.map_map, Function.comp_def, Arith.Net.Lin.eval_var] using hb

open Classical in
/-- `Job.accepts`, with any commands in the place of the script and of the acts of the job. -/
@[implemented_by Job.accepts] def Job.passes (j : Job) (c : Cfg) (_ : Script) (fs : List Arith.Net.FStep) (res : List Arith.Net.Lin)
    (lo hi : Nat) (ranges : List Range) (α β : Int) (E : List Nat) : Bool :=
  decide (∃ more t i S, Derived c more ∧ Reach (c.ext more) (j.start (c.ext more)) .empty fs t ∧
    j.finish (c.ext more) res t.s i = some S ∧ covers lo hi (ranges.map fun r => (r.lo, r.hi)) = true ∧
    ∀ r ∈ ranges, S.accepts c.n r { α := α, β := β } E = true)

open Classical in
/-- `Spec.check`, with any commands in the place of the script and the acts. -/
@[implemented_by Spec.check] def Spec.passes (sp : Spec) (c : Cfg) (_ : Script) (_ _ : List Act) (fs : List Arith.Net.FStep)
    (res : List Arith.Net.Lin) : Bool :=
  decide (∃ more, Derived c more ∧ sp.Holds (c.ext more) fs res)

/-- The check by given commands, with the rules of `c`. -/
theorem Job.replay_sound {j : Job} {lo hi : Nat} {ranges : List Range} {α β : Int} {E : List Nat} {t : Run} {i : Nat}
    {S : Schedule} (reach : Reach c (j.start c) .empty fs t) (h : j.finish c res t.s i = some S)
    (cov : covers lo hi (ranges.map fun r => (r.lo, r.hi)) = true)
    (acc : ∀ r ∈ ranges, S.accepts c.n r { α := α, β := β } E = true) (L : Laws c I)
    (hc : c.Sound I x R) {v : Nat → ZMod m} (hv : ∀ f ∈ fs, f.Holds R v) {H : A} (hH : addOrderOf H = c.n)
    (hH0 : H ≠ 0) (init : ∀ f ∈ j.init, f.Holds I x [H] ((List.range j.nIn).map v))
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hE : x ∉ E) :
    I j.rep [] ((α * x + β) • H) (res.map (·.eval v)) := by
  obtain ⟨r, hr, h1, h2⟩ := covers_mem cov hlo hhi
  obtain ⟨e, safe⟩ := Schedule.accepts_sound (acc r hr) hH (T := tablesOf S.tables H) (fun _ _ _ _ => rfl) h1 h2
  rw [show (Goal.mk α β 0 0).eval x = α * x + β by simp [Goal.eval]] at e
  rw [← e]
  replace safe := safe hE
  unfold Job.finish at h
  split at h
  · cases h
  rename_i k _ hk
  rw [Bool.cond_eq_ite] at h
  split at h
  swap
  · cases h
  rename_i g
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at g
  obtain ⟨⟨⟨⟨g0, g4⟩, g1⟩, g2⟩, g3⟩ := g
  obtain rfl := Option.some.inj h
  have sem := (sem_of_safe g1 safe).2 []
  have h0 := (run_step (T := tablesOf c.tables H) (x := x) _ [] g3).1
  simp only [Schedule.result, List.append_nil] at sem ⊢
  generalize run (tablesOf c.tables H) x [] (Step.lin k.pt [] :: t.s.steps).reverse = regs at *
  have h0 : regs.getD 0 0 = H := by
    rw [Step.eval, tablesOf, g2] at h0; simpa [Sel.eval, Table.entry, signedSum] using h0
  have lead := reach.leads (regs := regs) L hc nofun hv (by rw [St.Sem, h0]; exact sem.2.2)
  obtain ⟨c1, c2⟩ := St.learnAll_spec (x := x) (regs := regs) L (abs := true) (bits := []) (pts := [[(1, 0)]])
    (env := outP 0 j.nIn) j.init ((St.start 1 [.look 0 .one []] []).push 2 ⟨[], [(1, 0)], []⟩)
  obtain ⟨W, ⟨⟨u, hu⟩, -⟩, a⟩ := lead.2 _ (free_real v _) fun u hu => ⟨hu, (c2 lead.1).2 u
    ((start_at (by simp)).push ((L.pnz ..).2 (by rwa [eval_single, one_smul, h0])))
    (by rw [val_outP hu, ← List.range_eq_range']; simpa only [List.map_cons, List.map_nil, eval_single, one_smul, h0, bitsOf, cond] using init),
    nofun, fun _ _ h => (by cases h)⟩
  have := (a u hu).2.1.facts _ k (mem_of_drop hk)
  rw [Known.Holds, g0, (a u hu).2.1.alg.equals (L.hm ▸ g4), List.map_map,
    show val u ∘ linP m = (·.eval v) from funext (val_linP (a u hu).1)] at this
  have e : regs.getD t.s.len 0 = Lin.eval regs k.pt := sem.1
  rwa [e]

/-- The check of a rule by given commands. -/
theorem Spec.Holds.sound {sp : Spec} (h : sp.Holds c fs res) (L : Laws c I) (hc : ∀ y, (sp.abs = true → y = x) → c.Sound I y R) :
    sp.Sound I x (Arith.Net.Rel R fs res) := by
  intro a g b P y la lg lb lP hy ⟨v, ha, hv, hb⟩ pre forb
  obtain ⟨t, gh, at', reach, h⟩ := h
  simp only [Spec.finish, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.isEmpty_iff, L.hm] at h
  obtain ⟨⟨⟨⟨g1, g0⟩, g2⟩, g3⟩, g4⟩ := h
  have L' : Laws { c with name := false } I := ⟨L.1, L.2, L.3, L.4, L.5, L.6⟩
  have hc' : Cfg.Sound { c with name := false } I y R := ⟨(hc y hy).1, (hc y hy).2⟩
  obtain ⟨regs, hr⟩ : ∃ regs, regs = P ++ sp.looks.map (Look.val y P) := ⟨_, rfl⟩
  have hp : ((List.range (sp.nPt + sp.looks.length)).map fun i => ([(1, i)] : PLin)).map (Lin.eval regs) = regs := by
    refine List.ext_getElem (by simp [hr, lP]) fun i h1 h2 => ?_
    simp [eval_single, h2]
  have sem : t.s.Sem { c with name := false } y regs := by rw [St.Sem, g1]; trivial
  have lead := reach.leads (regs := regs) L' hc' nofun hv sem
  rw [← hr] at pre forb ⊢
  have fr := (free_real v 1).fresh (k := sp.nG) (by decide) g2 (env := []) rfl (Q := fun e => e = g)
    fun _ _ => ⟨g, lg, rfl⟩
  have env : ∀ u, (∀ i, u (K * i) = v i) ∧ ([] ++ fresh 1 sp.nG).map (val u) = g →
      (outP 0 sp.nArg ++ fresh 1 sp.nG).map (val u) = a ++ g := fun u hu => by
    rw [List.map_append, val_outP hu.1, ← List.range_eq_range', ← la, ← ha, ← hu.2, List.nil_append]
  have looks : ∀ (l : List Look) (Q : List A), (∀ k ∈ l, k.val y regs = k.val y P) →
      (∃ t, regs = Q ++ l.map (Look.val y P) ++ t) →
      ∀ e ∈ lookRegs Q.length l, regs.getD e.2 0 = e.1.val y regs := by
    intro l
    induction l with
    | nil => simp [lookRegs]
    | cons k l ih =>
      rintro Q hk ⟨t, ht⟩
      refine List.forall_mem_cons.2 ⟨by rw [hk k (List.mem_cons_self ..)]; simp [ht], ?_⟩
      simpa using ih (Q ++ [k.val y P]) (fun e he => hk e (List.mem_cons_of_mem _ he)) ⟨t, by simp [ht]⟩
  obtain ⟨c1, c2⟩ := St.learnAll_spec (x := y) (regs := regs) L' (abs := true) (bits := [])
    (pts := (List.range (sp.nPt + sp.looks.length)).map fun i => [(1, i)])
    (env := outP 0 sp.nArg ++ fresh 1 sp.nG) (sp.forbid.map (fun l => { rep := 2, pt := l }) ++ sp.pre) _
  obtain ⟨W, ⟨⟨u, hu⟩, -⟩, w⟩ := lead.2
    (fun u => (∀ i, u (K * i) = v i) ∧ ([] ++ fresh 1 sp.nG).map (val u) = g) (by rw [Spec.start, c1]; exact fr)
    fun u hu => ⟨hu.1, (c2 lead.1).2 u
    (by
      have := start_at (I := I) (u := u) (len := sp.nPt + sp.looks.length) (steps := [])
        (lP ▸ looks sp.looks P (fun k hk => by
          rw [Look.val, Look.val, hr, eval_take (List.all_eq_true.1 g0 k hk) _ lP.ge]) ⟨[], by simp [hr]⟩)
      exact ⟨this.alg.setN _, this.facts, this.looks⟩)
    (by
      rw [hp, env u hu]
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hf
        exact (L.pnz ..).2 (forb l hl)
      · exact pre f hf), nofun, fun _ _ h => (by cases h)⟩
  have := (w u hu).2.1.hasAllAt L' sem g4
  rw [hp, List.map_append, List.map_append, env u (w u hu).1, List.map_map,
    show val u ∘ linP m = (·.eval v) from funext (val_linP (w u hu).1.1), ← hb] at this
  exact ⟨_, by simpa using g3, this⟩


theorem Laws.ext {more : List (Nat × Spec)} (L : Laws c I) : Laws (c.ext more) I := ⟨L.1, L.2, L.3, L.4, L.5, L.6⟩

theorem Derived.sound {more : List (Nat × Spec)} (hd : Derived c more) (L : Laws c I) (hc : c.Sound I x R) :
    (c.ext more).Sound I x R := by
  refine ⟨fun r hr => ?_, hc.progs⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact hc.rules r hr
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    obtain ⟨ab, h⟩ := hd e he
    have s := h.sound (x := x) (R := R) L fun y hy => (hy ab).symm ▸ hc
    exact fun a g b P y h1 h2 h3 h4 h5 h6 => s a g b P y h1 h2 h3 h4 h5 (by
      have := rel_aloneAt (R := R) (id := e.1) h6
      rwa [h1, h3] at this)

/-- STATUS: `Job.accepts_sound` holds as well if the rules and their arguments are given in the place of a search, facts and
equations are dropped on the way, and rules about single steps are derived from the others. -/
theorem Job.passes_sound {j : Job} {lo hi : Nat} {ranges : List Range} {α β : Int} {E : List Nat}
    (h : j.passes c sc fs res lo hi ranges α β E = true) (L : Laws c I)
    (hc : c.Sound I x R) {v : Nat → ZMod m} (hv : ∀ f ∈ fs, f.Holds R v) {H : A} (hH : addOrderOf H = c.n)
    (hH0 : H ≠ 0) (init : ∀ f ∈ j.init, f.Holds I x [H] ((List.range j.nIn).map v))
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hE : x ∉ E) :
    I j.rep [] ((α * x + β) • H) (res.map (·.eval v)) := by
  obtain ⟨more, t, i, S, hd, reach, h, cov, acc⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact Job.replay_sound (c := c.ext more) reach h cov acc L.ext (hd.sound L hc) hv hH hH0 init hlo hhi hE

/-- STATUS: The same for `Spec.check_sound`. -/
theorem Spec.passes_sound {sp : Spec} {first last : List Act} (h : sp.passes c sc first last fs res = true)
    (L : Laws c I) (hc : ∀ y, (sp.abs = true → y = x) → c.Sound I y R) :
    sp.Sound I x (Arith.Net.Rel R fs res) := by
  obtain ⟨more, hd, h⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
  exact h.sound L.ext fun y hy => hd.sound L (hc y hy)

end NistP.Link
