import NistP.Models.Link.AlgSound
import NistP.Models.Link.PointSound
import NistP.Scalar.CombThm
/-! # Soundness of the checker -/
namespace NistP.Link
open Isa.Sym NistP.FPoly
open NistP.Sched

variable {m : Nat} [Fact m.Prime] {A : Type} [AddCommGroup A]

/-- The reserved statements have their meaning, those of `fin` hold of nonzero points only, and a multiple of a nonzero
point vanishes only if `n` divides the factor. -/
structure Laws (c : Cfg) (I : Interp A (ZMod m)) : Prop where
  hm : c.m = m
  eq : ∀ b Q u w, I 0 b Q [u, w] ↔ u = w
  nz : ∀ b Q u, I 1 b Q [u] ↔ u ≠ 0
  pnz : ∀ b Q, I 2 b Q [] ↔ Q ≠ 0
  fin : ∀ r ∈ c.fin, ∀ b Q a, I r b Q a → Q ≠ 0
  ord : ∀ (k : ℤ) (Q : A), k • Q = 0 → k % c.n = 0 ∨ Q = 0

def Rule.Sound (I : Interp A (ZMod m)) (x : Nat) (R : Nat → List (ZMod m) → List (ZMod m) → Prop) : Rule → Prop
  | .real id sp => sp.Sound I x (R id)
  | .virt p sp => sp.Sound I x fun a b => p.eval a = b

/-- Every rule is right, and the stages that are said to run a program do so. -/
structure Cfg.Sound (c : Cfg) (I : Interp A (ZMod m)) (x : Nat)
    (R : Nat → List (ZMod m) → List (ZMod m) → Prop) : Prop where
  rules : ∀ r ∈ c.rules, r.Sound I x R
  progs : ∀ e ∈ c.progs, ∀ a b, R e.1 a b → e.2.eval a = b

/-- The multiples of `H` that the tables name. -/
def tablesOf (T : List Table) (H : A) (tab i : Nat) : A := (T.getD tab default).entry i • H

variable {c : Cfg} {I : Interp A (ZMod m)} {x : Nat} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
  {sc : Script} {fs : List Arith.Net.FStep} {res : List Arith.Net.Lin}

section State
variable {regs : List A} {u : Nat → ZMod m} {W : (Nat → ZMod m) → Prop} {s s' : St}

def Known.Holds (I : Interp A (ZMod m)) (x : Nat) (regs : List A) (u : Nat → ZMod m) (r : Nat) (f : Known) : Prop :=
  I r (f.bits.map (Sel.eval x)) (Lin.eval regs f.pt) (f.args.map (val u))

/-- What the state says holds under the valuation `u`. -/
structure St.At (I : Interp A (ZMod m)) (x : Nat) (regs : List A) (s : St) (u : Nat → ZMod m) : Prop where
  alg : s.alg.Ok u
  facts : ∀ r, ∀ f ∈ s.bucket r, f.Holds I x regs u r
  looks : ∀ e ∈ s.looks, regs.getD e.2 0 = e.1.val x regs

/-- The schedule so far holds of the registers. -/
def St.Sem (c : Cfg) (x : Nat) (regs : List A) (s : St) : Prop :=
  Link.Sem (tablesOf c.tables (regs.getD 0 0)) x regs s.steps s.len

theorem St.At.push (h : s.At I x regs u) {r : Nat} {f : Known} (hf : f.Holds I x regs u r) :
    (s.push r f).At I x regs u := by
  refine ⟨h.alg, fun r' g hg => ?_, h.looks⟩
  simp only [St.bucket, St.push, Trie.get_set] at hg
  split at hg
  · subst r'
    rcases List.mem_cons.1 hg with rfl | hg
    · exact hf
    · exact h.facts _ g hg
  · exact h.facts _ g hg

theorem St.At.emit (h : s.At I x regs u) (st : Step) : (s.emit st).At I x regs u := ⟨h.alg, h.facts, h.looks⟩

theorem St.Sem.of_emit {st : Step} (h : (s.emit st).Sem c x regs) : s.Sem c x regs := h.2.2

theorem St.Sem.fold (h : s.Sem c x regs) (l : PLin) : Lin.eval regs (s.fold l) = Lin.eval regs l := by
  rw [← eval_norm l]
  unfold St.fold
  split
  · rename_i a b r e
    rw [e]
    split
    · rename_i i hi
      rw [eval_single, findName_sound h hi, ← eval_prim]
    · rfl
  · rfl

theorem St.name_spec (l : PLin) : (s.name c l).1.alg = s.alg ∧
    ((s.name c l).1.Sem c x regs → s.Sem c x regs ∧ Lin.eval regs (s.name c l).2 = Lin.eval regs l ∧
      ∀ u, s.At I x regs u → (s.name c l).1.At I x regs u) := by
  unfold St.name
  split
  · rename_i a b r e
    cases c.name
    · exact ⟨rfl, fun h => ⟨h, by rw [← St.Sem.fold (s := s) h l, e]; rfl, fun _ h => h⟩⟩
    · refine ⟨rfl, fun h => ⟨h.of_emit, ?_, fun _ h => h.emit _⟩⟩
      have h1 : regs.getD s.len 0 = Lin.eval regs (prim (a :: b :: r)).2 := h.1
      rw [← h.of_emit.fold l, e]
      simp only [cond]
      rw [eval_single, h1, ← eval_prim]
  · exact ⟨rfl, fun h => ⟨h, h.fold l, fun _ h => h⟩⟩

theorem nzProd_sound {nz : Terms → Bool} (hnz : ∀ p, nz p = true → val u p ≠ 0) {q : Terms} :
    ∀ {l : List (Terms × Terms × Terms)}, (∀ e ∈ l, val u e.1 = val u e.2.1 * val u e.2.2) →
      nzProd nz q l = true → val u q ≠ 0
  | [], _, h => by cases h
  | (r, a, b) :: l, hl, h => by
    simp only [nzProd, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [← termsEq_eq h.1.1, hl _ (List.mem_cons_self ..)]
      exact mul_ne_zero (hnz _ h.1.2) (hnz _ h.2)
    · exact nzProd_sound hnz (fun e he => hl e (List.mem_cons_of_mem _ he)) h

theorem cast_ne {k : Nat} (h : Nat.beq (k % m) 0 = false) : (k : ZMod m) ≠ 0 := fun e => by
  rw [Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e)] at h; cases h

theorem monVal_ne {a : Mon} (h : ∀ v ∈ a, u v ≠ 0) : monVal u a ≠ 0 := by
  induction a with
  | nil => exact one_ne_zero
  | cons v a ih => exact mul_ne_zero (h v (List.mem_cons_self ..)) (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem St.At.isNz (L : Laws c I) (h : s.At I x regs u) : ∀ (f : Nat) (p : Terms), s.isNz m f p = true → val u p ≠ 0
  | 0, _, e => by cases e
  | f + 1, p, e => by
    suffices k : val u (monic m (s.alg.reduce m p)) ≠ 0 by
      rw [val_monic, h.alg.reduce] at k; exact right_ne_zero_of_mul k
    unfold St.isNz at e
    split at e
    · cases e
    · rename_i k hk
      rw [hk]; simpa [val, monVal] using cast_ne (by simpa using e)
    · rename_i a b r k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at e
      rw [hk, val, val, add_zero]
      exact mul_ne_zero (cast_ne e.1) (monVal_ne fun v hv => by simpa [val, monVal] using h.isNz L f _ (e.2 v hv))
    · simp only [Bool.or_eq_true, List.any_eq_true] at e
      rcases e with ⟨k, hk, e⟩ | e
      · have := h.facts 1 k hk
        rw [Known.Holds, listEq_eq e] at this
        exact (L.nz ..).1 this
      · refine nzProd_sound (h.isNz L f) (fun a ha => ?_) e
        cases g : s.alg.prods.get (key (lead (monic m (s.alg.reduce m p))).1) with
        | none => simp [g] at ha
        | some l => exact h.alg.prods _ l g a (by simpa [g] using ha)

theorem St.At.has (L : Laws c I) (h : s.At I x regs u) {r : Nat} {f : Known} (e : s.has m r f = true) :
    f.Holds I x regs u r := by
  unfold St.has at e
  split at e
  · rename_i a b ha
    rw [Known.Holds, ha]; exact (L.eq ..).2 (h.alg.same e)
  · rename_i a ha
    rw [Known.Holds, ha]; exact (L.nz ..).2 (h.isNz L _ _ e)
  · simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with ⟨k, hk, ⟨e1, e2⟩, e3⟩ | ⟨k, hk, ⟨e1, e2⟩, e3⟩
    · rw [Known.Holds, ← e1, ← e2, ← listEq_eq e3]; exact h.facts _ k hk
    · rw [Known.Holds, ← e1, ← e2, ← h.alg.sames e3]; exact h.facts _ k hk

theorem St.learn_frame (r : Nat) (f : Known) : (s.learn m r f).alg.N = s.alg.N ∧ (s.learn m r f).steps = s.steps ∧
    (s.learn m r f).len = s.len := by
  unfold St.learn
  split
  · rename_i a b _
    refine ⟨?_, rfl, rfl⟩
    cases (linear a && !linear b && Nat.beq b.length 1) <;> simp
  · rename_i a _; cases Nat.beq (inv m (lead a).2 % m) 0 <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem St.At.learn (L : Laws c I) (h : s.At I x regs u) {r : Nat} {f : Known} (e : f.Holds I x regs u r) :
    (s.learn m r f).At I x regs u := by
  unfold St.learn
  split
  · rename_i a b ha
    rw [Known.Holds, ha] at e
    have k := h.alg.addRel (p := sub m a b) (by rw [val_sub]; exact sub_eq_zero.2 ((L.eq ..).1 e))
    refine ⟨?_, h.facts, h.looks⟩
    cases (linear a && !linear b && Nat.beq b.length 1)
    · exact k
    · exact k.addFac (((L.eq ..).1 e).trans (k.facOf b))
  · rename_i a ha
    rw [Known.Holds, ha] at e
    cases g : Nat.beq (inv m (lead a).2 % m) 0
    · exact h.push ((L.nz ..).2 (by rw [val_monic]; exact mul_ne_zero (cast_ne g) ((L.nz ..).1 e)))
    · exact h
  · rename_i ha
    rw [Known.Holds, ha] at e
    exact h.push ((L.pnz ..).2 (prim_ne ((L.pnz ..).1 e)))
  · exact h.push e

theorem St.forbid_spec (L : Laws c I) {fin : List PLin} (l : PLin) : (s.forbid c fin l).alg = s.alg ∧
    ((s.forbid c fin l).Sem c x regs → s.Sem c x regs ∧ ∀ u, s.At I x regs u → (∀ q ∈ fin, Lin.eval regs q ≠ 0) →
      (s.forbid c fin l).At I x regs u ∧ Lin.eval regs l ≠ 0) := by
  unfold St.forbid
  simp only
  split
  · exact ⟨rfl, fun h => ⟨h.of_emit, fun u a _ => ⟨a.emit _, h.2.1 l (List.mem_cons_self ..)⟩⟩⟩
  · rename_i hn
    have key : s.Sem c x regs → Lin.eval regs (prim (s.fold l)).2 ≠ 0 → Lin.eval regs l ≠ 0 := fun h e e0 => by
      rw [← h.fold l, eval_prim] at e0
      exact (L.ord _ _ e0).elim hn e
    cases g : (fin.contains (prim (s.fold l)).2 ||
      ((s.bucket 2).any fun e => e.pt == (prim (s.fold l)).2 && e.args.isEmpty) ||
      (s.bucket 2).any fun e => e.pt == (prim (norm l)).2 && (prim (norm l)).1 == (prim (s.fold l)).1 && e.args.isEmpty)
    · refine ⟨rfl, fun h => ?_⟩
      have h' : (s.emit (.lin [] [(prim (s.fold l)).2])).Sem c x regs := h
      have e := h'.2.1 _ (List.mem_cons_self ..)
      exact ⟨h'.of_emit, fun u a _ => ⟨(a.emit _).push ((L.pnz ..).2 e), key h'.of_emit e⟩⟩
    · refine ⟨rfl, fun h => ⟨h, fun u a hf => ⟨a, ?_⟩⟩⟩
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.isEmpty_iff] at g
      rcases g with (g | ⟨k, hk, e1, e2⟩) | ⟨k, hk, ⟨e1, e3⟩, e2⟩
      · exact key h (hf _ g)
      · have := a.facts 2 k hk
        rw [Known.Holds, e1, e2] at this
        exact key h ((L.pnz ..).1 this)
      · have := a.facts 2 k hk
        rw [Known.Holds, e1, e2] at this
        intro e0
        rw [← eval_norm, eval_prim, e3] at e0
        exact (L.ord _ _ e0).elim hn ((L.pnz ..).1 this)

theorem St.forbids_spec (L : Laws c I) {fin : List PLin} (ls : List PLin) :
    ∀ s : St, (ls.foldl (St.forbid c fin) s).alg = s.alg ∧
    ((ls.foldl (St.forbid c fin) s).Sem c x regs → s.Sem c x regs ∧
      ∀ u, s.At I x regs u → (∀ q ∈ fin, Lin.eval regs q ≠ 0) →
        (ls.foldl (St.forbid c fin) s).At I x regs u ∧ ∀ l ∈ ls, Lin.eval regs l ≠ 0) := by
  induction ls with
  | nil => exact fun s => ⟨rfl, fun h => ⟨h, fun u a _ => ⟨a, by simp⟩⟩⟩
  | cons l ls ih =>
    intro s
    obtain ⟨a1, a2⟩ := ih (s.forbid c fin l)
    obtain ⟨b1, b2⟩ := St.forbid_spec (s := s) (x := x) (regs := regs) (fin := fin) L l
    refine ⟨a1.trans b1, fun h => ⟨(b2 (a2 h).1).1, fun u a hf => ?_⟩⟩
    obtain ⟨c1, c2⟩ := (b2 (a2 h).1).2 u a hf
    obtain ⟨d1, d2⟩ := (a2 h).2 u c1 hf
    exact ⟨d1, List.forall_mem_cons.2 ⟨c2, d2⟩⟩

theorem findLook_mem {l : Look} {i : Nat} : ∀ {r : List (Look × Nat)}, findLook l r = some i → (l, i) ∈ r
  | [], h => by cases h
  | (k, j) :: r, h => by
    unfold findLook at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (findLook_mem h)

theorem St.look_spec {l : Look} {i : Nat} (h : s.look c l = some (s', i)) : s'.alg = s.alg ∧
    (s'.Sem c x regs → s.Sem c x regs ∧ ∀ u, s.At I x regs u → s'.At I x regs u ∧ regs.getD i 0 = l.val x regs) := by
  unfold St.look at h
  split at h
  · rename_i j hj; cases h
    exact ⟨rfl, fun h => ⟨h, fun u a => ⟨a, a.looks _ (findLook_mem hj)⟩⟩⟩
  · split at h
    · rename_i a ha
      simp only at h
      split at h
      · rename_i ht; cases h
        refine ⟨rfl, fun h => ⟨h.2.2, fun u b => ?_⟩⟩
        have e : regs.getD s.len 0 = l.val x regs := by
          refine Eq.trans h.1 ?_
          simp only [Step.eval, Look.val, tablesOf, ht, entry_tblScale, ha, eval_single, smul_smul, mul_comm a]
        exact ⟨⟨b.alg, b.facts, List.forall_mem_cons.2 ⟨e, b.looks⟩⟩, e⟩
      · cases h
    · cases h

theorem St.lookAll_spec {abs : Bool} {bits : List Sel} {pts : List PLin} : ∀ {ls : List Look} {s s' : St} {o},
    St.lookAll c abs bits pts ls s = some (s', o) → s'.alg = s.alg ∧
    (s'.Sem c x regs → s.Sem c x regs ∧ ∀ u, s.At I x regs u → s'.At I x regs u ∧
      o.map (Lin.eval regs) = ls.map (Look.val (bitsOf x abs bits) (pts.map (Lin.eval regs))))
  | [], s, s', o, h => by cases h; exact ⟨rfl, fun h => ⟨h, fun u a => ⟨a, rfl⟩⟩⟩
  | l :: ls, s, s', o, h => by
    obtain ⟨⟨s₁, i⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨s₂, o₂⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨a1, a2⟩ := St.look_spec (I := I) (x := x) (regs := regs) h1
    obtain ⟨b1, b2⟩ := St.lookAll_spec h2
    refine ⟨b1.trans a1, fun h => ⟨(a2 (b2 h).1).1, fun u a => ?_⟩⟩
    obtain ⟨c1, c2⟩ := (a2 (b2 h).1).2 u a
    obtain ⟨d1, d2⟩ := (b2 h).2 u c1
    refine ⟨d1, ?_⟩
    simp only [List.map_cons, d2, eval_single, one_smul, c2, Look.val, eval_selSubst, index_selSubst,
      (a2 (b2 h).1).1.fold, eval_substL]

theorem St.inst_holds (h : s.alg.Ok u) {abs bits pt pts env} {f : Pat}
    (e : Lin.eval regs pt = Lin.eval regs (substL pts f.pt)) :
    (s.inst m abs bits pt env f).Holds I x regs u f.rep ↔
      f.Holds I (bitsOf x abs bits) (pts.map (Lin.eval regs)) (env.map (val u)) := by
  have : (val u ∘ s.alg.reduce m) = val u := funext fun p => h.reduce p
  simp only [Known.Holds, St.inst, Pat.Holds, e, eval_substL, List.map_map, this, val_evalPs]
  rw [show Sel.eval x ∘ selSubst abs bits = Sel.eval (bitsOf x abs bits) from funext (eval_selSubst x abs bits)]

theorem St.At.hasAll (L : Laws c I) (h : s.At I x regs u) (hs : s.Sem c x regs) {abs bits pts env} {l : List Pat}
    (e : s.hasAll m abs bits pts env l = true) :
    ∀ f ∈ l, f.Holds I (bitsOf x abs bits) (pts.map (Lin.eval regs)) (env.map (val u)) := fun f hf => by
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 e f hf) with e | e
  · unfold Alg.eqFac at e
    split at e
    · rename_i a b h0 ha
      rw [Pat.Holds, h0, ha]
      exact (L.eq ..).2 (by rw [h.alg.facE, h.alg.facE, facEq_val e])
    · cases e
  · exact (St.inst_holds h.alg (hs.fold _)).1 (h.has L e)

theorem St.learnAll_spec (L : Laws c I) {abs bits pts env} : ∀ (l : List Pat) (s : St),
    (St.learnAll c abs bits pts env l s).alg.N = s.alg.N ∧
    ((St.learnAll c abs bits pts env l s).Sem c x regs → s.Sem c x regs ∧ ∀ u, s.At I x regs u →
      (∀ f ∈ l, f.Holds I (bitsOf x abs bits) (pts.map (Lin.eval regs)) (env.map (val u))) →
      (St.learnAll c abs bits pts env l s).At I x regs u)
  | [], s => ⟨rfl, fun h => ⟨h, fun _ a _ => a⟩⟩
  | f :: l, s => by
    obtain ⟨a1, a2⟩ := St.name_spec (s := s) (c := c) (I := I) (x := x) (regs := regs) (substL pts f.pt)
    unfold St.learnAll
    simp only [L.hm]
    generalize s.name c (substL pts f.pt) = y at *
    obtain ⟨b1, b2⟩ := St.learnAll_spec L (abs := abs) (bits := bits) (pts := pts) (env := env) l
      (y.1.learn m f.rep (y.1.inst m abs bits y.2 env f))
    obtain ⟨c1, c2, c3⟩ := St.learn_frame (m := m) (s := y.1) f.rep (y.1.inst m abs bits y.2 env f)
    refine ⟨by rw [b1, c1, a1], fun h => ?_⟩
    have h1 : y.1.Sem c x regs := by have := (b2 h).1; rwa [St.Sem, c2, c3] at this
    obtain ⟨d1, d2, d3⟩ := a2 h1
    refine ⟨d1, fun u a hf => (b2 h).2 u ((d3 u a).learn L ?_) fun g hg => hf g (List.mem_cons_of_mem _ hg)⟩
    exact (St.inst_holds (d3 u a).alg d2).2 (hf f (List.mem_cons_self ..))

theorem finPts_ne (L : Laws c I) (hs : s.Sem c x regs) {pts : List PLin} {y env} : ∀ {l : List Pat},
    (∀ f ∈ l, f.Holds I y (pts.map (Lin.eval regs)) env) → ∀ q ∈ finPts c pts s l, Lin.eval regs q ≠ 0
  | [], _ => by simp [finPts]
  | f :: l, h => by
    have ih := finPts_ne L hs fun g hg => h g (List.mem_cons_of_mem _ hg)
    unfold finPts
    cases g : c.fin.contains f.rep
    · exact ih
    · refine List.forall_mem_cons.2 ⟨prim_ne ?_, ih⟩
      rw [hs.fold, eval_substL]
      exact L.fin _ (by simpa using g) _ _ _ (h f (List.mem_cons_self ..))

/-- If the schedule of `s'` holds, so does that of `s`, and valuations for `s` that satisfy `Q` extend to `s'`. -/
def Leads (c : Cfg) (I : Interp A (ZMod m)) (x : Nat) (regs : List A) (Q : (Nat → ZMod m) → Prop) (s s' : St) : Prop :=
  s'.Sem c x regs → s.Sem c x regs ∧ ∀ W, Free W s.alg.N → (∀ u, W u → Q u ∧ s.At I x regs u) →
    ∃ W', Free W' s'.alg.N ∧ ∀ u, W' u → W u ∧ s'.At I x regs u

variable {Q : (Nat → ZMod m) → Prop}

theorem Leads.refl : Leads c I x regs Q s s := fun h => ⟨h, fun W f a => ⟨W, f, fun u w => ⟨w, (a u w).2⟩⟩⟩

theorem Leads.trans {s'' : St} (h : Leads c I x regs Q s s') (h' : Leads c I x regs Q s' s'') :
    Leads c I x regs Q s s'' := fun e => by
  refine ⟨(h (h' e).1).1, fun W f a => ?_⟩
  obtain ⟨W₁, f₁, a₁⟩ := (h (h' e).1).2 W f a
  obtain ⟨W₂, f₂, a₂⟩ := (h' e).2 W₁ f₁ fun u w => ⟨(a u (a₁ u w).1).1, (a₁ u w).2⟩
  exact ⟨W₂, f₂, fun u w => ⟨(a₁ u (a₂ u w).1).1, (a₂ u w).2⟩⟩

theorem St.apply_leads (L : Laws c I) {sp : Spec} {i : Inst} {outs : List Terms} {Rr}
    (hsp : sp.Sound I x Rr) (h : s.apply c sp i outs = some s') :
    Leads c I x regs (fun u => s.alg.Ok u → Rr (i.args.map (val u)) (outs.map (val u))) s s' := by
  unfold St.apply at h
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
    have pre := d1.hasAll L hs₁ hpre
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

theorem Leads.mono {Q' : (Nat → ZMod m) → Prop} (h : Leads c I x regs Q' s s') (hQ : ∀ u, Q u → Q' u) :
    Leads c I x regs Q s s' := fun e => ⟨(h e).1, fun W f a => (h e).2 W f fun u w => ⟨hQ u (a u w).1, (a u w).2⟩⟩

variable {v : Nat → ZMod m}

theorem args_val (h : s.alg.Ok u) (hu : ∀ i, u (K * i) = v i) (l : List Arith.Net.Lin) :
    (l.map fun l => s.alg.reduce m (linP m l)).map (val u) = l.map (·.eval v) := by
  rw [List.map_map]; exact List.map_congr_left fun a _ => (h.reduce _).trans (val_linP hu a)

theorem St.use_leads (L : Laws c I) (hc : c.Sound I x R) {cur : Option Arith.Net.FStep}
    (hv : ∀ f, cur = some f → f.Holds R v) {a : Use} {loc loc' : List Terms}
    (h : s.use c cur a loc = some (s', loc')) : Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s' := by
  unfold St.use at h
  simp only [L.hm] at h
  split at h
  · rename_i id sp f hr
    rw [Bool.cond_eq_ite] at h
    split at h
    swap
    · cases h
    rename_i hid
    obtain ⟨s₁, h1, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain rfl := Nat.beq_eq.mp hid
    refine (St.apply_leads L (hc.rules _ (List.mem_of_getElem? hr)) h1).mono fun u hu ok => ?_
    rw [args_val ok hu, val_outP hu]
    exact hv f rfl
  · rename_i p sp hr
    obtain ⟨⟨g, o⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Bool.cond_eq_ite] at h
    split at h
    swap
    · cases h
    obtain ⟨s₁, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have := St.apply_leads (regs := regs) L (hc.rules _ (List.mem_of_getElem? hr)) h2
    refine fun hs => ⟨(this hs).1, fun W fr a => ?_⟩
    obtain ⟨W', gd, w1, w2⟩ := Alg.Good.evalSlp ⟨fr, fun u w => (a u w).2.alg⟩ h1
    obtain ⟨W₂, f₂, a₂⟩ := (this hs).2 W' gd.free fun u w =>
      ⟨fun _ => w2 u w, gd.ok u w, (a u (w1 u w)).2.facts, (a u (w1 u w)).2.looks⟩
    exact ⟨W₂, f₂, fun u w => ⟨w1 u (a₂ u w).1, (a₂ u w).2⟩⟩
  · cases h

theorem St.try_leads (L : Laws c I) (hc : c.Sound I x R) {cur : Option Arith.Net.FStep}
    (hv : ∀ f, cur = some f → f.Holds R v) {loc loc' : List Terms} : ∀ {l : List Use},
    s.try c cur loc l = some (s', loc') → Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s'
  | [], h => by cases h
  | a :: l, h => by
    unfold St.try at h
    split at h
    · rename_i y hy; cases h; exact St.use_leads L hc hv hy
    · exact St.try_leads L hc hv h

theorem St.tryAll_leads (L : Laws c I) (hc : c.Sound I x R) : ∀ (l : List (List Use)) (s : St),
    Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s (s.tryAll c l)
  | [], _ => .refl
  | a :: l, s => by
    unfold St.tryAll
    split
    · rename_i y hy
      exact (St.try_leads L hc (fun _ e => by cases e) hy).trans (St.tryAll_leads L hc l _)
    · exact St.tryAll_leads L hc l s

theorem operands_ne {q : Terms} (hq : val u q ≠ 0) : ∀ {l : List (Terms × Terms × Terms)},
    (∀ e ∈ l, val u e.1 = val u e.2.1 * val u e.2.2) → ∀ p ∈ operands q l, val u p ≠ 0
  | [], _ => by simp [operands]
  | (r, a, b) :: l, h => by
    have ih := operands_ne hq fun e he => h e (List.mem_cons_of_mem _ he)
    unfold operands
    cases g : termsEq r q
    · exact ih
    · have := h _ (List.mem_cons_self ..)
      simp only [termsEq_eq g] at this
      rw [this] at hq
      exact List.forall_mem_cons.2 ⟨left_ne_zero_of_mul hq, List.forall_mem_cons.2 ⟨right_ne_zero_of_mul hq, ih⟩⟩

theorem St.spread_spec (L : Laws c I) : ∀ (f : Nat) (l : List Terms) (seen) (s : St),
    (s.spread m f l seen).alg = s.alg ∧ (s.spread m f l seen).steps = s.steps ∧ (s.spread m f l seen).len = s.len ∧
      ∀ u, s.At I x regs u → (∀ p ∈ l, val u p ≠ 0) → (s.spread m f l seen).At I x regs u
  | 0, _, _, _ => ⟨rfl, rfl, rfl, fun _ h _ => h⟩
  | _ + 1, [], _, _ => ⟨rfl, rfl, rfl, fun _ h _ => h⟩
  | f + 1, p :: l, seen, s => by
    unfold St.spread
    simp only [Bool.cond_eq_ite]
    split
    · obtain ⟨a, b, d, e⟩ := St.spread_spec L f l seen s
      exact ⟨a, b, d, fun u h hl => e u h fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩
    · rename_i g
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at g
      refine (fun ⟨a, b, d, e⟩ => ⟨a, b, d, fun u h hl => ?_⟩) (St.spread_spec L f _ _ _)
      have hq : val u (monic m (s.alg.reduce m p)) ≠ 0 := by
        rw [val_monic, h.alg.reduce]; exact mul_ne_zero (cast_ne g.1.2) (hl p (List.mem_cons_self ..))
      exact e u (h.push ((L.nz ..).2 hq)) (List.forall_mem_append.2
        ⟨operands_ne hq (mem_getD h.alg.prods _), fun q hq => hl q (List.mem_cons_of_mem _ hq)⟩)

theorem nzArgs_ne (L : Laws c I) : ∀ {l : List Known}, (∀ k ∈ l, k.Holds I x regs u 1) → ∀ p ∈ nzArgs l, val u p ≠ 0
  | [], _ => by simp [nzArgs]
  | k :: l, h => by
    have ih := nzArgs_ne L fun e he => h e (List.mem_cons_of_mem _ he)
    unfold nzArgs
    split
    · rename_i a ha
      have := h k (List.mem_cons_self ..)
      rw [Known.Holds, ha] at this
      exact List.forall_mem_cons.2 ⟨(L.nz ..).1 this, ih⟩
    · exact ih

theorem St.spread_leads (L : Laws c I) (f : Nat) (seen) :
    Leads c I x regs Q s (s.spread m f (nzArgs (s.bucket 1)) seen) := by
  obtain ⟨a, b, d, e⟩ := St.spread_spec (x := x) (regs := regs) L f (nzArgs (s.bucket 1)) seen s
  refine fun hs => ⟨by rwa [St.Sem, b, d] at hs, fun W fr h => ⟨W, a ▸ fr, fun u w => ⟨w, ?_⟩⟩⟩
  exact e u (h u w).2 (nzArgs_ne L ((h u w).2.facts 1))

theorem St.auto_leads (L : Laws c I) (hc : c.Sound I x R) (a : Auto) : ∀ (k : Nat) (s : St),
    Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s (s.auto c a k)
  | 0, _ => .refl
  | k + 1, s => by
    unfold St.auto
    simp only [Bool.cond_eq_ite]
    split
    · exact (St.tryAll_leads L hc _ _).trans (St.tryAll_leads L hc _ _)
    · exact ((St.tryAll_leads L hc _ _).trans (St.tryAll_leads L hc _ _)).trans (St.auto_leads L hc a k _)

theorem St.act_leads (L : Laws c I) (hc : c.Sound I x R) {cur : Option Arith.Net.FStep}
    (hv : ∀ f, cur = some f → f.Holds R v) {a : Act} {loc loc' : List Terms}
    (h : s.act c cur a loc = some (s', loc')) : Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s' := by
  unfold St.act at h
  split at h
  · cases h
  · rename_i f
    simp only [L.hm] at h
    split at h
    · cases h
    rename_i p hp
    obtain ⟨⟨g, o⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Bool.cond_eq_ite] at h
    split at h
    swap
    · cases h
    rename_i hl
    cases h
    refine fun hs => ⟨hs, fun W fr a => ?_⟩
    obtain ⟨W', gd, w1, w2⟩ := Alg.Good.evalSlp (p := p) ⟨fr, fun u w => (a u w).2.alg⟩
      (Option.bind_eq_some_iff.2 ⟨_, h1, rfl⟩)
    refine ⟨W', by simpa using gd.free, fun u w => ⟨w1 u w, ?_, (a u (w1 u w)).2.facts, (a u (w1 u w)).2.looks⟩⟩
    refine (gd.ok u w).define ?_
    have hp' : (f.id, p) ∈ c.progs := by
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hp
      rw [e]; simp
    rw [← w2 u w, args_val (a u (w1 u w)).2.alg (a u (w1 u w)).1, val_outP (a u (w1 u w)).1, List.length_map,
      Nat.beq_eq.mp hl]
    exact hc.progs _ hp' _ _ (hv f rfl)
  · exact St.use_leads L hc hv h
  · exact St.try_leads L hc hv h
  · exact St.try_leads L hc hv h
  · cases h; exact St.tryAll_leads L hc _ _
  · cases h; rw [L.hm]; exact St.spread_leads L _ _
  · cases h; exact St.auto_leads L hc _ _ _

theorem St.acts_leads (L : Laws c I) (hc : c.Sound I x R) {cur : Option Arith.Net.FStep}
    (hv : ∀ f, cur = some f → f.Holds R v) : ∀ {l : List Act} {s s' : St} {loc : List Terms},
    St.acts c cur l s loc = some s' → Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s'
  | [], s, s', _, h => by cases h; exact .refl
  | a :: l, s, s', loc, h => by
    obtain ⟨⟨s₁, loc₁⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    exact (St.act_leads L hc hv h1).trans (St.acts_leads L hc hv h)

theorem St.plans_leads (L : Laws c I) (hc : c.Sound I x R) {cur : Option Arith.Net.FStep}
    (hv : ∀ f, cur = some f → f.Holds R v) {loc : List Terms} : ∀ {l : List (List Act)} {s' : St},
    s.plans c cur loc l = some s' → Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s s'
  | [], _, h => by cases h
  | p :: l, s', h => by
    unfold St.plans at h
    split at h
    · rename_i s₁ h1; cases h; exact St.acts_leads L hc hv h1
    · exact St.plans_leads L hc hv h

theorem St.bump_leads (b : Nat) : Leads c I x regs Q s (s.bump b) := by
  unfold St.bump
  cases g : Nat.blt s.alg.N (K * b + 1)
  · exact .refl
  · exact fun hs => ⟨hs, fun W f a => ⟨W, f.mono (Nat.blt_eq.mp g).le, fun u w =>
      ⟨w, (a u w).2.alg.setN _, (a u w).2.facts, (a u w).2.looks⟩⟩⟩

theorem St.run_leads (L : Laws c I) (hc : c.Sound I x R) : ∀ {fs : List Arith.Net.FStep} {i : Nat} {s : St},
    (∀ f ∈ fs, f.Holds R v) → Leads c I x regs (fun u => ∀ i, u (K * i) = v i) s (s.run c sc fs i)
  | [], _, _, _ => .refl
  | f :: fs, i, s, hv => by
    have hv' := fun g hg => hv g (List.mem_cons_of_mem _ hg)
    unfold St.run
    split
    · rename_i s₁ h1
      exact ((St.bump_leads _).trans (St.plans_leads L hc
        (fun g e => by cases e; exact hv f (List.mem_cons_self ..)) h1)).trans (St.run_leads L hc hv')
    · refine Leads.trans ?_ (St.run_leads L hc hv')
      exact fun hs => ⟨hs, fun W fr a => ⟨W, fr, fun u w => ⟨w, (a u w).2.alg, (a u w).2.facts, (a u w).2.looks⟩⟩⟩

omit [Fact m.Prime] in
theorem free_real (v : Nat → ZMod m) (N : Nat) : Free (fun u => ∀ i, u (K * i) = v i) N :=
  ⟨⟨fun j => v (j / K), fun i => congrArg v (Nat.mul_div_cancel_left _ (by decide))⟩, fun u h g c _ hg i => by
    rw [Function.update_of_ne (by rintro rfl; exact hg (Nat.mul_mod_right ..)), h]⟩

theorem start_at {len steps looks} (h : ∀ e ∈ looks, regs.getD e.2 0 = e.1.val x regs) :
    (St.start len steps looks).At I x regs u :=
  ⟨⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩, fun _ _ h => (by cases h), h⟩

theorem findPt_sound (h : s.alg.Ok u) {a : List Terms} {l : PLin} {r : Nat} : ∀ {k : List Known},
    (∀ f ∈ k, f.Holds I x regs u r) → findPt m s a k = some l → I r [] (Lin.eval regs l) (a.map (val u))
  | [], _, e => by cases e
  | f :: k, hk, e => by
    unfold findPt at e
    rw [Bool.cond_eq_ite] at e
    split at e
    · rename_i g; cases e
      simp only [Bool.and_eq_true, List.isEmpty_iff] at g
      have := hk f (List.mem_cons_self ..)
      rwa [Known.Holds, g.1, h.sames g.2] at this
    · exact findPt_sound h (fun g hg => hk g (List.mem_cons_of_mem _ hg)) e

end State

/-- STATUS: If the checker turns a sequence of field-level steps into a schedule over a base point `H ≠ 0`, the laws and
all rules are right, the steps and the facts about the inputs hold, and the schedule is safe, then the results
represent the schedule's point. -/
theorem Job.check_sound {j : Job} {S : Schedule} (h : j.check c sc fs res = some S) (L : Laws c I)
    (hc : c.Sound I x R) {v : Nat → ZMod m} (hv : ∀ f ∈ fs, f.Holds R v) {H : A} (hH : H ≠ 0)
    (init : ∀ f ∈ j.init, f.Holds I x [H] ((List.range j.nIn).map v))
    (safe : S.Safe (tablesOf S.tables H) x) :
    I j.rep [] (S.result (tablesOf S.tables H) x) (res.map (·.eval v)) := by
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Bool.cond_eq_ite] at h
  split at h
  swap
  · cases h
  rename_i g
  simp only [Bool.and_eq_true, beq_iff_eq] at g
  obtain ⟨⟨g1, g2⟩, g3⟩ := g
  obtain rfl := Option.some.inj h
  obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 hs
  have sem := (sem_of_safe g1 safe).2 []
  have h0 := (run_step (T := tablesOf c.tables H) (x := x) _ [] g3).1
  simp only [Schedule.result, List.append_nil] at sem ⊢
  generalize run (tablesOf c.tables H) x [] (Step.lin l [] :: s.steps).reverse = regs at *
  have h0 : regs.getD 0 0 = H := by
    rw [Step.eval, tablesOf, g2] at h0; simpa [Sel.eval, Table.entry, signedSum] using h0
  have lead := ((St.acts_leads (regs := regs) L hc (fun _ e => by cases e) h1).trans (St.run_leads L hc hv)).trans
    (St.acts_leads L hc (fun _ e => by cases e) h2) (by rw [St.Sem, h0]; exact sem.2.2)
  obtain ⟨c1, c2⟩ := St.learnAll_spec (x := x) (regs := regs) L (abs := true) (bits := []) (pts := [[(1, 0)]])
    (env := outP 0 j.nIn) j.init ((St.start 1 [.look 0 .one []] []).push 2 ⟨[], [(1, 0)], []⟩)
  obtain ⟨W, ⟨⟨u, hu⟩, -⟩, a⟩ := lead.2 _ (free_real v _) fun u hu => ⟨hu, (c2 lead.1).2 u
    ((start_at (by simp)).push ((L.pnz ..).2 (by rwa [eval_single, one_smul, h0])))
    (by rw [val_outP hu, ← List.range_eq_range']; simpa only [List.map_cons, List.map_nil, eval_single, one_smul, h0, bitsOf, cond] using init)⟩
  have := findPt_sound (a u hu).2.alg ((a u hu).2.facts j.rep) (L.hm ▸ hl)
  rw [List.map_map, show val u ∘ linP m = (·.eval v) from funext (val_linP (a u hu).1)] at this
  have e : regs.getD s.len 0 = Lin.eval regs l := sem.1
  rwa [e]

/-- STATUS: If the checker and the schedule checker accept, the laws and all rules are right, the steps and the facts
about the inputs hold, and `H ≠ 0` has order `n`, then the results represent `(α x + β) H` for every `x` of the interval
that is not listed as exceptional. -/
theorem Job.accepts_sound {j : Job} {lo hi : Nat} {ranges : List Range} {α β : Int} {E : List Nat}
    (h : j.accepts c sc fs res lo hi ranges α β E = true) (L : Laws c I)
    (hc : c.Sound I x R) {v : Nat → ZMod m} (hv : ∀ f ∈ fs, f.Holds R v) {H : A} (hH : addOrderOf H = c.n)
    (hH0 : H ≠ 0) (init : ∀ f ∈ j.init, f.Holds I x [H] ((List.range j.nIn).map v))
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hE : x ∉ E) :
    I j.rep [] ((α * x + β) • H) (res.map (·.eval v)) := by
  unfold Job.accepts at h
  split at h
  · cases h
  rename_i S hS
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨r, hr, h1, h2⟩ := covers_mem h.1 hlo hhi
  obtain ⟨e, safe⟩ := Schedule.accepts_sound (h.2 r hr) hH (T := tablesOf S.tables H) (fun _ _ _ _ => rfl) h1 h2
  rw [show (Goal.mk α β 0 0).eval x = α * x + β by simp [Goal.eval]] at e
  rw [← e]
  exact Job.check_sound hS L hc hv hH0 init (safe hE)

/-- STATUS: If the checker accepts a rule for a sequence of steps, and the laws and the rules that it uses are right, the
rule is right for the relation that the sequence defines. -/
theorem Spec.check_sound {sp : Spec} {first last : List Act} (h : sp.check c sc first last fs res = true)
    (L : Laws c I) (hc : ∀ y, (sp.abs = true → y = x) → c.Sound I y R) :
    sp.Sound I x (Arith.Net.Rel R fs res) := by
  intro a g b P y la lg lb lP hy ⟨v, ha, hv, hb⟩ pre forb
  unfold Spec.check at h
  split at h
  · cases h
  rename_i s hs
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.isEmpty_iff, L.hm] at h
  obtain ⟨⟨⟨⟨g1, g0⟩, g2⟩, g3⟩, g4⟩ := h
  generalize List.map _ (List.drop _ _) = gh at g3 g4
  obtain ⟨s₁, h1, h2⟩ := Option.bind_eq_some_iff.1 hs
  have L' : Laws { c with name := false } I := ⟨L.1, L.2, L.3, L.4, L.5, L.6⟩
  have hc' : Cfg.Sound { c with name := false } I y R := ⟨(hc y hy).1, (hc y hy).2⟩
  obtain ⟨regs, hr⟩ : ∃ regs, regs = P ++ sp.looks.map (Look.val y P) := ⟨_, rfl⟩
  have hp : ((List.range (sp.nPt + sp.looks.length)).map fun i => ([(1, i)] : PLin)).map (Lin.eval regs) = regs := by
    refine List.ext_getElem (by simp [hr, lP]) fun i h1 h2 => ?_
    simp [eval_single, h2]
  have sem : s.Sem { c with name := false } y regs := by rw [St.Sem, g1]; trivial
  have lead := ((St.acts_leads (regs := regs) L' hc' (fun _ e => by cases e) h1).trans (St.run_leads L' hc' hv)).trans
    (St.acts_leads L' hc' (fun _ e => by cases e) h2) sem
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
    (fun u => (∀ i, u (K * i) = v i) ∧ ([] ++ fresh 1 sp.nG).map (val u) = g) (by rw [c1]; exact fr) fun u hu => ⟨hu.1, (c2 lead.1).2 u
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
      · exact pre f hf)⟩
  have := (w u hu).2.hasAll L' sem g4
  rw [hp, List.map_append, List.map_append, env u (w u hu).1, List.map_map,
    show val u ∘ linP m = (·.eval v) from funext (val_linP (w u hu).1.1), ← hb] at this
  exact ⟨_, by simpa using g3, this⟩

end NistP.Link
