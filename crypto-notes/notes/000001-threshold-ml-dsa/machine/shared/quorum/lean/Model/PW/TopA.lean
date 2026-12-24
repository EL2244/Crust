import Model.PW.Stmt
import Model.PF2.LinkA
/-! The relation between funR and the first dealer. -/
namespace E2E.PW.Tp
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Cl := Nat → Nat × Nat → Option Cell
abbrev CP (α : Type) := Prog (CQ (Nat × Nat)) Cell α
noncomputable def onc : Step Cl (CQ (Nat × Nat)) Cell := once cellLaw cell0 cellIx
noncomputable def stT (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) : Step (SD × Cl) QH AH := wrap (deal (src0 O) E k n) onc
def toH (φ : PD) : PhH := ⟨φ.b, φ.I, φ.M, φ.y.map (·.cs)⟩
/-- The phase has read its cell number j. -/
def Read (φ : PD) (j : Nat) : Prop := j = 0 ∨ (j = 1 ∧ φ.y ≠ none)
noncomputable def picked (O : Bytes → Y) (E : Env) (k : FKey) (sh : Nat → Fq) (B : HBat) (V : Views) (M : Bytes) (ψ : List FP) (I : List Nat) :
    Option Ch := (((((nonces I).map fun a m => B.w E k a m + V.kn a m).zipIdx).map fun x =>
      selO O E (E.xa k.rho) (O (bytesOf (O (k.key E sh).pk) ++ M)) x.1 (O (gPt ψ x.2))).mapM id).map flatP
noncomputable def datAt (k : FKey) (B : HBat) (c : Nat × Nat → Cell) (I : List Nat) (cs : Ch) : Dat :=
  datOf cs (rowsOf k B I (tsOf I) ((c (phNo I, 0)).er.take (nonces I).length) cs) (c (phNo I, 1)).T
structure PhOk (O : Bytes → Y) (E : Env) (k : FKey) (e : Option (Nat → Fq)) (B : HBat) (V : Views) (κ : Nat → List FP) (c : Nat × Nat → Cell)
    (φ : PD) : Prop where
  sh : Shape φ.I ∧ phNo φ.I < min nPh (V.vt.length / 3)
  er : φ.er = (c (phNo φ.I, 0)).er.take (nonces φ.I).length
  y : ∀ y, φ.y = some y → y = datAt k B c φ.I y.cs ∧ ∃ sh, e = some sh ∧ picked O E k sh B V φ.M (κ (phNo φ.I)) φ.I = some y.cs
structure RelG (O : Bytes → Y) (E : Env) (k : FKey) (gx : Nat → Base) (gc : Nat → Nat × Nat → Cell) (s : StH) (t : SD) (cl : Cl) : Prop where
  kr : s.kr = t.kr
  ret : s.ret = t.ret
  msgs : s.msgs = t.msgs
  phs : s.phs = t.phs.map toH
  vw : ∀ b, s.vw b = (t.rd b).map (·.1)
  bats : ∀ b : Nat, s.bats[b]? = (t.bats[b]?).map fun B => if t.rd b = none then B else glue B (gx b)
  ok : ∀ B ∈ t.bats, BatOk B
  rdy : ∀ b V κ, t.rd b = some (V, κ) → ∃ B, t.bats[b]? = some B ∧ V.Ok B ∧ Fits k (glue B (gx b)) V κ (gc b)
  ph : ∀ φ ∈ t.phs, ∃ B V κ, t.bats[φ.b]? = some B ∧ t.rd φ.b = some (V, κ) ∧ PhOk O E k t.kr.e B V κ (gc φ.b) φ
  cell : ∀ b, t.rd b ≠ none → ∀ p j, p < 32 → j < 2 → (∀ φ ∈ t.phs, φ.b = b → phNo φ.I = p → ¬ Read φ j) → cl b (p, j) = some (gc b (p, j))
  apart : ∀ (u v : Nat) φ ψ, t.phs[u]? = some φ → t.phs[v]? = some ψ → φ.b = ψ.b → phNo φ.I = phNo ψ.I → u = v
def Rel (O : Bytes → Y) (E : Env) (k : FKey) (s : StH) (z : SD × Cl) : Prop := ∃ gx gc, RelG O E k gx gc s z.1 z.2
def StepAt (O : Bytes → Y) (E : Env) (k : FKey) (n : Nat) (q : QH) : Prop := ∀ s z, Rel O E k s z →
  ∀ (f : AH × StH → Rat) (f' : AH × SD × Cl → Rat), (∀ a t t', Rel O E k t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) →
    (under O (funR E k n s q)).E f ≤ (stT O E k n z q).E f'

theorem w_glue (E k) (B : HBat) (x : Base) : (glue B x).w E k = B.w E k := rfl
theorem ok_glue {V : Views} {B : HBat} (h : V.Ok B) (x : Base) : V.Ok (glue B x) := ⟨h.sets, h.vt, h.ins, h.fit, h.zero⟩

theorem at_map {s : StH} {t : SD} (h : s.phs = t.phs.map toH) (b : Nat) (I : List Nat) :
    s.at b I = (t.at b I).map fun x => (toH x.1, x.2) := by
  unfold StH.at SD.at
  rw [h, List.zipIdx_map, List.find?_map]; rfl
theorem at_get {t : SD} {b I φ u} (h : t.at b I = some (φ, u)) : t.phs[u]? = some φ ∧ φ.b = b ∧ φ.I = I := by
  have p := List.find?_some h
  simp only [decide_eq_true_eq] at p
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h), p⟩
theorem set_same {α : Type} {l : List α} {u : Nat} {x : α} (h : l[u]? = some x) : l.set u x = l := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self a
theorem set_get {α : Type} {l : List α} {u v : Nat} {x y : α} (h : (l.set u x)[v]? = some y) : (v = u ∧ y = x) ∨ (v ≠ u ∧ l[v]? = some y) := by
  rw [List.getElem?_set] at h
  split at h
  · next c => split at h
              · cases h; exact .inl ⟨c.symm, rfl⟩
              · cases h
  · next c => exact .inr ⟨fun e => c e.symm, h⟩
theorem run_read {α : Type} {cl : Cl} {b j x} (h : cl b j = some x) (K : Cell → CP α) (g : α × Cl → Rat) :
    ((Prog.ask (.read b j) K).run onc cl).E g = ((K x).run onc (setAt cl b (setAt (cl b) j none))).E g := by
  simp only [run, E_bind, onc, once, h, E_pure]
theorem run_up {α β : Type} (O : Bytes → Y) (P : Prog Bytes Y β) (K : β → CP α) (cl : Cl) (g : α × Cl → Rat) :
    ((((src0 O).up P).bind K).run onc cl).E g = (under O P).E fun o => ((K o).run onc cl).E g := by
  simp only [src0, E_run_bind, run, E_bind, E_pure]
theorem nonces_le {I : List Nat} (h : Shape I) : (nonces I).length ≤ 3 := by
  have := h.2.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega

variable {O : Bytes → Y} {E : Env} {k : FKey} {gx gc s t cl} (h : RelG O E k gx gc s t cl)
include h
theorem RelG.unread {u : Nat} {φ : PD} (hu : t.phs[u]? = some φ) {j : Nat} (hj : j < 2) (hr : ¬ Read φ j) :
    cl φ.b (phNo φ.I, j) = some (gc φ.b (phNo φ.I, j)) := by
  obtain ⟨B, V, κ, -, e, p⟩ := h.ph φ (List.mem_of_getElem? hu)
  refine h.cell _ (by rw [e]; nofun) _ _ p.sh.1.2.2.2.2.1 hj fun ψ m e1 e2 => ?_
  obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 m
  have := h.apart v u ψ φ hv hu e1 e2
  subst this; rw [hu] at hv; cases hv; exact hr
theorem RelG.phAt {u : Nat} {φ : PD} (hu : t.phs[u]? = some φ) {B V κ} (hB : t.bats[φ.b]? = some B) (hV : t.rd φ.b = some (V, κ)) :
    PhOk O E k t.kr.e B V κ (gc φ.b) φ := by
  obtain ⟨B', V', κ', a, e, p⟩ := h.ph φ (List.mem_of_getElem? hu)
  rw [hB] at a; rw [hV] at e; cases a; cases e; exact p
/-- A phase reads a cell. -/
theorem RelG.set {u : Nat} {φ φ' : PD} (hu : t.phs[u]? = some φ) (eb : φ'.b = φ.b) (eI : φ'.I = φ.I) {B V κ} (hB : t.bats[φ.b]? = some B)
    (hV : t.rd φ.b = some (V, κ)) (ok : PhOk O E k t.kr.e B V κ (gc φ.b) φ') {j : Nat} (hr : Read φ' j) (mono : ∀ i, Read φ i → Read φ' i) :
    RelG O E k gx gc { s with phs := s.phs.set u (toH φ') } { t with phs := t.phs.set u φ' }
      (setAt cl φ.b (setAt (cl φ.b) (phNo φ.I, j) none)) := by
  have new : φ' ∈ t.phs.set u φ' := List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hu).1)
  refine ⟨h.kr, h.ret, h.msgs, by simp only [h.phs, List.map_set], h.vw, h.bats, h.ok, h.rdy, fun ψ m => ?_,
    fun b hb p i hp hi H => ?_, fun v w a c hv hw e1 e2 => ?_⟩
  · rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact h.ph ψ m
    · exact ⟨B, V, κ, eb ▸ hB, eb ▸ hV, eb ▸ ok⟩
  · have old := h.cell b hb p i hp hi fun ψ m e1 e2 r => by
      obtain ⟨v, hv⟩ := List.mem_iff_getElem?.1 m
      by_cases c : v = u
      · subst c; rw [hu] at hv; cases hv; exact H φ' new (eb.trans e1) (by rw [eI]; exact e2) (mono i r)
      · exact H ψ (List.mem_of_getElem? ((List.getElem?_set_ne (Ne.symm c)).trans hv)) e1 e2 r
    by_cases c : b = φ.b
    · subst c
      rw [setAt_self, setAt_ne _ _ fun e => ?_]
      · exact old
      · have e1 : p = phNo φ.I := congrArg Prod.fst e
        have e2 : i = j := congrArg Prod.snd e
        exact H φ' new eb (by rw [eI, e1]) (e2 ▸ hr)
    · rw [setAt_ne _ _ c]; exact old
  · have key : ∀ (v : Nat) a, (t.phs.set u φ')[v]? = some a → ∃ a', t.phs[v]? = some a' ∧ a'.b = a.b ∧ a'.I = a.I := fun v a hv => by
      rcases set_get hv with ⟨rfl, rfl⟩ | ⟨-, x⟩
      · exact ⟨φ, hu, eb.symm, eI.symm⟩
      · exact ⟨a, x, rfl, rfl⟩
    obtain ⟨a', x1, x2, x3⟩ := key v a hv
    obtain ⟨c', y1, y2, y3⟩ := key w c hw
    exact h.apart v w a' c' x1 y1 (by rw [x2, y2, e1]) (by rw [x3, y3, e2])
theorem RelG.fresh {b I V} (c : NewOk b V I (t.phs.map fun φ => (φ.b, φ.I)) t.ret) : ∀ ψ ∈ t.phs, ψ.b = b → phNo ψ.I ≠ phNo I := fun ψ m e x => by
  obtain ⟨_, _, _, -, -, p⟩ := h.ph ψ m
  have l : ∀ J, Shape J → J.getLastD 0 ∈ J := fun J hJ => by
    cases J with
    | nil => exact absurd hJ.2.1 (by decide)
    | cons a J => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  have a := p.sh.1.2.2.2.1; have a' := c.1.2.2.2.1
  have : I.getLastD 0 = ψ.I.getLastD 0 := by unfold phNo at x; omega
  exact c.2.2.1 (ψ.b, ψ.I) (List.mem_map_of_mem m) e _ (l I c.1) (this ▸ l _ p.sh.1)
/-- A new phase. -/
theorem RelG.add {b I M B V κ} (hB : t.bats[b]? = some B) (hV : t.rd b = some (V, κ))
    (c : NewOk b V I (t.phs.map fun φ => (φ.b, φ.I)) t.ret) :
    RelG O E k gx gc { s with phs := s.phs ++ [{ b := b, I := I, M := M }], msgs := M :: s.msgs }
      { t with phs := t.phs ++ [{ b := b, I := I, M := M, er := (gc b (phNo I, 0)).er.take (nonces I).length }], msgs := M :: t.msgs }
      (setAt cl b (setAt (cl b) (phNo I, 0) none)) := by
  have ne := h.fresh c
  have get : ∀ (v : Nat) (a x : PD), (t.phs ++ [x])[v]? = some a → t.phs[v]? = some a ∨ (v = t.phs.length ∧ a = x) := fun v a x hv => by
    rw [List.getElem?_append] at hv
    split at hv
    · exact .inl hv
    · obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 hv
      simp only [List.length_cons, List.length_nil] at l
      exact .inr ⟨by omega, by simpa using e.symm⟩
  refine ⟨h.kr, h.ret, congrArg _ h.msgs, by simp only [h.phs, List.map_append]; rfl, h.vw, h.bats, h.ok, h.rdy, fun ψ m => ?_,
    fun b' hb p i hp hi H => ?_, fun v w a d hv hw e1 e2 => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · exact h.ph ψ m
    · rw [List.mem_singleton.1 m]
      exact ⟨B, V, κ, hB, hV, ⟨c.1, c.2.1⟩, rfl, nofun⟩
  · have old := h.cell b' hb p i hp hi fun ψ m => H ψ (List.mem_append_left _ m)
    by_cases q : b' = b
    · subst q
      rw [setAt_self, setAt_ne _ _ fun e => ?_]
      · exact old
      · have e1 : p = phNo I := congrArg Prod.fst e
        have e2 : i = 0 := congrArg Prod.snd e
        exact H _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) rfl e1.symm (.inl e2)
    · rw [setAt_ne _ _ q]; exact old
  · rcases get v a _ hv with x | ⟨rfl, rfl⟩ <;> rcases get w d _ hw with y | ⟨rfl, rfl⟩
    · exact h.apart v w a d x y e1 e2
    · exact absurd e2 (ne a (List.mem_of_getElem? x) e1)
    · exact absurd e2.symm (ne d (List.mem_of_getElem? y) e1.symm)
    · rfl

end E2E.PW.Tp
