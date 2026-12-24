import Model.S2.BoxG
import Model.QM.Alg
namespace E2E.S2.Lk
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E E2E.RO E2E.SB
attribute [local irreducible] unifT
set_option linter.unusedSectionVars false
variable {K : Kem1} [Tb K] {α : Type}

def Tru (s : ISt K) : Prop := ∀ c b, (c, b) ∈ s.ro → ¬ isVis c → b = Tb.g c
theorem mem_look {X Z : Type} [DecidableEq X] {t : Table X Z} {x : X} {y : Z} (h : look t x = some y) : (x, y) ∈ t := by
  induction t with
  | nil => cases h
  | cons e t ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look] at h
    split at h
    · cases h; subst_vars; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem look_keep {X Z : Type} [DecidableEq X] {t : Table X Z} {x y : X} {b z : Z} (e : look t x = none) (q : look t y = some z) :
    look ((x, b) :: t) y = some z := by
  have : x ≠ y := fun e' => by rw [e', q] at e; cases e
  simp only [look, this, if_false, q]
def More (s t : ISt K) : Prop := (∃ a b p, t = { s with ro := a, seen := b, priv := p }) ∧
  (∀ y z, look s.ro y = some z → look t.ro y = some z) ∧ ∀ y z, look s.priv y = some z → look t.priv y = some z
theorem More.refl (s : ISt K) : More s s := ⟨⟨s.ro, s.seen, s.priv, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩
theorem More.trans {s t u : ISt K} (h : More s t) (h' : More t u) : More s u := by
  obtain ⟨⟨a, b, c, rfl⟩, p, q⟩ := h; obtain ⟨⟨a', b', c', rfl⟩, p', q'⟩ := h'
  exact ⟨⟨a', b', c', rfl⟩, fun y z e => p' y z (p y z e), fun y z e => q' y z (q y z e)⟩
theorem More.own {s t : ISt K} (h : More s t) (c : Call K) : own t c = own s c := by
  obtain ⟨⟨a, b, p, rfl⟩, _⟩ := h; cases c <;> rfl
theorem More.name {s t : ISt K} (h : More s t) (a : Nat) : t.name a = s.name a := by
  obtain ⟨⟨a, b, p, rfl⟩, _⟩ := h; rfl
theorem More.bytes {s t : ISt K} (h : More s t) (n : KN K) : t.bytes n = s.bytes n := by
  obtain ⟨⟨a, b, p, rfl⟩, _⟩ := h; cases n <;> rfl
def Ans (s : ISt K) (c : Call K) (b : Big) : Prop :=
  (∃ x, own s c = some x ∧ look s.priv x = some b) ∨ (own s c = none ∧ look s.ro c = some b)
theorem Ans.more {s t : ISt K} {c : Call K} {b : Big} (a : Ans s c b) (h : More s t) : Ans t c b :=
  a.imp (fun ⟨x, e, l⟩ => ⟨x, (h.own c).trans e, h.2.2 _ _ l⟩) fun ⟨e, l⟩ => ⟨(h.own c).trans e, h.2.1 _ _ l⟩
noncomputable def nx (s : ISt K) (c : Call K) : Dist (ISt K × Big) :=
  match own s c, look s.ro c with
  | some x, _ => (lazy (univ Big) s.priv x).map fun r => ({ s with priv := r.2 }, r.1)
  | none, some b => .pure (s, b)
  | none, none => if clash s c (Tb.g c) then .zero else .pure (record s c (Tb.g c), Tb.g c)
theorem record_eq (s : ISt K) (c : Call K) (b : Big) : ∃ l, record s c b = { s with ro := (c, b) :: s.ro, seen := l } := by
  unfold record; split
  · exact ⟨_, rfl⟩
  · exact ⟨s.seen, rfl⟩
theorem lazy_spec {X Z : Type} [DecidableEq X] {u : List Z} {τ : Table X Z} {x : X} {r : Z × Table X Z} (h : (lazy u τ x).Supp r) :
    look r.2 x = some r.1 ∧ ∀ y z, look τ y = some z → look r.2 y = some z := by
  unfold lazy at h; split at h
  · next e => rw [supp_pure h]; exact ⟨e, fun _ _ q => q⟩
  · next e => obtain ⟨y, _, e'⟩ := supp_map h; rw [e']; exact ⟨if_pos rfl, fun _ _ q => look_keep e q⟩
theorem tru_record {s : ISt K} (T : Tru s) (c : Call K) : Tru (record s c (Tb.g c)) := fun y z m v => by
  obtain ⟨l, r⟩ := record_eq s c (Tb.g c)
  rw [r] at m
  rcases List.mem_cons.1 m with m | m
  · cases m; rfl
  · exact T y z m v
theorem nx_spec {s : ISt K} {c : Call K} {r : ISt K × Big} (h : (nx s c).Supp r) : More s r.1 ∧ Ans r.1 c r.2 := by
  unfold nx at h
  split at h
  · next x o =>
    obtain ⟨y, hy, rfl⟩ := supp_map h
    have m : More s { s with priv := y.2 } := ⟨⟨s.ro, s.seen, _, rfl⟩, fun _ _ q => q, (lazy_spec hy).2⟩
    exact ⟨m, .inl ⟨x, (m.own c).trans o, (lazy_spec hy).1⟩⟩
  · next b o e => rw [supp_pure h]; exact ⟨.refl _, .inr ⟨o, e⟩⟩
  · next o e =>
    split at h
    · obtain ⟨_, hw, _⟩ := h; cases hw
    · rw [supp_pure h]
      obtain ⟨l, r⟩ := record_eq s c (Tb.g c)
      have m : More s (record s c (Tb.g c)) := by rw [r]; exact ⟨⟨_, _, s.priv, rfl⟩, fun _ _ q => look_keep e q, fun _ _ q => q⟩
      exact ⟨m, .inr ⟨(m.own c).trans o, by show look (record s c _).ro c = _; rw [r]; exact if_pos rfl⟩⟩
theorem pv_fail0 {X Z β : Type} (h : X → Z) (F : β → Rat) : Skel.Q.pv h F (Prog.fail : Prog X Z β) = 0 := by
  simp only [Prog.fail, Skel.Q.pv, E_zero_dist]
theorem pre_cons (s : ISt K) (X : ISt K → Rat) (c : Call K) (l : List (Call K)) :
    Skel.Q.pv Tb.g X (preO true (c :: l) s) = (nx s c).E fun r => Skel.Q.pv Tb.g X (preO true l r.1) := by
  unfold nx
  rw [preO]
  cases o : own s c with
  | some x => simp only [Option.isSome_some, if_true, Skel.Q.pv, fillL, o, E_bind, E_pure, E_map]
  | none =>
    cases e : look s.ro c with
    | some b => simp only [Option.isSome_none, Bool.false_eq_true, if_false, E_pure]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Skel.Q.pv, true_and]
      split
      · rw [pv_fail0, E_zero_dist]
      · rw [E_pure]
theorem pre_le {X X' : ISt K → Rat} (l : List (Call K)) {s : ISt K} (h : ∀ t, More s t → X t ≤ X' t) :
    Skel.Q.pv Tb.g X (preO true l s) ≤ Skel.Q.pv Tb.g X' (preO true l s) := by
  induction l generalizing s with
  | nil => exact h s (.refl s)
  | cons c l ih =>
    rw [pre_cons, pre_cons]
    exact E_mono_supp fun r hr => ih fun t m => h t ((nx_spec hr).1.trans m)
theorem pre_congr {X X' : ISt K → Rat} (l : List (Call K)) {s : ISt K} (h : ∀ t, More s t → X t = X' t) :
    Skel.Q.pv Tb.g X (preO true l s) = Skel.Q.pv Tb.g X' (preO true l s) :=
  Rat.le_antisymm (pre_le l fun t m => le_of_eq' (h t m)) (pre_le l fun t m => le_of_eq' (h t m).symm)
variable {σ : Type} (st : Step σ (KemQ K.toKem) (KemA K.toKem)) (k : σ)
theorem run_fail (Ψ : α × σ → Rat) : ((Prog.fail : KP K α).run st k).E Ψ = 0 := by simp [Prog.fail, Prog.run]
theorem callG_run (s : ISt K) (c : Call K) (f : ISt K → Big → KP K α) (Ψ : α × σ → Rat) :
    ((s.callG c f).run st k).E Ψ = (nx s c).E fun r => ((f r.1 r.2).run st k).E Ψ := by
  unfold ISt.callG nx
  cases o : own s c with
  | some x => simp only [ISt.under, Prog.run, E_bind, E_map]
  | none =>
    cases e : look s.ro c with
    | some b => simp only [E_pure]
    | none =>
      simp only [Prog.run, E_bind, E_pure]
      split
      · rw [run_fail, E_zero_dist]
      · rw [E_pure]
theorem under_some {s : ISt K} {n c b} (e : look s.priv (n, c) = some b) (f : ISt K → Big → KP K α) (Ψ : α × σ → Rat) :
    ((s.under n c f).run st k).E Ψ = ((f s b).run st k).E Ψ := by
  simp only [ISt.under, Prog.run, E_bind]; rw [E_lazy_some e]
theorem call_ans {s : ISt K} {c : Call K} {b : Big} (a : Ans s c b) (f : ISt K → Big → KP K α) (Ψ : α × σ → Rat) :
    ((s.call c f).run st k).E Ψ = ((f s b).run st k).E Ψ := by
  unfold ISt.call
  rcases a with ⟨x, o, l⟩ | ⟨o, l⟩
  · cases c <;> simp only [own] at o
    · cases o
    · simp only [o]; exact under_some st k l f Ψ
  · cases c <;> simp only [own] at o <;> simp only [o, l]
theorem one_eq (s : ISt K) (c : Call K) (P : ISt K → KP K α) (f : ISt K → Big → KP K α) (Ψ : α × σ → Rat)
    (h : ∀ t, More s t → P t = t.call c f) :
    Skel.Q.pv Tb.g (fun t => ((P t).run st k).E Ψ) (preO true [c] s) = ((s.callG c f).run st k).E Ψ := by
  rw [pre_cons, callG_run]
  refine E_congr_supp fun r e => ?_
  show ((P r.1).run st k).E Ψ = _
  rw [h _ (nx_spec e).1, call_ans st k (nx_spec e).2]
theorem comps_eq {th i w} (l : List (Id × KN K)) (s : ISt K) (f : ISt K → List (Id × KN K) → KP K α) (Ψ : α × σ → Rat) :
    Skel.Q.pv Tb.g (fun t => ((ISt.comps th i w l t f).run st k).E Ψ) (preO true (l.flatMap fun x => valPt x.2 (.vtag x.1 i th w)) s) =
      ((ISt.compsG th i w l s f).run st k).E Ψ := by
  induction l generalizing s f with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨j, n⟩ := x
    cases n with
    | val v =>
      simp only [List.flatMap_cons, valPt, List.cons_append, List.nil_append, ISt.comps, ISt.compsG]
      rw [pre_cons, callG_run]
      refine E_congr_supp fun r e => ?_
      rw [← ih]
      exact pre_congr _ fun t m => call_ans st k ((nx_spec e).2.more m) _ Ψ
    | _ => simp only [List.flatMap_cons, valPt, List.nil_append, ISt.comps, ISt.compsG]; exact ih s _

def add (e : Tab K) (s : ISt K) : ISt K := { s with ro := e ++ s.ro }
section
variable (e : Tab K) {Ψ : α × σ → Rat} (hΨ : ∀ r, 0 ≤ Ψ r) {t₀ : Tab K} {f f' : ISt K → KP K α}
  (h : ∀ s : ISt K, s.ro = t₀ → ((f (add e s)).run st k).E Ψ ≤ ((f' s).run st k).E Ψ)
include hΨ h
theorem reveal_add (l) (s : ISt K) (hs : s.ro = t₀) : ((ISt.reveal l (add e s) f).run st k).E Ψ ≤ ((ISt.reveal l s f').run st k).E Ψ := by
  induction l generalizing s with
  | nil => exact h s hs
  | cons x l ih =>
    unfold ISt.reveal
    split
    · rw [run_fail]; exact E_nonneg _ hΨ
    · next c =>
      rw [if_neg fun z => c (z.imp (fun ⟨a, b, p, q⟩ => ⟨a, b, p, List.mem_append_right _ q⟩) id)]
      exact ih { s with opened := x :: s.opened } hs
theorem expose_add (n) (s : ISt K) (hs : s.ro = t₀) : (((add e s).expose n f).run st k).E Ψ ≤ ((s.expose n f').run st k).E Ψ := by
  have b : (add e s).bytes n = s.bytes n := by cases n <;> rfl
  unfold ISt.expose
  rw [b]
  split
  · exact h s hs
  · simp only [Prog.run, E_bind]
    exact E_mono _ fun y => reveal_add st k e hΨ h _ s hs
end
theorem exposeAll_add (e : Tab K) {Ψ : α × σ → Rat} (hΨ : ∀ r, 0 ≤ Ψ r) {t₀ : Tab K} {f f' : ISt K → KP K α}
    (h : ∀ s : ISt K, s.ro = t₀ → ((f (add e s)).run st k).E Ψ ≤ ((f' s).run st k).E Ψ) (l) (s : ISt K) (hs : s.ro = t₀) :
    ((ISt.exposeAll l (add e s) f).run st k).E Ψ ≤ ((ISt.exposeAll l s f').run st k).E Ψ := by
  induction l generalizing s with
  | nil => exact h s hs
  | cons n l ih => exact expose_add st k e hΨ (fun s hs => ih s hs) n s hs

end E2E.S2.Lk
