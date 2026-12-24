import Model.PH.Held
import Model.SR.HrC
import Model.SK.TabE
/-! The store only grows, and notes come from calls that make them. -/
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
variable {K : Kem1} {c : Cx} {x y : SB K} {α : Type}

structure Wax (a b : ISt K) : Prop where
  ro : ∀ c z, look a.ro c = some z → look b.ro c = some z
  priv : ∀ k z, look a.priv k = some z → look b.priv k = some z
  names : ∃ l, b.names = a.names ++ l
  opened : ∀ e ∈ a.opened, e ∈ b.opened
def Mute (a b : ISt K) : Prop := ∀ n cx i j who z, look b.priv (n, noteCall cx i j who) = some z → look a.priv (n, noteCall cx i j who) = some z
theorem Wax.trans {a b d : ISt K} (h : Wax a b) (k : Wax b d) : Wax a d :=
  ⟨fun _ _ e => k.ro _ _ (h.ro _ _ e), fun _ _ e => k.priv _ _ (h.priv _ _ e),
    let ⟨l, e⟩ := h.names; let ⟨m, f⟩ := k.names; ⟨l ++ m, by rw [f, e, List.append_assoc]⟩, fun _ e => k.opened _ (h.opened _ e)⟩
namespace Hb
open E2E.SK.N (AllS AllS.fail)
def Aw (g : Prop) (a b : ISt K) : Prop := Wax a b ∧ (g → Mute a b)
def Nn (g : Prop) (u : KCall K) : Prop := g → ∀ cx i j who, u ≠ noteCall cx i j who
variable {g : Prop} {s₀ s : ISt K}
theorem Aw.refl : Aw g s s := ⟨⟨fun _ _ => id, fun _ _ => id, ⟨[], (List.append_nil _).symm⟩, fun _ => id⟩, fun _ _ _ _ _ _ _ => id⟩
theorem Aw.trans {t : ISt K} (h : Aw g s₀ s) (k : Aw g s t) : Aw g s₀ t :=
  ⟨h.1.trans k.1, fun e _ _ _ _ _ _ a => h.2 e _ _ _ _ _ _ (k.2 e _ _ _ _ _ _ a)⟩
theorem Aw.same {t : ISt K} (h : Aw g s₀ s) (e4 : ∀ c z, look s.ro c = some z → look t.ro c = some z := by exact fun _ _ => id)
    (e1 : ∃ l, t.names = s.names ++ l := by first | exact ⟨_, rfl⟩ | exact ⟨[], (List.append_nil _).symm⟩) (e2 : t.priv = s.priv := by rfl)
    (e3 : s.opened ⊆ t.opened := by first | exact List.Subset.refl _ | exact List.subset_cons_self _ _) : Aw g s₀ t :=
  h.trans ⟨⟨e4, fun _ _ a => e2 ▸ a, e1, fun _ a => e3 a⟩, fun _ _ _ _ _ _ _ a => e2 ▸ a⟩
theorem Aw.new {t : ISt K} (h : Aw g s₀ s) {n u z} (hl : look s.priv (n, u) = none) (hu : Nn g u) (e2 : t.priv = ((n, u), z) :: s.priv)
    (e1 : t.names = s.names := by rfl) (e3 : t.opened = s.opened := by rfl) (e4 : t.ro = s.ro := by rfl) : Aw g s₀ t :=
  h.trans ⟨⟨fun _ _ a => e4 ▸ a, fun _ _ a => e2 ▸ bx_keep hl a, ⟨[], by rw [e1, List.append_nil]⟩, fun _ a => e3 ▸ a⟩,
    fun e _ _ _ _ _ _ a => (bx_new (e2 ▸ a)).resolve_right fun b => hu e _ _ _ _ (Prod.mk.inj b.1).2.symm⟩
section
variable {p : α → Prop} (h : Aw g s₀ s)
include h
theorem under_all {n : KN K} {u : KCall K} (hu : Nn g u) {f : ISt K → Big → KP K α} (hf : ∀ t b, Aw g s₀ t → AllS p (f t b)) :
    AllS p (s.under n u f) := fun r hr => by
  rcases bx_lazy hr with ⟨-, e⟩ | ⟨a, e⟩
  · exact hf _ _ (h.same (e2 := e))
  · exact hf _ _ (h.new a hu e)
theorem call_all (u : Call K) {f : ISt K → Big → KP K α} (hf : ∀ t b, Aw g s₀ t → AllS p (f t b)) : AllS p (s.call u f) := by
  unfold ISt.call
  cases u with
  | pub u =>
    cases e : look s.ro (.pub u) with
    | some b => exact hf _ _ h
    | none =>
      intro b _; dsimp only; split
      · exact AllS.fail _
      · exact hf _ _ (h.same fun _ _ => bx_keep e)
  | key v u =>
    dsimp only
    cases a : s.owner v u with
    | some n => exact under_all h (fun _ _ _ _ _ z => by have := (owner_kind a).2.1; rw [show u = _ from z] at this; cases this) hf
    | none =>
      cases e : look s.ro (.key v u) with
      | some b => exact hf _ _ h
      | none =>
        have h1 : ∀ b : Big, Aw g s₀ { s with ro := (.key v u, b) :: s.ro, seen := b.y :: s.seen } := fun b => h.same fun _ _ => bx_keep e
        have h2 : ∀ b : Big, Aw g s₀ { s with ro := (.key v u, b) :: s.ro } := fun b => h.same fun _ _ => bx_keep e
        cases u <;> first
          | exact fun b _ => hf _ _ (h2 b)
          | (intro b _; dsimp only; split
             · exact AllS.fail _
             · exact hf _ _ (h1 b))
theorem half_all (n u) {f : ISt K → KN K → KP K α} (hf : ∀ t m, Aw g s₀ t → AllS p (f t m)) : AllS p (s.half n u f) := by
  unfold ISt.half
  split
  · exact call_all h _ fun t b a => hf t _ a
  · exact hf s _ h
theorem tags_all (th i w) (l : List (Id × KN K)) {f : ISt K → List (Id × KN K) → KP K α} (hf : ∀ t m, Aw g s₀ t → AllS p (f t m)) :
    AllS p (ISt.comps th i w l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _ h
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact call_all h _ fun _ _ a => ih a fun _ _ b => hf _ _ b
      | exact ih h fun _ _ b => hf _ _ b
theorem reveal_all (l : List (KN K × Bytes)) {f : ISt K → KP K α} (hf : ∀ t, Aw g s₀ t → AllS p (f t)) : AllS p (ISt.reveal l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih =>
    unfold ISt.reveal; split
    · exact AllS.fail _
    · exact ih h.same
theorem expose_all (n : KN K) {f : ISt K → KP K α} (hf : ∀ t, Aw g s₀ t → AllS p (f t)) : AllS p (s.expose n f) := by
  unfold ISt.expose; split
  · exact hf _ h
  · exact fun _ _ => reveal_all h _ hf
theorem exposeAll_all (l : List (KN K)) {f : ISt K → KP K α} (hf : ∀ t, Aw g s₀ t → AllS p (f t)) : AllS p (ISt.exposeAll l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact expose_all h x fun t a => ih a
theorem tie_all (a b : KN K) {f : ISt K → Bytes → KP K α} (hf : ∀ t d, Aw g s₀ t → AllS p (f t d)) : AllS p (s.tie a b f) := by
  unfold ISt.tie; split
  · exact hf _ _ h
  split
  · exact fun _ _ => hf _ _ h.same
  · exact expose_all h _ fun _ u => expose_all u _ fun _ v => hf _ _ v
theorem tieAll_all (l : List (KN K × KN K)) {f : ISt K → List Bytes → KP K α} (hf : ∀ t d, Aw g s₀ t → AllS p (f t d)) :
    AllS p (ISt.tieAll l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _ h
  | cons x l ih => exact tie_all h _ _ fun t d a => ih a fun _ _ b => hf _ _ b
theorem unlock_all (cd : Codec) (n : KN K) {f : ISt K → KP K α} (hf : ∀ t, Aw g s₀ t → AllS p (f t)) : AllS p (s.unlock cd n f) := by
  unfold ISt.unlock
  split
  · refine exposeAll_all h _ fun u b => ?_
    split
    · exact AllS.fail _
    next e =>
    refine hf _ (b.same fun _ _ => ?_)
    cases u.oldest _ with
    | none => exact id
    | some _ => exact bx_keep (Option.not_isSome_iff_eq_none.1 e)
  · exact hf _ h
theorem unlockAll_all (cd : Codec) (l : List (KN K)) {f : ISt K → KP K α} (hf : ∀ t, Aw g s₀ t → AllS p (f t)) :
    AllS p (ISt.unlockAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact unlock_all h cd x fun t a => ih a
theorem send_all (cd : Codec) (n : KN K) {u : KCall K} (hu : Nn g u) {f : ISt K → Big → KP K α} (hf : ∀ t b, Aw g s₀ t → AllS p (f t b)) :
    AllS p (s.send cd n u f) := by
  unfold ISt.send; split
  · exact hf _ _ h
  · next e =>
    intro z _
    have h1 : Aw g s₀ { s with priv := ((n, u), z) :: s.priv } := h.new e hu rfl
    exact reveal_all h1 _ fun _ u => unlockAll_all u cd _ fun _ v => hf _ _ v
theorem sendAll_all (cd : Codec) (l : List (KN K × KCall K)) (hl : ∀ x ∈ l, Nn g x.2) {f : ISt K → KP K α}
    (hf : ∀ t, Aw g s₀ t → AllS p (f t)) : AllS p (ISt.sendAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact send_all h cd _ (hl x List.mem_cons_self) fun t _ a => ih a fun y m => hl y (List.mem_cons_of_mem _ m)
end
theorem secret_no {n : KN K} {z} (h : z ∈ ISt.secretTags n) : Nn g z.2 := by
  unfold ISt.secretTags at h
  split at h
  · obtain ⟨y, _, e⟩ := List.mem_filterMap.1 h
    split at e <;> cases e
    exact fun _ _ _ _ _ => nofun
  · cases h
theorem box_all (cd : Codec) (h : Aw g s₀ s) (q : BQ K) (hq : g → NoNote q) : AllS (fun r => Aw g s₀ r.2) (boxI cd true s q) := by
  cases q with
  | hash x => exact fun _ _ => h.same
  | ro c => simp only [boxI]; exact call_all h _ fun t b a => a
  | ek p => intro a; cases a <;> first | exact AllS.fail _ | exact h
  | mention y => exact h.same
  | hedge p => exact h.same
  | derive k c =>
    simp only [boxI]; split
    · exact call_all h _ fun t b a => a.same
    · exact h.same
    · split <;> exact h.same
    · exact h.same
  | enc cv tk i j p =>
    simp only [boxI]; split
    · exact h.same
    · intro a; cases a <;> try exact AllS.fail _
      dsimp only; split
      · exact AllS.fail _
      · exact h.same
  | encTo cv tk i j e =>
    simp only [boxI]; split
    · exact h.same
    · exact fun _ _ => h.same
  | dec p ct => intro a; dsimp only; split <;> first | exact AllS.fail _ | exact h.same
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine half_all h _ _ fun t u ht => half_all ht _ _ fun t v ht => ?_
    split <;> exact ht.same
  | eval k c =>
    simp only [boxI]; split
    · exact call_all h _ fun t b a => a
    · exact send_all h cd _ hq fun t b a => a
    · split
      · exact h
      · next hl =>
        intro x _; dsimp only; split
        · exact AllS.fail _
        · exact h.new hl hq rfl
    · exact under_all h hq fun t b a => a
  | check k c n tag =>
    simp only [boxI]; split
    · exact call_all h _ fun t b a => a
    · exact h
  | vkey th i w l =>
    simp only [boxI]
    refine tags_all h _ _ _ _ fun _ _ a => ?_
    split
    · exact a.same
    split
    · exact a.same
    · exact sendAll_all a cd _ (fun x m => let ⟨_, _, z⟩ := List.mem_flatMap.1 m; secret_no z) fun _ u => u.same
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact exposeAll_all h _ fun _ a => call_all a _ fun _ _ b => b
    · exact h
    · exact fun _ _ => h.same
    · split
      · exact tieAll_all h _ fun _ _ a => a.same
      · exact exposeAll_all h _ fun _ a => a.same
  | sum sk b => exact h
  | tell k => exact h
theorem early_all (cd : Codec) (h : Aw g s₀ s) (q : BQ K) (hq : g → NoNote q) : AllS (fun r => Aw g s₀ r.2) (RO.early (boxI cd true) s q) := by
  unfold RO.early; split
  · split
    · intro x _; dsimp only; split
      · exact AllS.fail _
      · exact h.same
    · exact box_all cd h _ hq
  · split
    · next u => exact fun x _ => h.new u.2.2 hq rfl
    · exact box_all cd h _ hq
  · exact box_all cd h _ hq
theorem post_aw (T : BP K α) (hT : g → AllQ NoNote T) (h : Aw g s₀ x.1) : Post c T x fun _ y => Aw g s₀ y.1 := by
  induction T generalizing x with
  | ret a => exact .ret h
  | coin d k ih => exact .coin fun b => ih b (hT · b) h
  | ask q k ih =>
    intro r hr
    obtain ⟨u, hu, hr⟩ := supp_bind hr
    exact ih u.1 (fun e => (hT e).2 _) (SK.N.E.box_supp (σ := x) (early_all c.cd h q fun e => (hT e).1) hu) r hr
end Hb
theorem post_wax (T : BP K α) : Post c T x fun _ y => Wax x.1 y.1 ∧ (AllQ NoNote T → Mute x.1 y.1) := Hb.post_aw T id .refl
theorem Wax.ans (h : Wax x.1 y.1) (so : Sound y) {n u v} (a : ans x.1 n u = some v) : ans y.1 n u = some v := by
  rcases val_or n with ⟨b, rfl⟩ | hv
  case inr => rw [ans_sec _ hv] at a ⊢; exact h.priv _ _ a
  simp only [SR.ans, gkey] at a
  cases o : x.1.owner b u with
  | some m =>
    obtain ⟨b1, b2, b3⟩ := owner_some o
    rw [o, Option.getD_some, valAt_sec _ (owner_kind o).1] at a
    exact (ans_opened so (so.own _ (h.opened _ b1)).1 b3 b2).trans (h.priv _ _ a)
  | none =>
    rw [o] at a
    have r := h.ro _ _ a
    cases o' : y.1.owner b u with
    | none => simp only [SR.ans, gkey, o', Option.getD_none]; exact r
    | some m => obtain ⟨b1, b2, b3⟩ := owner_some o'; exact absurd (bx_mem r) (((so.own _ b1).2 b2).1 _ _ b3.symm)
theorem Wax.name (h : Wax x.1 y.1) {k : Nat} (lt : k < x.1.names.length) : y.1.name k = x.1.name k ∧ k < y.1.names.length := by
  obtain ⟨l, e⟩ := h.names
  exact ⟨by simp only [ISt.name, e, List.getD_eq_getElem?_getD, List.getElem?_append_left lt], by rw [e, List.length_append]; omega⟩
theorem Wax.dern (h : Wax x.1 y.1) {n u m} (a : DerN x n u m) : DerN y n u m := by
  cases n <;> first | exact a | exact let ⟨z, a, b⟩ := a; ⟨z, h.ro _ _ a, b⟩
end E2E.SR
