import Model.RO.Stmt2
import Model.SK.All
namespace E2E.SK.N
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
section Hoare
variable {Q A Q' A' α β σ τ : Type}
def Hr (st : Step σ Q A) (p : α → σ → Prop) : Prog Q A α → σ → Prop
  | .ret x, s => p x s
  | .ask q k, s => ∀ r, (st s q).Supp r → Hr st p (k r.1) r.2
  | .coin _ k, s => ∀ b, Hr st p (k b) s
variable {st : Step σ Q A}
theorem Hr.bind {p : α → σ → Prop} {p' : β → σ → Prop} {T : Prog Q A α} {f : α → Prog Q A β} {s : σ} (hT : Hr st p T s)
    (hf : ∀ x t, p x t → Hr st p' (f x) t) : Hr st p' (T.bind f) s := by
  induction T generalizing s with
  | ret x => exact hf x s hT
  | ask q k ih => exact fun r hr => ih r.1 (hT r hr)
  | coin d k ih => exact fun b => ih b (hT b)
theorem Hr.mono {p p' : α → σ → Prop} (h : ∀ x t, p x t → p' x t) {T : Prog Q A α} {s : σ} (hT : Hr st p T s) : Hr st p' T s := by
  induction T generalizing s with
  | ret x => exact h x s hT
  | ask q k ih => exact fun r hr => ih r.1 (hT r hr)
  | coin d k ih => exact fun b => ih b (hT b)
theorem Hr.of_all {p : α → Prop} {I : σ → Prop} (h : ∀ s q r, I s → (st s q).Supp r → I r.2) {T : Prog Q A α} (hT : All p T)
    {s : σ} (hs : I s) : Hr st (fun x t => p x ∧ I t) T s := by
  induction T generalizing s with
  | ret x => exact ⟨hT, hs⟩
  | ask q k ih => exact fun r hr => ih r.1 (hT r.1) (h s q r hs hr)
  | coin d k ih => exact fun b => ih b (hT b) hs
theorem Hr.and_all {p : α → Prop} {p' : α → σ → Prop} {T : Prog Q A α} {s : σ} (a : All p T) (b : Hr st p' T s) :
    Hr st (fun x t => p x ∧ p' x t) T s := by
  induction T generalizing s with
  | ret x => exact ⟨a, b⟩
  | ask q k ih => exact fun r hr => ih r.1 (a r.1) (b r hr)
  | coin d k ih => exact fun x => ih x (a x) (b x)
theorem Hr.via {I : τ → σ → Prop} {impl : τ → Q' → Prog Q A (A' × τ)}
    (h : ∀ t q s, I t s → Hr st (fun r s' => I r.2 s') (impl t q) s) (T : Prog Q' A' α) (t : τ) (s : σ) (ht : I t s) :
    Hr st (fun r s' => I r.2 s') (T.via impl t) s := by
  induction T generalizing t s with
  | ret x => exact ht
  | ask q k ih => exact (h t q s ht).bind fun r s' hr => ih r.1 r.2 s' hr
  | coin d k ih => exact fun b => ih b t s ht
theorem Hr.E_le {p : α → σ → Prop} {T : Prog Q A α} {s : σ} (hT : Hr st p T s) {g g' : α × σ → Rat}
    (h : ∀ x t, p x t → g (x, t) ≤ g' (x, t)) : (T.run st s).E g ≤ (T.run st s).E g' := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact h x s hT
  | ask q k ih => simp only [run, E_bind]; exact E_mono_supp fun r hr => ih r.1 (hT r hr)
  | coin d k ih => simp only [run, E_bind]; exact E_mono _ fun b => ih b (hT b)
def AllS (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, AllS p (k a)
  | .coin d k => ∀ b, d.Supp b → AllS p (k b)
theorem AllS.fail (p : α → Prop) : AllS p (Prog.fail : Prog Q A α) := fun b => b.elim
theorem all_supp {p : α → Prop} {T : Prog Q A α} (hT : AllS p T) {s : σ} {r : α × σ} (h : (T.run st s).Supp r) : p r.1 := by
  induction T generalizing s with
  | ret x => cases supp_pure h; exact hT
  | ask q k ih => obtain ⟨a, _, h⟩ := supp_bind h; exact ih a.1 (hT a.1) h
  | coin d k ih => obtain ⟨a, ha, h⟩ := supp_bind h; exact ih a (hT a ha) h
end Hoare
theorem look_mem {X Y : Type} [DecidableEq X] {τ : Table X Y} {x : X} {y : Y} (h : look τ x = some y) : (x, y) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    obtain ⟨x', y'⟩ := e
    simp only [look] at h
    split at h
    · cases h; subst_vars; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem look_cons {X Y : Type} [DecidableEq X] (τ : Table X Y) (a x : X) (b : Y) :
    look ((a, b) :: τ) x = if x = a then some b else look τ x := by
  simp only [look]
  by_cases e : x = a
  · subst e; simp
  · rw [if_neg e]; split
    · next c => first | exact absurd c e | exact absurd c.symm e
    · rfl
theorem lazy_supp {X Y : Type} [DecidableEq X] {u : List Y} {τ : Table X Y} {x : X} {r} (h : (lazy u τ x).Supp r) :
    r.2 = τ ∨ (look τ x = none ∧ r.2 = (x, r.1) :: τ) := by
  unfold lazy at h
  split at h
  · cases supp_pure h; exact .inl rfl
  · next e => obtain ⟨y, _, rfl⟩ := supp_map h; exact .inr ⟨e, rfl⟩
variable {K : Kem1}
def Tab (s : ISt K) (c : PCall) (y : Y) : Prop := ∃ b, (Call.pub c, b) ∈ s.ro ∧ b.y = y
def Non (s : ISt K) (n : KN K) (e : K.EK) (l : Nat) (y : Y) : Prop := ∃ x, look s.priv (n, .nonce e l) = some x ∧ x.y = y
structure Inv (s : ISt K) : Prop where
  pseen : ∀ c y, Tab s c y → y ∈ s.seen
  pinj : ∀ c c' y, Tab s c y → Tab s c' y → c = c'
  seen : ∀ n e l y, Non s n e l y → y ∈ s.seen
  inj : ∀ n e l n' e' l' y, Non s n e l y → Non s n' e' l' y → n = n'
structure Aft (s₀ t : ISt K) : Prop where
  inv : Inv t
  names : s₀.names <+: t.names
  priv : ∀ x b, look s₀.priv x = some b → look t.priv x = some b
  tab : ∀ c y, Tab s₀ c y → Tab t c y
variable {s₀ s : ISt K}
theorem Aft.refl (h : Inv s) : Aft s s := ⟨h, List.prefix_refl _, fun _ _ a => a, fun _ _ a => a⟩
theorem Aft.trans {t : ISt K} (a : Aft s₀ s) (b : Aft s t) : Aft s₀ t :=
  ⟨b.inv, a.names.trans b.names, fun x y h => b.priv x y (a.priv x y h), fun x y h => b.tab x y (a.tab x y h)⟩
theorem Aft.of {t : ISt K} (h : Aft s₀ s) (e1 : s.names <+: t.names) (e2 : t.priv = s.priv) (e3 : s.seen ⊆ t.seen)
    (e4 : ∀ c b, (Call.pub c, b) ∈ t.ro ↔ (Call.pub c, b) ∈ s.ro) : Aft s₀ t := by
  have x : ∀ n e l y, Non t n e l y → Non s n e l y := fun n e l y a => by unfold Non at *; rw [← e2]; exact a
  have z : ∀ c y, Tab t c y ↔ Tab s c y := fun c y => exists_congr fun b => and_congr_left' (e4 c b)
  exact ⟨⟨fun c y a => e3 (h.inv.pseen c y ((z c y).1 a)), fun c c' y a b => h.inv.pinj c c' y ((z c y).1 a) ((z c' y).1 b),
    fun n e l y a => e3 (h.inv.seen n e l y (x _ _ _ _ a)), fun _ _ _ _ _ _ _ a b => h.inv.inj _ _ _ _ _ _ _ (x _ _ _ _ a) (x _ _ _ _ b)⟩,
    h.names.trans e1, fun a b c => by rw [e2]; exact h.priv a b c, fun c y a => (z c y).2 (h.tab c y a)⟩
theorem Aft.same {t : ISt K} (h : Aft s₀ s) (e1 : s.names <+: t.names := by first | exact List.prefix_refl _ | exact List.prefix_append _ _)
    (e2 : t.priv = s.priv := by rfl) (e3 : s.seen ⊆ t.seen := by first | exact List.Subset.refl _ | exact List.subset_cons_self _ _)
    (e4 : t.ro = s.ro := by rfl) : Aft s₀ t := h.of e1 e2 e3 fun _ _ => by rw [e4]
theorem Aft.new {t : ISt K} (h : Aft s₀ s) {n c x} (hl : look s.priv (n, c) = none) (e1 : t.names = s.names)
    (e2 : t.priv = ((n, c), x) :: s.priv) (e4 : t.ro = s.ro)
    (e3 : ((∀ e l, c ≠ .nonce e l) ∧ t.seen = s.seen) ∨ (x.y ∉ s.seen ∧ t.seen = x.y :: s.seen)) : Aft s₀ t := by
  have sub : s.seen ⊆ t.seen := e3.elim (fun a => a.2 ▸ List.Subset.refl _) fun a => a.2 ▸ List.subset_cons_self _ _
  have z : ∀ c y, Tab t c y ↔ Tab s c y := fun c y => by unfold Tab; rw [e4]
  have c2 : ∀ m e l y, Non t m e l y → Non s m e l y ∨ (m = n ∧ y = x.y ∧ x.y ∉ s.seen ∧ y ∈ t.seen) := fun m e l y ⟨z, a, b⟩ => by
    rw [e2, look_cons] at a
    split at a
    · next q =>
      cases q; cases a
      rcases e3 with u | u
      · exact absurd rfl (u.1 e l)
      · exact .inr ⟨rfl, b.symm, u.1, by rw [u.2, b]; exact List.mem_cons_self⟩
    · exact .inl ⟨z, a, b⟩
  refine ⟨⟨fun c y a => sub (h.inv.pseen c y ((z c y).1 a)), fun c c' y a b => h.inv.pinj c c' y ((z c y).1 a) ((z c' y).1 b),
    fun m e l y a => (c2 _ _ _ _ a).elim (fun a => sub (h.inv.seen _ _ _ _ a)) fun a => a.2.2.2, fun _ _ _ _ _ _ y a b => ?_⟩,
    e1 ▸ h.names, fun a b c => ?_, fun c y a => (z c y).2 (h.tab c y a)⟩
  · rcases c2 _ _ _ _ a with a | a <;> rcases c2 _ _ _ _ b with b | b
    · exact h.inv.inj _ _ _ _ _ _ _ a b
    · exact absurd (b.2.1 ▸ h.inv.seen _ _ _ _ a) b.2.2.1
    · exact absurd (a.2.1 ▸ h.inv.seen _ _ _ _ b) a.2.2.1
    · rw [a.1, b.1]
  · have := h.priv a b c
    rw [e2, look_cons, if_neg fun q => by rw [q, hl] at this; cases this]; exact this
theorem Aft.pub (h : Aft s₀ s) {c : PCall} {b : Big} (n : b.y ∉ s.seen) :
    Aft s₀ { s with ro := (.pub c, b) :: s.ro, seen := b.y :: s.seen } := by
  have x : ∀ c' y, Tab { s with ro := (.pub c, b) :: s.ro, seen := b.y :: s.seen } c' y ↔ (c' = c ∧ y = b.y) ∨ Tab s c' y :=
    fun c' y => ⟨fun ⟨z, m, e⟩ => (List.mem_cons.1 m).imp (fun m => by cases m; exact ⟨rfl, e.symm⟩) fun m => ⟨z, m, e⟩,
      fun m => m.elim (fun m => ⟨b, m.1 ▸ List.mem_cons_self, m.2.symm⟩) fun ⟨z, m, e⟩ => ⟨z, List.mem_cons_of_mem _ m, e⟩⟩
  refine ⟨⟨fun c' y a => ?_, fun c' c'' y a a' => ?_, fun m e l y a => List.mem_cons_of_mem _ (h.inv.seen m e l y a), h.inv.inj⟩,
    h.names, h.priv, fun c' y a => (x c' y).2 (.inr (h.tab c' y a))⟩
  · rcases (x c' y).1 a with a | a
    · exact a.2 ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.inv.pseen c' y a)
  · rcases (x c' y).1 a with a | a <;> rcases (x c'' y).1 a' with a' | a'
    · rw [a.1, a'.1]
    · exact absurd (a.2 ▸ h.inv.pseen _ _ a') n
    · exact absurd (a'.2 ▸ h.inv.pseen _ _ a) n
    · exact h.inv.pinj _ _ _ a a'
theorem owner_no {v : Bytes} {c : KCall K} {n} (h : s.owner v c = some n) (e l) : c ≠ .nonce e l := fun z => by
  subst z
  obtain ⟨x, a, _⟩ := Option.map_eq_some_iff.1 h
  have a0 := List.find?_some a
  have := (of_decide_eq_true a0).2.2
  unfold KN.opens at this
  split at this <;> cases this
section
variable {α : Type} {p : α → Prop} (h : Aft s₀ s)
include h
theorem under_all {n : KN K} {c : KCall K} (hc : ∀ e l, c ≠ .nonce e l) {f : ISt K → Big → KP K α}
    (hf : ∀ t b, Aft s₀ t → AllS p (f t b)) : AllS p (s.under n c f) := fun r hr => by
  rcases lazy_supp hr with e | ⟨a, e⟩
  · exact hf _ _ (h.same (e2 := e))
  · exact hf _ _ (h.new a rfl e rfl (.inl ⟨hc, rfl⟩))
theorem call_all (c : Call K) {f : ISt K → Big → KP K α}
    (hf : ∀ t b, Aft s₀ t → (∀ c', c = .pub c' → Tab t c' b.y) → AllS p (f t b)) : AllS p (s.call c f) := by
  unfold ISt.call
  cases c with
  | pub c =>
    cases e : look s.ro (.pub c) with
    | some b => exact hf _ _ h fun c' z => by cases z; exact ⟨b, look_mem e, rfl⟩
    | none =>
      intro b _; dsimp only; split
      · exact AllS.fail _
      · next n => exact hf _ _ (h.pub n) fun c' z => by cases z; exact ⟨b, List.mem_cons_self, rfl⟩
  | key v c =>
    dsimp only
    cases a : s.owner v c with
    | some n => exact under_all h (owner_no a) fun t b u => hf t b u fun _ z => nomatch z
    | none =>
      cases e : look s.ro (.key v c) with
      | some b => exact hf _ _ h fun _ z => nomatch z
      | none =>
        have h1 : ∀ b : Big, Aft s₀ { s with ro := (.key v c, b) :: s.ro, seen := b.y :: s.seen } := fun b =>
          h.of (List.prefix_refl _) rfl (List.subset_cons_self _ _) fun _ _ => by simp
        have h2 : ∀ b : Big, Aft s₀ { s with ro := (.key v c, b) :: s.ro } := fun b =>
          h.of (List.prefix_refl _) rfl (List.Subset.refl _) fun _ _ => by simp
        cases c <;> first
          | exact fun b _ => hf _ _ (h2 b) fun _ z => nomatch z
          | (intro b _; dsimp only; split
             · exact AllS.fail _
             · exact hf _ _ (h1 b) fun _ z => nomatch z)
theorem half_all (n c) {f : ISt K → KN K → KP K α} (hf : ∀ t m, Aft s₀ t → AllS p (f t m)) : AllS p (s.half n c f) := by
  unfold ISt.half
  split
  · exact call_all h _ fun t b a _ => hf t _ a
  · exact hf s _ h
theorem tags_all (th i w) (l : List (Id × KN K)) {f : ISt K → List (Id × KN K) → KP K α} (hf : ∀ t m, Aft s₀ t → AllS p (f t m)) :
    AllS p (ISt.comps th i w l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _ h
  | cons x l ih =>
    obtain ⟨j, m⟩ := x
    cases m <;> first
      | exact call_all h _ fun _ _ a _ => ih a fun _ _ b => hf _ _ b
      | exact ih h fun _ _ b => hf _ _ b
theorem reveal_all (l : List (KN K × Bytes)) {f : ISt K → KP K α} (hf : ∀ t, Aft s₀ t → AllS p (f t)) : AllS p (ISt.reveal l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih =>
    unfold ISt.reveal; split
    · exact AllS.fail _
    · exact ih h.same
theorem expose_all (n : KN K) {f : ISt K → KP K α} (hf : ∀ t, Aft s₀ t → AllS p (f t)) : AllS p (s.expose n f) := by
  unfold ISt.expose; split
  · exact hf _ h
  · exact fun _ _ => reveal_all h _ hf
theorem exposeAll_all (l : List (KN K)) {f : ISt K → KP K α} (hf : ∀ t, Aft s₀ t → AllS p (f t)) : AllS p (ISt.exposeAll l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact expose_all h x fun t a => ih a
theorem tie_all (a b : KN K) {f : ISt K → Bytes → KP K α} (hf : ∀ t d, Aft s₀ t → AllS p (f t d)) : AllS p (s.tie a b f) := by
  unfold ISt.tie; split
  · exact hf _ _ h
  split
  · exact fun _ _ => hf _ _ h.same
  · exact expose_all h _ fun _ u => expose_all u _ fun _ v => hf _ _ v
theorem tieAll_all (l : List (KN K × KN K)) {f : ISt K → List Bytes → KP K α} (hf : ∀ t d, Aft s₀ t → AllS p (f t d)) :
    AllS p (ISt.tieAll l s f) := by
  induction l generalizing s f with
  | nil => exact hf _ _ h
  | cons x l ih => exact tie_all h _ _ fun t d a => ih a fun _ _ b => hf _ _ b
theorem unlock_all (cd : Codec) (n : KN K) {f : ISt K → KP K α} (hf : ∀ t, Aft s₀ t → AllS p (f t)) : AllS p (s.unlock cd n f) := by
  unfold ISt.unlock
  split
  · refine exposeAll_all h _ fun u b => ?_
    split
    · exact AllS.fail _
    · refine hf _ (b.of (List.prefix_refl _) rfl (List.Subset.refl _) fun _ _ => ?_)
      cases u.oldest _ <;> simp
  · exact hf _ h
theorem unlockAll_all (cd : Codec) (l : List (KN K)) {f : ISt K → KP K α} (hf : ∀ t, Aft s₀ t → AllS p (f t)) :
    AllS p (ISt.unlockAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact unlock_all h cd x fun t a => ih a
theorem send_all (cd : Codec) (n : KN K) {c : KCall K} (hc : ∀ e l, c ≠ .nonce e l) {f : ISt K → Big → KP K α}
    (hf : ∀ t b, Aft s₀ t → AllS p (f t b)) : AllS p (s.send cd n c f) := by
  unfold ISt.send; split
  · exact hf _ _ h
  · next e =>
    intro x _
    have h1 : Aft s₀ { s with priv := ((n, c), x) :: s.priv } := h.new e rfl rfl rfl (.inl ⟨hc, rfl⟩)
    exact reveal_all h1 _ fun _ u => unlockAll_all u cd _ fun _ v => hf _ _ v
theorem sendAll_all (cd : Codec) (l : List (KN K × KCall K)) (hl : ∀ x ∈ l, ∀ e m, x.2 ≠ .nonce e m) {f : ISt K → KP K α}
    (hf : ∀ t, Aft s₀ t → AllS p (f t)) : AllS p (ISt.sendAll cd l s f) := by
  induction l generalizing s with
  | nil => exact hf _ h
  | cons x l ih => exact send_all h cd _ (hl x List.mem_cons_self) fun t _ a => ih a fun y m => hl y (List.mem_cons_of_mem _ m)
end
theorem secret_no {n : KN K} {x} (h : x ∈ ISt.secretTags n) (e m) : x.2 ≠ .nonce e m := by
  unfold ISt.secretTags at h
  split at h
  · obtain ⟨y, _, z⟩ := List.mem_filterMap.1 h
    split at z <;> cases z
    exact nofun
  · cases h
theorem boxI_all (cd : Codec) (kem : Bool) (h : Aft s₀ s) (q : BQ K) :
    AllS (fun r => Aft s₀ r.2 ∧ ∀ c b, q = .ro (.pub c) → r.1 = .big b → Tab r.2 c b.y) (boxI cd kem s q) := by
  cases q with
  | hash x => exact fun _ _ => ⟨h.same, nofun⟩
  | ro c => simp only [boxI]; exact call_all h _ fun t b a m => ⟨a, fun c' b' e e' => by cases e; cases e'; exact m _ rfl⟩
  | ek p => intro a; cases a <;> first | exact AllS.fail _ | exact ⟨h, nofun⟩
  | mention y => exact ⟨h.same, nofun⟩
  | hedge p => exact ⟨h.same, nofun⟩
  | derive k c =>
    simp only [boxI]; split
    · exact call_all h _ fun t b a _ => ⟨a.same, nofun⟩
    · split
      · exact ⟨h.same, nofun⟩
      · exact under_all h (by exact fun _ _ z => nomatch z) fun t b a => ⟨a.same, nofun⟩
    · split <;> exact ⟨h.same, nofun⟩
    · exact ⟨h.same, nofun⟩
  | enc cv tk i j p =>
    simp only [boxI]; split
    · exact ⟨h.same, nofun⟩
    · intro a; cases a <;> try exact AllS.fail _
      dsimp only; split
      · exact AllS.fail _
      · exact ⟨h.same, nofun⟩
  | encTo cv tk i j e =>
    simp only [boxI]; split
    · exact ⟨h.same, nofun⟩
    · exact fun _ _ => ⟨h.same, nofun⟩
  | dec p ct => intro a; dsimp only; split <;> first | exact AllS.fail _ | exact ⟨h.same, nofun⟩
  | pair a b i j cx lo hi =>
    simp only [boxI]
    refine half_all h _ _ fun t u ht => half_all ht _ _ fun t v ht => ?_
    split <;> exact ⟨ht.same, nofun⟩
  | eval k c =>
    simp only [boxI]; split
    · exact call_all h _ fun t b a _ => ⟨a, nofun⟩
    · exact send_all h cd _ (by exact fun _ _ z => nomatch z) fun t b a => ⟨a, nofun⟩
    · split
      · exact ⟨h, nofun⟩
      · next hl =>
        intro x _; dsimp only; split
        · exact AllS.fail _
        · next n => exact ⟨h.new hl rfl rfl rfl (.inr ⟨n, rfl⟩), nofun⟩
    · next n _ => exact under_all h (fun e l z => n e l z) fun t b a => ⟨a, nofun⟩
  | check k c n tag =>
    simp only [boxI]; split
    · exact call_all h _ fun t b a _ => ⟨a, nofun⟩
    · exact ⟨h, nofun⟩
  | vkey th i w l =>
    simp only [boxI]
    refine tags_all h _ _ _ _ fun _ _ a => ?_
    (try dsimp only); split
    · exact ⟨a.same, nofun⟩
    split
    · exact ⟨a.same, nofun⟩
    · exact sendAll_all a cd _ (fun x m => let ⟨_, _, z⟩ := List.mem_flatMap.1 m; secret_no z) fun _ u => ⟨u.same, nofun⟩
  | «seal» sk th i w m hs =>
    simp only [boxI]; split
    · exact exposeAll_all h _ fun _ a => call_all a _ fun _ _ b _ => ⟨b, nofun⟩
    · exact ⟨h, nofun⟩
    · exact fun _ _ => ⟨h.same, nofun⟩
    · split
      · exact tieAll_all h _ fun _ _ a => ⟨a.same, nofun⟩
      · exact exposeAll_all h _ fun _ a => ⟨a.same, nofun⟩
  | sum sk b => exact ⟨h, nofun⟩
  | tell k => exact ⟨h, nofun⟩
def At (s : ISt K) (k : Nat) (n : KN K) : Prop := s.names[k]? = some n
theorem At.aft {k n} (a : At s₀ k n) (h : Aft s₀ s) : At s k n := by
  obtain ⟨l, e⟩ := h.names
  unfold At at *
  rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a
theorem At.name {k n} (a : At s k n) : s.name k = n := by
  unfold ISt.name; rw [List.getD_eq_getElem?_getD, show s.names[k]? = some n from a]; rfl
theorem at_new (s : ISt K) (n : KN K) : At (s.push n) s.names.length n := by simp [At, ISt.push]
section
variable {cd : Codec} {nk cm : Nat} {kem real : Bool} {σ : (boxISys K cd nk cm kem real).σ}
local notation "ST" => Sys.step (boxISys K cd nk cm kem real)
theorem box_supp {q : BQ K} {r} {p : BA K × ISt K → Prop} (h : AllS p (boxI cd kem σ.1 q)) (hr : (ST σ q).Supp r) : p (r.1, r.2.1) := by
  obtain ⟨z, hz, rfl⟩ := supp_map hr
  exact all_supp h hz
theorem lift {α : Type} {p : α → Prop} {X : BP K α} (a : All p X) (b : Aft s₀ σ.1) : Hr ST (fun x u => p x ∧ Aft s₀ u.1) X σ :=
  Hr.of_all (I := fun u : (boxISys K cd nk cm kem real).σ => Aft s₀ u.1) (fun u q _ x y => (box_supp (σ := u) (boxI_all cd kem x q) y).1) a b
theorem hashP_hr (b : Aft s₀ σ.1) (c : PCall) : Hr ST (fun y u => Aft s₀ u.1 ∧ Tab u.1 c y) (hashP c) σ := by
  intro r hr
  have := box_supp (boxI_all cd kem b _) hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact ⟨this.1, this.2 c _ rfl rfl⟩
theorem draw_hr (b : Aft s₀ σ.1) (p : Party) (kd nw per sd) : Hr ST (fun k u => Aft s₀ u.1 ∧ At u.1 k (.der (.hedge p) (.draw kd nw per sd)))
    ((getH (.hedge p)).bind fun h0 => getH (.derive h0 (.draw kd nw per sd))) σ := by
  intro r hr
  have := box_supp (p := fun r => Aft s₀ r.2 ∧ ∀ k, r.1 = .h k → At r.2 k (.hedge p))
    (show AllS _ (boxI cd kem σ.1 (.hedge p)) from ⟨b.same, fun k e => by cases e; exact at_new _ _⟩) hr
  obtain ⟨a, t⟩ := r
  cases a <;> try exact fun b => b.elim
  next k =>
  intro r hr
  have e : boxI cd kem t.1 (.derive k (.draw kd nw per sd)) = t.1.give (.der (.hedge p) (.draw kd nw per sd)) := by
    simp only [boxI]; rw [(this.2 k rfl).name]
  have := box_supp (p := fun r => Aft s₀ r.2 ∧ ∀ k', r.1 = .h k' → At r.2 k' (.der (.hedge p) (.draw kd nw per sd)))
    (by rw [e]; exact ⟨this.1.same, fun k e => by cases e; exact at_new _ _⟩) hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact ⟨this.1, this.2 _ rfl⟩
theorem nonce_hr (b : Aft s₀ σ.1) {k n c} (hk : At σ.1 k (.der n c)) (e : K.EK) (l : Nat) :
    Hr ST (fun x u => Aft s₀ u.1 ∧ Non u.1 (.der n c) e l x.y) (getBig (.eval k (.nonce e l))) σ := by
  intro r hr
  have a2 : AllS (fun r : BA K × ISt K => ∀ x, r.1 = .big x → Non r.2 (.der n c) e l x.y) (boxI cd kem σ.1 (.eval k (.nonce e l))) := by
    simp only [boxI]; rw [hk.name]; dsimp only
    cases q : look σ.1.priv (.der n c, .nonce e l) with
    | some y => exact fun x z => by cases z; exact ⟨_, q, rfl⟩
    | none =>
      intro x _; (try dsimp only); split
      · exact AllS.fail _
      · exact fun y z => by cases z; exact ⟨_, by rw [look_cons, if_pos rfl], rfl⟩
  have h1 := box_supp (boxI_all cd kem b _) hr
  have h2 := box_supp a2 hr
  obtain ⟨a, t⟩ := r
  cases a <;> first | exact fun b => b.elim | exact ⟨h1.1, h2 _ rfl⟩
theorem inv_init {v : (boxISys K cd nk cm kem real).σ} (hv : (boxISys K cd nk cm kem real).init.Supp v) : Inv v.1 := by
  obtain ⟨z, _, rfl⟩ := supp_map hv
  exact ⟨fun _ _ ⟨_, m, _⟩ => (nomatch m), fun _ _ _ ⟨_, m, _⟩ => (nomatch m), fun _ _ _ _ ⟨_, m, _⟩ => (nomatch m),
    fun _ _ _ _ _ _ _ ⟨_, m, _⟩ => nomatch m⟩
end
end E2E.SK.N
