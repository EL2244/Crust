import Refine.MoulinMajorityFull.Proof.CoordinatorBase
open MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Again
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : MoulinMajority.Setup} {α β γ ι : Type} {X : Tables} {log : List Point}

inductive Leads (X : Tables) (P : List Point → α → Prop) : List Point → Orc α → Prop
  | clash {log p} : Clash X log → Leads X P log p
  | ret {log a} : P log a → Leads X P log (.ret a)
  | ask {log z k} : Leads X P (z :: log) (k (Point.at X z)) → Leads X P log (.ask z k)
  | draw {log : List Point} {γ : Type} {d : PMF γ} {k : γ → Orc α} : Leads X P log (k d.support_nonempty.some) → Leads X P log (.draw d k)
theorem Leads.bind {P : List Point → α → Prop} {Q : List Point → β → Prop} {p : Orc α} {f : α → Orc β} (h : Leads X P log p)
    (u : ∀ l a, log <:+ l → P l a → Leads X Q l (f a)) : Leads X Q log (p.bind f) := by
  induction h with
  | clash h => exact .clash h
  | ret h => exact u _ _ List.suffix_rfl h
  | ask _ ih => exact .ask (ih fun l a s => u l a ((List.suffix_cons _ _).trans s))
  | draw _ ih => exact .draw (ih u)
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Runs.leads {P : List Point → α → Prop} {p : Orc α} {l a} (h : Runs X p l a) (u : P (l ++ log) a) : Leads X P log p := by
  induction h generalizing log with
  | ret a => exact .ret u
  | ask _ ih => rw [List.append_assoc] at u; exact .ask (ih u)
  | draw _ ih => exact .draw (ih u)
def Lead (X : Tables) (log : List Point) (p : Mo α) (P : List Point → α → Prop) : Prop :=
  Leads X (fun l c => ∃ a, c = some a ∧ P l a) log p.run
variable {P : List Point → α → Prop} {Q : List Point → β → Prop}
theorem lead_clash {p : Mo α} (h : Clash X log) : Lead X log p P := .clash h
theorem lead_pure {a} (h : P log a) : Lead X log (pure a) P := .ret ⟨a, rfl, h⟩
theorem Lead.bind {p : Mo α} {f : α → Mo β} (h : Lead X log p P) (u : ∀ l a, log <:+ l → P l a → Lead X l (f a) Q) :
    Lead X log (p >>= f) Q := Leads.bind h (by rintro l _ s ⟨a, rfl, h⟩; exact u l a s h)
theorem Lead.map {p : Mo α} {f : α → β} (h : Lead X log p fun l a => Q l (f a)) : Lead X log (f <$> p) Q :=
  Leads.bind h (by rintro l _ s ⟨a, rfl, h⟩; exact .ret ⟨_, rfl, h⟩)
theorem Lead.mono {p : Mo α} {P' : List Point → α → Prop} (h : Lead X log p P) (u : ∀ l a, log <:+ l → P l a → P' l a) :
    Lead X log p P' := by
  simpa using h.bind (f := pure) fun l a s h => lead_pure (u l a s h)
theorem lead_compute {p : Prg α} {a} (h : Computes X p a) (u : P (asked X p.run (taped []) ++ log) a) : Lead X log (compute p) P :=
  (runs_compute h).leads ⟨a, rfl, u⟩
theorem lead_onTape {p : Prg α} {tape} {P : List Point → _ → Prop} (u : P (asked X p.run (taped tape) ++ log) (exec X p.run (taped tape))) :
    Lead X log (onTape p tape) P := (runs_onTape p tape).leads ⟨_, rfl, u⟩
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Trk.lead {p : Mo γ} {f : γ → Host G α} {q : Coordinator G β} {R} (h : Lead X log p fun l c => Trk X l (f c) q R) :
    Trk X log (ofModel p >>= f) q R := fun s => by
  rw [ofModel_bind]
  unfold Lead at h
  generalize p.run = o at h
  induction h with
  | clash h => exact .halts h
  | ret h => obtain ⟨a, rfl, h⟩ := h; exact h s
  | @ask _ z _ _ ih => cases z with
    | inl z => exact .ora ih
    | inr f => exact .fn ih
  | draw _ ih => exact ih
theorem lead_filterM {f : ι → Mo Bool} {v : ι → Bool} {I : ι → List Point → Prop} (mono : ∀ i l l', l <:+ l' → I i l → I i l') :
    ∀ (L : List ι) log, (∀ i ∈ L, ∀ l, Lead X l (f i) fun l' b => b = v i ∧ I i l') →
      Lead X log (L.filterM f) fun l' r => r = L.filter v ∧ ∀ i ∈ L, I i l' := by
  suffices ∀ (L acc : List ι) log, (∀ i ∈ L, ∀ l, Lead X l (f i) fun l' b => b = v i ∧ I i l') →
      Lead X log (List.filterAuxM f L acc) fun l' r => r = (L.filter v).reverse ++ acc ∧ ∀ i ∈ L, I i l' by
    intro L log h
    rw [List.filterM]
    exact (this L [] log h).bind fun l a _ e => lead_pure ⟨by simp [e.1], e.2⟩
  intro L
  induction L with
  | nil => exact fun _ _ _ => lead_pure ⟨rfl, nofun⟩
  | cons i L ih =>
    intro acc log h
    refine (h i (by simp) log).bind fun l b _ ⟨e, hi⟩ => (ih _ l fun j hj => h j (by simp [hj])).mono fun l' r s ⟨e', u⟩ => ⟨?_, ?_⟩
    · subst e; rw [e', List.filter_cons]; cases v i <;> simp
    · exact List.forall_mem_cons.2 ⟨mono _ _ _ s hi, u⟩

theorem computes_mapM {f : ι → Prg α} {v : ι → α} : ∀ L : List ι, (∀ i ∈ L, Computes X (f i) (v i)) → Computes X (L.mapM f) (L.map v)
  | [], _ => by rw [List.mapM_nil]; exact computes_pure _
  | i :: L, h => by
    rw [List.mapM_cons]
    exact (h i (by simp)).bind ((computes_mapM L fun j hj => h j (by simp [hj])).bind (computes_pure _))
theorem computes_each : ∀ (n : ℕ) (f : Fin n → Prg α) (v : Fin n → α), (∀ i, Computes X (f i) (v i)) → Computes X (each n f) v
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; exact computes_pure _
  | n + 1, f, v, h => by
    rw [← Fin.cons_self_tail v]
    exact (h 0).bind ((computes_each n _ _ fun i => h i.succ).bind (computes_pure _))
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Computes.seq {p : Prg (α → β)} {q : Prg α} {f a} (h : Computes X p f) (u : Computes X q a) : Computes X (p <*> q) (f a) := by
  rw [seq_eq_bind_map]; exact h.bind (u.map f)
theorem computes_g (w y) : Computes X (gAt w y) (X.gOf w y) := computes_fn _
theorem computes_prf (key w y) : Computes X (prfAt key w y) (X.prfOf key w y) := computes_fn _
theorem computes_hash (w y) : Computes X (hashAt w y) (X.hashed w y) := (computes_fn _).map _
theorem evals_mapM {f : ι → Coordinator G α} {v : ι → α} : ∀ L : List ι, (∀ i ∈ L, Evals X (f i) (v i)) → Evals X (L.mapM f) (L.map v)
  | [], _ => by rw [List.mapM_nil]; exact evals_pure _
  | i :: L, h => by
    rw [List.mapM_cons]
    exact (h i (by simp)).bind ((evals_mapM L fun j hj => h j (by simp [hj])).bind (evals_pure _))
theorem evals_each : ∀ (n : ℕ) (f : Fin n → Coordinator G α) (v : Fin n → α), (∀ i, Evals X (f i) (v i)) → Evals X (each n f) v
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; exact evals_pure _
  | n + 1, f, v, h => by
    rw [← Fin.cons_self_tail v]
    exact (h 0).bind ((evals_each n _ _ fun i => h i.succ).bind (evals_pure _))
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Evals.seq {p : Coordinator G (α → β)} {q : Coordinator G α} {f a} (h : Evals X p f) (u : Evals X q a) : Evals X (p <*> q) (f a) := by
  rw [seq_eq_bind_map]; exact h.bind (u.map f)
theorem evals_anyM {f : ι → Coordinator G Bool} {v : ι → Bool} : ∀ L : List ι, (∀ i ∈ L, Evals X (f i) (v i)) → Evals X (L.anyM f) (L.any v)
  | [], _ => evals_pure _
  | i :: L, h => by
    rw [List.anyM, List.any_cons]
    refine (h i (by simp)).bind ?_
    cases v i
    · exact evals_anyM L fun j hj => h j (by simp [hj])
    · exact evals_pure _
theorem evals_filterM {f : ι → Coordinator G Bool} {v : ι → Bool} (L : List ι) (h : ∀ i ∈ L, Evals X (f i) (v i)) :
    Evals X (L.filterM f) (L.filter v) := by
  suffices ∀ (L acc : List ι), (∀ i ∈ L, Evals X (f i) (v i)) → Evals X (List.filterAuxM f L acc) ((L.filter v).reverse ++ acc) by
    rw [List.filterM]
    exact (this L [] h).bind (by simpa using evals_pure _)
  intro L
  induction L with
  | nil => exact fun _ _ => evals_pure _
  | cons i L ih =>
    intro acc h
    refine (h i (by simp)).bind ?_
    have := ih (cond (v i) (i :: acc) acc) fun j hj => h j (by simp [hj])
    rw [List.filter_cons]; revert this; cases v i <;> simp
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Ends.unique {p : Play G α} {a b} (h : Ends X p a) (h' : Ends X p b) : a = b := by
  induction h with
  | ret a => cases h'; rfl
  | ora _ ih => cases h' with | ora h' => exact ih h'
  | fn _ ih => cases h' with | fn h' => exact ih h'
theorem _root_.Refine.MoulinMajorityFull.Coordinator.Evals.unique {p : Coordinator G α} {a b} (h : Evals X p a) (h' : Evals X p b) : a = b :=
  congrArg Prod.fst ((h ([], ∅)).unique (h' _))

end Refine.MoulinMajorityFull.Coordinator.Again
