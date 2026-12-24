import Gyre.Keyed.Proof.TypedTail
/-! # Common parts of the moves that sign, draw or leave the transcript as it is -/
noncomputable section
namespace Gyre.Keyed.Typed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Keyed.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Keyed.State p π.bare} {b₀ : Book p.N π.bare}

theorem law1_bind (c : Code p π α) (k : α → Code p π β) (u) : law1 mat Γ H E g z (c >>= k) u = (law1 mat Γ H E g z c u).bind fun r => law1 mat Γ H E g z (k r.1) r.2 := lawWith_seq ..
theorem lawR_then (c : Keyed.Code p π.bare α) (k : α → Keyed.Code p π.bare β) (u) :
    lawR g z (c >>= k) u = (lawR g z c u).bind fun r => lawR g z (k r.1) r.2 := lawWith_seq ..
theorem lawR_map (k : α → β) (c : Keyed.Code p π.bare α) (u) : lawR g z (k <$> c) u = (lawR g z c u).map fun r => (k r.1, r.2) :=
  lawWith_map ..
theorem law1_closed (c : Prog Empty Nil α) (k : α → Code p π β) (u) :
    law1 mat Γ H E g z (closed c >>= k) u = (fixed (fun _ => ()) c).bind fun a => law1 mat Γ H E g z (k a) u := by
  rw [law1_bind, law1, closed_law, PMF.bind_map]; rfl
theorem lawR_closed (c : Prog Empty Nil α) (k : α → Keyed.Code p π.bare β) (u) :
    lawR g z (closed c >>= k) u = (fixed (fun _ => ()) c).bind fun a => lawR g z (k a) u := by
  rw [lawR_then, lawR, closed_law, PMF.bind_map]; rfl
theorem law1_ask (x : In p π) : law1 mat Γ H E g z (ask x) (b, r) = .pure (val g r.1 x, b, r.next mat Γ H E g x) := lawWith_call ..
theorem law2_ask (e : d.core = r.1) (x : In p π) (w) :
    law2 Γ H E g z enc₀ (own z' mat Γ H E (ask x)) d w = .pure ((val g r.1 x, { d with core := (r.next mat Γ H E g x).1 }), w) := by
  refine (lawWith_seq _ _ _ _).trans ?_
  rw [lawWith_map, e, law2_note, PMF.pure_map, PMF.pure_bind]; rfl
theorem law2_plain {mv o t' b₁} (hc : lawR g z (Keyed.drive enc₀ Γ H E mv t) b₀ = .pure ((o, t'), b₁)) :
    law2 Γ H E g z enc₀ (plain <$> move mv) d (t, b₀) = .pure ((plain o, d), t', b₁) := by
  rw [law2_map, law2_move, hc, PMF.pure_map, PMF.pure_bind]
theorem alike_bind {γ : Type} (l : PMF γ) {k : γ → PMF ((α × State p π) × Book p.N π × Rec p π)} {k'}
    (h : ∀ a, Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (k a) (k' a)) : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (l.bind k) (l.bind k') := by
  simpa using (Coupled.refl l).bind (Rel₂ := Alike mat Γ H E g z enc enc₀) (f := k) (f' := k') fun a _ e => e ▸ h a
/-- An honest party signs on both sides. -/
theorem sign_bind (F : Fine Γ z z' enc enc₀) {i m w} (hi : i ∉ p.C) {f : Option π.sig.Sig → Code p π (α × State p π)} {f' : Option π.sig.Sig → Ex p π α}
    (next : ∀ σ, Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f σ) ({ b with signed := (i, m) :: b.signed }, r))
      (law2 Γ H E g z enc₀ (f' σ) { d with book := { d.book with signed := (i, m) :: d.book.signed } } w)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (use (.sign i m) >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m)) >>= f') d w) := by
  rw [law1_bind, law1_sign hi, law2_bind, law2_sign F hi, PMF.bind_map, PMF.bind_map]
  exact alike_bind _ next
/-- The service does not sign for a corrupt party. -/
theorem unsigned_bind {i m w} (hi : i ∈ p.C) {f : Option π.sig.Sig → Code p π (α × State p π)} {f' : Option π.sig.Sig → Ex p π α}
    (next : Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f none) (b, r)) (law2 Γ H E g z enc₀ (f' none) d w)) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (use (.sign i m) >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m)) >>= f') d w) := by
  have e₁ : law1 mat Γ H E g z (use (.sign i m)) (b, r) = .pure (none, b, r) := by
    refine (lawWith_call _ _ _).trans ?_
    simp only [host1, svc, service, serveWith, hi, if_true]; exact PMF.pure_map _ _
  have e₂ : law2 Γ H E g z enc₀ (own z' mat Γ H E (use (.sign i m))) d w = .pure ((none, d), w) := by
    refine (lawWith_seq _ _ _ _).trans ?_
    simp only [service, serveWith, hi, if_true, lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_bind]; rfl
  rw [law1_bind, e₁, law2_bind, e₂, PMF.pure_bind, PMF.pure_bind]
  exact next
theorem next_of {x : Node p π} {a} (e : ev mat Γ H E g z b (hash x) r = (a, r')) : a = g.2 (.hash x) ∧ r' = r.next mat Γ H E g (.hash x) :=
  ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
/-- Both sides hash one node. -/
theorem hash_bind (F : Fine Γ z z' enc enc₀) (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (x : Node p π) {f : Digest → Code p π (α × State p π)} {f' : Digest → Ex p π α}
    (next : ∀ a r' d', Logged r' x a → Later r r' → Rel mat Γ H E g z enc enc₀ s (b, r') d' t b₀ → d'.faces = d.faces →
      Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (f a) (b, r')) (law2 Γ H E g z enc₀ (f' a) d' (t, b₀))) :
    Coupled (Alike mat Γ H E g z enc enc₀) 1 0 (law1 mat Γ H E g z (hash x >>= f) (b, r)) (law2 Γ H E g z enc₀ (own z' mat Γ H E (hash x) >>= f') d (t, b₀)) :=
  public_bind F h (calm_hash x) fun a r' d' e nb L h' q => by
    obtain ⟨rfl, rfl⟩ := next_of e
    exact next _ _ d' (hash_logged F h.good x nb) L h' q
theorem Rel.put (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {n x y f} (hf : d.faces[n]? = some f) (T : Twins g s.approved r n x y f)
    (q : shareOf t y = some x.s1) : Rel mat Γ H E g z enc enc₀ { s with procs := s.procs.set n x } (b, r) d { t with procs := t.procs.set n y } b₀ := by
  have := h.set T q
  rwa [set_same hf] at this
theorem label_get {c : Core p π} {e a} (h : c.label e = some a) : c.get e = some (.label a) := by
  unfold Core.label at h
  rcases hc : c.get e with _ | m <;> rw [hc] at h
  · cases h
  · cases m <;> cases h; rfl
theorem claim_get {c : Core p π} {e a y} : c.claim a e = some y ↔ c.get e = some (.claim a y) := by
  unfold Core.claim
  rcases c.get e with _ | m
  · simp
  · cases m <;> simp [and_comm]
theorem stored_eq (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {name l} (hl : r.1.label name = some l) (i) :
    t.stored i l = (s.stored i name).map (·.s1) := by
  have := h.disk
  unfold Keyed.State.stored State.stored
  generalize s.disk = u, t.disk = u₀ at this
  induction this with
  | nil => simp
  | @cons a a₀ _ _ k _ ih =>
    have e : a.name = name ↔ a₀.2.1 = l := ⟨fun e => by rw [e, hl] at k; exact (Option.some.inj k.2.1).symm,
      fun e => h.good.wf.inj _ _ (.label l) trivial (e ▸ label_get k.2.1) (label_get hl)⟩
    by_cases c : a.party = i ∧ a.name = name
    · have c₀ : a₀.1 = i ∧ a₀.2.1 = l := ⟨k.1.trans c.1, e.1 c.2⟩
      simp [c, c₀, k.2.2.2.2]
    · have c₀ : ¬ (a₀.1 = i ∧ a₀.2.1 = l) := fun x => c ⟨k.1.symm.trans x.1, e.2 x.2⟩
      simpa only [List.find?_cons, c, c₀, decide_false] using ih
/-- A stored share has a label with its key. -/
theorem stored_label (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {i name k} (hk : s.stored i name = some k) :
    ∃ l, r.1.label name = some l ∧ l.rho = k.rho ∧ l.t = k.t := by
  have hn : k.name = name := by have := List.find?_some hk; exact (of_decide_eq_true this).2
  have hm := List.mem_of_find?_eq_some hk
  have := h.disk
  generalize s.disk = u, t.disk = u₀ at this hm
  induction this with
  | nil => cases hm
  | cons e _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, hn ▸ e.2.1, e.2.2.1, e.2.2.2.1⟩
    · exact ih hm
theorem names_stored (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (i name) :
    (d.names.find? fun k => k.1 = i ∧ k.2.1 = name).map (·.2.2) = (s.stored i name).map fun k => (k.rho, k.t) := by
  rw [h.desk.2.2, List.find?_map, Option.map_map]; rfl
theorem ev_foldlM {γ : Type} {k : α → γ → Code p π α} {k₀ : α → γ → Keyed.Code p π.bare α}
    (h : ∀ a i, ev mat Γ H E g z b (k a i) r = (evR g z b₀ (k₀ a i), r)) (l : List γ) (a : α) :
    ev mat Γ H E g z b (l.foldlM k a) r = (evR g z b₀ (l.foldlM k₀ a), r) := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, List.foldlM_cons, ev_bind, evR_bind, h, ih]
theorem ev_mapM {γ : Type} {k : γ → Code p π α} {k₀ : γ → Keyed.Code p π.bare α} (l : List γ)
    (h : ∀ i ∈ l, ev mat Γ H E g z b (k i) r = (evR g z b₀ (k₀ i), r)) :
    ev mat Γ H E g z b (l.mapM k) r = (evR g z b₀ (l.mapM k₀), r) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons, ev_bind, evR_bind, h i List.mem_cons_self, ev_bind, evR_bind,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]; rfl
theorem calm_part {o} (x : Proc p π) (sid e G n a) : Calm o (part x sid e G n a) := by
  refine Calm.foldlM (fun a i => ?_) _ _
  exact Calm.bind calm_ask fun _ => Calm.bind calm_ask fun _ => Calm.bind calm_ask fun _ => Calm.pure _
theorem calm_partR {o} (x : Keyed.Proc p π.bare) (sid V G n a) : Calm o (Keyed.part x sid V G n a) := by
  refine Calm.foldlM (fun a i => ?_) _ _
  exact Calm.bind (calm_askR _) fun _ => Calm.bind (calm_askR _) fun _ => Calm.bind (calm_askR _) fun _ => Calm.pure _
theorem ev_part {ap n x y f sid e a W G} (T : Twins g ap r n x y f) (hb : r.1.batch sid = some a) (he : r.1.get e = some (.group a W G))
    (k u) : ev mat Γ H E g z b (part x sid e G k u) r = (evR g z b₀ (Keyed.part y a W G k u), r) := by
  have h₁ (k i l) : ev mat Γ H E g z b (ask (.half k sid i l)) r = (g.1 (.half k a i l), r) := by rw [ev_quiet, val_half hb]
  have h₂ (κ i l) : ev mat Γ H E g z b (ask (.pad κ sid i l e k)) r = (g.1 (.pad κ a W G k i l), r) := by rw [ev_quiet, val_pad hb he]
  unfold part Keyed.part
  dsimp only
  rw [← T.party, ← T.same.2.1, ← T.same.2.2.2.2.2.1]
  refine ev_foldlM (fun u i => ?_) _ _
  rw [ev_bind, h₁, ev_bind, h₁, ev_bind, h₂]; rfl
theorem law1_masked {sid a} (hb : r.1.batch sid = some a) (o e i l κ k) :
    law1 mat Γ H E g z (masked o e sid i l κ k) (b, r) = .pure (k + g.1 (.mask o e.2 e.1 a i l κ), b, r) := by
  have e₁ : ev mat Γ H E g z b (ask (.mask o e.2 e.1 sid i l κ)) r = (g.1 (.mask o e.2 e.1 a i l κ), r) :=
    (ev_quiet b).trans (congrArg (·, r) (val_mask hb ..))
  have e₂ : ev mat Γ H E g z b (masked o e sid i l κ k) r = (k + g.1 (.mask o e.2 e.1 a i l κ), r) :=
    (ev_map b _ _ r).trans (congrArg (fun u : Key × Rec p π => (k + u.1, u.2)) e₁)
  exact (law1_calm (o := false) (c := masked o e sid i l κ k) (.map _ calm_ask) b r).trans (by rw [e₂])
theorem lawR_masked (o e a i l κ k) :
    lawR g z (Keyed.masked o e a i l κ k) b₀ = .pure (k + g.1 (.mask o e.2 e.1 a i l κ), b₀) :=
  lawR_calm (o := false) (c := Keyed.masked o e a i l κ k) (.map _ (calm_askR _)) b₀
end Gyre.Keyed.Typed
