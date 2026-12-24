import MoulinHelped.Proof.Fast.CallShutPads
open MoulinMajority MoulinHelped.Fast MoulinHelped.Linking MoulinHelped.Linking.Mch
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Cells
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.Byte
open Moulin.Engine (nth)
variable {G : Setup} {g : Fix'} {k : Kit G} {σ σ' : Mach G}

theorem at_bare (x : StepCall G) (σ : Low' G) : At g (fun r => r.2.2 = σ.2 ∧ Keep.Moves g x σ.1 r.1 r.2.1) ((bare x).serve (Linking.low k) σ) := by
  rw [bare, serve_one]; exact low_bare k g x σ
theorem of_step {x : Vault G} {y} (h : Step k g x σ y σ') {P : x.Reply × Low' G → Prop}
    (u : At g P ((x.answer false).serve (Linking.low k) σ.1)) : P (y, σ'.1) :=
  at_map (g := g) (U := fun r : x.Reply × Mach G => P (r.1, r.2.1)) u _ h.1
theorem of_sec {x : SecretCall G} {free y} (h : Step k g (.sec x free) σ y σ') (P : x.Reply → HiddenStore G → Prop)
    (u : At (onCells g) (fun r => P r.1 r.2) (Linking.plain k (sh σ) x)) : P y (sh σ') := (of_step h (low_at u)).2
theorem watch_of {x : Vault G} {y} (h : Step k g x σ y σ') : σ'.2 = σ.2.note σ.1.1 σ.1.2.1 x y :=
  at_map (g := g) (U := fun r : x.Reply × Mach G => r.2.2 = σ.2.note σ.1.1 σ.1.2.1 x r.1) (at_any fun _ => rfl) _ h.1
theorem at_step (L : Lawful g) (l : Link G) (r p) {e} (he : l.runBelow = .inl e) (σ : Low' G) (C : Clean σ.2.1) :
    At g (fun o => Up g σ.2.1 o.2.2.1 ∧ ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) σ.1 o.1 o.2.1 ∧
      (l.task.Ok → 1 ≤ l.n → Armed σ.2.1 l → (l.n = 1 → Arcs g o.2.2.1 l named) ∧ (l.n = 2 → Diths g o.2.2.1 l d)))
      (((Vault.step l r p).answer false).serve (Linking.low k) σ) := by
  simp only [Vault.answer, he, Sum.elim_inl]
  generalize hO : ((l.task.partyList ++ l.task.receiverList).erase l.party).filter _ = other
  have arcs := along_mapM (g := g) (k := k) (s₀ := σ.2.1) up_order other (fun j _ => along_seq up_order (f := fun x y => (j, x, y))
    (along_arc L l j l.party j) (along_arc L l j j l.party) fun _ _ _ u e a b => arced_later (e a b) u.later)
    fun _ _ _ _ u ⟨a, b, e, e1, e2⟩ => ⟨a, b, e, fun x y => arced_later (e1 x y) u.later, fun x y => arced_later (e2 x y) u.later⟩
  rw [serve_bind']
  refine at_bind (arcs σ (.refl C)) fun ⟨named, σ₁⟩ ⟨z₁, u₁, a₁⟩ => ?_
  have diths : Along g σ.2.1 k (Up g) (l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow))
      fun d s => l.n = 2 → (∀ c ∈ l.seeds, c < σ.2.1.names.length) → Diths g s l (d.getD · 0) := by
    refine (along_mapM up_order (Q := fun y d s => y.1 < σ.2.1.names.length → ∃ u : Fin 8 → Stream, d = ditherOf l.task.roundingRow (nth u) ∧
      ∀ j : Fin 8, Stands g s y.1 "dither" (l.dither y.2 ++ [le 2 j]) (u j)) _ (fun y _ => along_sec fun s u =>
        (at_dith (k := k) L u.clean _ _ _).mono fun _ e => ⟨e.1, fun c => e.2 (c.trans_le u.later.names.length_le)⟩)
      fun _ _ _ _ u e c => (e c).imp fun _ e => ⟨e.1, fun j => u.later.stands _ _ _ _ (e.2 j)⟩).mono fun out s all _ b c hc => ?_
    have := at_index all (n := c) (by simpa using hc) 0
    rw [List.getElem_zipIdx, zero_add] at this
    rw [List.getD_eq_getElem l.seeds _ hc]
    exact this (b _ (List.getElem_mem _))
  have none' (h : l.n ≠ 2) : Along g σ.2.1 k (Up g) (pure [] : Low G (List Pair))
      fun d s => l.n = 2 → (∀ c ∈ l.seeds, c < σ.2.1.names.length) → Diths g s l (d.getD · 0) :=
    along_pure up_order fun _ e => (h e).elim
  have wide : Along g σ.2.1 k (Up g) (safely .wideMask) fun _ _ => True := along_any L fun _ _ e => by cases e
  have zero : Along g σ.2.1 k (Up g) (pure 0 : Low G Vals) fun _ _ => True := along_pure up_order fun _ => trivial
  have tail {d v} (σ₃ : Low' G) (z₃ : σ₃.1 = σ.1) (u₃ : Up g σ₁.2.1 σ₃.2.1)
      (a₃ : l.n = 2 → (∀ c ∈ l.seeds, c < σ.2.1.names.length) → Diths g σ₃.2.1 l d) :
      At g (fun o => Up g σ.2.1 o.2.2.1 ∧ ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) σ.1 o.1 o.2.1 ∧
        (l.task.Ok → 1 ≤ l.n → Armed σ.2.1 l → (l.n = 1 → Arcs g o.2.2.1 l named) ∧ (l.n = 2 → Diths g o.2.2.1 l d)))
        ((bare (.reply e r { p with named := (named.lookup ·) } d v)).serve (Linking.low k) σ₃) := (at_bare _ σ₃).mono fun o h => by
    rw [show o.2.2.1 = σ₃.2.1 from congrArg (·.1) h.1]
    refine ⟨u₁.trans u₃, _, _, _, z₃ ▸ h.2, fun ok one arm => ⟨fun n1 j hj => ?_, fun n2 => a₃ n2 arm.1⟩⟩
    have mo : j ∈ other := hO ▸ List.mem_filter.2 ⟨Keep.partners_sub ok hj, by simp [n1]⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem mo
    obtain ⟨x, y, e', -⟩ := at_index a₁ hn (l.party, 0)
    have lt : n < named.length := a₁.length_eq ▸ hn
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (lookup_some (l := named) (e' ▸ List.getD_eq_getElem named _ lt ▸ List.getElem_mem lt))
    obtain ⟨n', hn', e₂⟩ := List.getElem_of_mem (lookup_mem ha)
    obtain ⟨x', y', e₃, h1, h2⟩ := at_index a₁ (a₁.length_eq ▸ hn') (l.party, 0)
    rw [List.getD_eq_getElem named _ hn', e₂] at e₃
    obtain ⟨e₄, rfl⟩ := Prod.mk.inj e₃
    rw [← e₄] at h1 h2
    have b := (arm.2 one).1 _ hj
    exact ⟨_, ha, arced_later (h1 hj b) u₃.later, arced_later (h2 hj b) u₃.later⟩
  have go {q : Low G (List Pair)} {q' : Low G Vals} (h : Along g σ.2.1 k (Up g) q fun d s =>
      l.n = 2 → (∀ c ∈ l.seeds, c < σ.2.1.names.length) → Diths g s l (d.getD · 0)) (h' : Along g σ.2.1 k (Up g) q' fun _ _ => True) :
      At g (fun o => Up g σ.2.1 o.2.2.1 ∧ ∃ named d v, Keep.Moves g (.reply e r { p with named := named } d v) σ.1 o.1 o.2.1 ∧
        (l.task.Ok → 1 ≤ l.n → Armed σ.2.1 l → (l.n = 1 → Arcs g o.2.2.1 l named) ∧ (l.n = 2 → Diths g o.2.2.1 l d)))
        ((q >>= fun d => q' >>= fun v => bare (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) v)).serve (Linking.low k) σ₁) := by
    rw [serve_bind']
    refine at_bind (h σ₁ u₁) fun x e₂ => ?_
    rw [serve_bind']
    refine at_bind (h' x.2 (u₁.trans e₂.2.1)) fun y e₃ => ?_
    exact tail (d := (x.1.getD · 0)) (v := y.1) y.2 (e₃.1.trans (e₂.1.trans z₁)) (e₂.2.1.trans e₃.2.1) fun a b c hc =>
      (e₂.2.2 a b c hc).imp fun _ e => ⟨e.1, fun j => e₃.2.1.later.stands _ _ _ _ (e.2 j)⟩
  by_cases h2 : l.n = 2
  · rw [if_pos (show l.n = 2 ∧ ¬ false = true from ⟨h2, nofun⟩)]
    split_ifs <;> first | exact go diths wide | exact go diths zero
  · rw [if_neg (show ¬ (l.n = 2 ∧ ¬ false = true) from fun e => h2 e.1)]
    split_ifs <;> first | exact go (none' h2) wide | exact go (none' h2) zero
theorem at_stop (l : Link G) (σ : Low' G) (C : Clean σ.2.1) : At g (fun o => Wider σ.2.1 o.2.2.1 ∧ ∀ e, l.runBelow = .inl e → 1 ≤ l.n → Armed σ.2.1 l →
    ∃ said, Keep.Moves g (.move (.abort e)) σ.1 said o.2.1 ∧ (said matches .disclosed .. → ∃ x x', List.Forall₂ (Shows o.2.2.1) l.seeds x ∧
      List.Forall₂ (fun j => Shows o.2.2.1 (l.runs j)) (l.task.partners l.party) x' ∧ o.1 = some (x ++ x').flatten))
    (((Vault.abort l).answer false).serve (Linking.low k) σ) := by
  simp only [Vault.answer]
  rcases he : l.runBelow with e | e
  swap
  · exact at_pure ⟨.refl C, nofun⟩
  dsimp only
  rw [serve_bind']
  refine at_bind (at_bare _ σ) fun ⟨said, σ₁⟩ h => ?_
  have s₁ : σ₁.2.1 = σ.2.1 := congrArg (·.1) h.1
  split
  · rename_i keys d hs
    refine (along_seq (g := g) (k := k) (s₀ := σ.2.1) wider_order (f := fun x y => some (x ++ y))
      (along_shows (List.range l.seeds.length) (l.seeds.getD · 0) _) (along_shows (l.task.partners l.party) l.runs _)
      (fun _ _ _ u e b => (e b).imp fun _ e => ⟨e.1.imp fun _ _ => u.shows, e.2⟩) σ₁ (by rw [s₁]; exact .refl C)).mono
      fun o ⟨z, w, a, b, e, h1, h2⟩ => ⟨s₁ ▸ w, fun e' he' one arm => ⟨.disclosed keys d, ?_, fun _ => ?_⟩⟩
    · cases he'; exact z ▸ hs ▸ h.2
    · obtain ⟨x, hx, rfl⟩ := h1 fun c m => arm.1 _ (by rw [List.getD_eq_getElem _ _ (List.mem_range.1 m)]; exact List.getElem_mem _)
      obtain ⟨x', hx', rfl⟩ := h2 (arm.2 one).1
      refine ⟨x, x', ?_, hx', e.trans (by rw [List.flatten_append])⟩
      have : l.seeds = (List.range l.seeds.length).map (l.seeds.getD · 0) :=
        List.ext_getElem (by simp) fun n h₁ _ => by simp [h₁]
      rw [this, List.forall₂_map_left_iff]; exact hx
  · rename_i no
    exact at_pure ⟨by rw [s₁]; exact .refl C, fun e' he' _ _ => ⟨said, by cases he'; exact h.2, fun m => by cases said <;> first | exact (no _ _ rfl).elim | cases m⟩⟩
theorem _root_.MoulinHelped.ByteBlame.Road.shutStep : ShutStep := fun G k g _ L x σ y σ' h C => by
  have up (u : Up g (sh σ) (sh σ')) := And.intro u.clean u.later
  have same (z : StepCall G) : At g (fun r => Up g σ.1.2.1 r.2.2.1) ((bare z).serve (Linking.low k) σ.1) :=
    (at_bare z σ.1).mono fun r e => by rw [show r.2.2.1 = σ.1.2.1 from congrArg (·.1) e.1]; exact .refl C
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  · exact up (of_step h (same (.move (.online (.ora z)))))
  · exact up (of_step h (P := fun r => Up g σ.1.2.1 r.2.2.1) (Mch.serve_map .. ▸ at_map (same _)))
  · exact up (of_step h (P := fun r => Up g σ.1.2.1 r.2.2.1) (Mch.serve_map .. ▸ at_map (same _)))
  · exact up (of_step h (same (.move (.start j t))))
  · exact up (of_step h (same (.move (.online (.sign c ts msg)))))
  · rcases he : l.runBelow with e | e
    · exact up (of_step h (at_step L l r p he σ.1 C)).1
    · refine up (of_step h (P := fun r => Up g σ.1.2.1 r.2.2.1) ?_)
      simp only [Vault.answer, he, Sum.elim_inr]
      split
      · rw [serve_bind']
        refine at_bind (CallWalk.along_pads L l false σ.1 (.refl C)) fun x e' => ?_
        exact (at_bare (g := g) (k := k) (.fastNext e r (x.1 + l.extra)) x.2).mono fun o e'' => by rw [show o.2.2.1 = x.2.2.1 from congrArg (·.1) e''.1]; exact e'.2.1
      · exact same (.next e r p)
  · exact (of_step h (at_stop l σ.1 C)).1.later C h.2.1
  · exact (of_step h (along_shows _ _ _ σ.1 (.refl C))).2.1.later C h.2.1
  · exact up (of_step h (along_any L (fun _ _ e => by subst e; cases free) σ.1 (.refl C))).2.1
  · refine up (of_step h (P := fun r => Up g σ.1.2.1 r.2.2.1) ?_)
    simp only [Vault.answer]
    rw [serve_bind']
    refine at_bind (CallWalk.along_pads L l false σ.1 (.refl C)) fun x e' => ?_
    exact (at_bare (g := g) (k := k) (.fastSign c ts msg x.1) x.2).mono fun o e'' => by rw [show o.2.2.1 = x.2.2.1 from congrArg (·.1) e''.1]; exact e'.2.1
  · exact up (of_step h (same (.move (.online (.peek c r)))))
  · exact up (of_step h (CallWalk.along_repad L l false σ.1 (.refl C))).2.1
theorem _root_.MoulinHelped.ByteBlame.Road.vaulted : Vaulted := fun G k g _ L x σ y σ' h C => by
  have got {L : List (ℕ ⊕ Bytes)} {n c : ℕ} (e : L[n]? = some (.inl c)) : L.getD n (.inr []) = .inl c := by
    rw [List.getD_eq_getElem?_getD, e]; rfl
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l <;> try trivial
  · obtain ⟨a, b⟩ := of_step h (at_bare (.move (.online (.ora z))) σ.1)
    unfold Keep.Moves at b; rw [bare_ora] at b
    have := (PMF.mem_support_pure_iff _ _).1 b
    exact ⟨Prod.ext (Prod.ext (congrArg (·.2) this) a) ((watch_of h).trans (by simp [Watch.note, Watch.Places, Watch.Steps, shortOf])), congrArg (·.1) this⟩
  · intro e he ok _ one arm
    obtain ⟨-, named, d, v, a, b⟩ := of_step h (at_step L l r p he σ.1 C)
    exact ⟨named, d, v, a, b ok one arm⟩
  · exact (of_step h (at_stop l σ.1 C)).2
  · exact fun b => (of_step h (along_shows _ _ _ σ.1 (.refl C))).2.2 fun c m => b c ((Finset.mem_sort _).1 m)
  rcases x with f | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨n, x⟩ | ⟨n, x, τ⟩ | ⟨n, key, x⟩ | _ | _ | _ | _ | _ <;> try trivial
  · have : At g (fun r => r.2 = σ.1 ∧ r.1 = Hop.eval (onCells g) ((sh σ).ask f)) (((Vault.sec (.ask f) free).answer false).serve (Linking.low k) σ.1) := by
      show At _ _ ((safely (.ask f)).serve _ _)
      rw [safely, serve_one]
      exact at_map (at_cell g (at_map (at_map (at_eval (noDraw_ask f) ⟨rfl, rfl⟩))))
    obtain ⟨a, b⟩ := of_step h this
    exact ⟨Prod.ext a ((watch_of h).trans (by simp [Watch.note, Watch.Places, Watch.Steps, shortOf])), b⟩
  · refine of_sec h (fun (r : Bytes) s => r.length = 32 ∧ ∀ c, (sh σ).pairs[n]? = some (.inl c) → (c, encode x) ∈ s.tagged ∧
      r = tagOf g (.inl c) x) (at_map (at_eval (noDraw_prfAt ..) ⟨read_length .., fun c e => ?_⟩))
    rw [got e]
    exact ⟨by simp, rfl⟩
  · refine of_sec h (fun (r : Bool) _ => ∀ c, (sh σ).pairs[n]? = some (.inl c) → (c, encode x) ∈ (sh σ).tagged →
      τ = tagOf g (.inl c) x → r = true) ?_
    show At _ _ (if _ then _ else _)
    split_ifs with u
    · obtain ⟨c', e', no⟩ := u
      exact at_pure fun c e m _ => (no (by cases e'.symm.trans (got e); exact m)).elim
    · refine at_map (at_eval (noDraw_prfAt ..) fun c e _ t => decide_eq_true ?_)
      rw [got e]; exact t
  · refine fun hn => of_sec h (fun (r : Bytes) s => Briefed g s n (if key then "key" else "seed") x r)
      (at_map (at_eval (noDraw_gAt ..) ⟨_, ⟨_, getD_of hn, rfl, fun _ _ => ?_⟩, rfl⟩))
    cases key <;> simp
end MoulinHelped.ByteBlame.Road.Cells
