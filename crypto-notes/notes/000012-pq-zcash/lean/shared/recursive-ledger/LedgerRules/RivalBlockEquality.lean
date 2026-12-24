import LedgerRules.ReducedRowsMatch
/-! Which blocks with a common parent are equal is read off L0. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
def bss (z : LEv) : Option (Nat × List Stamp) := match (flat z).head? with | some (.block _ p _ ss) => some (p, ss) | _ => none
def nmF (f : Form) : List AllowedLeakage.Nm := .fresh f.e :: tags f
abbrev CS := Nat × Nat × List (List AllowedLeakage.Nm)
def cstep (l : List CS) (z : LEv) : List CS := match bss z with
  | some (p, ss) => let u := (l.getD p default).1; let L := (ss.map (·.forms.flatMap nmF)).filter (· != [])
    l ++ [(((l.tail.find? fun n => n.2.1 = u && n.2.2.length = L.length && (n.2.2.zip L).all fun x => sameSet x.1 x.2).map (·.1)).getD l.length, u, L)]
  | none => l
/-- a forged block (parent, verdict) is taken to have no twin -/
def cstep2 (l : List CS) : Option (Nat × Bool) × LEv → List CS
  | (some (p, ok), _) => if ok then l ++ [(l.length, (l.getD p default).1, [[.fresh l.length]])] else l | (none, z) => cstep l z
def bF (T : List LEv) : List Form := T.flatMap fun z => ((bss z).map fun y => y.2.flatMap (·.forms)).getD []
/-- mined bodies are whole, and a change word names plan and fee -/
def NamB (F : List Form) : Prop := ∀ f ∈ F, f.skip = [] ∧ Full f.p ∧ ∀ h ∈ F, (f.chg.id = h.chg.id ↔ f.p.f = h.p.f ∧ f.fee = h.fee) ∧ ∀ a ∈ h.p.acts, n0 a h.e ≠ .cm f.chg.id
def PW (F : List Form) (x : AllowedLeakage.Nm) : Prop := ∃ f ∈ F, ∃ a ∈ f.p.acts, x = n0 a f.e ∨ x = n1 a f.e
def rho (π : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) (F F' : List Form) (x y : AllowedLeakage.Nm) : Prop := (∃ e, x = .fresh e ∧ y = .fresh e) ∨ (π x y ∧ PW F x ∧ PW F' y) ∨
  ∃ f ∈ F, ∃ f' ∈ F', π (.feW f.p.f) (.feW f'.p.f) ∧ f.fee = f'.fee ∧ x = .cm f.chg.id ∧ y = .cm f'.chg.id
def NR (ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) (a b : List AllowedLeakage.Nm) : Prop := (∀ x ∈ a, ∃ y ∈ b, ρ x y) ∧ ∀ y ∈ b, ∃ x ∈ a, ρ x y
variable {π ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {F F' : List Form} {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop}
theorem pw_ne (N : NamB F) {x} (h : PW F x) : (∀ e, x ≠ .fresh e) ∧ ∀ f ∈ F, x ≠ .cm f.chg.id := by
  obtain ⟨h, m, a, u, rfl | rfl⟩ := h
  · exact ⟨fun e => by unfold n0; split <;> simp [nfn], fun f v => ((N f v).2.2 h m).2 a u⟩
  · unfold n1; split <;> simp [nfn]
theorem rho_bij (B : Bij π) (N : NamB F) (N' : NamB F') : Bij (rho π F F') := by
  rintro a b a' b' (⟨e, rfl, rfl⟩ | p | ⟨f, m, f', m', p, q, rfl, rfl⟩) (⟨e', rfl, rfl⟩ | r | ⟨h, n, h', n', r, s, rfl, rfl⟩)
  · rfl
  · exact iff_of_false ((pw_ne N r.2.1).1 e).symm ((pw_ne N' r.2.2).1 e).symm
  · simp
  · exact iff_of_false ((pw_ne N p.2.1).1 e') ((pw_ne N' p.2.2).1 e')
  · exact B _ _ _ _ p.1 r.1
  · exact iff_of_false ((pw_ne N p.2.1).2 h n) ((pw_ne N' p.2.2).2 h' n')
  · simp
  · exact iff_of_false ((pw_ne N r.2.1).2 f m).symm ((pw_ne N' r.2.2).2 f' m').symm
  · have := B _ _ _ _ p r; simp only [AllowedLeakage.Nm.cm.injEq, AllowedLeakage.Nm.feW.injEq, ((N f m).2.2 h n).1, ((N' f' m').2.2 h' n').1, q, s] at this ⊢; rw [this]
theorem same_eq (B : Bij ρ) {a b c d} (p : NR ρ a b) (q : NR ρ c d) : sameSet a c = sameSet b d := by
  have k : ∀ {ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} {a b c d}, Bij ρ → NR ρ a b → NR ρ c d → (∀ x ∈ a, x ∈ c) → ∀ y ∈ b, y ∈ d := fun B p q h y m => by
    obtain ⟨x, u, v⟩ := p.2 y m; obtain ⟨z, w, t⟩ := q.1 x (h x u); exact (B _ _ _ _ v t).1 rfl ▸ w
  have B' : Bij (flip ρ) := fun _ _ _ _ p q => (B _ _ _ _ p q).symm
  rw [Bool.eq_iff_iff]; simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h => ⟨k B p q h.1, k B q p h.2⟩, fun h => ⟨k B' p.symm q.symm h.1, k B' q.symm p.symm h.2⟩⟩
theorem nm_half (S : Std on) (pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2) (N : NamB F) (N' : NamB F') {f f'} (m : f ∈ F) (m' : f' ∈ F') (e : f.e = f'.e)
    (h : DM R (form on f) (form on f')) : ∀ x ∈ nmF f, ∃ y ∈ nmF f', rho π F F' x y := by
  have t : ∀ f x, x ∈ nmF f ↔ x = .fresh f.e ∨ x = .cm f.chg.id ∨ ∃ a ∈ f.p.acts, x = n0 a f.e ∨ x = n1 a f.e := fun f x => by
    have : ∀ a e, pair onCore a e = [.w (0, n0 a e), .w (0, n1 a e)] := fun a e => by
      rw [← pair_eq std_0]; unfold pair nfc; cases a.spend <;> by_cases k : a.n.kind = 1 <;> simp only [k, if_true, if_false] <;> rfl
    simp [nmF, tags, this, Doc.words]
  rw [form_eq S, form_eq S] at h; simp only [Doc.tup, Doc.list, dm_cons, dm_n, dm_w, Int.natCast_inj] at h
  simp only [t]; rintro x (rfl | rfl | ⟨a, u, v⟩)
  · exact ⟨_, .inl rfl, .inl ⟨_, rfl, by rw [e]⟩⟩
  · exact ⟨_, .inr (.inl rfl), .inr (.inr ⟨f, m, f', m', pi _ _ h.2.2.2.2.2.1 (by simp) (by simp), h.2.2.1, rfl, rfl⟩)⟩
  · obtain ⟨b, w, q⟩ := listed_tot S (N f m).2.1 h.2.2.2.2.2.2.1 u (by simp [a21, Doc.tup]) (by simp [a21, Doc.tup])
    simp only [a21, Doc.tup, Doc.list, dm_cons, (N f m).1, (N' f' m').1, List.contains_nil, Bool.false_eq_true, if_false] at q
    obtain ⟨_, k, q⟩ := dm_bag q.2.2.1 (.w (0, x)) (by rcases v with rfl | rfl <;> simp only [List.mem_cons, true_or, or_true])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl <;> refine ⟨_, .inr (.inr ⟨b, w, ?_⟩), .inr (.inl ⟨pi _ _ (dm_w.1 q) (by simp) (by simp), ⟨f, m, a, u, v⟩, f', m', b, w, ?_⟩)⟩ <;> simp
def SR (ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) : List CS → List CS → Prop := All2 fun n n' => n.1 = n'.1 ∧ n.2.1 = n'.2.1 ∧ All2 (NR ρ) n.2.2 n'.2.2
def BR (ρ : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) (z z' : LEv) : Prop := match bss z, bss z' with
  | some a, some b => a.1 = b.1 ∧ All2 (fun s s' => NR ρ (s.forms.flatMap nmF) (s'.forms.flatMap nmF)) a.2 b.2 | none, none => True | _, _ => False
theorem sr_get {l l'} (s : SR ρ l l') (p) : (l.getD p default).1 = (l'.getD p default).1 := by
  by_cases k : p < l.length
  · exact (MoveVerdicts.get s _ _ p k).1
  · simp [List.getD_eq_getElem?_getD, k, ← MoveVerdicts.len s]
theorem cstep_rel (B : Bij ρ) {l l' z z'} (s : SR ρ l l') (b : BR ρ z z') : SR ρ (cstep l z) (cstep l' z') := by
  unfold BR at b; unfold cstep
  rcases e : bss z with _ | ⟨p, ss⟩ <;> rcases e' : bss z' with _ | ⟨p', ss'⟩ <;> simp only [e, e'] at b ⊢
  · exact s
  obtain ⟨rfl, b⟩ := b
  have L := MoveVerdicts.filter (p := (· != [])) (q := (· != [])) (MoveVerdicts.map b) fun a c h => by
    cases a <;> cases c <;> first | rfl | (have := h.1 _ (.head _); simp at this; done) | (have := h.2 _ (.head _); simp at this)
  have u := sr_get s p
  refine MoveVerdicts.app s (.cons ⟨?_, u, L⟩ .nil)
  simp only [u, MoveVerdicts.len s]; congr 1
  have t : SR ρ l.tail l'.tail := by cases s; exact .nil; assumption
  generalize l.tail = a at t; generalize l'.tail = a' at t; generalize List.filter _ _ = c at L; generalize List.filter _ _ = c' at L
  have zp : ∀ {a a'}, All2 (NR ρ) a a' → ∀ {c c'}, All2 (NR ρ) c c' → ((a.zip c).all fun x => sameSet x.1 x.2) = (a'.zip c').all fun x => sameSet x.1 x.2 := fun p => by
    induction p with | nil => exact fun _ => rfl | cons p _ ih => intro _ _ q; cases q with | nil => rfl | cons q r => simp only [List.zip_cons_cons, List.all_cons, same_eq B p q, ih r]
  induction t with
  | nil => rfl
  | cons q _ ih => simp only [List.find?_cons, q.2.1, MoveVerdicts.len q.2.2, MoveVerdicts.len L, zp q.2.2 L] at ih ⊢; split; exact congrArg some q.1; exact ih
theorem ok_head {xi} : ∀ {z x}, ok0 xi z = true → x ∈ flat z → ok0 xi x = true := by
  intro z; induction z with
  | both a b p q => intro x o m; simp only [ok0, Bool.and_eq_true, flat, List.mem_append] at o m; exact m.elim (p o.1) (q o.2)
  | _ => intro x o m; cases List.mem_singleton.1 m; exact o
theorem cls_eq {xi T T'} (S : Std on) (pa : on .parent = true) (ch : .chain ∈ C) (B : Bij π) (pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2)
    (N : NamB (bF T)) (N' : NamB (bF T')) (h : All2 (fun z z' => seen C z = seen C z' ∧ (seen C z = true → ok0 xi z = true ∧ ok0 xi z' = true ∧
      DM R (ev on C z) (ev on C z'))) T T') (H) :
    ((List.zip H T).foldl cstep2 [(0, 0, [])]).map (·.1) = ((List.zip H T').foldl cstep2 [(0, 0, [])]).map (·.1) := by
  have sn : ∀ {z y}, bss z = some y → seen C z = true ∧ ∃ b e, (flat z).head? = some (.block b y.1 e y.2) := fun {z y} e => by
    unfold bss at e; split at e <;> cases e; exact ⟨by rw [seen_head ‹_›]; simpa [seen] using ch, _, _, ‹_›⟩
  have hf : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {z z' y}, bss z = some y → DM R (ev on C z) (ev on C z') → ∃ ss', bss z' = some (y.1, ss') ∧
      All2 (fun s s' => DM R (stamp on true s) (stamp on true s')) y.2 ss' := fun {R z z' y} e d => by
    obtain ⟨_, b, e, q⟩ := sn e; have a := flat_dm d; have l := @leaf_flat z'; unfold bss
    generalize flat z = u at a q; generalize flat z' = w at a l
    cases a with
    | nil => cases q
    | cons a _ => cases q; obtain ⟨_, _, _, _, rfl, b, c⟩ := cov_block S (l (.head _)) a; exact ⟨_, by simp [b pa], c⟩
  have k : All2 (BR (rho π (bF T) (bF T'))) T T' := MoveVerdicts.imp h fun z m z' m' q => by
    unfold BR; cases e : bss z with
    | none => cases e' : bss z' with
      | none => trivial
      | some y => obtain ⟨_, c, _⟩ := hf e' (q.2 (q.1 ▸ (sn e').1)).2.2.symm; rw [e] at c; cases c
    | some y =>
      obtain ⟨o, o', d⟩ := q.2 (sn e).1; obtain ⟨ss', e', c⟩ := hf e d; rw [e']
      obtain ⟨_, _, _, u⟩ := sn e; obtain ⟨_, _, _, u'⟩ := sn e'
      have o := ok_head o (List.mem_of_mem_head? u); have o' := ok_head o' (List.mem_of_mem_head? u')
      simp only [ok0, List.all_eq_true, decide_eq_true_eq] at o o'
      have f : ∀ {T z y s f}, z ∈ T → bss z = some y → s ∈ y.2 → f ∈ s.forms → f ∈ bF T := fun m e u v =>
        List.mem_flatMap.2 ⟨_, m, by rw [e]; exact List.mem_flatMap.2 ⟨_, u, v⟩⟩
      refine ⟨rfl, MoveVerdicts.imp c fun s v s' v' r => ?_⟩
      have a := cov_stamp S r; have a' := cov_stamp S r.symm
      refine ⟨fun x w => ?_, fun x w => ?_⟩ <;> obtain ⟨g, w, t⟩ := List.mem_flatMap.1 w
      · obtain ⟨g', w', r⟩ := a.2.mem g w
        obtain ⟨y, p, q⟩ := nm_half S pi N N' (f m e v w) (f m' e' v' w') (by rw [o s v g w, o' s' v' g' w', a.1.1]) r x t
        exact ⟨y, List.mem_flatMap.2 ⟨g', w', p⟩, q⟩
      · obtain ⟨g', w', r⟩ := a'.2.mem g w
        obtain ⟨y, p, q⟩ := nm_half (π := flip π) S (fun x y r a b => pi y x r b a) N' N (f m' e' v' w) (f m e v w') (by rw [o s v g' w', o' s' v' g w, a.1.1]) r x t
        exact ⟨y, List.mem_flatMap.2 ⟨g', w', p⟩, q.imp (fun ⟨e, a, b⟩ => ⟨e, b, a⟩) (·.imp (fun q => ⟨q.1, q.2.2, q.2.1⟩)
          fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨c, d, a, b, e, f.symm, h, g⟩)⟩
  have B := rho_bij B N N'; have fr : ∀ e, rho π (bF T) (bF T') (.fresh e) (.fresh e) := fun e => .inl ⟨e, rfl, rfl⟩
  generalize rho π _ _ = ρ at k B fr
  suffices ∀ l l', SR ρ l l' → ((List.zip H T).foldl cstep2 l).map (·.1) = ((List.zip H T').foldl cstep2 l').map (·.1) from this _ _ (.cons ⟨rfl, rfl, .nil⟩ .nil)
  have z : ∀ {l l'}, SR ρ l l' → l.map (·.1) = l'.map (·.1) := fun s => by induction s <;> simp_all
  clear h N N'; induction k generalizing H with
  | nil => intro l l' s; simpa using z s
  | cons p _ ih =>
    intro l l' s; rcases H with _ | ⟨_ | ⟨q, _ | _⟩, H⟩
    · exact z s
    · exact ih _ _ _ (cstep_rel B s p)
    · exact ih _ _ _ s
    · refine ih _ _ _ (MoveVerdicts.app s (.cons ⟨MoveVerdicts.len s, sr_get s q, .cons ?_ .nil⟩ .nil)); rw [MoveVerdicts.len s]; simp [NR, fr]
end LedgerRules.Priv.TallyMatch
