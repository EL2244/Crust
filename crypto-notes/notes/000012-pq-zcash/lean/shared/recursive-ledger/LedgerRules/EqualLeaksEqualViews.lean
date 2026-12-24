import LedgerRules.AlignmentFromNames
/-! The name facts hold, so equal leaks give equivalent views. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
theorem km_congr {π} {a b m m' : Nt} (k : KM π a b) (p : AllowedLeakage.SymbolicName.pkn a = AllowedLeakage.SymbolicName.pkn m) (q : AllowedLeakage.SymbolicName.pkn b = AllowedLeakage.SymbolicName.pkn m') : KM π m m' := by
  have p := cm_data (a := a) (m := { a with key := m.key, hk := m.hk }) (by simp only [AllowedLeakage.SymbolicName.cm, p]; rfl)
  have q := cm_data (a := b) (m := { b with key := m'.key, hk := m'.hk }) (by simp only [AllowedLeakage.SymbolicName.cm, q]; rfl)
  unfold KM at k ⊢; simp only at p q; rw [← p.2.2.2.1, ← q.2.2.2.1]
  cases e : a.key <;> cases e' : b.key <;> simp only [e, e'] at k ⊢
  · rw [← p.2.2.2.2 e, ← q.2.2.2.2 e']; exact k
  · exact k
theorem om_congr {π} {a b m m' : Nt} (o : OM π a b) (p : AllowedLeakage.SymbolicName.cm a = AllowedLeakage.SymbolicName.cm m) (q : AllowedLeakage.SymbolicName.cm b = AllowedLeakage.SymbolicName.cm m') : OM π m m' := by
  have s := cm_data p; have t := cm_data q; simp [AllowedLeakage.SymbolicName.cm] at p q
  exact ⟨by rw [← s.1, ← t.1]; exact o.1, by rw [← s.2.1, ← t.2.1]; exact o.2.1, by rw [← s.2.2.1, ← t.2.2.1]; exact o.2.2.1, km_congr o.2.2.2 p.2.1 q.2.1⟩
variable {c : Cx} (S : Std c.on) (d : DL c.on c.C c.T c.T' c.R c.π) (F : c.Fits) (F' : c.symm.Fits)
include d
theorem om_of {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} (r : ∀ x y, R x y → c.R x y) {a b : Nt} (h : DM R (opening a) (opening b)) : OM c.π a b := by
  obtain ⟨v, p, q, k⟩ := dm_open h
  refine ⟨v, d.pi _ _ (r _ _ p) (by simp) (by simp), d.pi _ _ (r _ _ q) (by simp) (by simp), ?_⟩
  unfold KM; cases e : a.key <;> cases e' : b.key <;> simp only [e, e'] at k ⊢
  · exact k
  · exact d.pi _ _ (r _ _ k) (by simp) (by simp)
omit d in
theorem on_vis {k} (o : On c.al k) : .clW k ∈ vis c.on c.C c.T := by obtain ⟨a, b, h, rfl⟩ := o; have := h.1.2.2; simp [opened] at this; exact this.1.1
omit d in
theorem kn_pak {a} (o : Kn c.al a) : pak c.on c.C c.T a = true := by
  rcases o with ⟨b, h⟩ | ⟨p, h⟩
  · simp [pak, (h.1.2.2.1 rfl).1]
  · have := h.1.2.1; simp at this; simp [pak, this]
omit d in
theorem open_vis {m} (o : Open c.al m) : opened c.on c.C c.T m = true := by
  obtain ⟨p, ⟨a, b, h, g⟩, k⟩ := o
  have q : .rcm m.grp ∈ vis c.on c.C c.T := by have := h.1.2.2; simp [opened, g] at this; exact this.1.2
  simp only [opened, Bool.and_eq_true, List.contains_iff_mem, on_vis p, q, true_and]
  cases e : m.key with
  | none => rfl
  | some a => rcases k a e with ⟨b, h⟩ | h
              · exact h.1.2.2.2.2 rfl
              · simp [kn_pak (.inr h)]
include S F F'
theorem names : NF c.π c.X c.Y c.al := by
  have nf : ∀ {m : Nt} {e k}, m ∈ notes c.T → nfn m e ∈ vis c.on c.C c.T → m.key = some k → On c.al m.cls → Kn c.al k →
      ∃ b : Nt, c.π (nfn m e) (nfn b e) ∧ ∀ m' : Nt, nfn m' e = nfn b e → c.π (.clW m.cls) (.clW m'.cls) ∧ KM c.π m m' := by
    intro m e k n v h o p
    obtain ⟨b, r, s, t⟩ := k_nf S d n v (on_vis o) (by simp [h, kn_pak p])
    refine ⟨b, d.pi _ _ r (by simp) (by simp), fun m' q => ?_⟩
    simp [nfn] at q; rw [show m'.cls = b.cls by omega]
    refine ⟨d.pi _ _ t (by simp) (by simp), ?_⟩
    unfold KM; rw [q.1, h]; rw [h] at s
    rcases e : b.key with _ | ⟨p, j⟩ <;> simp [e, keyD] at s ⊢
    exact d.pi _ _ s (by simp) (by simp)
  have ff : ∀ {r r' f}, c.al.ff r r' f → Open c.al (c.X.cf r f) → OM c.π (c.X.cf r f) (c.Y.cf r' f) := fun {r r' f} h o => by
    obtain ⟨a, m, b, n, e, q, k, _⟩ := k_cm S d h.1.2.2.2.2.1 h.1.2.2.2.2.2.2.1 (open_vis o)
    exact om_congr (om_of d (fun _ _ h => h) k) (F.idn a m _ (F.wf.scF r f h.1.1 h.1.2.1).2 e)
      (F'.idn b n _ (F'.wf.scF r' f h.2.1 h.2.2.1).2 ((d.c3 _ _ _ h.1.2.2.2.2.2.1).1 q))
  refine ⟨fun r t r' t' s u p q => ?_, fun r r' h => ⟨h.1.2.2.1, fun o => ?_⟩, fun r r' f h => ⟨h.1.2.2.2.1, ff h⟩, fun r t r' t' e h => ?_,
    fun m m' e h => ?_, fun m m' h => ?_, fun l a a' h => d.pi _ _ h.1.2.1 (by simp) (by simp), fun p p' h => ?_⟩
  · have := (d.B _ _ _ _ p.1.2.2 q.1.2.2).1 rfl; injection this with a b
    obtain rfl : r' = s := a
    exact ⟨rfl, F'.ix _ _ _ p.2.2.1 q.2.2.1 b⟩
  · rcases h.1.2.2.2 with ⟨f, k⟩ | k | k | ⟨k, m, v⟩
    · have p := F.wf.srcF _ r (F.wf.scF r f h.1.1 h.1.2.1).2 (by rw [F.wf.cf]; exact F.wf.chg r h.1.1)
      have q := F'.wf.srcF _ r' (F'.wf.scF r' f h.2.1 h.2.2.1).2 (by rw [F'.wf.cf]; exact F'.wf.chg r' h.2.1)
      have z := ff k ⟨p.2.1 ▸ o.1, p.2.2.2.1 ▸ o.2.1, (pkn_inj c.X p.2.2.1).1 ▸ o.2.2⟩
      have a := F.wn.cap r h.1.1 h.1.2.1; have b := F'.wn.cap r' h.2.1 h.2.2.1; have := k.1.2.2.2.1; have := k.2.2.2.2.1
      simp only [Cx.symm] at q b this
      refine ⟨?_, p.2.1 ▸ q.2.1 ▸ z.2.1, p.2.2.2.1 ▸ q.2.2.2.1 ▸ z.2.2.1, km_congr z.2.2.2 p.2.2.1 q.2.2.1⟩
      have := z.1; rw [a.2, b.2] at this; omega
    · exact om_of d (fun _ _ h => h.1) (k.2.2.2 h.1.2.1 h.2.2.1).2
    · exact absurd (on_vis o.1) k
    · obtain ⟨a, s, b, t, e, q, z⟩ := k_feW S d k m v (open_vis o)
      have := (d.B _ _ _ _ h.1.2.2.1 (d.pi _ _ q (by simp) (by simp))).1 rfl; injection this with this
      have p := F.fees a s (by rw [e]; exact h.1.2.1); have q := F'.fees b t (by rw [← this]; exact h.2.2.1)
      rw [p, q, e, ← this] at z; exact om_of d (fun _ _ h => h) z
  · have pi : ∀ {x y}, c.Rb (0, x) (0, y) → c.π x y := fun h => d.pi _ _ h.1 (by simp) (by simp)
    have p := h.1.2.2.2 _ (.inl rfl); have q := h.1.2.2.2 _ (.inr rfl)
    have v : n0 (c.X.at_ r t) e ∈ vis c.on c.C c.T := p.elim (·.2.1) (·.2.1)
    have u : ∀ {y}, c.π (n0 (c.X.at_ r t) e) y → y = n0 (c.Y.at_ r' t') e ∨ y = n1 (c.Y.at_ r' t') e :=
      fun k => p.imp (fun p => (d.B _ _ _ _ k (pi p)).1 rfl) fun p => (d.B _ _ _ _ k (pi p)).1 rfl
    refine ⟨⟨pn _ _, pn _ _, p.imp pi pi, q.imp pi pi⟩, fun s o => ?_, fun k s g o n => ?_⟩
    · simp only [n0, s, Bool.false_eq_true, if_false] at v u
      obtain ⟨a, m, b, n, i, q, k, _⟩ := k_cm S d h.1.2.2.1 v (open_vis o)
      have := u (d.pi _ _ q (by simp) (by simp))
      cases z : (c.Y.at_ r' t').spend <;> simp [z, n1, nfn] at this
      exact ⟨rfl, om_congr (om_of d (fun _ _ h => h) k) (F.idn a m _ (F.wf.scA r t h.1.1.1 h.1.1.2.1).1 i)
        (F'.idn b n _ (F'.wf.scA r' t' h.2.1.1 h.2.1.2.1).1 this)⟩
    · simp only [n0, s, if_true] at v u
      obtain ⟨b, q, k⟩ := nf h.1.2.2.1 v g o n
      have := u q
      cases z : (c.Y.at_ r' t').spend <;> simp only [z, n1, Bool.false_eq_true, if_false, if_true] at this
      · simp [nfn] at this
      · exact ⟨rfl, k _ (this.resolve_right (by simp [nfn])).symm⟩
  · have p := d.pi _ _ h.1.2.2.2.2.1 (by simp) (by simp)
    refine ⟨p, fun k g o n => ?_⟩
    obtain ⟨b, q, k⟩ := nf h.1.2.2.2.1 h.1.2.2.2.2.2.1 g o n
    exact k _ ((d.B _ _ _ _ p q).1 rfl)
  · have := om_of d (fun _ _ h => h) h.1.2.1; exact ⟨this.2.1, this.2.2.1⟩
  · have p := d.pi _ _ h.1.1 (by simp) (by simp)
    exact ⟨p, fun l j a' k => k_37 S d p h.1.2.1 k⟩
theorem set_of_leak {Rk Rk'} (E : c.ExtraR Rk) (E' : c.symm.ExtraR Rk') : SELeak c.X c.Y c.al :=
  set_of_names (Rk := Rk) (Rk' := Rk') ⟨F.wf, F'.wf, F.wn, F'.wn, good S d F F' E, c.al_symm ▸ good (c := c.symm) S d.symm F' F E', d.B,
    names S d F F', c.al_symm ▸ names (c := c.symm) S d.symm F' F⟩
/-- The premises of Hy hold for the alignment read off equal leaks. -/
theorem hy_of_leak (E : c.Extra) (E' : c.symm.Extra) : Hy c.X c.Y c.al :=
  ⟨F.wf, F'.wf, good S d F F' E, by rw [c.al_symm]; exact good (c := c.symm) S d.symm F' F E', set_of_leak S d F F' E E'⟩
theorem se_of_leak (E : c.Extra) (E' : c.symm.Extra) : SE (c.X.fr (fK c.X c.Y c.al)) (c.Y.fr (gK c.X c.Y c.al)) :=
  simK (hy_of_leak S d F F' E E')
#print axioms se_of_leak
end LedgerRules.Priv.TallyMatch
