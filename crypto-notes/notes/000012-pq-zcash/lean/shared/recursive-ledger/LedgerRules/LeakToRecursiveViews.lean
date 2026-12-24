import LedgerRules.CoverageKeysCells
/-! The privacy theorem: equal leaks give an alignment that covers what is shown, move by move, and the recursive design's words there are equivalent. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable (c : Cx)
def Memo (p p' : Plan) : Prop := p.pub = p'.pub ∧ p.ext = p'.ext ∧ p.len = p'.len ∧ ∀ i, i < p.len → c.al.atm (6 * p.memo + 1, i) (6 * p'.memo + 1, i)
def Acts (P : AllowedLeakage.Act → AllowedLeakage.Act → Prop) (p p' : Plan) : Prop :=
  (∀ x ∈ p.acts, ∃ y ∈ p'.acts, P x y) ∧ (p.ord ≠ [] → p'.ord ≠ [] → All2 (SlotM P p p') p.ord p'.ord)
def Fee (p p' : Plan) : Prop := c.X.run p.f ∧ c.X.hf p.f = true → c.Y.run p'.f ∧ c.Y.hf p'.f = true → c.al.fe p.f p'.f
/-- bodies; the index is equal by the anchors (idx_eq), by the coalition's input, or as an item of its own -/
def FoC (f f' : Form) : Prop := f.e = f'.e → Memo c f.p f'.p ∧ f.fee = f'.fee ∧ Fee c f.p f'.p ∧ Acts (AM c f f') f.p f'.p ∧
  f.skip.contains f.p.f = f'.skip.contains f'.p.f ∧
  (c.X.hf f.p.f = true → c.Y.hf f'.p.f = true → f.skip.contains f.p.f = false → c.al.ff f.p.f f'.p.f f.fee)
def StC (s s' : Stamp) : Prop := SS c.C c.T s ∧ SS c.C c.T' s' ∧ s.anchor = s'.anchor ∧
  (c.on .rel = true → c.al.atm (6 * c.rx s.rel + 4, 0) (6 * c.ry s'.rel + 4, 0)) ∧ Bag2 (fun f f' => DM c.Rb (form c.on f) (form c.on f') ∧ FoC c f f') s.forms s'.forms
def Ord (p p' : Plan) : Prop := (p.ord ≠ [] ∧ p'.ord ≠ []) ∨ ∀ t t', c.al.am p.me t p'.me t' → t = t'
def Keys (l r r' : Nat) : Prop := ∀ t a a', c.X.sp r t → (c.X.at_ r t).n.key = some a → (c.Y.at_ r' t).n.key = some a' → c.al.ky l a a'
def Cov (x y : LEv) : Prop := DM c.Rb (ev c.on c.C x) (ev c.on c.C y) ∧ match x with
  | .send _ s => ∃ t s', y = .send t s' ∧ StC c s s'
  | .block _ p _ ss => ∃ b p' e ss', y = .block b p' e ss' ∧ (c.on .parent = true → p = p') ∧ All2 (StC c) ss ss'
  | .held fs => ∃ fs', y = .held fs' ∧ Bag2 (FoC c) fs fs'
  | .job _ f a => ∃ t f', y = .job t f' a ∧ f.fee = f'.fee ∧ (Ord c f.p f'.p → c.al.op f.p.me f'.p.me ∧ Keys c 2 f.p.me f'.p.me)
  | .plan k _ p s => ∃ k' t p', y = .plan k' t p' s ∧ Memo c p p' ∧ Acts c.ds p p' ∧ ((k ≠ .part ∧ p.f = p.me) ∨ p.cap > 0 → Fee c p p') ∧
      (k ≠ .part → k' ≠ .part ∧ (Ord c p p' → c.al.prs p.me p'.me ∧ Keys c 3 p.me p'.me))
  | .pk a => ∃ b, y = .pk b ∧ c.al.ky 0 a b
  | .pak a => ∃ b, y = .pak b ∧ c.al.ky 2 a b
  | .party p => ∃ q, y = .party q ∧ c.al.pa p q
  | .notes ns => ∃ ms, y = .notes ms ∧ Bag2 (fun n m => c.X.sc n → c.Y.sc m → c.al.nt n m) ns ms
  | .seed k => ∃ j j', k = 4 * (j + 1) ∧ y = .seed (4 * (j' + 1)) ∧ c.al.atm (3 * j + 2, 0) (3 * j' + 2, 0)
  | .list _ _ lo vs => ∃ t s vs', y = .list t s lo vs' ∧ ∀ v ∈ vs, ∃ v' ∈ vs', All2 (fun q q' => ∀ m m' e, q = (e, .nf m 0) → q' = (e, .nf m' 0) →
      c.X.sc m ∧ m.key.isSome → c.Y.sc m' ∧ m'.key.isSome → e < 2 ^ 64 → c.al.ls m m' e) v.2 v'.2
  | _ => True
structure Cx.FitPlan (c : Cx) : Prop where
  plan : ∀ k t p s, Sh c.C c.T (.plan k t p s) → Full p ∧ (k = .press ∨ k = .plan ∨ k = .part)
  seed : ∀ k, Sh c.C c.T (.seed k) → ∃ j, k = 4 * (j + 1)
structure Cx.SideR (c : Cx) (Rk : Term → Term → Prop) : Prop where
  F : c.Fits
  G : c.FitShape
  H : c.FitPlan
  E : c.ExtraR Rk
abbrev Cx.Side (c : Cx) : Prop := c.SideR (RK c.X c.Y c.al)
variable {c}
theorem idx_eq {ep : Nat → Nat} (a : ∀ s f, SS c.C c.T s → f ∈ s.forms → f.e = ep s.anchor) (b : ∀ s f, SS c.C c.T' s → f ∈ s.forms → f.e = ep s.anchor)
    {s s' f f'} (h : StC c s s') (m : f ∈ s.forms) (m' : f' ∈ s'.forms) : f.e = f'.e := by rw [a s f h.1 m, b s' f' h.2.1 m', h.2.2.1]
variable (S : Std c.on) (K : c.on .kOfee = true) (d : DL c.on c.C c.T c.T' c.R c.π) {Rk Rk' : Term → Term → Prop} (L : c.SideR Rk) (L' : c.symm.SideR Rk')
include S K d L L'
theorem foc {f f'} (a : FS c.C c.T f) (a' : FS c.C c.T' f') (h : DM c.Rb (form c.on f) (form c.on f')) : FoC c f f' := fun e => by
  obtain ⟨⟨p1, p2, p3, p4⟩, q, s, ff, k⟩ := cov_form S d L.G L'.G a a' e h
  exact ⟨⟨p1, p3, cov_memo d (by simp) p4⟩, p2, fun u u' => cov_fe d L.F L'.F K (by simp) (by simp) q u u' (fs_notes a).2.2 (fs_notes a').2.2, k, s, ff⟩
theorem stc {s s'} (a : SS c.C c.T s) (a' : SS c.C c.T' s') (h : DM c.Rb (stamp c.on true s) (stamp c.on true s')) : StC c s s' := by
  obtain ⟨e, k⟩ := cov_stamp S h
  exact ⟨a, a', e.1, fun q => ⟨.inr (.inr ⟨_, _, rfl, rfl, e.2 q⟩), .inr (.inr ⟨_, _, rfl, rfl, Cx.rb_symm (e.2 q)⟩)⟩,
    k.imp fun f m f' m' q => ⟨q, foc S K d L L' (.inl ⟨s, a, m⟩) (.inl ⟨s', a', m'⟩) q⟩⟩
theorem cov {x y} (a : Sh c.C c.T x) (a' : Sh c.C c.T' y) (h : DM c.Rb (ev c.on c.C x) (ev c.on c.C y)) : Cov c x y := by
  have l : leaf y := let ⟨_, _, _, m⟩ := a'; leaf_flat m
  have g := good S d L.F L'.F L.E
  have sm := cov_small S l h
  refine ⟨h, ?_⟩
  cases x with
  | send t s => obtain ⟨t', s', rfl, k⟩ := cov_send S l h; exact ⟨t', s', rfl, stc S K d L L' ⟨_, a, .inl ⟨_, rfl⟩⟩ ⟨_, a', .inl ⟨_, rfl⟩⟩ k⟩
  | block b p e ss =>
    obtain ⟨b', p', e', ss', rfl, q, k⟩ := cov_block S l h
    exact ⟨_, _, _, _, rfl, q, MoveVerdicts.imp k fun s m s' m' k => stc S K d L L' ⟨_, a, .inr ⟨_, _, _, _, rfl, m⟩⟩ ⟨_, a', .inr ⟨_, _, _, _, rfl, m'⟩⟩ k⟩
  | held fs =>
    kind y l h
    exact ⟨_, rfl, (dm_bag2 h.2.1).imp fun f m f' u q => foc S K d L L' (.inr ⟨_, a, m⟩) (.inr ⟨_, a', u⟩) q⟩
  | job t f n =>
    obtain ⟨t', f', rfl, e, k⟩ := cov_job S l h
    have o : Opn c.C c.T true f.p := ⟨_, _, _, a, rfl⟩; have o' : Opn c.C c.T' true f'.p := ⟨_, _, _, a', rfl⟩
    refine ⟨t', f', rfl, e, fun O => ?_⟩
    have := (cov_op S d L.G L'.G o o' k O).1
    exact ⟨this, fun t u v s p q => (cov_keys L.G L'.G g this s p q).1 _ _ o o' rfl rfl⟩
  | plan k t p s =>
    obtain ⟨u, w⟩ := L.H.plan _ _ _ _ a
    obtain ⟨k', t', p', rfl, e1, e2, e3, q⟩ := cov_plan S (by rcases w with rfl | rfl | rfl <;> exact S.t _ (by decide)) l h
    obtain ⟨⟨z1, z2⟩, _, z3⟩ := cov_desc S d u q
    refine ⟨k', t', p', rfl, ⟨e1, e2, cov_memo d (by simp) e3⟩, ⟨fun x m => let ⟨y, n, r⟩ := z1 x m; ⟨y, n, r.1⟩, fun o o' => MoveVerdicts.imp (z2 o o') fun i _ j _ r => ?_⟩,
      fun v u u' => cov_fe d L.F L'.F K (by simp) (by simp) (z3 (v.imp (by simp [own]) id)) u u' (sh_fees a (by simp [plans])) (sh_fees a' (by simp [plans])), fun n => ?_⟩
    · unfold SlotM at r ⊢; split <;> simp_all
    · have o : Opn c.C c.T false p := ⟨k, t, s, a, w.imp id (·.resolve_right n)⟩
      obtain ⟨_, ru, _, w1, _⟩ := L.G.opn _ _ o
      have n0 : 0 < c.X.n p.me := by
        have := (Nat.le_div_iff_mul_le L.F.wf.C).1 (L.F.wf.pos _ ru); have := L.F.wf.C; omega
      have m := (w1 (c.orig p.me 0)).1 (List.mem_map_of_mem (List.mem_range.2 n0))
      obtain ⟨y, _, _, r⟩ := z1 _ m.1
      have n' : k' ≠ .part := by rintro rfl; simp [own, m.2, n] at r
      have o' : Opn c.C c.T' false p' := ⟨k', t', s, a', (L'.H.plan _ _ _ _ a').2.imp id (·.resolve_right n')⟩
      simp only [bne_iff_ne.2 n, bne_iff_ne.2 n', Bool.true_and] at q
      refine ⟨n', fun O => ?_⟩
      have := cov_op S d L.G L'.G o o' q O
      exact ⟨this.2 rfl, fun t u v s p q => (cov_keys L.G L'.G g this.1 s p q).2 (this.2 rfl)⟩
  | pk b =>
    obtain ⟨b', rfl, k⟩ := sm.1 _ rfl
    have p := k.2.1; have q := k.2.2; simp only [kn, if_true] at p q
    exact ⟨_, rfl, ⟨by omega, k.1, by simp, by simp, fun _ => by simp [p]⟩, by omega, k.1, by simp, by simp,
      fun _ => by simp [Cx.symm, q]⟩
  | pak b =>
    obtain ⟨b', rfl, k, k'⟩ := sm.2.1 _ rfl
    exact ⟨_, rfl, ⟨by omega, k'.1, fun _ => ⟨sh_paks (.inl a), k.1⟩, by simp, by simp⟩, by omega, k'.1,
      fun _ => ⟨sh_paks (.inl a'), k.1⟩, by simp, by simp⟩
  | party p => obtain ⟨q, rfl, k⟩ := sm.2.2.1 _ rfl; exact ⟨_, rfl, k, Cx.rb_symm k⟩
  | notes ns => obtain ⟨ms, rfl, k⟩ := sm.2.2.2 _ rfl; exact ⟨_, rfl, k.imp fun _ _ _ _ q s s' => nt_of s s' q⟩
  | seed k =>
    kind y l h
    obtain ⟨j, rfl⟩ := L.H.seed _ a; obtain ⟨j', rfl⟩ := L'.H.seed _ a'; simp only [dm_w] at h
    exact ⟨j, j', rfl, rfl, .inr (.inl ⟨_, _, rfl, rfl, a, h.2.1, h.2.2.1⟩), .inr (.inl ⟨_, _, rfl, rfl, a', Cx.rb_symm h.2.1, Cx.rb_symm h.2.2.1⟩)⟩
  | list t s lo vs =>
    kind y l h
    rename_i t' s' lo' vs'
    obtain rfl : lo = lo' := by simpa [num, S.t .range (by decide), Int.natCast_inj] using h.2.2.2.1
    refine ⟨_, _, _, rfl, fun v m => ?_⟩
    obtain ⟨_, k, q⟩ := dm_bag h.2.2.2.2.1 _ (List.mem_map_of_mem m); obtain ⟨v', u, rfl⟩ := List.mem_map.1 k
    simp only [dm_cons] at q
    refine ⟨v', u, MoveVerdicts.imp (MoveVerdicts.unmap (MoveVerdicts.unmap (dm_list q.2.1))) ?_⟩
    rintro _ i _ j r m m' e rfl rfl p q b
    simp only [dm_w, Src.nm, nfc_std S] at r
    have nt : ∀ {T t s lo vs v e m}, Sh c.C T (.list t s lo vs) → v ∈ vs → (e, AllowedLeakage.Src.nf m 0) ∈ v.2 → m ∈ notes T := fun a u i => sh_notes a (by
      simp only [notesOf, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨_, u, _, .inr i, by simp [Src.notes]⟩))
    exact ⟨⟨p.1, p.2, b, nt a ‹_› i, r⟩, q.1, q.2, b, nt a' u j, Cx.rb_symm r⟩
  | _ => trivial
def EvC (c : Cx) (z z' : LEv) : Prop := seen c.C z = true → seen c.C z' = true ∧ All2 (Cov c) (flat z) (flat z')
theorem cov_all : All2 (EvC c) c.T c.T' := MoveVerdicts.imp (cov_ev d.b) fun z m z' m' h s =>
  ⟨(h s).1, MoveVerdicts.imp (h s).2 fun x u y v k => cov S K d L L' ⟨z, m, s, u⟩ ⟨z', m', (h s).1, v⟩ k⟩
omit S K d L L' in
theorem leak_to_K {on : AllowedLeakage.On} (dc : Decl) (C : List _root_.LedgerRules.Role) (x y : List Ev) (S : Std on) (K : on .kOfee = true)
    (h : Obs.Iso ((leakOf on dc C x).toObs .word) ((leakOf on dc C y).toObs .word)) : ∃ R π, ∀ X Y ix iy rx ry hx hy ac rh pf kf lk cd,
    let c : Cx := ⟨on, .chain :: C, lower on x dc, lower on y dc, X, Y, R, π, ix, iy, rx, ry, hx, hy, ac, rh, pf, kf, lk, cd⟩
    c.Side → c.symm.Side → SE (X.fr (fK X Y c.al)) (Y.fr (gK X Y c.al)) ∧ Hy X Y c.al ∧ All2 (EvC c) c.T c.T' ∧ All2 (EvC c.symm) c.T' c.T := by
  obtain ⟨R, π, d⟩ := dl_of_iso S h
  exact ⟨R, π, fun X Y ix iy rx ry hx hy ac rh pf kf lk cd L L' => ⟨se_of_leak S d L.F L'.F L.E L'.E, hy_of_leak S d L.F L'.F L.E L'.E,
    cov_all S K d L L', cov_all (c := Cx.symm _) S K d.symm L' L⟩⟩
#print axioms leak_to_K
end LedgerRules.Priv.TallyMatch
