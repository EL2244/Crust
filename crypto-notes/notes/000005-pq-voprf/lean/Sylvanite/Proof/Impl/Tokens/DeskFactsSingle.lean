import Sylvanite.Proof.Impl.Tokens.DeskLead
/-! For the ideal client with a period of a day or more, the two worlds of `single` are one program. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate
variable {Λ : Keys.Lists} {F : Feed Λ} {l : Limits} {D P : ℕ} {k : Kind}

def Leads (D : ℕ) (s : Ideal Λ) : Prop := ∀ n c, s.clients n = some c → c.2.lead.val ≤ D

theorem write_lead (m : Mem) (j : Job) (t b) : (m.write P j t b).lead = m.lead := by unfold Mem.write; split <;> rfl
theorem later_lead (m : Mem) (t t') : (m.later P t t').lead = m.lead := by unfold Mem.later; dsimp only; split <;> rfl

theorem Leads.map {s : Ideal Λ} (x : Leads D s) {f : accept.Config × Mem → accept.Config × Mem} (e : ∀ c, (f c).2.lead = c.2.lead) n c
    (z : (s.clients n).map f = some c) : c.2.lead.val ≤ D := by
  obtain ⟨c, y, rfl⟩ := Option.map_eq_some_iff.1 z
  rw [e]; exact x n c y

theorem Leads.put {s : Ideal Λ} (x : Leads D s) {m c'} (e : c'.2.lead.val ≤ D) n c
    (z : update s.clients m (some c') n = some c) : c.2.lead.val ≤ D := by
  rw [update_apply] at z
  split at z
  · cases z; exact e
  · exact x n c z

theorem Leads.issue {s : Ideal Λ} (x : Leads D s) (ref) : Leads D (s.issue P k ref) := by
  unfold Ideal.issue; dsimp only; split
  exacts [x.map fun _ => rfl, x]

theorem Leads.step {s s' : Ideal Λ} {q} (x : Leads D s) (y : Step F D P k s q s') : Leads D s' := by
  cases y
  case setup e => exact x.put e
  case ask => exact x.map fun _ => later_lead ..
  case go h r j c p' key _ f _ _ =>
    have : Leads D (s.effect P k h j c r.fault (bit P c.2 j s.now.1 r.jitter) p') :=
      x.put (by dsimp only; split; exacts [by rw [write_lead]; exact x _ _ f, x _ _ f])
    unfold Ideal.fin; dsimp only; split
    · cases key; exacts [this, this.issue _]
    · exact this
  all_goals exact x

theorem effect_job (s : Ideal Λ) (h j c f b p) : (s.effect P k h j c f b p).jobs h =
    some { j with phase := p, fresh := fun r => j.fresh r ∨ j.phase.reads = some r } := by simp only [Ideal.effect, update_self]
theorem effect_client (s : Ideal Λ) (h j c f b p) : (s.effect P k h j c f b p).clients j.owner = some (c.1,
    if f ≠ some false ∧ (j.phase.swaps → b) then c.2.write P j s.now.1 (k.outputs * (Impl.Tok.Cl.cfgV (Engine.completed c.1)).count)
    else c.2) := by simp only [Ideal.effect, update_self]

def Alike (D : ℕ) (i : Fin 16) (m m' : Mem) : Prop :=
  m'.tried i = m.tried i ∧ m'.kept = m.kept ∧ m'.lease = m.lease ∧ m.lead.val ≤ D ∧ m'.lead.val ≤ D

/-- The refill `h` of cell `i` in both worlds. -/
def Twin (D h : ℕ) (i : Fin 16) (s s' : Ideal Λ) : Prop := s'.now = s.now ∧ s'.issued = s.issued ∧ s'.newest = s.newest ∧
  ∃ j o c m m', s.jobs h = some j ∧ s'.jobs h = some { j with owner := o } ∧ s.clients j.owner = some (c, m) ∧
    s'.clients o = some (c, m') ∧ Alike D i m m' ∧ j.op = 1#u8 ∧ (j.phase = .idle ∨ 6 ≤ j.phase.ctorIdx ∧ j.cell = i)

variable {h : ℕ} {i : Fin 16} {s s' : Ideal Λ}

theorem Twin.issue (x : Twin D h i s s') (ref) : Twin D h i (s.issue P k ref) (s'.issue P k ref) := by
  have y := x
  obtain ⟨a, b, c, j, o, cf, m, m', e, e', f, f', al, r⟩ := y
  unfold Ideal.issue
  dsimp only
  by_cases z : Selects P k s.now.2 (era P s.now.1) ref ∧ s.issued (era P s.now.1 + 1) = none
  · rw [if_pos z, if_pos (by rwa [a, b])]
    exact ⟨a, by simp only [a, b], rfl, j, o, cf, { m with kept := m.kept ∧ s.newest = ref }, { m' with kept := m'.kept ∧ s'.newest = ref },
      e, e', by simp only [f]; rfl, by simp only [f']; rfl, ⟨al.1, by simp only [al.2.1, c], al.2.2⟩, r⟩
  · rw [if_neg z, if_neg (by rwa [a, b])]; exact x

theorem Twin.ask (x : Twin D h i s s') (p : ℕ × Λ.H) : Twin D h i
    { s with now := p, clients := fun n => (s.clients n).map fun c => (c.1, c.2.later P s.now.1 p.1) }
    { s' with now := p, clients := fun n => (s'.clients n).map fun c => (c.1, c.2.later P s'.now.1 p.1) } := by
  obtain ⟨a, b, c, j, o, cf, m, m', e, e', f, f', al, r⟩ := x
  refine ⟨rfl, b, c, j, o, cf, _, _, e, e', by simp only [f]; rfl, by simp only [f']; rfl, ?_, r⟩
  simp only [Mem.later, a]
  split
  exacts [⟨al.1, al.2.1, by simp only [al.2.2.1], al.2.2.2⟩, ⟨rfl, al.2.1, by simp only [al.2.2.1], al.2.2.2⟩]

variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} {Y : Simulation M G RG}

theorem Twin.go (x : Twin D h i s s') (r σ) : Bis (fun o o' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ Twin D h i o.2.1 o'.2.1)
    (ideal F l D P k Y (.go h r) (s, σ)) (ideal F l D P k Y (.go h r) (s', σ)) := by
  have y := x
  obtain ⟨a, b, c, j, o, cf, m, m', e, e', f, f', al, op, ph⟩ := y
  have bt (it : InTime j s.now.1 r) : bit P m' { j with owner := o } s.now.1 r.jitter = bit P m j s.now.1 r.jitter := by
    obtain ⟨p, ce⟩ := ph.resolve_left it.1
    unfold bit; dsimp only
    split <;> first | rfl | (rename_i z; rw [z] at p; exact absurd p (by decide)) | simp only [ce, al.1, al.2.1, al.2.2.1]
  have := (go_bis (F := F) (l := l) (D := D) (P := P) (k := k) (Y := Y) (x := r) σ e e' f f' rfl a b rfl bt).bind
    (Ψ := fun o o' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ Twin D h i o.2.1 o'.2.1) (f := .pure) (g := .pure) ?_
  · simpa using this
  rintro ⟨w, u, τ⟩ ⟨_, u', _⟩ z
  dsimp only [Went] at z
  obtain ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨it, p', key, y, rfl, rfl⟩⟩ := z
  · exact .pure ⟨rfl, rfl, x⟩
  · exact .pure ⟨rfl, rfl, a, b, c, _, o, cf, m, m', update_self .., update_self .., f, f', al, op, .inl rfl⟩
  refine .pure ⟨rfl, rfl, ?_⟩
  obtain ⟨p, ce⟩ := ph.resolve_left it.1
  have : Twin D h i (s.effect P k h j (cf, m) r.fault (bit P m j s.now.1 r.jitter) p')
      (s'.effect P k h { j with owner := o } (cf, m') r.fault (bit P m j s.now.1 r.jitter) p') := by
    refine ⟨a, b, c, _, o, cf, _, _, effect_job .., effect_job .., effect_client .., effect_client s' h { j with owner := o } .., ?_, op, ?_⟩
    · dsimp only
      split
      swap; · exact al
      unfold Mem.write; dsimp only
      split <;> first | exact al | exact ⟨by simp [ce], al.2⟩ | exact ⟨al.1, rfl, al.2.2⟩ | exact ⟨al.1, al.2.1, rfl, al.2.2.2⟩ | exact ⟨al.1, al.2.1, by rw [a], al.2.2.2⟩
    · rcases y with y | y
      · exact .inl y
      · dsimp only
        split at y <;> first | exact y.elim | (rename_i z; rw [z] at p; exact absurd p (by decide)) | skip
        exact y.imp_right fun y => ⟨p.trans y.1.le, ce⟩
  simp only [Ideal.fin, a, bt it]
  split
  · cases key
    exacts [this, this.issue _]
  · exact this

theorem Twin.start (hP : 86400 ≤ P) (x : Twin D h i s s') {field : Str} (fi : field.val.map (·.val) = [i.val]) (g : ¬ Gate D P s.now.1) (jit σ) :
    Bis (fun o o' => o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ Twin D h i o.2.1 o'.2.1)
    (ideal F l D P k Y (.start h field jit) (s, σ)) (ideal F l D P k Y (.start h field jit) (s', σ)) := by
  have y := x
  obtain ⟨a, b, c, j, o, cf, m, m', e, e', f, f', al, op, ph⟩ := y
  simp only [ideal, e, e', f, f', Option.bind_some, Option.map_some]
  refine .pure ?_
  by_cases z : jit ≤ 300 ∧ Within l D s.now.1 ∧ (j.phase = .idle ∨ j.op = 0#u8)
  swap
  · rw [if_neg z, if_neg (a ▸ z :)]; exact ⟨rfl, rfl, x⟩
  rw [if_pos z, if_pos (a ▸ z :)]
  have o₀ : j.op ≠ 0#u8 := by rw [op]; decide
  have o₃ : j.op ≠ 3#u8 := by rw [op]; decide
  have id := z.2.2.resolve_right o₀
  have bl := startBlind hP { j with owner := o } cf field (s.now.1 + jit) s.now.1 m'.lead m.lead jit al.2.2.2.2 al.2.2.2.1 z.1
    (fun y => (o₀ y).elim) fun _ _ => g
  have hd : Fin.ofNat 16 ((Engine.bv field).headD 0).toNat = i := by
    obtain ⟨y, fi, v⟩ : ∃ y, field.val = [y] ∧ y.val = i.val := by simpa using fi
    ext; simp [Engine.bv, Impl.bytesV, fi, v]
  simp only [a, bl]
  simp only [Job.start, if_neg o₀, if_neg o₃, hd]
  split
  · exact ⟨rfl, trivial, rfl, b, c, _, o, cf, m, m', update_self .., update_self .., f, f', al, op, ph⟩
  split
  · exact ⟨rfl, trivial, rfl, b, c, _, o, cf, m, m', update_self .., update_self .., f, f', al, op, ph⟩
  split
  · exact ⟨rfl, trivial, rfl, b, c, _, o, cf, m, m', update_self .., update_self .., f, f', al, op, .inr ⟨le_rfl, rfl⟩⟩
  · exact ⟨rfl, trivial, rfl, b, c, _, o, cf, m, m', update_self .., update_self .., f, f', al, op, .inl id⟩

theorem single_eq (hP : 86400 ≤ P) {α} (A : M.Adv _ _ α) :
    Y.play F l D P k (single Λ D P false A) = Y.play F l D P k (single Λ D P true A) := by
  simp only [Simulation.play, single, wrap_map, wrap_wrap, Functor.map_map]
  refine ((Bis.wrap (fun (x y : Option (ℕ × Fin 16) × Ideal Λ × Y.σ) => y.1 = x.1 ∧ y.2.2 = x.2.2 ∧
    x.1.elim (y.2.1 = x.2.1 ∧ Leads D x.2.1) fun z => Twin D z.1 z.2 x.2.1 y.2.1) ?_ A (s := (none, _)) (t := (none, _)) ⟨rfl, rfl, rfl, fun _ _ e => by cases e⟩).map fun _ _ e => e.1).eq
  rintro q ⟨z, s, σ⟩ ⟨z', s', σ'⟩ ⟨e₁, e₂, x⟩
  dsimp only at e₁ e₂ x
  subst z' σ'
  rcases z with _ | ⟨h, i⟩
  · obtain ⟨rfl, x⟩ := x
    rcases q with q | ⟨n, n', h, i⟩
    · simp only [picked, wrap_map, wrap_call, Functor.map_map]
      refine (step_bis q _ _).map ?_
      rintro o _ ⟨rfl, y⟩
      exact ⟨rfl, rfl, rfl, rfl, x.step y⟩
    · simp only [picked, wrap_bind, wrap_call, ideal, pure_bind]
      split
      swap; · exact .pure ⟨rfl, rfl, rfl, rfl, x⟩
      rename_i y
      obtain ⟨y, ⟨c, m⟩, f, -⟩ := y
      replace f : s'.clients n = some (c, m) := f
      rw [f] at y
      obtain ⟨⟨_, m'⟩, f', y⟩ := Option.map_eq_some_iff.1 y.symm
      simp only [Prod.mk.injEq] at y
      obtain ⟨rfl, y₁, y₂, y₃⟩ := y
      simp only [wrap_map, wrap_call, ideal, Bool.false_eq_true, if_false, if_true, f, f', map_pure, Option.isSome_some]
      refine .pure ?_
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, { owner := n, op := 1#u8, site := .new _ }, n', _, m, m', by simp only [update_self], by simp only [update_self], f, f',
          ⟨y₁, y₂, y₃, x _ _ f, x _ _ f'⟩, rfl, .inl rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, x⟩
  replace x : Twin D h i s s' := x
  rcases q with (_ | _ | ⟨g, field, jit⟩ | ⟨g, r⟩ | y | _) | _
  case inl.start =>
    have x' := x.ask (P := P) s.now
    simp only [picked, wrap_bind, wrap_call, ideal, pure_bind, pass_zero, x.1] at x' ⊢
    split
    swap; · exact .pure ⟨rfl, rfl, rfl, x'⟩
    rename_i y
    obtain ⟨rfl, fi, y⟩ := y
    have := x'.start (F := F) (l := l) (k := k) (Y := Y) hP fi y jit σ
    simp only [wrap_map, wrap_call, Functor.map_map]
    exact this.map fun _ _ e => ⟨congrArg some e.1, rfl, e.2.1.symm, e.2.2⟩
  case inl.go =>
    simp only [picked]
    split
    swap; · exact .pure ⟨rfl, rfl, rfl, x⟩
    subst g
    simp only [wrap_map, wrap_call, Functor.map_map]
    exact (x.go r σ).map fun _ _ e => ⟨congrArg some e.1, rfl, e.2.1.symm, e.2.2⟩
  case inl.ask =>
    have x' := x.ask (P := P) (F.pass y s.now)
    simp only [picked, wrap_map, wrap_call, ideal, map_pure, x.1, x.2.1] at x' ⊢
    exact .pure ⟨rfl, rfl, rfl, x'⟩
  all_goals exact .pure ⟨rfl, rfl, rfl, x⟩

end Sylvanite.Tok.Desk
