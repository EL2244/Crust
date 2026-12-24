import LedgerRules.RecipeMatching
/-! Document level: the alignment read off the bijection of names, and the premises left over. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
def Sh (C : List LedgerRules.Role) (T : List LEv) (x : LEv) : Prop := ∃ z ∈ T, seen C z = true ∧ x ∈ flat z
/-- a plan whose holder's actions are opened: by a job (true), by a press or a plan file (false) -/
def Opn (C : List LedgerRules.Role) (T : List LEv) (j : Bool) (p : Plan) : Prop :=
  if j then ∃ t f a, Sh C T (.job t f a) ∧ p = f.p else ∃ k t s, Sh C T (.plan k t p s) ∧ (k = .press ∨ k = .plan)
structure Cx where
  on : AllowedLeakage.On
  C : List LedgerRules.Role
  (T T' : List LEv)
  (X Y : LeakWd)
  R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop
  π : Nm → Nm → Prop
  (ix iy : Nat → Nat → Nat)                   -- request index of the action at a wire place of a run
  (rx ry : Nat → Nat)                         -- step at which a pack's proof was released
  (hx hy : Acct → Prop)                       -- host keys shown
  (ac rh pf kf : Nat → Nat → Prop)            -- what the design shows beyond L0: account words, rho, plan file, coin key
  (lk cd : Nat → Nat → Nat → Nat → Prop)      -- a cell's opening to a neighbour, an output as condition
namespace Cx
variable (c : Cx)
def symm : Cx := ⟨c.on, c.C, c.T', c.T, c.Y, c.X, flip c.R, flip c.π, c.iy, c.ix, c.ry, c.rx, c.hy, c.hx, flip c.ac, flip c.rh, flip c.pf, flip c.kf,
  fun r t r' t' => c.lk r' t' r t, fun r t r' t' => c.cd r' t' r t⟩
def Rb (x y : AllowedLeakage.Wd) : Prop := c.R x y ∧ x.2 ∈ vis c.on c.C c.T ∧ y.2 ∈ vis c.on c.C c.T'
def ds (a b : AllowedLeakage.Act) : Prop := c.π (.plnW a.r a.i) (.plnW b.r b.i)
def orig (r t : Nat) : AllowedLeakage.Act := { c.X.at_ r t with r := r, i := c.ix r t }
def acts (r : Nat) : List AllowedLeakage.Act := (List.range (c.X.n r)).map (c.orig r)
def am (r t r' t' : Nat) : Prop := c.X.run r ∧ t < c.X.n r ∧ c.ds (c.orig r t) (c.symm.orig r' t')
def pr (r t r' t' e : Nat) : Prop := c.am r t r' t' ∧ e + 1 < 2 ^ 64 ∧ (c.X.at_ r t).n ∈ notes c.T ∧
  ∀ x, x = n0 (c.X.at_ r t) e ∨ x = n1 (c.X.at_ r t) e → c.Rb (0, x) (0, n0 (c.Y.at_ r' t') e) ∨ c.Rb (0, x) (0, n1 (c.Y.at_ r' t') e)
def ff (r r' f : Nat) : Prop := c.X.run r ∧ c.X.hf r = true ∧ c.π (.feW r) (.feW r') ∧ f ≤ (c.X.pl r).cap ∧ c.X.cf r f ∈ notes c.T ∧
  c.Rb (3, .cm (c.X.cf r f).id) (3, .cm (c.Y.cf r' f).id)
def oa (a b : AllowedLeakage.Act) : Prop := a.spend = b.spend ∧ c.ds a b ∧ DM c.Rb (opening a.n) (opening b.n) ∧
  (a.spend = true → DM c.Rb (akD a.n.key) (akD b.n.key))
def op (r r' : Nat) : Prop := c.X.run r ∧ (∃ j p, Opn c.C c.T j p ∧ p.me = r) ∧ All2 c.oa (c.acts r) (c.symm.acts r') ∧
  (c.X.hf r = true → c.Y.hf r' = true → c.π (.feW r) (.feW r') ∧ DM c.Rb (opening (c.X.pl r).chg) (opening (c.Y.pl r').chg))
def prs (r : Nat) : Prop := ∃ p, Opn c.C c.T false p ∧ p.me = r
def fe (r r' : Nat) : Prop := c.X.run r ∧ c.X.hf r = true ∧ c.π (.feW r) (.feW r') ∧ ((∃ f, c.ff r r' f ∧ c.symm.ff r' r f) ∨ c.op r r' ∨
  .clW (c.X.pl r).chg.cls ∉ vis c.on c.C c.T ∨ (c.on .kOfee = true ∧ (r, (c.X.pl r).chg) ∈ fees c.T ∧ .feW r ∈ vis c.on c.C c.T))
def cl (r j r' j' : Nat) : Prop := j < c.X.c r ∧ c.am r (j * c.X.C) r' (j' * c.X.C) ∧
  (j + 1 = c.X.c r ∧ c.X.hf r = true → (c.fe r r' ∧ c.symm.fe r' r) ∧ j' + 1 = c.Y.c r')
def nt (m m' : Nt) : Prop := c.X.sc m ∧ DM c.R (opening m) (opening m') ∧ opened c.on c.C c.T m = true
def ls (m m' : Nt) (e : Nat) : Prop := c.X.sc m ∧ m.key.isSome ∧ e < 2 ^ 64 ∧ m ∈ notes c.T ∧ c.Rb (1, nfn m e) (1, nfn m' e)
def ky (l : Nat) (a a' : Acct) : Prop := l ≤ 3 ∧ c.R (2, kn l a) (2, kn l a') ∧
  (l = 2 → a ∈ paks c.C c.T ∧ c.R (2, kn 0 a) (2, kn 0 a')) ∧ (l = 3 → (∃ r t, c.prs r ∧ c.X.sp r t ∧ (c.X.at_ r t).n.key = some a) ∨ c.hx a) ∧
  (l = 0 → ((vis c.on c.C c.T).contains (.key a.1 a.2) || pak c.on c.C c.T a) = true)
/-- memo words; named seeds of notes (name 4 (k + 1), coin (3 k + 2, 0)); proof bytes -/
def atm (x x' : Nat × Nat) : Prop := (∃ m i m' i', x = (6 * m + 1, i) ∧ x' = (6 * m' + 1, i') ∧ c.π (.memo m i) (.memo m' i')) ∨
  (∃ k k', x = (3 * k + 2, 0) ∧ x' = (3 * k' + 2, 0) ∧ Sh c.C c.T (.seed (4 * (k + 1))) ∧
    c.Rb (2, .clW (4 * (k + 1))) (2, .clW (4 * (k' + 1))) ∧ c.Rb (2, .rcm (4 * (k + 1))) (2, .rcm (4 * (k' + 1)))) ∨
  ∃ v v', x = (6 * c.rx v + 4, 0) ∧ x' = (6 * c.ry v' + 4, 0) ∧ c.Rb (0, .rel v) (0, .rel v')
def lk' (r j r' j' : Nat) : Prop := c.lk r j r' j' ∨ (c.op r r' ∧ c.symm.op r' r ∧ j = j' ∧ j < c.X.c r)
def al : Al where
  am r t r' t' := c.am r t r' t' ∧ c.symm.am r' t' r t
  cl r t r' t' := c.cl r t r' t' ∧ c.symm.cl r' t' r t
  lk r t r' t' := c.lk' r t r' t' ∧ c.symm.lk' r' t' r t
  cd := c.cd
  pr r t r' t' e := c.pr r t r' t' e ∧ c.symm.pr r' t' r t e
  ff r r' f := c.ff r r' f ∧ c.symm.ff r' r f
  fe r r' := c.fe r r' ∧ c.symm.fe r' r
  rh := c.rh
  op r r' := c.op r r' ∧ c.symm.op r' r
  prs r r' := (c.op r r' ∧ c.prs r) ∧ (c.symm.op r' r ∧ c.symm.prs r')
  pa p p' := c.Rb (2, .party p) (2, .party p') ∧ c.symm.Rb (2, .party p') (2, .party p)
  ac := c.ac
  pf := c.pf
  kf := c.kf
  nt m m' := c.nt m m' ∧ c.symm.nt m' m
  ls m m' e := c.ls m m' e ∧ c.symm.ls m' m e
  ky l a a' := c.ky l a a' ∧ c.symm.ky l a' a
  atm x x' := c.atm x x' ∧ c.symm.atm x' x
theorem al_symm : c.al.symm = c.symm.al := by
  simp only [Al.symm, al, Al.mk.injEq]
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> (funext; exact propext And.comm)
/-- The world carries the objects of the events, under the names of L0. -/
structure Fits : Prop where
  wf : c.X.WF
  wn : WN c.X
  idn : ∀ a ∈ notes c.T, ∀ m, c.X.sc m → a.id = m.id → AllowedLeakage.SymbolicName.cm a = AllowedLeakage.SymbolicName.cm m
  fees : ∀ q ∈ fees c.T, c.X.hf q.1 = true → q.2 = (c.X.pl q.1).chg
  ix : ∀ r t u, t < c.X.n r → u < c.X.n r → c.ix r t = c.ix r u → t = u
  rx : ∀ v u, .rel v ∈ vis c.on c.C c.T → .rel u ∈ vis c.on c.C c.T → c.rx v = c.rx u → v = u
/-- Good.sd; proved below for the names of L0 (sd_0) -/
def Sd : Prop := ∀ m r t x', c.X.sc m → c.X.src m.cls = .out r t → c.al.atm (c.X.sd m.cls) x' →
  (∀ m', c.al.nt m m' → x' = c.Y.sd m'.cls ∧ ∃ r' t', c.Y.src m'.cls = .out r' t') ∧
  ((∃ r' t' e, c.al.pr r t r' t' e) → (∃ d d', c.al.nt d d' ∧ d.cls = m.cls) ∨ ∃ a, m.key = some a ∧ (∀ a', ¬c.al.ky 0 a a') ∧ ∀ p', ¬c.al.pa a.1 p')
structure Fit0 : Prop where
  sd : ∀ k r t, c.X.src k = .out r t → (∀ j, k = 4 * (j + 1) → c.X.sd k = (3 * j + 2, 0)) ∧ ((∃ j, k = 4 * (j + 1)) ∨ (c.X.sd k).1 % 3 = 0)
  nam : ∀ m j, m.cls = 4 * (j + 1) → c.X.sc m → m.grp = m.cls ∧ ∃ r t, c.X.src m.cls = .out r t
/-- What L0 does not give, one item a line. -/
structure ExtraR (Rk : Term → Term → Prop) : Prop where
  C : c.X.C = c.Y.C
  sd : c.Sd
  fresh : Fresh c.X.toWd (fK c.X c.Y c.al)
  hk : ∀ i, Rk (c.X.hk i) (c.Y.hk i)                                        -- hostile words by equal recipes
  adv : ∀ m, c.X.sc m → c.X.src m.cls = .adv → ∃ d d', c.al.nt d d' ∧ d.cls = m.cls ∧ d.key = m.key ∧ c.Y.src d'.cls = .adv ∧
    Rk (c.X.psi d.cls) (c.Y.psi d'.cls) ∧ Rk (c.X.rcm d.cls) (c.Y.rcm d'.cls)
  u : ∀ r r', c.al.op r r' → (c.X.pl r).ext.coin = (c.Y.pl r').ext.coin                  -- jobs; presses show it
  run : ∀ r r', c.al.op r r' → c.X.hf r = c.Y.hf r' ∧ c.X.rng r = c.Y.rng r' ∧ c.X.gnd r = c.Y.gnd r' ∧
    RhoOK c.X c.Y c.al r r' ∧ ∀ j, j < c.X.c r → c.X.nums r j = c.Y.nums r' j            -- otherwise functions of kinds, values
  kc : ∀ r r', c.al.fe r r' → On c.al (c.X.pl r).chg.cls → (c.X.pl r).cap = (c.Y.pl r').cap → (∃ j j', c.al.lk r j r' j') → c.X.kc r = c.Y.kc r'
  rh : ∀ r r', c.rh r r' → c.X.rs r = some r ∧ ∀ s, c.rh r s ∨ c.al.op r s → r' = s
  lk : ∀ r j r' j', c.lk r j r' j' → c.al.cl r j r' j' ∧ RhoOK c.X c.Y c.al r r' ∧ c.X.nums r j = c.Y.nums r' j' ∧
    ∀ i, i < c.X.C → j * c.X.C + i < c.X.n r → c.al.am r (j * c.X.C + i) r' (j' * c.X.C + i)
  cd : ∀ r t r' t', c.cd r t r' t' → c.al.am r t r' t' ∧ (c.X.at_ r t).spend = false ∧ c.al.nt (c.X.at_ r t).n (c.Y.at_ r' t').n
  pa : ∀ p p', c.al.pa p p' → c.ac p p'
  ac : ∀ p p', c.ac p p' → (∀ q', c.ac p q' → p' = q') ∧ (∀ a a', c.al.ky 3 a a' → a.1 = p → a'.1 = p') ∧
    ∀ r r', c.al.prs r r' → c.X.tf r = false → c.X.own r = p → c.Y.own r' = p'
  tf : ∀ r r', c.al.prs r r' → c.X.tf r = c.Y.tf r'                                       -- a function of kinds
  pf : ∀ r r', c.pf r r' → c.al.prs r r'
  kf : ∀ r r', c.kf r r' → c.pf r r' ∧ ∀ q, c.X.ok r q → All2 (RK c.X c.Y c.al) (c.X.arg r (c.X.ci r q)) (c.Y.arg r' (c.Y.ci r' q))
abbrev Extra : Prop := c.ExtraR (RK c.X c.Y c.al)
end Cx

theorem MoveVerdicts.len {R : α → β → Prop} {l m} (h : All2 R l m) : l.length = m.length := by induction h <;> simp [*]
theorem MoveVerdicts.get {R : α → β → Prop} {l m} (h : All2 R l m) (a b) : ∀ t, t < l.length → R (l.getD t a) (m.getD t b) := by
  induction h with
  | nil => intro t h; simp at h
  | cons p _ ih => intro t h; cases t with
    | zero => simpa using p
    | succ t => simpa using ih t (by simpa using h)
theorem dm_open {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {m m' : Nt} (h : DM R (opening m) (opening m')) :
    m.v = m'.v ∧ R (2, .clW m.cls) (2, .clW m'.cls) ∧ R (2, .rcm m.grp) (2, .rcm m'.grp) ∧ match m.key, m'.key with
    | some a, some a' => R (2, kn 0 a) (2, kn 0 a') | none, none => m.hk = m'.hk | _, _ => False := by
  rcases e : m.key with _ | ⟨p, j⟩ <;> rcases e' : m'.key with _ | ⟨q, i⟩ <;>
    simp [opening, Doc.tup, Doc.list, e, e', keyD, Int.natCast_inj, kn] at h ⊢ <;> simp [h]
theorem Cx.rb_symm {c : Cx} {x y} (h : c.Rb x y) : c.symm.Rb y x := ⟨h.1, h.2.2, h.2.1⟩
theorem Cx.dm_symm {c : Cx} {d d'} (h : DM c.Rb d d') : DM c.symm.Rb d' d := h.symm.mono fun _ _ _ _ h => Cx.rb_symm h

theorem cm_data {a m : Nt} (e : AllowedLeakage.SymbolicName.cm a = AllowedLeakage.SymbolicName.cm m) : a.v = m.v ∧ a.cls = m.cls ∧ a.grp = m.grp ∧ a.key = m.key ∧ (a.key = none → a.hk = m.hk) := by
  simp [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.clW, Int.natCast_inj] at e
  obtain ⟨v, k, s, g⟩ := e
  refine ⟨v, s, g, ?_⟩
  rcases p : a.key with _ | ⟨p, j⟩ <;> rcases q : m.key with _ | ⟨q, i⟩ <;>
    simp [AllowedLeakage.SymbolicName.pkn, AllowedLeakage.SymbolicName.pk, AllowedLeakage.SymbolicName.ak, AllowedLeakage.SymbolicName.nk, p, q, H, Term.ofList, Int.natCast_inj] at k ⊢ <;> omega
theorem opening_eq {a m : Nt} (e : AllowedLeakage.SymbolicName.cm a = AllowedLeakage.SymbolicName.cm m) : opening a = opening m := by
  obtain ⟨v, s, g, k, h⟩ := cm_data e
  unfold opening; rw [v, s, g, ← k]; cases q : a.key
  · simp [h q]
  · simp
theorem rb_opened {c : Cx} {m m'} (h : DM c.Rb (opening m) (opening m')) : opened c.on c.C c.T m = true := by
  obtain ⟨_, p, q, k⟩ := dm_open h
  have p := p.2.1; have q := q.2.1; simp only at p q
  cases e : m.key <;> cases e' : m'.key <;> simp only [e, e'] at k <;> simp [opened, p, q, e]
  exact .inl k.2.1
theorem nt_of {c : Cx} {m m'} (s : c.X.sc m) (s' : c.Y.sc m') (h : DM c.Rb (opening m) (opening m')) : c.al.nt m m' :=
  ⟨⟨s, h.mono fun _ _ _ _ h => h.1, rb_opened h⟩, s', (Cx.dm_symm h).mono fun _ _ _ _ h => h.1, rb_opened (Cx.dm_symm h)⟩
variable {c : Cx} (S : Std c.on) (d : DL c.on c.C c.T c.T' c.R c.π) (F : c.Fits) (F' : c.symm.Fits) {Rk : Term → Term → Prop} (E : c.ExtraR Rk)
include S d F F' E
theorem good : GoodR c.X c.Y c.al Rk := by
  have nt : ∀ {m m'}, c.al.nt m m' → ∀ a a', m.key = some a → m'.key = some a' → c.al.ky 0 a a' := fun {m m'} h a a' e e' => by
    have := (dm_open h.1.2.1).2.2.2; simp only [e, e'] at this
    have p := h.1.2.2; have q := h.2.2.2; simp only [opened, e, e', Bool.and_eq_true, Option.all_some] at p q
    exact ⟨⟨by omega, this, by simp, by simp, fun _ => p.2⟩, by omega, this, by simp, by simp, fun _ => q.2⟩
  have n : ∀ {r r'}, c.al.op r r' → c.X.n r = c.Y.n r' := fun h => by
    have := MoveVerdicts.len h.1.2.2.1; simp only [Cx.acts, List.length_map, List.length_range] at this; exact this
  have cc : ∀ {r r'}, c.al.op r r' → c.X.c r = c.Y.c r' := fun h => by simp only [LeakWd.c, n h, E.C]
  have oa : ∀ {r r' t}, c.al.op r r' → t < c.X.n r → c.oa (c.orig r t) (c.symm.orig r' t) := fun {r r' t} h l => by
    have := MoveVerdicts.get h.1.2.2.1 default default t (by simpa [Cx.acts] using l)
    have l' : t < c.symm.X.n r' := n h ▸ l
    simpa [Cx.acts, List.getD_eq_getElem?_getD, l, l'] using this
  have am : ∀ {r r' t}, c.al.op r r' → t < c.X.n r → c.al.am r t r' t := fun h l =>
    ⟨⟨h.1.1, l, (oa h l).2.1⟩, h.2.1, n h ▸ l, (oa h l).2.1⟩
  have fe : ∀ {r r'}, c.al.op r r' → c.X.hf r = true → c.al.fe r r' := fun h f =>
    have f' := (E.run _ _ h).1 ▸ f
    ⟨⟨h.1.1, f, (h.1.2.2.2 f f').1, .inr (.inl h.1)⟩, h.2.1, f', (h.1.2.2.2 f f').1, .inr (.inl h.2)⟩
  have cl : ∀ {r r' j}, c.al.op r r' → j < c.X.c r → c.al.cl r j r' j := fun {r r' j} h l => by
    have : j * c.X.C < c.X.n r := by
      have := (Nat.le_div_iff_mul_le F.wf.C).1 (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at this; have := F.wf.C; omega
    refine ⟨⟨l, (am h this).1, fun q => ⟨fe h q.2, cc h ▸ q.1⟩⟩, cc h ▸ l, ?_, fun q => ⟨(fe h ((E.run _ _ h).1 ▸ q.2)).symm, (cc h).symm ▸ q.1⟩⟩
    have := (am h this).2; rwa [E.C] at this
  refine ⟨E.C, fun _ _ _ _ h => ⟨h.1.1, h.1.2.1⟩, fun _ _ _ _ _ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2.1⟩, fun r j r' j' h => ⟨h.1.1, ⟨h.1.2.1, ?_⟩, h.1.2.2⟩,
    fun r r' h => ⟨h.1.1, h.1.2.1, E.kc r r' h⟩,
    fun r r' f h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, .inl ⟨f, h⟩⟩, h.2.1, h.2.2.1, h.2.2.2.1, .inl ⟨f, h.2, h.1⟩⟩,
    E.rh, fun r j r' j' h => ?_, E.cd, fun r r' h => ?_, fun r r' h => ⟨⟨h.1.1, h.2.1⟩, E.tf r r' h⟩, E.pf, E.kf, fun m m' h => ?_,
    fun _ _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, fun l a a' h => ⟨h.1.1, fun b => ?_, fun b => ?_⟩, E.adv, ?_, E.sd, E.pa, E.ac, E.fresh⟩
  · have := h.2.2.1; rw [E.C]; exact this
  · rcases h.1 with k | ⟨p, q, rfl, l⟩
    · exact E.lk _ _ _ _ k
    · have k := E.run r r' ⟨p, q⟩; exact ⟨cl ⟨p, q⟩ l, k.2.2.2.1, k.2.2.2.2 j l, fun i _ l => am ⟨p, q⟩ l⟩
  · have k := E.run r r' h
    refine ⟨fun f => ?_, k.2.2.1, ⟨h.1.1, n h, k.2.1, fun j l => ⟨.inr ⟨h.1, h.2, rfl, l⟩, .inr ⟨h.2, h.1, rfl, cc h ▸ l⟩⟩⟩, E.u r r' h, fun t l => ?_⟩
    · have f' := k.1 ▸ f; have o := (h.1.2.2.2 f f').2
      exact nt_of (F.wf.scF r 0 h.1.1 f).1 (F'.wf.scF r' 0 h.2.1 f').1 o
    · have o := oa h l; have l' : t < c.Y.n r' := n h ▸ l
      have s := (F.wf.scA r t h.1.1 l).1; have s' := (F'.wf.scA r' t h.2.1 l').1
      refine ⟨o.1, nt_of s s' o.2.2.1, fun a a' p e e' => ?_, am h l⟩
      have : DM c.Rb (akD (c.X.at_ r t).n.key) (akD (c.Y.at_ r' t).n.key) := o.2.2.2 p
      rw [e, e'] at this; simp only [akD, dm_w] at this
      exact ⟨⟨by omega, this.1, by simp, by simp, by simp⟩, by omega, this.1, by simp, by simp, by simp⟩
  · have k := dm_open h.1.2.1
    refine ⟨h.1.1, k.1, ?_⟩
    have k := k.2.2.2; have z := nt h
    cases e : m.key <;> cases e' : m'.key <;> simp only [e, e'] at k ⊢
    · exact ⟨k, k ▸ E.hk _⟩
    · exact z _ _ e e'
  · have k := h.1.2.1; rw [show kn l = kn 1 by funext a; simp [kn]; omega] at k
    exact ⟨⟨by omega, k, by simp, by simp, by simp⟩, by omega, k, by simp, by simp, by simp⟩
  · have k := h.1.2.2.1 b; have k' := h.2.2.2.1 b
    exact ⟨⟨by omega, k.2, by simp, by simp, fun _ => by simp [pak, k.1]⟩, by omega, k.2, by simp, by simp, fun _ => by simp [pak, k'.1]⟩
  · rintro x x' y' ⟨⟨m, i, m', i', rfl, rfl, p⟩ | ⟨m, m', rfl, rfl, _, p, _⟩ | ⟨m, m', rfl, rfl, p⟩, _⟩
      ⟨⟨n, j, n', j', e, rfl, q⟩ | ⟨n, n', e, rfl, _, q, _⟩ | ⟨n, n', e, rfl, q⟩, _⟩ <;> simp only [Prod.mk.injEq] at e <;> (try omega)
    · have := (d.B _ _ _ _ p q).1 (by simp; omega); simp at this; simp [this]
    · have := (d.B _ _ _ _ (d.pi _ _ p.1 (by simp) (by simp)) (d.pi _ _ q.1 (by simp) (by simp))).1 (by simp; omega); simp at this ⊢; omega
    · obtain rfl := F.rx m n p.2.1 q.2.1 (by omega)
      have := (d.B _ _ _ _ (d.pi _ _ p.1 (by simp) (by simp)) (d.pi _ _ q.1 (by simp) (by simp))).1 rfl; simp at this; rw [this]
omit E
omit S d F F' in
theorem key_known {m : Nt} (kn : ¬∃ a, m.key = some a ∧ (∀ a', ¬c.al.ky 0 a a') ∧ ∀ p', ¬c.al.pa a.1 p') :
    m.key.all (fun a => (vis c.on c.C c.T).contains (.key a.1 a.2) || pak c.on c.C c.T a) = true := by
  cases g : m.key with
  | none => rfl
  | some a =>
    by_cases y : ∃ a', c.al.ky 0 a a'
    · exact y.choose_spec.1.2.2.2.2 rfl
    · obtain ⟨p', y⟩ : ∃ p', c.al.pa a.1 p' := Classical.byContradiction fun n => kn ⟨a, g, fun a' h => y ⟨a', h⟩, fun p' h => n ⟨p', h⟩⟩
      have := y.1.2.1; simp only at this; simp [pak, this]
/-- an opened output whose pair is seen is matched with the output at the same place -/
theorem nt_pr {r t r' t' e} (h : c.al.pr r t r' t' e) (s : (c.X.at_ r t).spend = false) (o : opened c.on c.C c.T (c.X.at_ r t).n = true) :
    (c.Y.at_ r' t').spend = false ∧ c.al.nt (c.X.at_ r t).n (c.Y.at_ r' t').n := by
  have p := h.1.2.2.2 _ (.inl rfl); simp only [n0, s, Bool.false_eq_true, if_false] at p
  obtain ⟨a, m, b, n, i, q, k, ob⟩ := k_cm S d h.1.2.2.1 (p.elim (·.2.1) (·.2.1)) o
  have q := d.pi _ _ q (by simp) (by simp)
  have pi : ∀ {x y}, c.Rb (0, x) (0, y) → c.π x y := fun h => d.pi _ _ h.1 (by simp) (by simp)
  have := p.imp (fun p => (d.B _ _ _ _ q (pi p)).1 rfl) fun p => (d.B _ _ _ _ q (pi p)).1 rfl
  have sn := (F.wf.scA r t h.1.1.1 h.1.1.2.1).1; have sn' := (F'.wf.scA r' t' h.2.1.1 h.2.1.2.1).1
  cases z : (c.Y.at_ r' t').spend <;> simp [z, n1, nfn] at this
  have eb := F'.idn b n _ sn' this; have db := cm_data eb
  rw [opening_eq (F.idn a m _ sn i), opening_eq eb] at k
  refine ⟨rfl, ⟨sn, k, o⟩, sn', k.symm, ?_⟩
  simp only [opened, db.2.1, db.2.2.1, db.2.2.2.1] at ob; exact ob
theorem sd_0 (N : c.Fit0) (N' : c.symm.Fit0) : c.Sd := by
  intro m r t x' s o a
  obtain ⟨z, w⟩ := N.sd _ r t o
  obtain ⟨k, k', rfl, e, p, q⟩ : ∃ k k', x' = (3 * k' + 2, 0) ∧ m.cls = 4 * (k + 1) ∧
      c.Rb (2, .clW (4 * (k + 1))) (2, .clW (4 * (k' + 1))) ∧ c.Rb (2, .rcm (4 * (k + 1))) (2, .rcm (4 * (k' + 1))) := by
    rcases a.1 with ⟨_, _, _, _, e, _⟩ | ⟨k, k', e, e', a⟩ | ⟨_, _, e, _⟩ <;> rcases w with ⟨j, w⟩ | w <;>
      first | (rw [e] at w; simp at w; omega) | (rw [e] at w; simp at w; done) | (rw [z j w] at e; simp at e; first | omega | exact ⟨k, k', e', by omega, a.2⟩)
  refine ⟨fun m' h => ?_, fun ⟨r', t', e', h⟩ => ?_⟩
  · have u : m'.cls = 4 * (k' + 1) := by
      have := (d.B _ _ _ _ (d.pi _ _ (dm_open h.1.2.1).2.1 (by simp) (by simp)) (d.pi _ _ p.1 (by simp) (by simp))).1 (by simp [e]); simpa using this
    obtain ⟨_, r', t', v⟩ := N'.nam m' k' u h.2.1
    exact ⟨((N'.sd _ r' t' v).1 k' u).symm, r', t', v⟩
  by_cases kn : ∃ a, m.key = some a ∧ (∀ a', ¬c.al.ky 0 a a') ∧ ∀ p', ¬c.al.pa a.1 p'
  · exact .inr kn
  obtain ⟨u, ⟨l, sp⟩, c1, c2, c3⟩ := F.wf.srcO m r t s o
  refine .inl ⟨_, _, (nt_pr S d F F' h sp ?_).2, c1.symm⟩
  have p := p.2.1; have q := q.2.1; simp only at p q
  simp only [opened, ← c1, ← c3, ← (pkn_inj c.X c2).1, (N.nam m k e s).1, e, Bool.and_eq_true, List.contains_iff_mem, p, q, true_and]
  exact key_known kn
end LedgerRules.Priv.TallyMatch
