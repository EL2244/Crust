import LedgerRules.LeakAlignmentHeights
/-! The recursive design's leak, in which the ledger's events may hold lists. -/
section
/-! The design's leak: events of a passive run by name; the naming premises of the privacy theorem. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.ListEvents
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable (g : CoreLeakView.Dial) (s : CoreLeakView.S)
abbrev qK (k : Nat) : AllowedLeakage.Plan := (s.t.plan k).q
def ClN (k : Nat) : Prop := (s.t.plan k).no = 0 ∧ (s.t.plan k).closed = true
def FoN (f : Form) : Prop := ∃ k e fee a, ClN s k ∧ f = CoreLeakView.tagF g (CoreLeakView.formOf s k e fee, a) ∧ e + 1 < 2 ^ 64 ∧ fee ≤ (qK s k).cap
def jobF (r fee : Nat) : Form := ⟨qK s r, 0, fee, (qK s r).chg, [], [], true⟩
/-- a form of an honest plan in an object of the coalition: whole, or plan words only -/
def HfN (f : Form) : Prop := ∃ r, ClN s r ∧ (f = CoreLeakView.formOf s r f.e f.fee ∧ f.e + 1 < 2 ^ 64 ∧ f.fee ≤ (qK s r).cap ∨
  f = { CoreLeakView.formOf s r 0 f.fee with skip := [(qK s r).me] })
open Classical in
def LfN : LEv → Prop
  | .send _ st => ∀ f ∈ st.forms, FoN g s f | .block _ _ _ ss => ∀ st ∈ ss, ∀ f ∈ st.forms, FoN g s f | .held fs => fs.filter (fun f => ¬HfN s f) = []
  | .notes ns => ∀ n ∈ ns, scK s n | .read _ _ _ _ xs => ∀ q ∈ xs, ∀ n ∈ q.2.notes, scK s n
  | .job _ f _ => ∃ r fee, ClN s r ∧ f = jobF s r fee | .plan k _ p _ => (k = .press ∨ k = .plan) ∧ ∃ r, ClN s r ∧ p = qK s r
  | .seed k => ∃ j, k = 4 * (j + 1) | .list _ _ _ vs => ∀ n ∈ vs.flatMap (fun v => (v.1 ++ v.2).flatMap (·.2.notes)), scK s n | _ => True
theorem held_iff {g s fs} : LfN g s (.held fs) ↔ ∀ f ∈ fs, HfN s f := by simp [LfN]
def unO : LEv → LEv | .oracle p => .pak (p, 0) | z => z
theorem unO_pak {z a} (h : unO z = .pak a) : z = .pak a ∨ z = .oracle a.1 := by cases z <;> cases h <;> simp
def opens : LEv → Prop | .job .. | .plan .. => True | _ => False
/-- an event of a passive run and the items beside it -/
def ShN (z : LEv) (e : CoreLeakView.Ex) : Prop := (∀ x ∈ flat z, LfN g s x) ∧ match e with
  | .opened k r => ClN s r ∧ ((k = .job ∧ ∃ t fee a, z = .job t (jobF s r fee) a) ∨ (k = .press ∨ k = .plan) ∧ ∃ t b, z = .plan k t (qK s r) b)
  | .host p => ∃ a, unO z = .pak a ∧ a.1 = p
  | _ => ∀ x ∈ flat z, ¬opens x
def rxK (τ : List Nat) (v : Nat) : Nat := τ.getD v (τ.sum + 1 + v)
theorem rxK_inj {τ : List Nat} (h : τ.Pairwise (· < ·)) {v u} (e : rxK τ v = rxK τ u) : v = u := by
  have le : ∀ i (l : i < τ.length), τ[i] ≤ τ.sum := fun i l => by
    have : ∀ (l : List Nat) a, a ∈ l → a ≤ l.sum := fun l => by induction l <;> simp; rename_i ih; exact fun a m => by have := ih a m; omega
    exact this _ _ (List.getElem_mem l)
  have p := List.pairwise_iff_getElem.1 h
  unfold rxK at e; by_cases a : v < τ.length <;> by_cases b : u < τ.length <;> simp [List.getD_eq_getElem?_getD, a, b] at e
  · rcases Nat.lt_trichotomy v u with l | l | l
    · have := p v u a b l; omega
    · exact l
    · have := p u v b a l; omega
  · have := le v a; omega
  · have := le u b; omega
  · exact e
/-- the world c.X is that of the ledger s -/
structure KX (c : Cx) : Prop where
  on : c.on = CoreLeakView.on g ∧ c.T = CoreLeakView.lower g s c.C
  ok : SOk s
  len : s.ex.length = s.t.out.length
  sh : ∀ z ∈ zs s, ShN g s z.1 z.2
  wf : c.X.WF
  sk : c.X.pl = plK s ∧ c.X.cf = cfK s ∧ c.X.src = srcK s ∧ c.X.sc = scK s ∧ c.X.run = runK s ∧ c.ix = ixK s
  one : ∀ r, c.X.hf r = true ∧ c.X.rs r = some r ∧ c.X.kc r = (ax s (r / 2)).cap ∧ c.X.own r = (s.t.plan (r / 2)).p
  rx : ∀ v u, c.rx v = c.rx u → v = u
  cl : ∀ k, ClN s k → let r := 2 * k; let q := qK s k; c.X.tf r = !CoreLeakView.spends s k ∧
    (∀ t, c.X.gnd r = some t ↔ q.ext.coin = 0 ∧ t < c.X.n r ∧ ixK s r t = 0) ∧ (∀ t, c.X.sp r t → (c.X.acc r t).1 = c.X.own r) ∧ q.net = q.pub ∧
    c.X.rng r = limbs 0 (uu (c.X.c r)) 0 0 ∧ ∀ j, let y := c.X.run_ r (0 - ofInt q.pub) (q.ext.coin == 0) j
      c.X.nums r j = limbs y.1 (uu y.2.toNat) (x1K s g.win k) 0
  seeds : ∀ y ∈ s.seeds, scK s y.1 ∧ (∃ r t, c.X.src y.1.cls = .out r t) ∧ ∀ j, y.2 = j + 1 → c.X.sd y.1.cls = (3 * j + 2, 0)
  sd : ∀ k r t, c.X.src k = .out r t → (c.X.sd k).1 % 3 = 0 ∨ ∃ j, c.X.sd k = (3 * j + 2, 0) ∧ ((c.X.at_ r t).n, j + 1) ∈ s.seeds
def lastK (C : List LedgerRules.Role) : List Nt := let v := (leakN (CoreLeakView.on g) C s.t.out.reverse).words
  ((s.seeds.filter fun y => v.contains (.rcm (4 * y.2)) && v.contains (.pad y.1.id) &&
    y.1.key.all fun a => v.contains (.key a.1 a.2) || v.contains (.party a.1)).map (·.1)).eraseDups
variable {g s} {c : Cx} (k : KX g s c)
include k
theorem zs_fst : (zs s).map (·.1) = s.t.out.reverse := by rw [zs, List.map_reverse, List.map_fst_zip (by rw [k.len]; exact Nat.le_refl _)]
theorem T_eq : c.T = (zs s).map (·.1) ++ [.notes (lastK g s c.C)] := by rw [zs_fst k, k.on.2]; rfl
theorem lf {z x} (m : z ∈ c.T) (f : x ∈ flat z) : LfN g s x := by
  rw [T_eq k, List.mem_append, List.mem_map, List.mem_singleton] at m
  rcases m with ⟨y, m, rfl⟩ | rfl
  · exact (k.sh y m).1 x f
  · simp only [flat, List.mem_singleton] at f; subst f; intro n m
    simp only [lastK, List.mem_eraseDups, List.mem_map, List.mem_filter] at m; obtain ⟨y, m, rfl⟩ := m; exact (k.seeds y m.1).1
theorem run2 {r} (h : ClN s r) : runK s (2 * r) ∧ 2 * r / 2 = r := ⟨⟨by omega, by rw [show 2 * r / 2 = r by omega]; exact h.1⟩, by omega⟩
theorem nK (r) : c.X.n r = (wireK s r).length := by simp [LeakWd.n, k.sk.1, plK]
theorem origK {r t a} (e : (wireK s r)[t]? = some a) : c.orig r t = a := by
  have := (wire_r k.ok e).1
  simp only [Cx.orig, LeakWd.at_, k.sk.1, k.sk.2.2.2.2.2, plK, ixK, List.getD_eq_getElem?_getD, List.getElem?_map, e, Option.map_some, Option.getD_some]
  cases a; simp at this; simp [this]
theorem actsK (r) : c.acts r = wireK s r := List.ext_getElem (by simp [Cx.acts, nK k]) fun t a b => by
  simp only [Cx.acts, List.getElem_map, List.getElem_range]; exact origK k (List.getElem?_eq_getElem b)
theorem q_facts {r} (h : ClN s r) : let q := qK s r; q.f = 2 * r ∧ q.me = 2 * r ∧ Full q ∧ q.ord ≠ [] ∧ wireK s (2 * r) = mine q ∧
    (wireK s (2 * r)).Perm q.acts ∧ 0 < c.X.n (2 * r) ∧ (c.X.pl (2 * r)).chg = q.chg ∧ (c.X.pl (2 * r)).cap = q.cap ∧ (c.X.pl (2 * r)).ext = q.ext ∧
    (∀ f, c.X.cf (2 * r) f = CoreLeakView.chgAt q f) ∧ ∀ n ∈ q.notes, scK s n := by
  have p := k.ok.plan r h.1; have o := p.ord; rw [h.2, if_pos rfl] at o; obtain ⟨u, e⟩ := run2 k h
  have w : wireK s (2 * r) = (qK s r).ord.filterMap ((qK s r).acts[·]?) := by simp [wireK, u, e, ordK, h.2]
  have pm : (wireK s (2 * r)).Perm (qK s r).acts := by
    rw [w]; refine (o.filterMap _).trans (.of_eq ?_)
    generalize (s.t.plan r).q.acts = l; induction l with
    | nil => rfl
    | cons a l ih => simp [List.range_succ_eq_map, List.filterMap_map, Function.comp_def, ih]
  have ar : ∀ a ∈ wireK s (2 * r), a.r = 2 * r ∧ scK s a.n := fun a m => by
    obtain ⟨t, l, rfl⟩ := List.getElem_of_mem m; have := wire_r k.ok (List.getElem?_eq_getElem l); exact ⟨this.1, this.2.1⟩
  refine ⟨p.f.1, p.f.2, fun _ i l => o.mem_iff.2 (List.mem_range.2 l), fun z => ?_, ?_, pm, ?_, by simp [k.sk.1, plK, e], by simp [k.sk.1, plK, e],
    by simp [k.sk.1, plK, e], fun f => by simp [k.sk.2.1, cfK, e], fun n m => ?_⟩
  · have := o.length_eq; have := p.slot.2.2; simp [z] at *; omega
  · rw [mine, ← w]; exact (List.filter_eq_self.2 fun a m => by simp [own, (ar a m).1, p.f.2]).symm
  · rw [nK k, pm.length_eq]; exact p.slot.2.2
  · rcases List.mem_cons.1 m with rfl | m
    · obtain ⟨_, _, _, z, _⟩ := cf_eq k.ok u; exact .inr ⟨2 * r, 0, u, by simpa [plK, e] using z⟩
    · obtain ⟨a, z, rfl⟩ := List.mem_map.1 m; exact (ar a (pm.mem_iff.2 z)).2
/-- every plan in an event is a closed plan, up to the tag -/
theorem plansK {x} (l : LfN g s x) : (∀ p ∈ plans x, ∃ r, ClN s r ∧ p.f = (qK s r).f ∧ p.chg = (qK s r).chg ∧ p.acts = (qK s r).acts) ∧
    ∀ f ∈ forms x, scK s f.chg := by
  have fo : ∀ f, FoN g s f → (∃ r, ClN s r ∧ f.p.f = (qK s r).f ∧ f.p.chg = (qK s r).chg ∧ f.p.acts = (qK s r).acts) ∧ scK s f.chg := by
    rintro _ ⟨r, e, fee, a, h, rfl, _⟩
    exact ⟨⟨r, h, rfl, rfl, rfl⟩, .inr ⟨2 * r, fee, (run2 k h).1, by simp [cfK, CoreLeakView.tagF, CoreLeakView.formOf, (run2 k h).2]⟩⟩
  have ho : ∀ f, HfN s f → (∃ r, ClN s r ∧ f.p.f = (qK s r).f ∧ f.p.chg = (qK s r).chg ∧ f.p.acts = (qK s r).acts) ∧ scK s f.chg := by
    rintro f ⟨r, h, e | e⟩ <;> (try replace e := e.1) <;>
      exact ⟨⟨r, h, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl⟩, .inr ⟨2 * r, f.fee, (run2 k h).1, by rw [cfK, (run2 k h).2]; exact congrArg Form.chg e⟩⟩
  have l' := l
  cases x <;> simp only [plans, forms, LfN, List.mem_map, List.mem_flatMap, List.mem_singleton, List.not_mem_nil, false_and, exists_false, false_imp_iff, implies_true, and_true] at l ⊢
  case send => exact ⟨fun _ ⟨f, m, e⟩ => e ▸ (fo f (l f m)).1, fun f m => (fo f (l f m)).2⟩
  case block => exact ⟨fun _ ⟨f, ⟨t, u, m⟩, e⟩ => e ▸ (fo f (l t u f m)).1, fun f ⟨t, u, m⟩ => (fo f (l t u f m)).2⟩
  case job => obtain ⟨r, fee, h, rfl⟩ := l
              exact ⟨fun _ ⟨f, m, e⟩ => e ▸ m ▸ ⟨r, h, rfl, rfl, rfl⟩, fun f m => m ▸ (q_facts k h).2.2.2.2.2.2.2.2.2.2.2 _ (List.mem_cons_self ..)⟩
  case plan => obtain ⟨_, r, h, rfl⟩ := l; exact fun p m => m ▸ ⟨r, h, rfl, rfl, rfl⟩
  case held => exact ⟨fun _ ⟨f, m, e⟩ => e ▸ (ho f (held_iff.1 l' f m)).1, fun f m => (ho f (held_iff.1 l' f m)).2⟩
theorem notesK {n} (m : n ∈ notes c.T) : scK s n := by
  simp only [notes, List.mem_eraseDups, List.mem_flatMap] at m; obtain ⟨x, ⟨z, a, b⟩, m⟩ := m
  have l := lf k a b; have p := plansK k l
  simp only [notesOf, List.mem_append, List.mem_flatMap, List.mem_map] at m
  rcases m with (m | ⟨f, m, rfl⟩) | ⟨q, m, u⟩
  · split at m
    · exact l n m
    · exact l n m
    · obtain ⟨q, u, v⟩ := List.mem_flatMap.1 m; exact l q u n v
    · cases m
  · exact p.2 f m
  · obtain ⟨r, h, _, e1, e2⟩ := p.1 q m
    exact (q_facts k h).2.2.2.2.2.2.2.2.2.2.2 n (by simpa only [Plan.notes, e1, e2] using u)
theorem fitsK : c.Fits ∧ c.FitShape ∧ c.FitPlan := by
  have id1 : ∀ {m d}, scK s m → scK s d → m.id = d.id → AllowedLeakage.SymbolicName.cm m = AllowedLeakage.SymbolicName.cm d := fun {m d} a b e => by
    obtain ⟨c1, c2, c3, c4⟩ := id_key k.ok a b e
    have p := (sc_v k.ok a).2.1; have q := (sc_v k.ok b).2.1
    simp only [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.rcm, AllowedLeakage.SymbolicName.clW, AllowedLeakage.SymbolicName.pkn, p, q, c1, c2, ← c3]; cases z : m.key <;> simp [c4, z]
  have sh : ∀ {x}, Sh c.C c.T x → LfN g s x := fun ⟨z, a, _, b⟩ => lf k a b
  refine ⟨⟨k.wf, ⟨fun m d a b => ?_, fun r u _ => ?_⟩, fun a m d b e => id1 (notesK k m) (k.sk.2.2.2.1 ▸ b) e, fun q m _ => ?_, fun r t u a b e => ?_,
    fun v u _ _ => k.rx v u⟩, ⟨fun f a => ?_, fun j p a => ?_⟩, fun _ _ _ _ a => ?_, fun _ a => sh a⟩
  · rw [k.sk.2.2.2.1] at a b; refine ⟨id1 a b, fun e => ?_⟩
    obtain ⟨c1, c2, _, c3, c4⟩ := cm_data e
    by_cases n : m.cls % 4 = 3
    · obtain ⟨y, p, rfl⟩ := sc_adv k.ok a n; obtain ⟨z, q, rfl⟩ := sc_adv k.ok b (c2 ▸ n); rw [(((k.ok.got y p).2 z q).2 c2).2 c1]
    obtain ⟨_, p, _⟩ := sc_mk k.ok a n; obtain ⟨_, q, _⟩ := sc_mk k.ok b (c2 ▸ n)
    have p := congrArg AllowedLeakage.Note.id p; have q := congrArg AllowedLeakage.Note.id q
    rw [p, q]; simp only [mkNote, c1, c2, ← c3]; cases z : m.key <;> simp [c4, z]
  · obtain ⟨_, _, _, a, b⟩ := cf_eq k.ok (k.sk.2.2.2.2.1 ▸ u); rw [k.sk.1, k.sk.2.1, a]; simp [b, mkNote]
  · simp only [fees, List.mem_map, List.mem_flatMap] at m; obtain ⟨p, ⟨x, ⟨z, a, b⟩, m⟩, rfl⟩ := m
    obtain ⟨r, h, e1, e2, _⟩ := (plansK k (lf k a b)).1 p m; have := q_facts k h
    simp only [e1, e2, this.1, this.2.2.2.2.2.2.2.1]
  · rw [nK k] at a b; rw [k.sk.2.2.2.2.2] at e
    exact place_inj k.ok (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b) (by simpa [ixK, List.getD_eq_getElem?_getD, a, b] using e)
  · obtain ⟨r, h, b, u, e, l⟩ : ∃ r, ClN s r ∧ f.e + 1 < 2 ^ 64 ∧ (Full (qK s r) → Full f.p) ∧ f.p.f = (qK s r).f ∧
        (f.skip.contains (qK s r).me = false → f.chg = CoreLeakView.chgAt (qK s r) f.fee ∧ f.fee ≤ (qK s r).cap) := by
      rcases a with ⟨t, ⟨x, a, ⟨_, rfl⟩ | ⟨_, _, _, ss, rfl, u⟩⟩, m⟩ | ⟨fs, a, m⟩
      · obtain ⟨r, _, _, _, h, rfl, b, l⟩ := sh a f m; exact ⟨r, h, b, id, rfl, fun _ => ⟨rfl, l⟩⟩
      · obtain ⟨r, _, _, _, h, rfl, b, l⟩ := sh a t u f m; exact ⟨r, h, b, id, rfl, fun _ => ⟨rfl, l⟩⟩
      · obtain ⟨r, h, ⟨e, b, l⟩ | e⟩ := held_iff.1 (sh a) f m
        · exact ⟨r, h, b, by rw [e]; exact id, by rw [e]; rfl, fun _ => ⟨congrArg Form.chg e, l⟩⟩
        · exact ⟨r, h, by rw [e]; exact (by decide : 0 + 1 < 2 ^ 64), by rw [e]; exact id, by rw [e]; rfl, fun z => by rw [e] at z; simp at z⟩
    have q := q_facts k h
    refine ⟨b, u q.2.2.1, fun _ z => ?_⟩
    rw [e, q.1] at z ⊢; rw [q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.1, k.sk.2.2.2.2.1]; exact ⟨(run2 k h).1, l (q.2.1 ▸ z)⟩
  · obtain ⟨r, h, rfl⟩ : ∃ r, ClN s r ∧ p = qK s r := by
      cases j
      · obtain ⟨_, _, _, a, _⟩ := a; exact (sh a).2
      · obtain ⟨_, _, _, a, rfl⟩ := a; obtain ⟨r, _, h, rfl⟩ := sh a; exact ⟨r, h, rfl⟩
    have q := q_facts k h
    rw [q.2.1, actsK k, k.sk.2.2.2.2.1, q.2.2.2.2.2.2.2.1]
    refine ⟨q.2.2.1, (run2 k h).1, fun _ => q.2.2.2.2.1, fun a => ⟨fun m => ⟨q.2.2.2.2.2.1.mem_iff.1 m, ?_⟩, fun m => q.2.2.2.2.2.1.mem_iff.2 m.1⟩, fun _ => ⟨q.1, rfl⟩⟩
    obtain ⟨t, l, rfl⟩ := List.getElem_of_mem m; exact (wire_r k.ok (List.getElem?_eq_getElem l)).1
  · obtain ⟨u, r, h, rfl⟩ := sh a; exact ⟨(q_facts k h).2.2.1, u.imp id .inl⟩
end LedgerRules.Priv.TallyMatch.ListEvents

end
section
/-! The design's leak: the items beside the events give the premises that L0 leaves over. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.ListEvents
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
/-- two ledgers with equal design leaks, and the relations that only the design's leak shows -/
structure KK (g : CoreLeakView.Dial) (s s' : CoreLeakView.S) (c : Cx) (π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) : Prop where
  D : DOk g
  d : DL c.on c.C c.T c.T' c.R c.π
  B : Bij π0
  sub : ∀ a b, c.π a b → π0 a b
  ex : DM π0 (CoreLeakView.extras g s c.C (vK g s c.C)) (CoreLeakView.extras g s' c.C (vK g s' c.C))
  x : KX g s c
  y : KX g s' c.symm
  C : c.X.C = c.Y.C
  ac : ∀ p p', c.ac p p' ↔ π0 (.party p) (.party p') ∧ Au g s c.C p = true ∧ Au g s' c.C p' = true
  rh : ∀ r r', (c.rh r r' ↔ c.al.op r r') ∧ (c.pf r r' ↔ c.al.prs r r') ∧ ¬c.kf r r' ∧ ∀ j j', ¬c.lk r j r' j' ∧ ¬c.cd r j r' j'
  hx : ∀ a, (c.hx a ↔ (.pak a, .host a.1) ∈ zs s) ∧ (c.hy a ↔ (.pak a, .host a.1) ∈ zs s')
variable {g : CoreLeakView.Dial} {s s' : CoreLeakView.S} {c : Cx} {π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop}
theorem KK.symm (k : KK g s s' c π0) : KK g s' s c.symm (flip π0) :=
  ⟨k.D, k.d.symm, fun _ _ _ _ p q => (k.B _ _ _ _ p q).symm, fun a b => k.sub b a, k.ex.symm, k.y, k.x, k.C.symm,
   fun p p' => (k.ac p' p).trans (and_congr_right fun _ => And.comm),
   fun r r' => ⟨(k.rh r' r).1.trans And.comm, (k.rh r' r).2.1.trans And.comm, (k.rh r' r).2.2.1, fun j j' => (k.rh r' r).2.2.2 j' j⟩, fun a => (k.hx a).symm⟩
/-- delivered notes are matched openings, and Rk holds of their words -/
def Ad (c : Cx) (s s' : CoreLeakView.S) (Rk : Term → Term → Prop) : Prop := ∀ y ∈ s.t.got, ∃ y' ∈ s'.t.got, c.al.nt y.2 y'.2 ∧
  Rk (c.X.psi y.2.cls) (c.Y.psi y'.2.cls) ∧ Rk (c.X.rcm y.2.cls) (c.Y.rcm y'.2.cls)
theorem ad_nil {Rk} (e : s.t.got = []) : Ad c s s' Rk := fun y m => by rw [e] at m; cases m
theorem op_n {r r'} (h : c.al.op r r') : c.X.n r = c.Y.n r' := by
  have := MoveVerdicts.len h.1.2.2.1; simp only [Cx.acts, List.length_map, List.length_range] at this; exact this
theorem op_oa {r r' t} (h : c.al.op r r') (l : t < c.X.n r) : c.oa (c.orig r t) (c.symm.orig r' t) := by
  have := MoveVerdicts.get h.1.2.2.1 default default t (by simpa [Cx.acts] using l)
  have l' : t < c.symm.X.n r' := op_n h ▸ l
  simpa [Cx.acts, List.getD_eq_getElem?_getD, l, l'] using this
theorem sum_all2 {S : α → β → Prop} {f : α → Int} {h : β → Int} {l m} (a : All2 S l m) (e : ∀ x y, S x y → f x = h y) : (l.map f).sum = (m.map h).sum := by
  induction a with | nil => rfl | cons p _ ih => simp [e _ _ p, ih]
theorem any_all2 {S : α → β → Prop} {f : α → Bool} {h : β → Bool} {l m} (a : All2 S l m) (e : ∀ x y, S x y → f x = h y) : l.any f = m.any h := by
  induction a with | nil => rfl | cons p _ ih => simp [e _ _ p, ih]
theorem sum_perm {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by induction p <;> simp_all <;> omega
theorem isC_t24 (p ow i r a) : isC (t24 p ow i r a) = ow a.r := by unfold t24; cases ow a.r <;> cases r <;> rfl
variable (k : KK g s s' c π0)
include k
theorem stdK : Std c.on := k.x.on.1 ▸ (std_K k.D).1
theorem visK {a} (n : ∀ i, a ≠ .cm i) (m : a ∈ vis c.on c.C c.T) : a ∈ vK g s c.C := by
  have := vis_words (stdK k) n m; rwa [k.x.on.1, k.x.on.2] at this
def PZ (g : CoreLeakView.Dial) (s s' : CoreLeakView.S) (c : Cx) (π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) (z z' : LEv × CoreLeakView.Ex) : Prop :=
  EM c.on c.C c.Rb z.1 z'.1 ∧ DM π0 (exD g s c.C (exS c.C z)) (exD g s' c.C (exS c.C z'))
theorem posK : All2 (PZ g s s' c π0) (zs s) (zs s') ∧
    Bag2 (fun y y' => π0 (.clW y.1.cls) (.clW y'.1.cls) ∧ π0 (.rcm (4 * y.2)) (.rcm (4 * y'.2))) (sdK g s c.C) (sdK g s' c.C) := by
  have e := k.ex; rw [extras_eq _ _ k.D, extras_eq _ _ k.D, dm_cons] at e
  have p := MoveVerdicts.unmap (MoveVerdicts.unmap (dm_list e.2))
  have q : All2 (EM c.on c.C c.Rb) c.T c.T' := cov_ev k.d.b
  have t := T_eq k.x; have t' : c.T' = _ := T_eq k.y
  rw [t, t'] at q
  exact ⟨MoveVerdicts.and (MoveVerdicts.unmap (MoveVerdicts.unsnoc (by simpa using MoveVerdicts.len p) q).1) p, (dm_bag2 e.1).imp fun _ _ _ _ h => by simpa [Doc.ws, Doc.list] using h⟩
theorem shK {z} (m : z ∈ zs s) (v : seen c.C z.1 = true) {x} (f : x ∈ flat z.1) : Sh c.C c.T x :=
  ⟨z.1, by rw [T_eq k.x]; exact List.mem_append_left _ (List.mem_map_of_mem m), v, f⟩
theorem op_uniq {r r' r''} (a : c.al.op r r') (b : c.al.op r r'') : r' = r'' := by
  have l : 0 < c.X.n r := by have := (Nat.le_div_iff_mul_le k.x.wf.C).1 (k.x.wf.pos _ a.1.1); have := k.x.wf.C; omega
  have := (k.d.B _ _ _ _ (op_oa a l).2.1 (op_oa b l).2.1).1 rfl; injection this
/-- an opened plan and its like at the same move -/
theorem opn_pair {z z' j r} (m : z ∈ zs s) (m' : z' ∈ zs s') (p : PZ g s s' c π0 z z') (v : seen c.C z.1 = true) (e : z.2 = .opened j r) :
    ∃ r', z'.2 = .opened j r' ∧ ClN s r ∧ ClN s' r' ∧ c.al.op (2 * r) (2 * r') ∧
      (j ≠ .job → c.al.prs (2 * r) (2 * r') ∧ ∀ t, c.X.sp (2 * r) t → (c.X.acc (2 * r) t).2 = (c.Y.acc (2 * r') t).2) ∧
      (qK s r).ext.coin = (qK s' r').ext.coin ∧ ((qK s r).ext.coin = 0 → π0 (.plnW (2 * r) 0) (.plnW (2 * r') 0)) ∧
      (CoreLeakView.spends s r = true → j ≠ .job → Au g s c.C (s.t.plan r).p = true → c.ac (s.t.plan r).p (s'.t.plan r').p) := by
  have S := stdK k; have F := fitsK k.x; have F' := fitsK k.y
  obtain ⟨v', q⟩ := p.1 v; have u := p.2; have a := (k.x.sh z m).2; have a' := (k.y.sh z' m').2
  simp only [exS, v, v', if_true, e] at u a
  cases e' : z'.2 <;> simp only [e', exD, Doc.list, List.map, dm_cons, dm_n, no_cons_nil, no_cons_n, no_cons_w, and_false, Int.natCast_inj] at u a'
  rename_i j' r'
  have Q := q_facts k.x a.1; have Q' := q_facts k.y a'.1
  obtain rfl : j = j' := by
    have := u.1; rcases a.2 with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> rcases a'.2 with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> simp at this ⊢
  refine ⟨r', rfl, a.1, a'.1, and_assoc.1 ⟨?_, u.2.2.2.1, fun z => ?_, fun z n w => ?_⟩⟩
  · rw [← Q.2.1, ← Q'.2.1]
    rcases a.2 with ⟨rfl, t, f, n, z1⟩ | ⟨h, t, b, z1⟩ <;> rcases a'.2 with ⟨h', t', f', n', z2⟩ | ⟨h', t', b', z2⟩
    · rw [z1, z2] at q; cases q with | cons q _ =>
      obtain ⟨_, _, i, _, q⟩ := cov_job S (y := .job ..) trivial q; injection i with _ i; subst i
      exact ⟨(cov_op (j := true) S k.d F.2.1 F'.2.1 ⟨t, jobF s r f, n, shK k m v (by rw [z1]; exact .head _), rfl⟩ ⟨t', jobF s' r' f', n', shK k.symm m' v' (by rw [z2]; exact .head _), rfl⟩ q
        (.inl ⟨Q.2.2.2.1, Q'.2.2.2.1⟩)).1, fun n => absurd rfl n⟩
    · rcases h' with h' | h' <;> cases h'
    · subst h'; rcases h with h | h <;> cases h
    · rw [z1, z2] at q; cases q with | cons q _ =>
      have n : (j != .part) = true := by rcases h with rfl | rfl <;> rfl
      obtain ⟨_, _, _, i, _, _, _, q⟩ := cov_plan S (k := j) (y := .plan j t' (qK s' r') b') (by rcases h with rfl | rfl <;> exact S.t _ (by decide)) trivial q
      injection i with i1 _ i2; subst i1 i2
      simp only [n, Bool.true_and, show c.on .index = true by rw [k.x.on.1]; rfl] at q
      have o := cov_op (j := false) S k.d F.2.1 F'.2.1 ⟨j, t, b, shK k m v (by rw [z1]; exact .head _), h⟩ ⟨j, t', b', shK k.symm m' v' (by rw [z2]; exact .head _), h⟩ q (.inl ⟨Q.2.2.2.1, Q'.2.2.2.1⟩)
      refine ⟨o.1, fun _ => ⟨o.2 rfl, fun t sp => ?_⟩⟩
      rw [planD_eq, planD_eq] at q; cases q with | cons q _ =>
      rw [listed_eq S Q.2.2.2.1, listed_eq S Q'.2.2.2.1] at q
      have q := MoveVerdicts.filter (dm_list q) fun _ _ h => dm_isC h
      rw [mine_eq (isC_t24 _ _ _ _), mine_eq (isC_t24 _ _ _ _),
        ← Q.2.2.2.2.1, ← Q'.2.2.2.2.1, ← actsK k.x, ← actsK k.y, ← Q.2.1, ← Q'.2.1] at q
      have l' : t < c.symm.X.n (qK s' r').me := op_n o.1 ▸ sp.1
      have q := MoveVerdicts.get (MoveVerdicts.unmap q) default default t (by simpa [Cx.acts] using sp.1)
      have sp' : (c.symm.X.at_ (qK s' r').me t).spend = true := (op_oa o.1 sp.1).1.symm.trans sp.2
      simp [Cx.acts, List.getD_eq_getElem?_getD, sp.1, l', t24, own, Cx.orig, sp.2, sp', Doc.tup, Doc.list, Int.natCast_inj] at q
      have q := q.2.2.2; unfold LeakWd.acc
      show _ = ((c.symm.X.at_ _ t).n.key.getD (0, 0)).2
      cases p : (c.X.at_ (qK s r).me t).n.key <;> cases p' : (c.symm.X.at_ (qK s' r').me t).n.key <;> simp [p, p'] at q ⊢ <;> omega
  · have := u.2.2.2.2.2.1; rw [← u.2.2.2.1, if_pos z, if_pos z, Q.2.1, Q'.2.1] at this; simpa using this
  · have := u.2.2.2.2.1; rw [if_pos (by simp [z, n, w])] at this
    split at this <;> simp at this
    rename_i y; simp at y; exact (k.ac _ _).2 ⟨this, w, y.2⟩
theorem opn_num {z z' j r j' r'} (p : PZ g s s' c π0 z z') (v : seen c.C z.1 = true) (e : z.2 = .opened j r) (e' : z'.2 = .opened j' r') :
    (ax s r).cap = (ax s' r').cap ∧ x1K s g.win r = x1K s' g.win r' := by
  have u := p.2; simp only [exS, v, (p.1 v).1, if_true, e, e', exD, Doc.list, dm_cons, dm_n, Int.natCast_inj] at u
  refine ⟨u.2.1, ?_⟩; have := u.2.2.1; unfold x1K ax; split <;> split <;> rename_i n n' <;> simp only [n, n', if_true, if_false] at this
  · rfl
  · omega
  · omega
  · rw [Nat.add_right_cancel this]
theorem host_pair {z z' p} (m : z ∈ zs s) (m' : z' ∈ zs s') (q : PZ g s s' c π0 z z') (e : z.2 = .host p) :
    ∃ p', z'.2 = .host p' ∧ c.ac p p' ∧ ∀ a, z.1 = .pak a → ∃ a', z'.1 = .pak a' ∧ a'.1 = p' ∧ c.al.ky 3 a a' := by
  have au : ∀ {s : CoreLeakView.S} {z p}, (z, CoreLeakView.Ex.host p) ∈ zs s → seen c.C z = true → Au g s c.C p = true := fun m v => by
    simp only [Au, aus, Bool.or_eq_true, List.contains_iff_mem, List.mem_filterMap, List.mem_map]; exact .inl ⟨_, ⟨_, m, rfl⟩, by simp [exS, v]⟩
  have a := k.x.sh z m; have a' := k.y.sh z' m'
  obtain ⟨z, _⟩ := z; obtain ⟨z', e'⟩ := z'; simp only at e; subst e; obtain ⟨b, a, o, rfl⟩ := a
  have v : seen c.C z = true := by rcases unO_pak o with e | e <;> simp only at e <;> rw [e] <;> rfl
  obtain ⟨v', w⟩ := q.1 v; have u := q.2
  simp only [exS, v, v', if_true] at u
  cases e' <;> simp [exD, Doc.list] at u
  obtain ⟨b', a', o', rfl⟩ := a'
  refine ⟨_, rfl, (k.ac _ _).2 ⟨u, au m v, au m' v'⟩, ?_⟩
  rintro a rfl; cases o
  rcases unO_pak o' with e | e <;> simp only at e <;> subst e <;> cases w with | cons w _ => ?_
  · obtain ⟨_, i, _, w⟩ := (cov_small (stdK k) (y := .pak _) trivial w).2.1 _ rfl; injection i with i; subst i
    exact ⟨a', rfl, rfl, ⟨by omega, w.1, by simp, fun _ => .inr ((k.hx a).1.2 m), by simp⟩,
      by omega, w.1, by simp, fun _ => .inr ((k.hx a').2.2 m'), by simp⟩
  · obtain ⟨_, i, _⟩ := (cov_small (stdK k) (y := .oracle _) trivial w).2.1 _ rfl; cases i
theorem opn_pos {j p} (o : Opn c.C c.T j p) : ∃ z ∈ zs s, ∃ i r, seen c.C z.1 = true ∧ z.2 = .opened i r ∧ p.me = 2 * r ∧ (j = false → i ≠ .job) := by
  obtain ⟨x, ⟨z, m, v, f⟩, h⟩ : ∃ x, Sh c.C c.T x ∧ ((j = true ∧ ∃ t f a, x = .job t f a ∧ p = f.p) ∨ ∃ i t b, x = .plan i t p b) := by
    cases j
    · obtain ⟨_, _, _, a, _⟩ := o; exact ⟨_, a, .inr ⟨_, _, _, rfl⟩⟩
    · obtain ⟨_, _, _, a, e⟩ := o; exact ⟨_, a, .inl ⟨rfl, _, _, _, rfl, e⟩⟩
  have op : opens x := by rcases h with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  rw [T_eq k.x, List.mem_append, List.mem_map, List.mem_singleton] at m
  rcases m with ⟨y, m, rfl⟩ | rfl
  · have a := (k.x.sh y m).2
    cases e : y.2 <;> simp only [e] at a <;> (try exact absurd op (a x f))
    · obtain ⟨_, a, _⟩ := a; rcases unO_pak a with a | a <;> rw [a] at f <;> cases List.mem_singleton.1 f <;> cases op
    · refine ⟨y, m, _, _, v, e, ?_⟩; have Q := (q_facts k.x a.1).2.1
      rcases a.2 with ⟨rfl, _, _, _, z1⟩ | ⟨u, _, _, z1⟩ <;> rw [z1] at f <;> cases List.mem_singleton.1 f <;>
        rcases h with ⟨rfl, _, _, _, h, rfl⟩ | ⟨_, _, _, h⟩ <;> cases h
      · exact ⟨Q, nofun⟩
      · exact ⟨Q, fun _ => by rcases u with rfl | rfl <;> nofun⟩
  · cases List.mem_singleton.1 f; cases op
end LedgerRules.Priv.TallyMatch.ListEvents

end
section
/-! The recursive design's leak: Extra, the items move by move, and lemmas toward the privacy theorem for that leak. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.ListEvents
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {s s' : CoreLeakView.S} {c : Cx} {π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} (k : KK g s s' c π0)
include k
theorem opn_items {j p} (o : Opn c.C c.T j p) : ∃ a b, p.me = 2 * a ∧ ClN s a ∧ ClN s' b ∧ c.al.op (2 * a) (2 * b) ∧
    (qK s a).ext.coin = (qK s' b).ext.coin ∧ ((qK s a).ext.coin = 0 → π0 (.plnW (2 * a) 0) (.plnW (2 * b) 0)) ∧
    (j = false → CoreLeakView.spends s a = true → Au g s c.C (s.t.plan a).p = true → c.ac (s.t.plan a).p (s'.t.plan b).p) := by
  obtain ⟨z, m, i, a, v, e, me, n⟩ := opn_pos k o
  obtain ⟨z', m', q⟩ := MoveVerdicts.mem (posK k).1 z m
  obtain ⟨b, _, h, h', op, _, u, w, ac⟩ := opn_pair k m m' q v e
  exact ⟨a, b, me, h, h', op, u, w, fun f sp au => ac sp (n f) au⟩
theorem op_items {r r'} (h : c.al.op r r') : ∃ a b, r = 2 * a ∧ r' = 2 * b ∧ ClN s a ∧ ClN s' b ∧ (qK s a).ext.coin = (qK s' b).ext.coin ∧
    ((qK s a).ext.coin = 0 → π0 (.plnW (2 * a) 0) (.plnW (2 * b) 0)) := by
  obtain ⟨j, p, o, rfl⟩ := h.1.2.1
  obtain ⟨a, b, e, u, u', op, w, z, _⟩ := opn_items k o
  exact ⟨a, b, e, op_uniq k h (e ▸ op), u, u', w, z⟩
theorem op_num {a b} (h : c.al.op (2 * a) (2 * b)) : (ax s a).cap = (ax s' b).cap ∧ x1K s g.win a = x1K s' g.win b := by
  obtain ⟨j, p, o, e0⟩ := h.1.2.1
  obtain ⟨z, m, i, a', v, e, me, _⟩ := opn_pos k o; obtain ⟨z', m', q⟩ := MoveVerdicts.mem (posK k).1 z m
  obtain ⟨b', e', _, _, op, _⟩ := opn_pair k m m' q v e
  obtain rfl : a = a' := by omega
  obtain rfl : b = b' := by have := op_uniq k h op; omega
  exact opn_num k q v e e'
theorem op_same {a b} (u : ClN s a) (u' : ClN s' b) (h : c.al.op (2 * a) (2 * b)) :
    (qK s a).cap = (qK s' b).cap ∧ (qK s a).pub = (qK s' b).pub ∧ CoreLeakView.spends s a = CoreLeakView.spends s' b := by
  have Q := q_facts k.x u; have Q' := q_facts k.y u'
  have o := h.1.2.2.1; rw [actsK k.x, actsK k.y] at o
  have cp : (qK s a).cap = (qK s' b).cap := by
    have := (dm_open (h.1.2.2.2 (k.x.one _).1 (k.y.one _).1).2).1
    have p := ((fitsK k.x).1.wn.cap _ h.1.1 (k.x.one _).1).1; have q := ((fitsK k.y).1.wn.cap _ h.2.1 (k.y.one _).1).1
    rw [← Q.2.2.2.2.2.2.2.2.1, ← Q'.2.2.2.2.2.2.2.2.1, ← p, ← q]; exact this
  refine ⟨cp, ?_, ?_⟩
  · rw [← (k.x.cl a u).2.2.2.1, ← (k.y.cl b u').2.2.2.1]; unfold Plan.net
    rw [cp, ← sum_perm (Q.2.2.2.2.2.1.map _), ← sum_perm (Q'.2.2.2.2.2.1.map _), sum_all2 o fun x y z => by rw [z.1, (dm_open z.2.2.1).1]]
  · unfold CoreLeakView.spends; rw [← Q.2.2.2.2.2.1.any_eq, ← Q'.2.2.2.2.2.1.any_eq]; exact any_all2 o fun _ _ z => z.1
theorem gnd_half {r r' t} (h : c.al.op r r') (e : c.X.gnd r = some t) : c.Y.gnd r' = some t := by
  obtain ⟨a, b, rfl, rfl, u, u', w, z⟩ := op_items k h
  obtain ⟨c0, l, i⟩ := ((k.x.cl a u).2.1 t).1 e
  refine ((k.y.cl b u').2.1 t).2 ⟨w ▸ c0, op_n h ▸ l, ?_⟩
  have := (k.B _ _ _ _ (k.sub _ _ (op_oa h l).2.1) (z c0)).1 (by simp [Cx.orig, k.x.sk.2.2.2.2.2, i])
  have y := k.y.sk.2.2.2.2.2; simp only [Cx.orig, y] at this; injection this
theorem sd_K : c.Sd := by
  intro m r t x' sc o a
  have S := stdK k; have F := (fitsK k.x).1; have F' := (fitsK k.y).1
  obtain ⟨j, j', rfl, sd, sh, q⟩ : ∃ j j', x' = (3 * j' + 2, 0) ∧ ((c.X.at_ r t).n, j + 1) ∈ s.seeds ∧ Sh c.C c.T (.seed (4 * (j + 1))) ∧
      c.Rb (2, .rcm (4 * (j + 1))) (2, .rcm (4 * (j' + 1))) := by
    rcases a.1 with ⟨_, _, _, _, e, _⟩ | ⟨j, j', e, e', a⟩ | ⟨_, _, e, _⟩ <;> rcases k.x.sd _ r t o with w | ⟨i, w, v⟩ <;> rw [e] at w <;>
      simp only [Prod.mk.injEq] at w <;> (try omega)
    exact ⟨j, j', e', (show i = j by omega) ▸ v, a.1, a.2.2⟩
  obtain ⟨u, ⟨l, sp⟩, c1, c2, c3⟩ := F.wf.srcO m r t sc o
  refine ⟨fun m' h => ?_, fun ⟨r', t', e', h⟩ => ?_⟩
  · have p : .clW m.cls ∈ vis c.on c.C c.T := by have := h.1.2.2; simp [opened] at this; exact this.1.1
    obtain ⟨y, my, p1, p2⟩ := (posK k).2.mem ((c.X.at_ r t).n, j + 1) (by
      simp only [sdK, List.mem_eraseDups, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
      exact ⟨sd, visK k (by simp) q.2.1, visK k (by simp) (c1 ▸ p)⟩)
    have e1 := (k.B _ _ _ _ p1 (k.sub _ _ (k.d.pi _ _ (dm_open h.1.2.1).2.1 (by simp) (by simp)))).1 (by simp [c1])
    have e2 := (k.B _ _ _ _ p2 (k.sub _ _ (k.d.pi _ _ q.1 (by simp) (by simp)))).1 rfl
    simp only [sdK, List.mem_eraseDups, List.mem_filter] at my; simp at e1 e2
    obtain ⟨_, v, w⟩ := k.y.seeds y my.1; rw [e1] at v w
    exact ⟨(w j' (by omega)).symm, v⟩
  by_cases kn : ∃ a, m.key = some a ∧ (∀ a', ¬c.al.ky 0 a a') ∧ ∀ p', ¬c.al.pa a.1 p'
  · exact .inr kn
  refine .inl ⟨_, _, (nt_pr S k.d F F' h sp ?_).2, c1.symm⟩
  have kk := key_known kn; rw [(pkn_inj c.X c2).1] at kk
  have T : c.T = s.t.out.reverse ++ [.notes (lastK g s c.C)] := by rw [T_eq k.x, zs_fst k.x]
  have v0 : ∀ {a}, (∀ i, a ≠ .cm i) → a ∈ vis c.on c.C c.T → a ∈ (leakN (CoreLeakView.on g) c.C s.t.out.reverse).words ∨
      ∃ n ∈ lastK g s c.C, a = .clW n.cls ∨ a = .rcm n.grp ∨ ∃ b, n.key = some b ∧ a = .key b.1 b.2 := fun n m => by
    rw [T] at m; refine (vis_snoc.1 m).imp (fun m => k.x.on.1 ▸ vis_words S n m) fun ⟨n, u, z, w⟩ => ⟨n, u, ?_⟩
    rcases e : n.key with _ | ⟨p, i⟩ <;> simp [opening, e, keyD, Doc.tup, Doc.list, Doc.words] at w ⊢ <;> grind
  have mem : (c.X.at_ r t).n ∈ lastK g s c.C := by
    simp only [lastK, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
    refine ⟨_, ⟨sd, ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · obtain ⟨z, mz, v, f⟩ := sh; rw [T, List.mem_append, List.mem_singleton] at mz
      rcases mz with mz | rfl
      · exact k.x.on.1 ▸ vis_words S (by simp) (sh_vis (a := (2, _)) ⟨z, mz, v, f⟩ (by simp [ev, Doc.tup, Doc.list, Doc.words]))
      · cases List.mem_singleton.1 f
    · have := (h.1.2.2.2 _ (.inr rfl)).elim (·.2.1) (·.2.1); simp only [n1, sp, Bool.false_eq_true, if_false] at this
      exact (v0 (by simp) this).resolve_right (by simp)
    · cases e : (c.X.at_ r t).n.key with
      | none => rfl
      | some a =>
        simp only [e, Option.all_some, pak, Bool.or_eq_true, List.contains_iff_mem] at kk ⊢
        rcases or_assoc.2 kk with z | z
        · rcases v0 (by simp) (z.elim id (paks_vis S)) with z | ⟨n, u, z⟩
          · exact .inl z
          · simp at z; simp only [lastK, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true] at u
            obtain ⟨y, u, rfl⟩ := u; simpa [z] using u.2.2
        · exact .inr ((v0 (by simp) z).resolve_right (by simp))
  have w : ∀ {a}, (2, a) ∈ (opening (c.X.at_ r t).n).words → a ∈ vis c.on c.C c.T := fun m => by rw [T]; exact vis_snoc.2 (.inr ⟨_, mem, _, m⟩)
  simp only [opened, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨⟨w (by simp [opening, Doc.tup, Doc.list, Doc.words]), w (by simp [opening, Doc.tup, Doc.list, Doc.words])⟩, kk⟩
theorem extraK {Rk : Term → Term → Prop} (hk : ∀ i, Rk (c.X.hk i) (c.Y.hk i)) (ad : Ad c s s' Rk) (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.X.pre r ∧ x.1 % 3 = 0) : c.ExtraR Rk := by
  have F := (fitsK k.x).1; have F' := (fitsK k.y).1
  have af : ∀ {p p' q'}, c.ac p p' → c.ac p q' → p' = q' := fun a b => by
    have := (k.B _ _ _ _ ((k.ac _ _).1 a).1 ((k.ac _ _).1 b).1).1 rfl; injection this
  have ow : ∀ a b, c.X.own (2 * a) = (s.t.plan a).p ∧ c.Y.own (2 * b) = (s'.t.plan b).p := fun a b =>
    ⟨by rw [(k.x.one _).2.2.2, show 2 * a / 2 = a by omega], by have := (k.y.one (2 * b)).2.2.2; rwa [show 2 * b / 2 = b by omega] at this⟩
  refine { C := k.C, sd := sd_K k, fresh := fresh_of fun r => ?_, hk, adv := fun m a b => ?_, u := fun r r' h => ?_, run := fun r r' h => ?_, kc := fun r r' _ _ _ ⟨j, j', l⟩ => ?_,
           rh := fun r r' h => ⟨(k.x.one r).2.1, fun t o => op_uniq k ((k.rh _ _).1.1 h) (o.elim (k.rh _ _).1.1 id)⟩,
           lk := fun r j r' j' h => absurd h ((k.rh r r').2.2.2 j j').1, cd := fun r j r' j' h => absurd h ((k.rh r r').2.2.2 j j').2,
           pa := fun p p' h => ?_, ac := fun p p' h => ⟨fun _ => af h, fun a a' y e => ?_, fun r r' y tf e => ?_⟩, tf := fun r r' h => ?_,
           pf := fun r r' => (k.rh r r').2.1.1, kf := fun r r' h => absurd h (k.rh r r').2.2.1 }
  · obtain ⟨x, m, e⟩ := z r
    refine ⟨x, m, fun x' a => ?_⟩
    rcases a.1 with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp only at e <;> omega
  · rw [k.x.sk.2.2.2.1] at a; rw [k.x.sk.2.2.1] at b
    rcases sc_src k.x.ok a with ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨y, u, rfl, _⟩ <;> (try (rw [e] at b; cases b))
    obtain ⟨y', u', n, q⟩ := ad y u
    exact ⟨_, _, n, rfl, rfl, show c.symm.X.src _ = _ from k.y.sk.2.2.1 ▸ src_adv k.y.ok (got_cls k.y.ok u'), q⟩
  · obtain ⟨a, b, rfl, rfl, u, u', w, _⟩ := op_items k h
    have := (q_facts k.y u').2.2.2.2.2.2.2.2.2.1; simp only [Cx.symm] at this
    rw [(q_facts k.x u).2.2.2.2.2.2.2.2.2.1, this]; exact w
  · have gn : c.X.gnd r = c.Y.gnd r' := Option.ext fun t => ⟨gnd_half k h, gnd_half k.symm h.symm⟩
    obtain ⟨a, b, rfl, rfl, u, u', w, _⟩ := op_items k h
    obtain ⟨cp, pb, _⟩ := op_same k u u' h
    have X := k.x.cl a u; have Y := k.y.cl b u'; have o := k.x.one (2 * a); have o' := k.y.one (2 * b)
    have c' := (q_facts k.y u').2.2.2.2.2.2.2.2.1; simp only [Cx.symm] at Y o' c'
    have ru := run_eq k.C (op_n h) gn (by simp [LeakWd.feo, LeakWd.fe, o.1, o'.1, c', (q_facts k.x u).2.2.2.2.2.2.2.2.1, cp])
      fun t l => ⟨(op_oa h l).1, (dm_open (op_oa h l).2.2.1).1⟩
    refine ⟨o.1.trans o'.1.symm, by rw [X.2.2.2.2.1, Y.2.2.2.2.1, LeakWd.c, LeakWd.c, op_n h, k.C], gn, ?_, fun j _ => by rw [X.2.2.2.2.2 j, Y.2.2.2.2.2 j, ru, pb, w, (op_num k h).2]⟩
    unfold RhoOK; rw [o.2.1, o'.2.1]; exact (k.rh _ _).1.2 h
  · have h : c.al.op r r' := let z := l.1.resolve_left ((k.rh r r').2.2.2 j j').1; ⟨z.1, z.2.1⟩
    obtain ⟨a, b, rfl, rfl, _⟩ := op_items k h
    have o' := (k.y.one (2 * b)).2.2.1; simp only [Cx.symm] at o'
    rw [(k.x.one _).2.2.1, o', show 2 * a / 2 = a by omega, show 2 * b / 2 = b by omega]; exact (op_num k h).1
  · refine (k.ac _ _).2 ⟨k.sub _ _ (k.d.pi _ _ h.1.1 (by simp) (by simp)), ?_, ?_⟩ <;> simp only [Au, Bool.or_eq_true, List.contains_iff_mem]
    · exact .inr (visK k (by simp) h.1.2.1)
    · exact .inr (visK k.symm (by simp) h.2.2.1)
  · have ak : ∀ {b}, c.R (2, kn 3 a) (2, kn 3 b) → b = a' := fun q => by
      have := (k.d.B _ _ _ _ (k.d.pi _ _ q (by simp) (by simp)) (k.d.pi _ _ y.1.2.1 (by simp) (by simp))).1 rfl
      simp [kn] at this; exact Prod.ext this.1 this.2
    rcases y.1.2.2.2.1 rfl with ⟨r, t, ⟨q, o, rfl⟩, sp, ky⟩ | hx
    · obtain ⟨i, j, me, u, u', op, _, _, ac⟩ := opn_items k o; rw [me] at sp ky
      have oa := op_oa op sp.1
      have sp' : c.Y.sp (2 * j) t := ⟨op_n op ▸ sp.1, oa.1.symm.trans sp.2⟩
      have p1 := (k.x.cl i u).2.2.1 t sp; have p2 := (k.y.cl j u').2.2.1 t sp'
      obtain ⟨b, kb⟩ := Option.isSome_iff_exists.1 ((F'.wf.scA _ t op.2.1 sp'.1).2 sp'.2)
      have dm : DM c.Rb (akD (c.X.at_ (2 * i) t).n.key) (akD (c.symm.X.at_ (2 * j) t).n.key) := oa.2.2.2 sp.2
      simp only [LeakWd.acc, ky, kb, akD, dm_w, Option.getD_some] at dm p1 p2
      obtain rfl := ak dm.1
      rw [(ow i j).1, e] at p1
      have sn : CoreLeakView.spends s i = true := by
        unfold CoreLeakView.spends; rw [← (q_facts k.x u).2.2.2.2.2.1.any_eq, ← actsK k.x]
        exact List.any_eq_true.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 sp.1), sp.2⟩
      exact (p2.trans (ow i j).2).trans (af (p1 ▸ ac rfl sn (p1 ▸ ((k.ac _ _).1 h).2.1)) h)
    · have m := (k.hx a).1.1 hx
      obtain ⟨z', m', q⟩ := MoveVerdicts.mem (posK k).1 _ m
      obtain ⟨_, _, ac, ky⟩ := host_pair k m m' q rfl
      obtain ⟨b, _, rfl, kz⟩ := ky a rfl
      rw [← ak kz.1.2.1]; exact af (e ▸ ac) h
  · obtain ⟨q, o, rfl⟩ := y.1.2
    obtain ⟨i, j, me, u, u', op, _, _, ac⟩ := opn_items k o
    obtain rfl := op_uniq k ⟨y.1.1, y.2.1⟩ (me ▸ op); rw [me] at tf e; rw [(k.x.cl i u).1] at tf; rw [(ow i j).1] at e
    exact (ow i j).2.trans (af (e ▸ ac rfl (by simpa using tf) (e ▸ ((k.ac _ _).1 h).2.1)) h)
  · obtain ⟨a, b, rfl, rfl, u, u', _⟩ := op_items k ⟨h.1.1, h.2.1⟩
    have := (k.y.cl b u').1; simp only [Cx.symm] at this
    rw [(k.x.cl a u).1, this, (op_same k u u' ⟨h.1.1, h.2.1⟩).2.2]
end LedgerRules.Priv.TallyMatch.ListEvents

end
section
/-! The design's leak: the privacy theorem for it, move by move; heights; the alignment built from equal leaks. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch.ListEvents
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
def par (z : LEv) : Option Nat := match (flat z).head? with | some (.block _ p _ _) => some p | _ => none
def hstep (l : List Nat) (z : LEv) : List Nat := match par z with | some p => l ++ [l.getD p 0 + 1] | none => l
def honB : Ev → Bool | .block _ _ _ _ _ false _ => false | _ => true
theorem step_h (g : CoreLeakView.Dial) (s : CoreLeakView.S) (e : Ev) : ∃ z k x, (CoreLeakView.lowerEv g s e).t.out = z :: s.t.out ∧ (CoreLeakView.lowerEv g s e).ok = k :: s.ok ∧
    (CoreLeakView.lowerEv g s e).ex = x :: s.ex ∧ (honB e = true → (∀ b p n u v c, e = .block b p n u v true c → k = some c) →
      (CoreLeakView.lowerEv g s e).t.nodes.map (·.path.length) = hstep (s.t.nodes.map (·.path.length)) z) := by
  cases e with
  | block b p n u v hon ok =>
    cases hon
    · cases ok <;> exact ⟨_, _, _, rfl, rfl, rfl, nofun⟩
    · simp only [CoreLeakView.lowerEv, if_true, CoreLeakView.put?]
      generalize (if (true && _) = true then why [] _ else why _ _) = no
      by_cases z : no = 0 <;> cases ok <;> simp only [z, if_true, if_false] <;> refine ⟨_, _, _, rfl, rfl, rfl, fun _ h => ?_⟩ <;>
        have := h _ _ _ _ _ _ rfl <;> simp [z] at this
      · have : (s.t.node p).path.length = (s.t.nodes.map (·.path.length)).getD p 0 := by
          simp only [Tab.node, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s.t.nodes[p]? <;> rfl
        show List.map _ (s.t.nodes ++ [_]) = _ ++ [_]
        rw [List.map_append, ← this]; rfl
      · rfl
  | reveal x => cases x <;> simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (try split) <;> exact ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | credit a n t c =>
    simp only [CoreLeakView.lowerEv]
    split <;> refine ⟨_, _, _, rfl, rfl, rfl, fun _ _ => ?_⟩ <;> (split <;> (try split) <;> rfl)
  | _ => simp only [CoreLeakView.lowerEv, CoreLeakView.put?] <;> (try split) <;> (try split) <;> exact ⟨_, _, _, rfl, rfl, rfl, fun _ _ => rfl⟩
/-- heights are read off the blocks' parents -/
theorem run_h (g : CoreLeakView.Dial) : ∀ l : List Ev, let s := CoreLeakView.run g l.reverse; s.ok.length = l.length ∧ s.ex.length = s.t.out.length ∧
    (l.all honB = true → CoreLeakView.agrees g l.reverse = true → s.t.nodes.map (·.path.length) = s.t.out.reverse.foldl hstep [1])
  | [] => ⟨rfl, rfl, fun _ _ => rfl⟩
  | e :: l => by
    obtain ⟨p, p', q⟩ := run_h g l
    obtain ⟨z, k, x, a, b, b', c⟩ := step_h g (CoreLeakView.run g l.reverse) e
    have r : CoreLeakView.run g (e :: l).reverse = CoreLeakView.lowerEv g (CoreLeakView.run g l.reverse) e := by simp [CoreLeakView.run]
    refine ⟨by rw [r, b]; simp [p], by rw [r, a, b']; simp [p'], fun h ag => ?_⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold CoreLeakView.agrees at ag q
    rw [r, b, List.reverse_cons, List.reverse_cons, List.zip_append (by simp [p]), List.all_append, Bool.and_eq_true] at ag
    rw [r, a, List.reverse_cons, List.foldl_append, ← q h.2 ag.1]
    exact c h.1 fun _ _ _ _ _ _ e => by subst e; simpa using ag.2
theorem seen_head {C} : ∀ {z x}, (flat z).head? = some x → seen C z = seen C x := by
  intro z; induction z with
  | both a b p _ =>
    intro x h
    have : ∀ z, flat z ≠ [] := fun z => by induction z <;> simp_all [flat]
    cases e : flat a with
    | nil => exact absurd e (this a)
    | cons y l => simp [flat, e] at h; exact p (by simp [e, h])
  | _ => intro x h; simp [flat] at h; rw [h]
theorem form_till {on R f f'} (S : Std on) (h : DM R (form on f) (form on f')) : f.p.ext.till = f'.p.ext.till := by
  simp only [form, S.t .ext (by decide), Doc.tup, Doc.list, dm_cons, dm_n, num, extD, if_true, Int.natCast_inj] at h; exact h.2.2.2.1.2.1
/-- a shown form carries its expiry, index and anchor -/
theorem tag_eq {g R y y'} (D : DOk g) (h : DM R (form (CoreLeakView.on g) (CoreLeakView.tagF g y)) (form (CoreLeakView.on g) (CoreLeakView.tagF g y'))) :
    y.1.p.ext.till = y'.1.p.ext.till ∧ y.1.e = y'.1.e ∧ y.2 = y'.2 := by
  have := form_till (std_K D).1 h; simp only [CoreLeakView.tagF, D.has, if_true] at this
  exact ⟨(cp_inj this).1, cp_inj (cp_inj this).2⟩
theorem ListMatchAll.map {S : γ → δ → Prop} {f : α → γ} {h : β → δ} {l m} (a : All2 (fun x y => S (f x) (h y)) l m) : All2 S (l.map f) (m.map h) := by
  induction a with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem par_half {on C R} (S : Std on) (pa : on .parent = true) (ch : .chain ∈ C) {z z' p} (h : EM on C R z z') (e : par z = some p) : par z' = some p := by
  unfold par at e ⊢; split at e <;> cases e
  rename_i q; have a := (h (by rw [seen_head q]; simpa [seen] using ch)).2
  have l := @leaf_flat z'
  generalize flat z = u at a q; generalize flat z' = w at a l
  cases a with
  | nil => cases q
  | cons a _ => cases q; obtain ⟨_, _, _, _, rfl, b, _⟩ := cov_block S (l (.head _)) a; simp [b pa]
theorem ht_of {s s' : CoreLeakView.S} {u w} (a : s.t.nodes.map (·.path.length) = u.foldl hstep [1]) (b : s'.t.nodes.map (·.path.length) = w.foldl hstep [1])
    (p : All2 (fun z z' => par z = par z') u w) : s.t.nodes.length = s'.t.nodes.length ∧ ∀ n, CoreLeakView.ht s n = CoreLeakView.ht s' n := by
  have : s.t.nodes.map (·.path.length) = s'.t.nodes.map (·.path.length) := by
    rw [a, b]; clear a b; generalize [1] = l
    induction p generalizing l with | nil => rfl | cons q _ ih => simp only [List.foldl_cons, hstep, q]; exact ih _
  refine ⟨by simpa using congrArg List.length this, fun n => ?_⟩
  have := congrArg (·[n]?) this; simp only [List.getElem?_map] at this
  unfold CoreLeakView.ht Tab.node; cases p : s.t.nodes[n]? <;> cases q : s'.t.nodes[n]? <;> simp [p, q] at this ⊢; rw [this]
variable {g : CoreLeakView.Dial} {s s' : CoreLeakView.S} {c : Cx} {π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop} (k : KK g s s' c π0)
include k
theorem xm {z z'} (m : z ∈ zs s) (m' : z' ∈ zs s') (p : PZ g s s' c π0 z z') (v : seen c.C z.1 = true) : DeliverySim.XM c s s' z.1 z'.1 z.2 z'.2 := by
  have u := p.2; simp only [exS, v, (p.1 v).1, if_true] at u
  cases e : z.2 with
  | host q => obtain ⟨q', e', ac, ky⟩ := host_pair k m m' p e
              rw [e']; exact ⟨ac, fun a a' h h' => by obtain ⟨b, i, _, ky⟩ := ky a h; rw [h'] at i; cases i; exact ky⟩
  | opened j r =>
    obtain ⟨r', e', h, h', op, pr, co, _, ac⟩ := opn_pair k m m' p v e
    rw [e']; refine ⟨rfl, (op_same k h h' op).2.1, co, ?_⟩; rintro rfl
    have o := (k.y.one (2 * r')).2.2.2; simp only [Cx.symm] at o
    rw [(q_facts k.x h).2.1, (q_facts k.y h').2.1, (k.x.one _).2.2.2, o, (run2 k.x h).2, (run2 k.y h').2, (k.x.cl r h).1]
    refine ⟨(k.rh _ _).2.1.2 (pr nofun).1, fun t => ac (by simpa using t) nofun ?_, (pr nofun).2⟩
    simp only [Au, aus, Bool.or_eq_true, List.contains_iff_mem, List.mem_filterMap, List.mem_map]
    exact .inl ⟨_, ⟨z, m, rfl⟩, by simpa [exS, v, e] using t⟩
  | ask a b d f i =>
    cases e' : z'.2 <;> simp [e, e', exD, Doc.list, Int.natCast_inj, DeliverySim.XM] at u ⊢
    rename_i a' _ _ _ _; exact ⟨by cases a <;> cases a' <;> simp at u ⊢, u.2⟩
  | _ => cases e' : z'.2 <;> simp [e, e', exD, Doc.list, Int.natCast_inj, DeliverySim.XM] at u ⊢ <;> exact u
theorem ht_eq (ch : .chain ∈ c.C) (a : s.t.nodes.map (·.path.length) = s.t.out.reverse.foldl hstep [1])
    (b : s'.t.nodes.map (·.path.length) = s'.t.out.reverse.foldl hstep [1]) : s.t.nodes.length = s'.t.nodes.length ∧ ∀ n, CoreLeakView.ht s n = CoreLeakView.ht s' n := by
  have p : c.on .parent = true := k.x.on.1 ▸ (std_K k.D).2.2.2
  refine ht_of a b ?_; rw [← zs_fst k.x, ← zs_fst k.y]
  exact ListMatchAll.map (MoveVerdicts.imp (MoveVerdicts.and (posK k).1 (MoveVerdicts.flip (posK k.symm).1)) fun _ _ _ _ h =>
    Option.ext fun _ => ⟨par_half (stdK k) p ch h.1.1, par_half (stdK k) p ch h.2.1⟩)
variable (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.X.pre r ∧ x.1 % 3 = 0) (z' : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.Y.pre r ∧ x.1 % 3 = 0)
include z z' in
/-- The privacy theorem for the design's leak, with nothing said of the coalition's words. ad: from got_match. -/
theorem lk_privacy_free (ad : All2 (fun y y' => c.al.nt y.2 y'.2) s.t.got s'.t.got) : GoodR c.X c.Y c.al (fun _ _ => True) ∧ GoodR c.Y c.X c.symm.al (fun _ _ => True) ∧ SELeak c.X c.Y c.al ∧
    All2 (fun z z' => EvC c z.1 z'.1 ∧ (seen c.C z'.1 = true → seen c.C z.1 = true) ∧ (seen c.C z.1 = true → DeliverySim.XM c s s' z.1 z'.1 z.2 z'.2)) (zs s) (zs s') := by
  have L : c.SideR fun _ _ => True := ⟨(fitsK k.x).1, (fitsK k.x).2.1, (fitsK k.x).2.2, extraK k (fun _ => trivial)
    (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem ad y m; ⟨y', u, n, trivial, trivial⟩) z⟩
  have L' : c.symm.SideR fun _ _ => True := ⟨(fitsK k.y).1, (fitsK k.y).2.1, (fitsK k.y).2.2, extraK k.symm (fun _ => trivial)
    (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem (MoveVerdicts.flip ad) y m; ⟨y', u, n.symm, trivial, trivial⟩) z'⟩
  refine ⟨good (stdK k) k.d L.F L'.F L.E, good (c := c.symm) (stdK k.symm) k.d.symm L'.F L.F L'.E, set_of_leak (stdK k) k.d L.F L'.F L.E L'.E,
    MoveVerdicts.imp (MoveVerdicts.and (posK k).1 (MoveVerdicts.flip (posK k.symm).1)) fun y m y' m' h =>
    ⟨fun v => ⟨(h.1.1 v).1, MoveVerdicts.imp (h.1.1 v).2 fun x u w t q => ?_⟩, fun v => (h.2.1 v).1, xm k m m' h.1⟩⟩
  exact cov (stdK k) (k.x.on.1 ▸ (std_K k.D).2.1) k.d L L' (shK k m v u) (shK k.symm m' (h.1.1 v).1 t) q
/-- The theorem at the design's leak. -/
theorem lk_privacy (hk : ∀ i, RK c.X c.Y c.al (c.X.hk i) (c.Y.hk i)) (hk' : ∀ i, RK c.Y c.X c.symm.al (c.Y.hk i) (c.X.hk i))
    (z : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.X.pre r ∧ x.1 % 3 = 0) (z' : ∀ r, ∃ x : Nat × Nat, .coin x.1 x.2 ∈ c.Y.pre r ∧ x.1 % 3 = 0)
    (ad : All2 (fun y y' => c.al.nt y.2 y'.2 ∧ RK c.X c.Y c.al (c.X.psi y.2.cls) (c.Y.psi y'.2.cls) ∧ RK c.X c.Y c.al (c.X.rcm y.2.cls) (c.Y.rcm y'.2.cls) ∧
      RK c.Y c.X c.symm.al (c.Y.psi y'.2.cls) (c.X.psi y.2.cls) ∧ RK c.Y c.X c.symm.al (c.Y.rcm y'.2.cls) (c.X.rcm y.2.cls)) s.t.got s'.t.got) :
    c.Side ∧ c.symm.Side ∧ Hy c.X c.Y c.al ∧ All2 (fun z z' => EvC c z.1 z'.1 ∧ (seen c.C z'.1 = true → seen c.C z.1 = true) ∧
      (seen c.C z.1 = true → DeliverySim.XM c s s' z.1 z'.1 z.2 z'.2)) (zs s) (zs s') :=
  have L : c.Side := ⟨(fitsK k.x).1, (fitsK k.x).2.1, (fitsK k.x).2.2, extraK k hk (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem ad y m; ⟨y', u, n.1, n.2.1, n.2.2.1⟩) z⟩
  have L' : c.symm.Side := ⟨(fitsK k.y).1, (fitsK k.y).2.1, (fitsK k.y).2.2, extraK k.symm hk' (fun y m => let ⟨y', u, n⟩ := MoveVerdicts.mem (MoveVerdicts.flip ad) y m; ⟨y', u, n.1.symm, n.2.2.2⟩) z'⟩
  ⟨L, L', hy_of_leak (stdK k) k.d L.F L'.F L.E L'.E, (lk_privacy_free k z z' (MoveVerdicts.imp ad fun _ _ _ _ h => h.1)).2.2.2⟩
omit k
def mkCx (g : CoreLeakView.Dial) (s s' : CoreLeakView.S) (C : List LedgerRules.Role) (X Y : LeakWd) (τ τ' : List Nat) (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (π π0 : AllowedLeakage.Nm → AllowedLeakage.Nm → Prop) : Cx :=
  let c : Cx := { on := CoreLeakView.on g, C, T := CoreLeakView.lower g s C, T' := CoreLeakView.lower g s' C, X, Y, R, π, ix := ixK s, iy := ixK s', rx := rxK τ, ry := rxK τ'
                  hx := fun a => (.pak a, .host a.1) ∈ zs s, hy := fun a => (.pak a, .host a.1) ∈ zs s'
                  ac := fun p p' => π0 (.party p) (.party p') ∧ Au g s C p = true ∧ Au g s' C p' = true
                  rh := fun _ _ => False, pf := fun _ _ => False, kf := fun _ _ => False, lk := fun _ _ _ _ => False, cd := fun _ _ _ _ => False }
  { c with rh := c.al.op, pf := c.al.prs }
end LedgerRules.Priv.TallyMatch.ListEvents

end
